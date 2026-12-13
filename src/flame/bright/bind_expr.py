"""Bind PostgreSQL scalar expressions, subqueries, windows, and aggregates inline."""

from __future__ import annotations

from collections.abc import Iterable
from dataclasses import dataclass
import re

from pglast import ast, enums

from flame.catalog import BOOL, INT4, ColumnType, SqlType

from . import block
from .bind_literal import numeric_literal, numeric_scale, typed_literal
from .collect import (
    InlineAggregate,
    InlineAggWindow,
    InlineCol,
    InlineExistsSubquery,
    InlineExpr,
    InlineInSubquery,
    InlineRankWindow,
    InlineRef,
    InlineScalarSubquery,
)
from .errors import reject
from .expressions import (
    TEMPORAL_KEYS,
    Aggregate,
    Binary,
    Choice,
    Expr,
    Literal,
    Operator,
    Parameter,
    SortKey,
    Unary,
    temporal_key,
)
from .resolve import ColumnScope, resolve_column


@dataclass(frozen=True)
class ExprMode:
    """Which computed calls are legal in the current clause."""

    subqueries: bool = False
    windows: bool = False
    aggregates: bool = False


PLAIN = ExprMode()
WHERE_MODE = ExprMode(subqueries=True)
SELECT_MODE = ExprMode(subqueries=True, windows=True, aggregates=True)
ORDER_MODE = ExprMode(windows=True, aggregates=True)
HAVING_MODE = ExprMode(aggregates=True)


def inferred_name(node: ast.Node | None, bound: InlineExpr | None = None):
    if isinstance(node, ast.A_Expr) and node.kind == enums.A_Expr_Kind.AEXPR_NULLIF:
        return "nullif", True
    if isinstance(node, ast.ColumnRef):
        return node.fields[-1].sval, True
    if isinstance(node, ast.FuncCall):
        return node.funcname[-1].sval, True
    if isinstance(node, ast.CoalesceExpr):
        return "coalesce", True
    if isinstance(node, ast.CaseExpr):
        label, strong = inferred_name(node.defresult)
        return (label, True) if strong else ("case", False)
    if isinstance(node, ast.TypeCast):
        label, strong = inferred_name(node.arg)
        return (label, True) if strong else (node.typeName.names[-1].sval, False)
    if isinstance(node, ast.SubLink):
        if node.subLinkType == enums.SubLinkType.EXISTS_SUBLINK:
            return "exists", True
        if node.subLinkType == enums.SubLinkType.EXPR_SUBLINK:
            if isinstance(bound, InlineScalarSubquery):
                return bound.query.columns[0].name, True
    return "?column?", False


def expect(expr: InlineExpr, dtype: SqlType, node: ast.Node) -> InlineExpr:
    if isinstance(node, ast.A_Const) and node.isnull:
        return Literal(ColumnType(dtype, True), None)
    if expr.type.dtype is not dtype:
        reject(f"expected {dtype.value}, got {expr.type.dtype.value}", node)
    return expr


def common_dtype(types: Iterable[SqlType], node: ast.Node) -> SqlType:
    types = set(types)
    if not types:
        return SqlType.TEXT
    if len(types) == 1:
        return next(iter(types))
    if SqlType.NUMERIC in types and types <= {
        SqlType.NUMERIC,
        SqlType.INT4,
        SqlType.INT8,
    }:
        return SqlType.NUMERIC
    if types == {SqlType.INT4, SqlType.INT8}:
        return SqlType.INT8
    reject("incompatible SQL types", node)


def coerce(expr: Expr, target: ColumnType) -> Expr:
    if target.dtype == SqlType.NUMERIC and expr.type.dtype != SqlType.NUMERIC:
        if expr.type.dtype == SqlType.INT4:
            expr = Unary(
                ColumnType(SqlType.INT8, expr.type.nullable), Operator.WIDEN, expr
            )
        expr = Unary(
            ColumnType(SqlType.NUMERIC, expr.type.nullable), Operator.TO_NUMERIC, expr
        )
    if expr.type.dtype != target.dtype:
        expr = Unary(ColumnType(target.dtype, expr.type.nullable), Operator.WIDEN, expr)
    if target.nullable and not expr.type.nullable:
        expr = Unary(target, Operator.NULLABLE, expr)
    return expr


def equal_values(left: Expr, right: Expr, node: ast.Node) -> Binary:
    dtype = common_dtype((left.type.dtype, right.type.dtype), node)
    left = coerce(left, ColumnType(dtype, left.type.nullable))
    right = coerce(right, ColumnType(dtype, right.type.nullable))
    if dtype in TEMPORAL_KEYS:
        return equal_values(temporal_key(left), temporal_key(right), node)
    op = {
        SqlType.INT4: Operator.EQ_INT,
        SqlType.INT8: Operator.EQ_BIG,
        SqlType.NUMERIC: Operator.EQ_NUMERIC,
        SqlType.TEXT: Operator.EQ_TEXT,
        SqlType.BOOL: Operator.EQ_BOOL,
    }[dtype]
    return Binary(
        ColumnType(SqlType.BOOL, left.type.nullable or right.type.nullable),
        op,
        left,
        right,
    )


def alternatives(
    nodes: Iterable[ast.Node | None],
    scope: ColumnScope,
    mode: ExprMode,
    context: ast.Node,
    *,
    comparison: bool = False,
) -> list[InlineExpr]:
    values = [
        None
        if node is None or isinstance(node, ast.A_Const) and node.isnull
        else bind_expression(node, scope, mode)
        for node in nodes
    ]
    types = {v.type.dtype for v in values if v is not None}
    if comparison and types == {SqlType.DATE, SqlType.TIMESTAMP}:
        axis = {
            SqlType.DATE: Operator.DATE_COMPARE_KEY,
            SqlType.TIMESTAMP: Operator.TIMESTAMP_COMPARE_KEY,
        }
        return [
            Literal(ColumnType(SqlType.INT8, True), None)
            if v is None
            else Unary(ColumnType(SqlType.INT8, v.type.nullable), axis[v.type.dtype], v)
            for v in values
        ]
    dtype = common_dtype(types, context)
    return [
        Literal(ColumnType(dtype, True), None)
        if v is None
        else coerce(v, ColumnType(dtype, v.type.nullable))
        for v in values
    ]


def bool_binary(op: Operator, left: Expr, right: Expr) -> Binary:
    return Binary(
        ColumnType(SqlType.BOOL, left.type.nullable or right.type.nullable),
        op,
        left,
        right,
    )


def compare_values(
    symbol: str, left: InlineExpr, right: InlineExpr, node: ast.Node
) -> InlineExpr:
    if symbol in ("=", "<>"):
        result = equal_values(left, right, node)
    else:
        if left.type.dtype in TEMPORAL_KEYS:
            left, right = temporal_key(left), temporal_key(right)
        op = {
            SqlType.INT4: Operator.GT_INT,
            SqlType.INT8: Operator.GT_BIG,
            SqlType.BOOL: Operator.GT_BOOL,
            SqlType.NUMERIC: Operator.GT_NUMERIC,
        }.get(left.type.dtype)
        if left.type.dtype == SqlType.TEXT and any(
            isinstance(x, Unary) and x.op == Operator.COLLATE_C for x in (left, right)
        ):
            op = Operator.GT_TEXT_C
        if op is None:
            reject("unsupported ordered comparison for this type", node)
        if symbol in ("<", ">="):
            left, right = right, left
        result = bool_binary(op, left, right)
    return (
        Unary(result.type, Operator.NOT, result)
        if symbol in ("<>", "<=", ">=")
        else result
    )


SCALAR_FUNCTIONS = {"lower", "btrim", "date_trunc"}


def string_constant(node: ast.Node):
    return (
        node.val.sval
        if isinstance(node, ast.A_Const) and isinstance(node.val, ast.String)
        else None
    )


def timestamp_operand(arg: InlineExpr, node: ast.Node) -> InlineExpr:
    if arg.type.dtype == SqlType.DATE:
        return Unary(
            ColumnType(SqlType.TIMESTAMP, arg.type.nullable),
            Operator.DATE_MIDNIGHT,
            arg,
        )
    if arg.type.dtype not in (SqlType.TIMESTAMP, SqlType.TIMESTAMPTZ):
        reject("expected a date or timestamp", node)
    return arg


def scalar_function(node: object) -> bool:
    return (
        isinstance(node, ast.FuncCall)
        and node.funcname[-1].sval in SCALAR_FUNCTIONS
        and tuple(n.sval for n in node.funcname[:-1]) in ((), ("pg_catalog",))
    )


def bind_expression(
    node: ast.Node | InlineCol,
    scope: ColumnScope,
    mode: ExprMode = PLAIN,
) -> InlineExpr:
    if isinstance(node, ast.ParamRef):
        parameters = scope.parameters
        if not 1 <= node.number <= len(parameters):
            reject(f"undeclared query parameter ${node.number}", node)
        slot = node.number - 1
        return Parameter(parameters[slot].type, slot)
    if isinstance(node, ast.SubLink):
        if not mode.subqueries:
            reject("subquery unsupported in this expression context", node)
        return bind_subquery(node, scope)
    if isinstance(node, ast.FuncCall) and node.over:
        if not mode.windows:
            reject("subquery unsupported in this expression context", node)
        return bind_window(node, scope, mode)
    if isinstance(node, InlineCol):
        return node
    if isinstance(node, ast.ColumnRef):
        return resolve_column(node, scope)
    if isinstance(node, ast.CollateClause):
        if tuple(n.sval for n in node.collname) not in (
            ("C",),
            ("POSIX",),
            ("pg_catalog", "C"),
            ("pg_catalog", "POSIX"),
        ):
            reject("expected explicit C or POSIX collation", node)
        value = expect(bind_expression(node.arg, scope, mode), SqlType.TEXT, node.arg)
        return Unary(value.type, Operator.COLLATE_C, value)
    if isinstance(node, ast.TypeCast):
        return bind_cast(node, scope, mode)
    if isinstance(node, ast.CaseExpr):
        operand = (
            bind_expression(node.arg, scope, mode) if node.arg is not None else None
        )
        values = alternatives(
            [arm.result for arm in node.args] + [node.defresult], scope, mode, node
        )
        target = ColumnType(values[0].type.dtype, any(v.type.nullable for v in values))
        result = coerce(values[-1], target)
        for arm, value in reversed(list(zip(node.args, values))):
            condition = bind_expression(arm.expr, scope, mode)
            condition = (
                equal_values(operand, condition, arm.expr)
                if operand is not None
                else expect(condition, SqlType.BOOL, arm.expr)
            )
            result = Choice(target, condition, coerce(value, target), result)
        return result
    if scalar_function(node):
        return bind_scalar_function(node, scope, mode)
    if isinstance(node, ast.FuncCall):
        if not mode.aggregates:
            reject(f"unsupported expression ({type(node).__name__})", node)
        inner_mode = ExprMode(subqueries=mode.subqueries)
        return InlineAggregate(bind_aggregate(node, scope, inner_mode), node)
    if isinstance(node, ast.CoalesceExpr):
        values = alternatives(node.args, scope, mode, node)
        result = values[-1]
        for value in reversed(values[:-1]):
            result = (
                Binary(result.type, Operator.COALESCE, value, result)
                if value.type.nullable
                else value
            )
        return result
    if isinstance(node, ast.A_Const):
        value = node.val
        if node.isnull:
            return Literal(ColumnType(SqlType.TEXT, True), None)
        if isinstance(value, ast.Integer):
            return Literal(INT4, value.ival)
        if isinstance(value, ast.Float) and value.fval == "-2147483648":
            # PostgreSQL stores this boundary int4 literal in a raw Float node.
            return Literal(INT4, -(2**31))
        if isinstance(value, ast.Float) and re.fullmatch(r"-?[0-9]+", value.fval):
            if len(value.fval) <= 20 and -(2**63) <= int(value.fval) < 2**63:
                return Literal(ColumnType(SqlType.INT8), int(value.fval))
            return numeric_literal(value.fval, (), node)
        if isinstance(value, ast.Float) and any(c in value.fval.lower() for c in ".e"):
            return numeric_literal(value.fval, (), node)
        if isinstance(value, ast.String):
            return Literal(ColumnType(SqlType.TEXT), value.sval)
        if isinstance(value, ast.Boolean):
            return Literal(BOOL, value.boolval)
        reject("only int4 and Boolean literals are supported", node)
    if isinstance(node, ast.A_Expr):
        return bind_operator(node, scope, mode)
    if isinstance(node, ast.BoolExpr):
        operands = [
            expect(bind_expression(arg, scope, mode), SqlType.BOOL, arg)
            for arg in node.args
        ]
        if node.boolop == enums.BoolExprType.NOT_EXPR:
            return Unary(operands[0].type, Operator.NOT, operands[0])
        op = {
            enums.BoolExprType.AND_EXPR: Operator.AND,
            enums.BoolExprType.OR_EXPR: Operator.OR,
        }[node.boolop]
        result = operands[0]
        for operand in operands[1:]:
            result = Binary(
                ColumnType(SqlType.BOOL, result.type.nullable or operand.type.nullable),
                op,
                result,
                operand,
            )
        return result
    if isinstance(node, ast.NullTest) and not node.argisrow:
        test = Unary(BOOL, Operator.IS_NULL, bind_expression(node.arg, scope, mode))
        if node.nulltesttype == enums.NullTestType.IS_NULL:
            return test
        return Unary(BOOL, Operator.NOT, test)
    reject(f"unsupported expression ({type(node).__name__})", node)


def bind_in_test(
    expr_node: ast.Node,
    col: block.Column,
    index: int,
    scope: ColumnScope,
    node: ast.Node,
) -> Binary:
    rhs = block.InnerCol(col.type, index)
    if isinstance(expr_node, ast.A_Const) and expr_node.isnull:
        test: InlineExpr = Literal(ColumnType(col.type.dtype, True), None)
    else:
        test = bind_expression(expr_node, scope, WHERE_MODE)
    return equal_values(test, rhs, node)


def bind_subquery(node: ast.SubLink, scope: ColumnScope) -> InlineExpr:
    assert scope.bind_select is not None
    # Child SELECTs inherit CTE declarations; column binding only sees the local row.
    body = scope.bind_select(node.subselect)
    if node.subLinkType == enums.SubLinkType.ANY_SUBLINK and not node.operName:
        if isinstance(node.testexpr, ast.RowExpr):
            args = node.testexpr.args
            if not args or len(args) != len(body.columns):
                reject("IN subquery tuple length must match subquery columns", node)
            comparison = bind_in_test(args[0], body.columns[0], 0, scope, node)
            for index, (arg, col) in enumerate(
                zip(args[1:], body.columns[1:]), start=1
            ):
                comparison = bool_binary(
                    Operator.AND,
                    comparison,
                    bind_in_test(arg, col, index, scope, node),
                )
            return InlineInSubquery(body, comparison, node)
        if len(body.columns) != 1:
            reject("IN subquery requires one column", node)
        comparison = bind_in_test(node.testexpr, body.columns[0], 0, scope, node)
        return InlineInSubquery(body, comparison, node)
    if node.subLinkType == enums.SubLinkType.EXPR_SUBLINK:
        if len(body.columns) != 1 or not select_at_most_one(body, scope.cte_env.by_id):
            reject(
                "scalar subquery requires one column and provably at most one row",
                node,
            )
        dtype = ColumnType(body.columns[0].type.dtype, True)
        return InlineScalarSubquery(body, dtype, node)
    if node.subLinkType == enums.SubLinkType.EXISTS_SUBLINK:
        return InlineExistsSubquery(body, node)
    reject("expected EXISTS or IN subquery", node)


def select_at_most_one(
    query: block.Query, cte_defs: dict[int, block.CteDef] | None = None
) -> bool:
    """Return True if the query is statically bounded to at most one row."""
    body = query.body
    if body.limit in (0, 1):
        return True
    if isinstance(body, block.SetOpBlock):
        return False
    if body.grouping is not None:
        return body.grouping.sets == ((),)
    if body.source is None:
        return True
    defs = dict(cte_defs or {})
    for cte in query.ctes:
        defs[cte.cte_id] = cte
    return from_at_most_one(body.source, defs)


def from_at_most_one(
    item: block.FromItem, defs: dict[int, block.CteDef]
) -> bool:
    """Return True if a FROM item is statically bounded to at most one row."""
    if isinstance(item, block.Derived):
        return select_at_most_one(item.query, defs)
    if isinstance(item, block.CteRef):
        return item.cte_id in defs and select_at_most_one(defs[item.cte_id].query, defs)
    if isinstance(item, block.FromProject):
        return from_at_most_one(item.child, defs)
    return False


def bind_window(
    node: ast.FuncCall, scope: ColumnScope, mode: ExprMode
) -> InlineExpr:
    window = node.over
    if window.name or window.refname or window.frameOptions != 1058:
        reject("expected an inline window with the default RANGE frame", window)
    inner_mode = ExprMode(subqueries=mode.subqueries)
    partition = tuple(
        bind_expression(key, scope, inner_mode)
        for key in window.partitionClause or ()
    )
    keys = tuple(
        bind_window_sort_key(key, scope, inner_mode)
        for key in window.orderClause or ()
    )
    names = tuple(n.sval for n in node.funcname)
    name = names[-1]
    if name in ("rank", "dense_rank", "row_number") and names[:-1] in (
        (),
        ("pg_catalog",),
    ):
        if (
            node.args
            or node.agg_filter
            or node.agg_star
            or node.agg_order
            or node.agg_distinct
        ):
            reject("rank functions take no arguments", node)
        return InlineRankWindow(name, partition, keys, node)  # type: ignore[arg-type]
    if node.agg_distinct:
        reject("DISTINCT window aggregate is unsupported", node)
    agg = bind_aggregate(node, scope, inner_mode, allow_over=True)
    return InlineAggWindow(partition, keys, agg, node)


def bind_window_sort_key(
    node: ast.SortBy, scope: ColumnScope, mode: ExprMode
) -> SortKey[InlineRef]:
    if node.sortby_dir == enums.SortByDir.SORTBY_USING:
        reject("ORDER BY USING is unsupported", node)
    key = node.node
    expr = None
    if isinstance(key, ast.CollateClause):
        path = tuple(part.sval for part in key.collname)
        if path not in (
            ("C",),
            ("pg_catalog", "C"),
            ("POSIX",),
            ("pg_catalog", "POSIX"),
        ):
            reject("expected C or POSIX collation", key)
        expr = expect(bind_expression(key.arg, scope, mode), SqlType.TEXT, key)
    collated = expr is not None
    if expr is None:
        expr = bind_expression(key, scope, mode)
    if not collated and expr.type.dtype not in {
        SqlType.INT4,
        SqlType.INT8,
        SqlType.NUMERIC,
        *TEMPORAL_KEYS,
    }:
        reject(
            'expected int4, int8, numeric, temporal, or C-collated text ORDER BY key',
            key,
        )
    descending = node.sortby_dir == enums.SortByDir.SORTBY_DESC
    nulls_first = (
        node.sortby_nulls == enums.SortByNulls.SORTBY_NULLS_FIRST
        if node.sortby_nulls != enums.SortByNulls.SORTBY_NULLS_DEFAULT
        else descending
    )
    return SortKey(expr, descending, nulls_first)


def bind_aggregate(
    node: ast.FuncCall,
    scope: ColumnScope,
    mode: ExprMode,
    *,
    allow_over: bool = False,
) -> Aggregate[InlineRef]:
    name = tuple(s.sval for s in node.funcname)
    op = name[-1]
    if (
        op not in ("count", "sum", "min", "max", "avg")
        or name[:-1] not in ((), ("pg_catalog",))
        or node.agg_order
        or (node.over and not allow_over)
        or node.func_variadic
        or node.agg_within_group
    ):
        reject("only plain COUNT, SUM, MIN and MAX are supported", node)
    predicate_filter = (
        expect(
            bind_expression(node.agg_filter, scope, mode),
            SqlType.BOOL,
            node.agg_filter,
        )
        if node.agg_filter
        else None
    )
    distinct_arg = None
    if node.agg_distinct:
        if len(node.args or ()) != 1:
            reject("DISTINCT aggregates require one argument", node)
        distinct_arg = bind_expression(node.args[0], scope, mode)
    if op != "count":
        if len(node.args or ()) != 1 or node.agg_star:
            reject(f"{op.upper()} expects one int4 expression", node)
        arg = bind_expression(node.args[0], scope, mode)
        scale = (
            numeric_scale(arg, node)
            if op == "avg" and arg.type.dtype == SqlType.NUMERIC
            else None
        )
        if distinct_arg is not None:
            arg = block.DistinctValue(arg.type)
        if op == "avg" and arg.type.dtype in (SqlType.INT4, SqlType.INT8):
            arg = coerce(arg, ColumnType(SqlType.INT8, arg.type.nullable))
            ctor, dtype = "avgBig", SqlType.NUMERIC
        elif scale is not None:
            ctor, dtype = "avgNumeric", SqlType.NUMERIC
        elif op == "sum" and arg.type.dtype in (SqlType.NUMERIC, SqlType.INT8):
            arg = coerce(arg, ColumnType(SqlType.NUMERIC, arg.type.nullable))
            ctor, dtype = "sumNumeric", SqlType.NUMERIC
        elif op != "avg" and arg.type.dtype == SqlType.INT4:
            ctor, dtype = (
                op + "Int",
                SqlType.INT8 if op == "sum" else SqlType.INT4,
            )
        else:
            reject("unsupported aggregate argument type", node)
        return Aggregate(
            ctor,
            arg,
            ColumnType(dtype, True),
            predicate_filter,
            distinct_arg,
            scale,
        )
    if node.agg_star:
        predicate: InlineExpr = Literal(BOOL, True)
    elif len(node.args or ()) == 1:
        value = bind_expression(node.args[0], scope, mode)
        if distinct_arg is not None:
            value = block.DistinctValue(value.type)
        predicate = Unary(BOOL, Operator.NOT, Unary(BOOL, Operator.IS_NULL, value))
    else:
        reject("COUNT expects * or one expression", node)
    return Aggregate(
        "cons",
        predicate,
        ColumnType(SqlType.INT8),
        predicate_filter,
        distinct_arg,
    )


def bind_cast(
    node: ast.TypeCast, scope: ColumnScope, mode: ExprMode
) -> InlineExpr:
    path = tuple(n.sval for n in node.typeName.names or ())
    if (
        path in (("numeric",), ("pg_catalog", "numeric"))
        and node.typeName.typmods
        and not node.typeName.arrayBounds
        and not isinstance(node.arg, ast.A_Const)
    ):
        mods = node.typeName.typmods
        if len(mods) not in (1, 2) or any(
            not isinstance(m, ast.A_Const) or not isinstance(m.val, ast.Integer)
            for m in mods
        ):
            reject("invalid numeric precision or scale", node)
        precision = mods[0].val.ival
        scale = mods[1].val.ival if len(mods) == 2 else 0
        if not 1 <= precision <= 1000 or not -1000 <= scale <= 1000:
            reject("invalid numeric precision or scale", node)
        arg = bind_expression(node.arg, scope, mode)
        if arg.type.dtype not in (SqlType.INT4, SqlType.INT8, SqlType.NUMERIC):
            reject("expected a numeric cast operand", node)
        target = ColumnType(SqlType.NUMERIC, arg.type.nullable)
        return Unary(target, Operator.ROUND_NUMERIC, coerce(arg, target), scale)
    if (
        not isinstance(node.arg, ast.A_Const)
        and path
        and path[:-1] in ((), ("pg_catalog",))
        and not (node.typeName.typmods or node.typeName.arrayBounds)
    ):
        arg = bind_expression(node.arg, scope, mode)
        if path[-1] == "timestamp" and arg.type.dtype == SqlType.DATE:
            return timestamp_operand(arg, node)
        if path[-1] == arg.type.dtype.value:
            return arg
        if path[-1] in ("int8", "numeric") and arg.type.dtype in (
            SqlType.INT4,
            SqlType.INT8,
        ):
            return coerce(arg, ColumnType(SqlType(path[-1]), arg.type.nullable))
    return typed_literal(node)


def bind_scalar_function(
    node: ast.FuncCall, scope: ColumnScope, mode: ExprMode
) -> InlineExpr:
    name = node.funcname[-1].sval
    if (
        node.over
        or node.agg_order
        or node.agg_filter
        or node.agg_distinct
        or node.func_variadic
        or node.agg_star
    ):
        reject("invalid scalar function modifiers", node)
    if name == "date_trunc" and len(node.args or ()) in (2, 3):
        unit = (string_constant(node.args[0]) or "").lower()
        if unit not in ("year", "month", "day", "hour", "minute", "second"):
            reject("unsupported date_trunc unit", node)
        value = timestamp_operand(bind_expression(node.args[1], scope, mode), node)
        utc = value.type.dtype == SqlType.TIMESTAMPTZ
        if utc and (len(node.args) != 3 or string_constant(node.args[2]) != "UTC"):
            reject("timestamptz truncation requires the explicit UTC zone", node)
        if not utc and (
            len(node.args) != 2
            or bind_expression(node.args[1], scope, mode).type.dtype == SqlType.DATE
        ):
            reject("use an explicit timestamp cast for date_trunc on dates", node)
        return Unary(
            value.type,
            Operator.TRUNC_UTC if utc else Operator.TRUNC_TS,
            value,
            unit,
        )
    if name in ("btrim", "lower") and len(node.args or ()) == 1:
        arg = node.args[0]
        if name == "lower":
            if not isinstance(arg, ast.CollateClause) or tuple(
                n.sval for n in arg.collname
            ) not in (
                ("C",),
                ("POSIX",),
                ("pg_catalog", "C"),
                ("pg_catalog", "POSIX"),
            ):
                reject('LOWER requires explicit COLLATE "C" or "POSIX"', node)
            arg = arg.arg
        value = expect(bind_expression(arg, scope, mode), SqlType.TEXT, arg)
        return Unary(
            value.type, Operator.TRIM if name == "btrim" else Operator.LOWER, value
        )
    reject("unsupported scalar function arguments", node)


def bind_operator(
    node: ast.A_Expr, scope: ColumnScope, mode: ExprMode
) -> InlineExpr:
    kind = enums.A_Expr_Kind
    if node.kind in (kind.AEXPR_BETWEEN, kind.AEXPR_NOT_BETWEEN):
        x, lo, hi = alternatives(
            (node.lexpr, *node.rexpr), scope, mode, node, comparison=True
        )
        result = bool_binary(
            Operator.AND,
            compare_values(">=", x, lo, node),
            compare_values("<=", x, hi, node),
        )
        return (
            Unary(result.type, Operator.NOT, result)
            if node.kind == kind.AEXPR_NOT_BETWEEN
            else result
        )
    if node.kind == kind.AEXPR_LIKE or (
        node.kind == kind.AEXPR_OP and len(node.name) == 1 and node.name[0].sval == "||"
    ):
        a, b = alternatives((node.lexpr, node.rexpr), scope, mode, node)
        expect(a, SqlType.TEXT, node)
        if node.kind == kind.AEXPR_LIKE:
            if (
                not isinstance(b, Literal)
                or not isinstance(b.value, str)
                or (len(b.value) - len(b.value.rstrip("\\"))) % 2
            ):
                reject("expected a literal LIKE pattern with complete escapes", node)
            result = bool_binary(Operator.LIKE_TEXT, a, b)
            return (
                Unary(result.type, Operator.NOT, result)
                if node.name[0].sval == "!~~"
                else result
            )
        return Binary(
            ColumnType(SqlType.TEXT, a.type.nullable or b.type.nullable),
            Operator.CONCAT_TEXT,
            a,
            b,
        )
    if node.kind == kind.AEXPR_NULLIF:
        a, b = alternatives((node.lexpr, node.rexpr), scope, mode, node)
        target = ColumnType(a.type.dtype, True)
        return Choice(
            target,
            equal_values(a, b, node),
            Literal(target, None),
            coerce(a, target),
        )
    if (
        node.kind == kind.AEXPR_OP
        and len(node.name) == 1
        and node.name[0].sval in ("+", "-", "*", "/")
        and node.lexpr
    ):
        interval = node.rexpr
        if (
            node.name[0].sval in ("+", "-")
            and isinstance(interval, ast.TypeCast)
            and tuple(n.sval for n in interval.typeName.names)
            in (("interval",), ("pg_catalog", "interval"))
        ):
            match = re.fullmatch(
                r"\s*([+-]?[0-9]{1,9})\s+(days?|hours?|minutes?|seconds?)\s*",
                string_constant(interval.arg) or "",
                re.IGNORECASE,
            )
            if not match or interval.typeName.typmods or interval.typeName.arrayBounds:
                reject("expected a whole-day or clock-unit interval literal", interval)
            amount, unit = match.groups()
            unit = unit.lower().rstrip("s")
            value = timestamp_operand(bind_expression(node.lexpr, scope, mode), node)
            utc = value.type.dtype == SqlType.TIMESTAMPTZ
            if utc and unit == "day":
                reject(
                    "calendar-day arithmetic on timestamptz needs a session timezone",
                    node,
                )
            delta = (
                int(amount)
                * {"day": 86400, "hour": 3600, "minute": 60, "second": 1}[unit]
                * 1000000
            )
            return Unary(
                value.type,
                Operator.SHIFT_UTC if utc else Operator.SHIFT_TS,
                value,
                delta if node.name[0].sval == "+" else -delta,
            )
        a, b = alternatives((node.lexpr, node.rexpr), scope, mode, node)
        dtype = a.type.dtype
        op = {"+": "ADD", "-": "SUB", "*": "MUL", "/": "DIV"}[node.name[0].sval]
        operator = Operator.__members__.get(f"{op}_{dtype.name}")
        if operator == Operator.DIV_NUMERIC:
            scale = max(numeric_scale(a, node), numeric_scale(b, node))
            return Binary(
                ColumnType(dtype, a.type.nullable or b.type.nullable),
                operator,
                a,
                b,
                scale,
            )
        if operator is None:
            reject("unsupported arithmetic type", node)
        return Binary(
            ColumnType(dtype, a.type.nullable or b.type.nullable), operator, a, b
        )
    if node.kind == kind.AEXPR_IN:
        if isinstance(node.lexpr, ast.RowExpr):
            lhs_args = node.lexpr.args
            if not lhs_args:
                reject("IN tuple must not be empty", node)
            rhs_tuples = []
            for item in node.rexpr:
                if not isinstance(item, ast.RowExpr) or len(item.args) != len(lhs_args):
                    reject("IN tuple items must be tuples of matching length", node)
                rhs_tuples.append(item.args)
            columns = [
                alternatives(
                    (lhs_args[i], *(tup[i] for tup in rhs_tuples)),
                    scope,
                    mode,
                    node,
                    comparison=True,
                )
                for i in range(len(lhs_args))
            ]
            tuple_eqs = []
            for j in range(len(rhs_tuples)):
                eq = equal_values(columns[0][0], columns[0][j + 1], node)
                for i in range(1, len(lhs_args)):
                    eq = bool_binary(
                        Operator.AND,
                        eq,
                        equal_values(columns[i][0], columns[i][j + 1], node),
                    )
                tuple_eqs.append(eq)
            result = tuple_eqs[0]
            for eq in tuple_eqs[1:]:
                result = bool_binary(Operator.OR, result, eq)
        else:
            x, *items = alternatives(
                (node.lexpr, *node.rexpr), scope, mode, node, comparison=True
            )
            result = equal_values(x, items[0], node)
            for item in items[1:]:
                result = bool_binary(Operator.OR, result, equal_values(x, item, node))
        return (
            Unary(result.type, Operator.NOT, result)
            if node.name[0].sval == "<>"
            else result
        )
    if (
        node.kind == kind.AEXPR_OP
        and len(node.name) == 1
        and node.name[0].sval in ("=", "<>", "<", "<=", ">", ">=")
    ):
        lhs, rhs = alternatives(
            (node.lexpr, node.rexpr), scope, mode, node, comparison=True
        )
        return compare_values(node.name[0].sval, lhs, rhs, node)
    reject(f"unsupported expression ({type(node).__name__})", node)
