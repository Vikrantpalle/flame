"""Bind PostgreSQL SELECTs and their clauses directly into fixed-shape blocks."""

from __future__ import annotations

from dataclasses import replace
from itertools import product
from pathlib import Path

from pglast import ast, enums

from flame.catalog import Catalog, CatalogEntry, Column, ColumnType, SqlType

from . import block
from .bind_clauses import grouping_sets, set_sort_key, sort_key
from .bind_expr import (
    HAVING_MODE,
    ORDER_MODE,
    SELECT_MODE,
    WHERE_MODE,
    bind_expression,
    common_dtype,
    expect,
    inferred_name,
)
from .bind_from import bind_from
from .collect import (
    InlineCol,
    InlineExpr,
    collect_grouped,
    collect_subqueries,
    collect_where,
    collect_windows,
    contains_inline_aggregate,
    contains_inline_window,
    strip_inline,
)
from .errors import TranslationError, binding_error, reject
from .expressions import Aggregate, SortKey
from .parse import ParsedQuery, SqlBindings, syntax_children
from .resolve import BindingContext, ColumnScope, CteEnv, matching_sources


def bind_query(
    parsed: ParsedQuery,
    catalog: Catalog,
    *,
    parameters: tuple[Column, ...] = (),
    previous: CatalogEntry | None = None,
    sql_bindings: SqlBindings | None = None,
) -> block.Query:
    """Bind a SELECT statement into a fixed-shape block.Query."""
    context = BindingContext(parsed.path, catalog, parameters, previous, sql_bindings)
    try:
        reject_wall_clock(parsed.statement)
        return replace(
            bind_select(parsed.statement, context, CteEnv()),
            parameters=parameters,
        )
    except TranslationError as error:
        if error.path is not None:
            raise
        raise binding_error(parsed.path, error.offset, str(error)) from None


def bind_select(
    node: ast.Node,
    context: BindingContext,
    cte_env: CteEnv,
) -> block.Query:
    if not isinstance(node, ast.SelectStmt):
        raise binding_error(context.path, node, "expected a SELECT statement")
    check_select(node, context.path)
    offset = slice_bound(node.limitOffset) or 0
    limit = slice_bound(node.limitCount)

    local_ctes: list[block.CteDef] = []
    seen_names: set[str] = set()
    env = cte_env
    if node.withClause:
        for cte in node.withClause.ctes:
            if cte.ctename in seen_names:
                raise binding_error(
                    context.path, cte, f"duplicate CTE {cte.ctename!r}"
                )
            seen_names.add(cte.ctename)
            # Register this CTE after its body binds against the earlier CTEs.
            cte_query = bind_select(cte.ctequery, context, env)
            aliases = cte.aliascolnames or ()
            if len(aliases) > len(cte_query.columns):
                raise binding_error(
                    context.path, cte, "too many CTE column aliases"
                )
            columns = tuple(
                Column(aliases[i].sval, column.type) if i < len(aliases) else column
                for i, column in enumerate(cte_query.columns)
            )
            cte_def = block.CteDef(
                cte_id=context.next_id(),
                name=cte.ctename,
                query=replace(cte_query, columns=columns),
                materialized=cte.ctematerialized
                != enums.CTEMaterialize.CTEMaterializeNever,
            )
            local_ctes.append(cte_def)
            env = env.with_cte(cte_def)

    if node.op != enums.SetOperation.SETOP_NONE:
        body: block.QueryBody = bind_set_operation(node, context, env, offset, limit)
    else:
        body = bind_projection(node, context, env, offset, limit)
    return block.Query(body=body, columns=body.columns, ctes=tuple(local_ctes))


def slice_bound(node: ast.Node | None) -> int | None:
    if node is None or isinstance(node, ast.A_Const) and node.isnull:
        return None
    if (
        isinstance(node, ast.A_Const)
        and isinstance(node.val, ast.Integer)
        and node.val.ival >= 0
    ):
        return node.val.ival
    reject("expected a nonnegative literal LIMIT/OFFSET", node)


def bind_set_operation(
    node: ast.SelectStmt,
    context: BindingContext,
    cte_env: CteEnv,
    offset: int,
    limit: int | None,
) -> block.SetOpBlock:
    left = bind_select(node.larg, context, cte_env)
    right = bind_select(node.rarg, context, cte_env)
    if len(left.columns) != len(right.columns):
        reject("set operation requires the same number of columns", node)
    columns = tuple(
        Column(
            a.name,
            ColumnType(
                common_dtype((a.type.dtype, b.type.dtype), node),
                a.type.nullable or b.type.nullable,
            ),
        )
        for a, b in zip(left.columns, right.columns)
    )
    operation = {
        enums.SetOperation.SETOP_UNION: "union",
        enums.SetOperation.SETOP_INTERSECT: "intersect",
        enums.SetOperation.SETOP_EXCEPT: "except",
    }[node.op]
    order = tuple(set_sort_key(key, columns) for key in node.sortClause or ())
    return block.SetOpBlock(
        op=operation,  # type: ignore[arg-type]
        all=bool(node.all),
        left=left,
        right=right,
        columns=columns,
        order=order,
        offset=offset,
        limit=limit,
    )


def bind_projection(
    node: ast.SelectStmt,
    context: BindingContext,
    cte_env: CteEnv,
    offset: int,
    limit: int | None,
) -> block.SelectBlock:
    def bind_nested(statement: ast.Node) -> block.Query:
        return bind_select(statement, context, cte_env)

    # 1. FROM
    if node.fromClause:
        source, col_sources = bind_from(
            node.fromClause[0], context, cte_env, bind_nested
        )
    else:
        source, col_sources = None, ()
    scope = ColumnScope(col_sources, context, cte_env, bind_nested)

    # 2. WHERE (subqueries + filter)
    where_subqueries: tuple[block.SubqueryCall, ...] = ()
    where: block.BlockExpr | None = None
    if node.whereClause is not None:
        raw_where = expect(
            bind_expression(node.whereClause, scope, WHERE_MODE),
            SqlType.BOOL,
            node.whereClause,
        )
        where_subqueries, where = collect_where(raw_where)

    # 3. SELECT targets (bind inline, then extract row_subqueries)
    target_names: list[str] = []
    raw_select: list[InlineExpr] = []
    for target in node.targetList:
        val = target.val
        if isinstance(val, ast.ColumnRef) and isinstance(val.fields[-1], ast.A_Star):
            qualifier = tuple(part.sval for part in val.fields[:-1])
            if target.name or len(qualifier) > 2:
                reject("unsupported wildcard target", val)
            sources = matching_sources(scope, qualifier, val)
            if not sources:
                reject("wildcard requires a FROM source", val)
            for src in sources:
                for column, col in zip(src.columns, src.cols):
                    target_names.append(column.name)
                    raw_select.append(InlineCol(col, val))
        else:
            bound_expr = bind_expression(val, scope, SELECT_MODE)
            target_names.append(target.name or inferred_name(val, bound_expr)[0])
            raw_select.append(bound_expr)

    row_subq_list: list[block.SubqueryCall] = []
    row_subq_nodes: list[ast.Node] = []
    select_no_subq = tuple(
        collect_subqueries(expr, "row", row_subq_list, row_subq_nodes)
        for expr in raw_select
    )
    row_subqueries = tuple(row_subq_list)

    columns = tuple(
        Column(name, expr.type) for name, expr in zip(target_names, select_no_subq)
    )

    # 4. ORDER BY (inline)
    order_inline = tuple(
        sort_key(key, scope, columns, select_no_subq, ORDER_MODE)
        for key in node.sortClause or ()
    )

    # 5. Grouping vs Windows
    is_grouped = bool(
        node.groupClause
        or node.havingClause
        or any(contains_inline_aggregate(expr) for expr in select_no_subq)
        or any(contains_inline_aggregate(key.expr) for key in order_inline)
    )
    has_windows = any(contains_inline_window(expr) for expr in select_no_subq) or any(
        contains_inline_window(key.expr) for key in order_inline
    )
    if is_grouped and has_windows:
        reject("use a grouped subquery before applying windows", node)

    windows: tuple[block.WindowCall, ...] = ()
    grouping: block.Grouping | None = None

    if not is_grouped:
        win_list: list[block.WindowCall] = []
        select = tuple(collect_windows(expr, win_list) for expr in select_no_subq)
        order = tuple(
            SortKey(
                collect_windows(key.expr, win_list), key.descending, key.nulls_first
            )
            for key in order_inline
        )
        windows = tuple(win_list)
    else:
        parts = [
            grouping_sets(item, scope, target_names, select_no_subq)
            for item in node.groupClause or ()
        ]
        raw_sets = tuple(
            tuple(dict.fromkeys(sum(items, ()))) for items in product(*parts)
        )
        keys = tuple(dict.fromkeys(key for group in raw_sets for key in group))
        key_index = {key: i for i, key in enumerate(keys)}
        sets = tuple(tuple(key_index[k] for k in group) for group in raw_sets)
        key_types = tuple(
            ColumnType(
                key.type.dtype,
                key.type.nullable or any(i not in group for group in sets),
            )
            for i, key in enumerate(keys)
        )

        agg_list: list[Aggregate[block.Ref]] = []
        select = tuple(
            collect_grouped(expr, keys, key_types, agg_list, row_subq_nodes)
            for expr in select_no_subq
        )
        columns = tuple(
            Column(name, expr.type) for name, expr in zip(target_names, select)
        )
        order = tuple(
            SortKey(
                collect_grouped(key.expr, keys, key_types, agg_list, row_subq_nodes),
                key.descending,
                key.nulls_first,
            )
            for key in order_inline
        )
        having: block.BlockExpr | None = None
        if node.havingClause is not None:
            raw_having = expect(
                bind_expression(node.havingClause, scope, HAVING_MODE),
                SqlType.BOOL,
                node.havingClause,
            )
            having = collect_grouped(
                raw_having, keys, key_types, agg_list, row_subq_nodes
            )
        grouping = block.Grouping(sets, keys, tuple(agg_list), having)

    # 6. DISTINCT + ORDER BY
    distinct = bool(node.distinctClause)
    if distinct and order:
        if any(key.expr not in select for key in order):
            reject(
                "SELECT DISTINCT requires ORDER BY expressions in the select list",
                node,
            )
        order = tuple(
            SortKey(
                block.OutputRef(
                    select.index(key.expr), columns[select.index(key.expr)].type
                ),
                key.descending,
                key.nulls_first,
            )
            for key in order
        )

    return block.SelectBlock(
        source=source,
        select=select,
        columns=columns,
        where_subqueries=where_subqueries,
        where=where,
        row_subqueries=row_subqueries,
        windows=windows,
        grouping=grouping,
        distinct=distinct,
        order=order,
        offset=offset,
        limit=limit,
    )


def check_select(node: ast.SelectStmt, path: Path) -> None:
    if node.withClause and node.withClause.recursive:
        raise binding_error(path, node.withClause, "WITH RECURSIVE is unsupported")
    if node.distinctClause and node.distinctClause != (None,):
        raise binding_error(path, node, "DISTINCT ON is unsupported")
    if node.limitOption == enums.LimitOption.LIMIT_OPTION_WITH_TIES:
        raise binding_error(path, node, "FETCH WITH TIES is unsupported")
    unsupported = {
        "intoClause": "SELECT INTO",
        "groupDistinct": "GROUP BY DISTINCT",
        "windowClause": "WINDOW",
        "valuesLists": "VALUES",
        "lockingClause": "row locking",
    }
    for attribute, clause in unsupported.items():
        value = getattr(node, attribute)
        if value:
            location = value[0] if isinstance(value, tuple) else value
            raise binding_error(path, location, f"{clause} is unsupported")
    if len(node.fromClause or ()) > 1:
        raise binding_error(path, node.fromClause[1], "use an explicit JOIN")
    if node.op == enums.SetOperation.SETOP_NONE and not node.targetList:
        raise binding_error(path, node, "expected a nonempty SELECT list")


_WALL_CLOCK_FUNCTIONS = {
    "now",
    "clock_timestamp",
    "statement_timestamp",
    "transaction_timestamp",
    "timeofday",
}


def reject_wall_clock(statement: ast.SelectStmt) -> None:
    pending = [statement]
    while pending:
        node = pending.pop()
        if isinstance(node, ast.SQLValueFunction) and node.op in _WALL_CLOCK_VALUES:
            reject("wall-clock time functions are not supported", node)
        if isinstance(node, ast.FuncCall):
            name = tuple(part.sval for part in node.funcname)
            if (len(name) == 1 and name[0] in _WALL_CLOCK_FUNCTIONS) or (
                len(name) == 2
                and name[0] == "pg_catalog"
                and name[1] in _WALL_CLOCK_FUNCTIONS
            ):
                reject("wall-clock time functions are not supported", node)
        pending.extend(syntax_children(node))


_WALL_CLOCK_VALUES = {
    enums.SQLValueFunctionOp.SVFOP_CURRENT_DATE,
    enums.SQLValueFunctionOp.SVFOP_CURRENT_TIME,
    enums.SQLValueFunctionOp.SVFOP_CURRENT_TIME_N,
    enums.SQLValueFunctionOp.SVFOP_CURRENT_TIMESTAMP,
    enums.SQLValueFunctionOp.SVFOP_CURRENT_TIMESTAMP_N,
    enums.SQLValueFunctionOp.SVFOP_LOCALTIME,
    enums.SQLValueFunctionOp.SVFOP_LOCALTIME_N,
    enums.SQLValueFunctionOp.SVFOP_LOCALTIMESTAMP,
    enums.SQLValueFunctionOp.SVFOP_LOCALTIMESTAMP_N,
}
