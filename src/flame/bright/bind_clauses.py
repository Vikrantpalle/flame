"""Resolve GROUP BY and ORDER BY against their distinct SQL namespaces."""

from __future__ import annotations

from collections.abc import Sequence
from itertools import combinations, product

from pglast import ast, enums

from flame.catalog import Column, SqlType

from . import block
from .bind_expr import ORDER_MODE, PLAIN, ExprMode, bind_expression, expect
from .collect import (
    InlineExpr,
    InlineRef,
    contains_inline_aggregate,
    contains_inline_window,
    strip_inline,
)
from .errors import reject
from .expressions import TEMPORAL_KEYS, SortKey
from .resolve import ColumnScope


def check_group_target(expr: InlineExpr, node: ast.Node) -> block.BlockExpr:
    if contains_inline_aggregate(expr) or contains_inline_window(expr):
        reject("GROUP BY cannot reference an aggregate or window expression", node)
    return strip_inline(expr)


def group_key(
    node: ast.Node,
    scope: ColumnScope,
    target_names: Sequence[str],
    target_exprs: Sequence[InlineExpr],
) -> block.BlockExpr:
    if isinstance(node, ast.A_Const):
        if not isinstance(node.val, ast.Integer) or not 1 <= node.val.ival <= len(
            target_exprs
        ):
            reject("expected a valid GROUP BY output position", node)
        return check_group_target(target_exprs[node.val.ival - 1], node)
    if isinstance(node, ast.ColumnRef) and len(node.fields) == 1:
        name = node.fields[0].sval
        if not any(
            col.name == name
            for source in scope.sources
            if source.visible
            for col in source.columns
        ):
            matches = [
                expr
                for label, expr in zip(target_names, target_exprs)
                if label == name
            ]
            if matches:
                values = [check_group_target(expr, node) for expr in matches]
                if any(value != values[0] for value in values[1:]):
                    reject("ambiguous GROUP BY output name", node)
                return values[0]
    return strip_inline(bind_expression(node, scope, PLAIN))


def grouping_sets(
    node: ast.Node,
    scope: ColumnScope,
    target_names: Sequence[str],
    target_exprs: Sequence[InlineExpr],
) -> list[tuple[block.BlockExpr, ...]]:
    """Each result is one grouping list. Repeated lists produce repeated groups."""
    if isinstance(node, ast.RowExpr):
        return [
            tuple(
                group_key(arg, scope, target_names, target_exprs) for arg in node.args
            )
        ]
    if not isinstance(node, ast.GroupingSet):
        return [(group_key(node, scope, target_names, target_exprs),)]
    kinds = enums.GroupingSetKind
    parts = [
        grouping_sets(arg, scope, target_names, target_exprs)
        for arg in node.content or ()
    ]
    if node.kind == kinds.GROUPING_SET_EMPTY:
        return [()]
    if node.kind == kinds.GROUPING_SET_SETS:
        return [group for part in parts for group in part]
    if node.kind == kinds.GROUPING_SET_ROLLUP:
        subsets = [parts[:i] for i in reversed(range(len(parts) + 1))]
    elif node.kind == kinds.GROUPING_SET_CUBE:
        subsets = [
            subset for i in range(len(parts) + 1) for subset in combinations(parts, i)
        ]
    else:
        reject("unsupported grouping set", node)
    return [sum(elements, ()) for subset in subsets for elements in product(*subset)]


def sort_key(
    node: ast.SortBy,
    scope: ColumnScope,
    columns: Sequence[Column],
    fields: Sequence[InlineExpr],
    mode: ExprMode = ORDER_MODE,
) -> SortKey[InlineRef]:
    if node.sortby_dir == enums.SortByDir.SORTBY_USING:
        reject("ORDER BY USING is unsupported", node)
    key = node.node
    expr: InlineExpr | None = None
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
    if isinstance(key, ast.A_Const):
        if not isinstance(key.val, ast.Integer):
            reject("ORDER BY literal must be an integer output position", key)
        ordinal = key.val.ival
        if not 1 <= ordinal <= len(fields):
            reject(f"ORDER BY position {ordinal} is outside the select list", key)
        expr = fields[ordinal - 1]
    if isinstance(key, ast.ColumnRef) and len(key.fields) == 1:
        field = key.fields[0]
        if isinstance(field, ast.String):
            matches = [
                expr
                for column, expr in zip(columns, fields)
                if column.name == field.sval
            ]
            if matches:
                if any(match != matches[0] for match in matches[1:]):
                    reject(f"ambiguous ORDER BY output name {field.sval!r}", key)
                expr = matches[0]
    if expr is None:
        expr = bind_expression(key, scope, mode)
    check_sortable(expr.type.dtype, collated, key)
    return SortKey(expr, *sort_flags(node))


def set_sort_key(
    node: ast.SortBy,
    columns: Sequence[Column],
) -> SortKey[block.Ref]:
    if node.sortby_dir == enums.SortByDir.SORTBY_USING:
        reject("ORDER BY USING is unsupported", node)
    key = node.node
    if not (
        isinstance(key, ast.A_Const)
        or (isinstance(key, ast.ColumnRef) and len(key.fields) == 1)
    ):
        reject("expected a set output name or position", key)
    expr: block.OutputRef | None = None
    if isinstance(key, ast.A_Const):
        if not isinstance(key.val, ast.Integer):
            reject("ORDER BY literal must be an integer output position", key)
        ordinal = key.val.ival
        if not 1 <= ordinal <= len(columns):
            reject(f"ORDER BY position {ordinal} is outside the select list", key)
        expr = block.OutputRef(ordinal - 1, columns[ordinal - 1].type)
    elif isinstance(key, ast.ColumnRef) and len(key.fields) == 1:
        field = key.fields[0]
        if isinstance(field, ast.String):
            matches = [
                block.OutputRef(i, col.type)
                for i, col in enumerate(columns)
                if col.name == field.sval
            ]
            if not matches:
                reject(f"unknown column {field.sval!r}", key)
            if len(matches) > 1:
                reject(f"ambiguous ORDER BY output name {field.sval!r}", key)
            expr = matches[0]
    if expr is None:
        reject("expected a set output name or position", key)
    check_sortable(expr.type.dtype, False, key)
    return SortKey(expr, *sort_flags(node))


def check_sortable(dtype: SqlType, collated: bool, key: ast.Node) -> None:
    if not collated and dtype not in {
        SqlType.INT4,
        SqlType.INT8,
        SqlType.NUMERIC,
        *TEMPORAL_KEYS,
    }:
        reject(
            'expected int4, int8, numeric, temporal, or C-collated text ORDER BY key',
            key,
        )


def sort_flags(node: ast.SortBy) -> tuple[bool, bool]:
    descending = node.sortby_dir == enums.SortByDir.SORTBY_DESC
    nulls_first = (
        node.sortby_nulls == enums.SortByNulls.SORTBY_NULLS_FIRST
        if node.sortby_nulls != enums.SortByNulls.SORTBY_NULLS_DEFAULT
        else descending
    )
    return descending, nulls_first
