"""Inline call representations and collection passes for SelectBlock binding.

During clause binding, subqueries, windows, aggregates, and column references
are stored inline as transient Inline* nodes carrying their AST node for exact
error locations. The collect functions extract calls into SelectBlock's explicit
list fields and strip all inline wrappers into pure block.Ref expressions.
"""

from __future__ import annotations

from dataclasses import dataclass, field, replace
from typing import Literal

from pglast import ast

from flame.catalog import BOOL, ColumnType, SqlType

from . import block
from .errors import reject
from .expressions import Aggregate, Binary, Choice, Expr, SortKey, Unary


@dataclass(frozen=True)
class InlineCol:
    col: block.Col
    node: ast.Node | None = field(default=None, compare=False)

    @property
    def type(self) -> ColumnType:
        return self.col.type


@dataclass(frozen=True)
class InlineExistsSubquery:
    query: block.Query
    node: ast.Node = field(compare=False)

    @property
    def type(self) -> ColumnType:
        return BOOL


@dataclass(frozen=True)
class InlineScalarSubquery:
    query: block.Query
    type: ColumnType
    node: ast.Node = field(compare=False)


@dataclass(frozen=True)
class InlineInSubquery:
    query: block.Query
    comparison: Expr[InlineRef | block.InnerCol]
    node: ast.Node = field(compare=False)

    @property
    def type(self) -> ColumnType:
        return ColumnType(SqlType.BOOL, True)


InlineSubquery = InlineExistsSubquery | InlineScalarSubquery | InlineInSubquery


@dataclass(frozen=True)
class InlineRankWindow:
    kind: Literal["rank", "dense_rank", "row_number"]
    partition: tuple[InlineExpr, ...]
    order: tuple[SortKey[InlineRef], ...]
    node: ast.Node = field(compare=False)

    @property
    def type(self) -> ColumnType:
        return ColumnType(SqlType.INT8)


@dataclass(frozen=True)
class InlineAggWindow:
    partition: tuple[InlineExpr, ...]
    order: tuple[SortKey[InlineRef], ...]
    aggregate: Aggregate[InlineRef]
    node: ast.Node = field(compare=False)

    @property
    def type(self) -> ColumnType:
        return self.aggregate.type


InlineWindow = InlineRankWindow | InlineAggWindow


@dataclass(frozen=True)
class InlineAggregate:
    aggregate: Aggregate[InlineRef]
    node: ast.Node = field(compare=False)

    @property
    def type(self) -> ColumnType:
        return self.aggregate.type


InlineRef = (
    InlineCol
    | block.SubqueryRef
    | block.DistinctValue
    | InlineSubquery
    | InlineWindow
    | InlineAggregate
)
InlineExpr = Expr[InlineRef]


def contains_inline_aggregate(expr: InlineExpr) -> bool:
    if isinstance(expr, InlineAggregate):
        return True
    if isinstance(expr, Unary):
        return contains_inline_aggregate(expr.operand)
    if isinstance(expr, Binary):
        return contains_inline_aggregate(expr.left) or contains_inline_aggregate(
            expr.right
        )
    if isinstance(expr, Choice):
        return (
            contains_inline_aggregate(expr.condition)
            or contains_inline_aggregate(expr.yes)
            or contains_inline_aggregate(expr.no)
        )
    return False


def contains_inline_window(expr: InlineExpr) -> bool:
    if isinstance(expr, InlineWindow):
        return True
    if isinstance(expr, Unary):
        return contains_inline_window(expr.operand)
    if isinstance(expr, Binary):
        return contains_inline_window(expr.left) or contains_inline_window(expr.right)
    if isinstance(expr, Choice):
        return (
            contains_inline_window(expr.condition)
            or contains_inline_window(expr.yes)
            or contains_inline_window(expr.no)
        )
    return False


def strip_inline(expr: InlineExpr) -> block.BlockExpr:
    """Strip InlineCol wrappers to produce a pure block.BlockExpr."""
    if isinstance(expr, InlineCol):
        return expr.col
    if isinstance(expr, (block.SubqueryRef, block.DistinctValue)):
        return expr
    if isinstance(expr, Unary):
        return replace(expr, operand=strip_inline(expr.operand))
    if isinstance(expr, Binary):
        return replace(
            expr, left=strip_inline(expr.left), right=strip_inline(expr.right)
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=strip_inline(expr.condition),
            yes=strip_inline(expr.yes),
            no=strip_inline(expr.no),
        )
    if isinstance(expr, (InlineSubquery, InlineWindow, InlineAggregate)):
        raise TypeError(f"unexpected uncollected inline call: {type(expr).__name__}")
    return expr


def strip_inline_with_inner(
    expr: Expr[InlineRef | block.InnerCol],
) -> Expr[block.Ref | block.InnerCol]:
    if isinstance(expr, block.InnerCol):
        return expr
    if isinstance(expr, InlineCol):
        return expr.col
    if isinstance(expr, (block.SubqueryRef, block.DistinctValue)):
        return expr
    if isinstance(expr, Unary):
        return replace(expr, operand=strip_inline_with_inner(expr.operand))
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=strip_inline_with_inner(expr.left),
            right=strip_inline_with_inner(expr.right),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=strip_inline_with_inner(expr.condition),
            yes=strip_inline_with_inner(expr.yes),
            no=strip_inline_with_inner(expr.no),
        )
    if isinstance(expr, (InlineSubquery, InlineWindow, InlineAggregate)):
        raise TypeError(f"unexpected uncollected inline call: {type(expr).__name__}")
    return expr


def strip_aggregate(agg: Aggregate[InlineRef]) -> Aggregate[block.Ref]:
    return replace(
        agg,
        argument=strip_inline(agg.argument),
        predicate=(
            strip_inline(agg.predicate) if agg.predicate is not None else None
        ),
        distinct_arg=(
            strip_inline(agg.distinct_arg) if agg.distinct_arg is not None else None
        ),
    )


def strip_sort(key: SortKey[InlineRef]) -> SortKey[block.Ref]:
    return SortKey(strip_inline(key.expr), key.descending, key.nulls_first)


def collect_subqueries(
    expr: InlineExpr,
    stage: Literal["where", "row"],
    subqueries: list[block.SubqueryCall],
    subq_nodes: list[ast.Node],
) -> InlineExpr:
    """Extract InlineSubquery calls into subqueries, replacing with SubqueryRef."""
    if isinstance(expr, InlineExistsSubquery):
        index = len(subqueries)
        subqueries.append(block.ExistsSubquery(expr.query))
        subq_nodes.append(expr.node)
        return block.SubqueryRef(stage, index, expr.type)
    if isinstance(expr, InlineScalarSubquery):
        index = len(subqueries)
        subqueries.append(block.ScalarSubquery(expr.query, expr.type))
        subq_nodes.append(expr.node)
        return block.SubqueryRef(stage, index, expr.type)
    if isinstance(expr, InlineInSubquery):
        # Extract any nested subqueries in the test expression before this IN.
        cmp = collect_subqueries_in_cmp(expr.comparison, stage, subqueries, subq_nodes)
        index = len(subqueries)
        subqueries.append(
            block.InSubquery(expr.query, strip_inline_with_inner(cmp))
        )
        subq_nodes.append(expr.node)
        return block.SubqueryRef(stage, index, expr.type)
    if isinstance(expr, InlineRankWindow):
        return replace(
            expr,
            partition=tuple(
                collect_subqueries(p, stage, subqueries, subq_nodes)
                for p in expr.partition
            ),
            order=tuple(
                SortKey(
                    collect_subqueries(k.expr, stage, subqueries, subq_nodes),
                    k.descending,
                    k.nulls_first,
                )
                for k in expr.order
            ),
        )
    if isinstance(expr, InlineAggWindow):
        return replace(
            expr,
            partition=tuple(
                collect_subqueries(p, stage, subqueries, subq_nodes)
                for p in expr.partition
            ),
            order=tuple(
                SortKey(
                    collect_subqueries(k.expr, stage, subqueries, subq_nodes),
                    k.descending,
                    k.nulls_first,
                )
                for k in expr.order
            ),
            aggregate=collect_subqueries_in_agg(
                expr.aggregate, stage, subqueries, subq_nodes
            ),
        )
    if isinstance(expr, InlineAggregate):
        return replace(
            expr,
            aggregate=collect_subqueries_in_agg(
                expr.aggregate, stage, subqueries, subq_nodes
            ),
        )
    if isinstance(expr, Unary):
        return replace(
            expr,
            operand=collect_subqueries(expr.operand, stage, subqueries, subq_nodes),
        )
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=collect_subqueries(expr.left, stage, subqueries, subq_nodes),
            right=collect_subqueries(expr.right, stage, subqueries, subq_nodes),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=collect_subqueries(expr.condition, stage, subqueries, subq_nodes),
            yes=collect_subqueries(expr.yes, stage, subqueries, subq_nodes),
            no=collect_subqueries(expr.no, stage, subqueries, subq_nodes),
        )
    return expr


def collect_subqueries_in_cmp(
    expr: Expr[InlineRef | block.InnerCol],
    stage: Literal["where", "row"],
    subqueries: list[block.SubqueryCall],
    subq_nodes: list[ast.Node],
) -> Expr[InlineRef | block.InnerCol]:
    if isinstance(expr, block.InnerCol):
        return expr
    if isinstance(expr, Unary):
        return replace(
            expr,
            operand=collect_subqueries_in_cmp(
                expr.operand, stage, subqueries, subq_nodes
            ),
        )
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=collect_subqueries_in_cmp(expr.left, stage, subqueries, subq_nodes),
            right=collect_subqueries_in_cmp(expr.right, stage, subqueries, subq_nodes),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=collect_subqueries_in_cmp(
                expr.condition, stage, subqueries, subq_nodes
            ),
            yes=collect_subqueries_in_cmp(expr.yes, stage, subqueries, subq_nodes),
            no=collect_subqueries_in_cmp(expr.no, stage, subqueries, subq_nodes),
        )
    return collect_subqueries(expr, stage, subqueries, subq_nodes)


def collect_subqueries_in_agg(
    agg: Aggregate[InlineRef],
    stage: Literal["where", "row"],
    subqueries: list[block.SubqueryCall],
    subq_nodes: list[ast.Node],
) -> Aggregate[InlineRef]:
    return replace(
        agg,
        argument=collect_subqueries(agg.argument, stage, subqueries, subq_nodes),
        predicate=(
            collect_subqueries(agg.predicate, stage, subqueries, subq_nodes)
            if agg.predicate is not None
            else None
        ),
        distinct_arg=(
            collect_subqueries(agg.distinct_arg, stage, subqueries, subq_nodes)
            if agg.distinct_arg is not None
            else None
        ),
    )


def collect_where(
    expr: InlineExpr,
) -> tuple[tuple[block.SubqueryCall, ...], block.BlockExpr]:
    subqueries: list[block.SubqueryCall] = []
    nodes: list[ast.Node] = []
    rewritten = collect_subqueries(expr, "where", subqueries, nodes)
    return tuple(subqueries), strip_inline(rewritten)


def collect_windows(
    expr: InlineExpr,
    windows: list[block.WindowCall],
) -> block.BlockExpr:
    """Extract InlineWindow calls into windows and strip InlineCol to Col."""
    if isinstance(expr, InlineRankWindow):
        call: block.WindowCall = block.RankWindow(
            expr.kind,
            tuple(strip_inline(p) for p in expr.partition),
            tuple(strip_sort(k) for k in expr.order),
        )
        if expr.kind == "row_number":
            for i, existing in enumerate(windows):
                if existing == call:
                    return block.WindowRef(i, call.type)
        index = len(windows)
        windows.append(call)
        return block.WindowRef(index, call.type)
    if isinstance(expr, InlineAggWindow):
        call = block.AggWindow(
            tuple(strip_inline(p) for p in expr.partition),
            tuple(strip_sort(k) for k in expr.order),
            strip_aggregate(expr.aggregate),
        )
        index = len(windows)
        windows.append(call)
        return block.WindowRef(index, call.type)
    if isinstance(expr, InlineCol):
        return expr.col
    if isinstance(expr, (block.SubqueryRef, block.DistinctValue)):
        return expr
    if isinstance(expr, Unary):
        return replace(expr, operand=collect_windows(expr.operand, windows))
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=collect_windows(expr.left, windows),
            right=collect_windows(expr.right, windows),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=collect_windows(expr.condition, windows),
            yes=collect_windows(expr.yes, windows),
            no=collect_windows(expr.no, windows),
        )
    return expr


def collect_grouped(
    expr: InlineExpr,
    keys: tuple[block.BlockExpr, ...],
    key_types: tuple[ColumnType, ...],
    aggregates: list[Aggregate[block.Ref]],
    subq_nodes: list[ast.Node],
) -> block.BlockExpr:
    """Rewrite a grouped SELECT/HAVING/ORDER BY expression to KeyRef and AggRef."""
    if not contains_inline_aggregate(expr):
        candidate = strip_inline(expr)
        if candidate in keys:
            index = keys.index(candidate)
            return block.KeyRef(index, key_types[index])
    if isinstance(expr, InlineAggregate):
        agg = strip_aggregate(expr.aggregate)
        if agg not in aggregates:
            aggregates.append(agg)
        return block.AggRef(aggregates.index(agg), agg.type)
    if isinstance(expr, InlineCol):
        reject("column must appear in GROUP BY or an aggregate", expr.node)
    if isinstance(expr, block.SubqueryRef):
        node = subq_nodes[expr.index] if expr.stage == "row" else None
        reject("column must appear in GROUP BY or an aggregate", node)
    if isinstance(expr, Unary):
        return replace(
            expr,
            operand=collect_grouped(
                expr.operand, keys, key_types, aggregates, subq_nodes
            ),
        )
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=collect_grouped(expr.left, keys, key_types, aggregates, subq_nodes),
            right=collect_grouped(expr.right, keys, key_types, aggregates, subq_nodes),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=collect_grouped(
                expr.condition, keys, key_types, aggregates, subq_nodes
            ),
            yes=collect_grouped(expr.yes, keys, key_types, aggregates, subq_nodes),
            no=collect_grouped(expr.no, keys, key_types, aggregates, subq_nodes),
        )
    return expr
