"""Fixed-shape bound SQL blocks.

Each SELECT is represented as a SelectBlock with explicit, ordered stages:
FROM -> where_subqueries -> WHERE -> row_subqueries -> windows | grouping ->
SELECT -> DISTINCT / ORDER BY / OFFSET / LIMIT.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from flame.catalog import BOOL, Column, ColumnType, SqlType

from .expressions import Aggregate, Expr, SortKey


@dataclass(frozen=True)
class Relation:
    """A table or upstream model relation visible to Bright's binder."""

    schema: str
    name: str
    columns: tuple[Column, ...]
    is_source: bool = True

    @property
    def key(self) -> tuple[str, str]:
        return self.schema, self.name


@dataclass(frozen=True)
class Col:
    """A column from a FROM leaf, identified by its leaf source_id and index."""

    source_id: int
    index: int
    type: ColumnType


@dataclass(frozen=True)
class SubqueryRef:
    """Reference to an attached subquery in where_subqueries or row_subqueries."""

    stage: Literal["where", "row"]
    index: int
    type: ColumnType


@dataclass(frozen=True)
class WindowRef:
    """Reference to a window call in SelectBlock.windows."""

    index: int
    type: ColumnType


@dataclass(frozen=True)
class KeyRef:
    """Reference to a grouping key in Grouping.keys."""

    index: int
    type: ColumnType


@dataclass(frozen=True)
class AggRef:
    """Reference to an aggregate in Grouping.aggregates."""

    index: int
    type: ColumnType


@dataclass(frozen=True)
class OutputRef:
    """Reference to a SELECT or set-operation output column (for ORDER BY)."""

    index: int
    type: ColumnType


@dataclass(frozen=True)
class DistinctValue:
    """Value supplied to an aggregate after its DISTINCT argument is deduplicated."""

    type: ColumnType


@dataclass(frozen=True)
class InnerCol:
    """An output column of an IN subquery's inner query."""

    type: ColumnType
    index: int = 0


Ref = Col | SubqueryRef | WindowRef | KeyRef | AggRef | OutputRef | DistinctValue
BlockExpr = Expr[Ref]


@dataclass(frozen=True)
class ExistsSubquery:
    query: Query

    @property
    def type(self) -> ColumnType:
        return BOOL

    @property
    def column(self) -> Column:
        return Column("?subquery?", BOOL)


@dataclass(frozen=True)
class ScalarSubquery:
    query: Query
    type: ColumnType

    @property
    def column(self) -> Column:
        return Column(self.query.columns[0].name, self.type)


@dataclass(frozen=True)
class InSubquery:
    query: Query
    comparison: Expr[Ref | InnerCol]

    @property
    def type(self) -> ColumnType:
        return ColumnType(SqlType.BOOL, True)

    @property
    def column(self) -> Column:
        return Column("?subquery?", self.type)


SubqueryCall = ExistsSubquery | ScalarSubquery | InSubquery


@dataclass(frozen=True)
class RankWindow:
    kind: Literal["rank", "dense_rank", "row_number"]
    partition: tuple[BlockExpr, ...]
    order: tuple[SortKey[Ref], ...]

    @property
    def type(self) -> ColumnType:
        return ColumnType(SqlType.INT8)


@dataclass(frozen=True)
class AggWindow:
    partition: tuple[BlockExpr, ...]
    order: tuple[SortKey[Ref], ...]
    aggregate: Aggregate[Ref]

    @property
    def type(self) -> ColumnType:
        return self.aggregate.type


WindowCall = RankWindow | AggWindow


@dataclass(frozen=True)
class RelationRef:
    """A source table or upstream model referenced in FROM."""

    relation: Relation
    source_id: int

    @property
    def columns(self) -> tuple[Column, ...]:
        return self.relation.columns


@dataclass(frozen=True)
class PreviousRef:
    """The incremental target relation referenced in FROM."""

    columns: tuple[Column, ...]
    source_id: int


@dataclass(frozen=True)
class CteRef:
    """A reference to a CTE declared in an enclosing Query.ctes."""

    cte_id: int
    columns: tuple[Column, ...]
    source_id: int


@dataclass(frozen=True)
class Derived:
    """A parenthesized subquery in FROM."""

    query: Query
    source_id: int

    @property
    def columns(self) -> tuple[Column, ...]:
        return self.query.columns


@dataclass(frozen=True)
class Join:
    kind: Literal["inner", "left", "right", "full"]
    left: FromItem
    right: FromItem
    on: BlockExpr


@dataclass(frozen=True)
class FromProject:
    """Projection inside FROM for JOIN ... USING column merging."""

    fields: tuple[BlockExpr, ...]
    columns: tuple[Column, ...]
    child: FromItem
    source_offsets: tuple[tuple[int, int], ...]


FromItem = RelationRef | PreviousRef | CteRef | Derived | Join | FromProject


@dataclass(frozen=True)
class Grouping:
    sets: tuple[tuple[int, ...], ...]
    keys: tuple[BlockExpr, ...]
    aggregates: tuple[Aggregate[Ref], ...]
    having: BlockExpr | None = None

    def key_type(self, index: int) -> ColumnType:
        key = self.keys[index]
        nullable = key.type.nullable or any(index not in group for group in self.sets)
        return ColumnType(key.type.dtype, nullable)

    @property
    def output_columns(self) -> tuple[Column, ...]:
        key_cols = tuple(
            Column("?group?", self.key_type(i)) for i in range(len(self.keys))
        )
        agg_cols = tuple(Column(agg.op, agg.type) for agg in self.aggregates)
        return key_cols + agg_cols


@dataclass(frozen=True)
class SelectBlock:
    source: FromItem | None
    select: tuple[BlockExpr, ...]
    columns: tuple[Column, ...]
    where_subqueries: tuple[SubqueryCall, ...] = ()
    where: BlockExpr | None = None
    row_subqueries: tuple[SubqueryCall, ...] = ()
    windows: tuple[WindowCall, ...] = ()
    grouping: Grouping | None = None
    distinct: bool = False
    order: tuple[SortKey[Ref], ...] = ()
    offset: int = 0
    limit: int | None = None

    @property
    def sliced(self) -> bool:
        return bool(self.offset) or self.limit is not None


@dataclass(frozen=True)
class SetOpBlock:
    op: Literal["union", "intersect", "except"]
    all: bool
    left: Query
    right: Query
    columns: tuple[Column, ...]
    order: tuple[SortKey[Ref], ...] = ()
    offset: int = 0
    limit: int | None = None

    @property
    def sliced(self) -> bool:
        return bool(self.offset) or self.limit is not None


QueryBody = SelectBlock | SetOpBlock


@dataclass(frozen=True)
class CteDef:
    cte_id: int
    name: str
    query: Query
    materialized: bool = True


@dataclass(frozen=True)
class Query:
    body: QueryBody
    columns: tuple[Column, ...]
    ctes: tuple[CteDef, ...] = ()
    parameters: tuple[Column, ...] = ()

    @property
    def sliced(self) -> bool:
        return self.body.sliced


def _collect_relations(query: Query, *, only: Literal["sources", "models"]) -> tuple[Relation, ...]:
    relations: dict[tuple[str, str], Relation] = {}
    visited_ctes: set[int] = set()

    def visit_query(q: Query, ctes: dict[int, CteDef]) -> None:
        local_ctes = dict(ctes)
        for cte in q.ctes:
            local_ctes[cte.cte_id] = cte
        body = q.body
        if isinstance(body, SetOpBlock):
            visit_query(body.left, local_ctes)
            visit_query(body.right, local_ctes)
            return
        if body.source is not None:
            visit_from(body.source, local_ctes)
        for call in body.where_subqueries:
            visit_query(call.query, local_ctes)
        for call in body.row_subqueries:
            visit_query(call.query, local_ctes)

    def visit_from(item: FromItem, ctes: dict[int, CteDef]) -> None:
        if isinstance(item, RelationRef):
            if (only == "sources") == item.relation.is_source:
                relations[item.relation.key] = item.relation
        elif isinstance(item, CteRef):
            if item.cte_id not in visited_ctes and item.cte_id in ctes:
                visited_ctes.add(item.cte_id)
                visit_query(ctes[item.cte_id].query, ctes)
        elif isinstance(item, Derived):
            visit_query(item.query, ctes)
        elif isinstance(item, Join):
            visit_from(item.left, ctes)
            visit_from(item.right, ctes)
        elif isinstance(item, FromProject):
            visit_from(item.child, ctes)

    visit_query(query, {})
    return tuple(relations.values())


def relation_inputs(query: Query) -> tuple[Relation, ...]:
    """Return referenced non-source relations in first-use order."""
    return _collect_relations(query, only="models")


def source_inputs(query: Query) -> tuple[Relation, ...]:
    """Return referenced physical source tables in first-use order."""
    return _collect_relations(query, only="sources")
