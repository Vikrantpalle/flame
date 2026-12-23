"""Typed relational plans and query results ready for Lean emission."""

from __future__ import annotations

from dataclasses import dataclass

from flame.catalog import Column, ColumnType

from .block import Relation
from .expressions import Aggregate, Expr, SortKey


@dataclass(frozen=True)
class Slot:
    type: ColumnType
    index: int


PlanExpr = Expr[Slot]


@dataclass(frozen=True)
class Plan:
    columns: tuple[Column, ...]
    node: (
        Unit
        | Scan
        | ModelRows
        | PreviousRows
        | RowsRef
        | PlanRef
        | LetRows
        | Join
        | Filter
        | Group
        | Project
        | SetOperation
        | Window
        | Subquery
        | Distinct
        | PlanSlice
    )


@dataclass(frozen=True)
class Unit:
    """One row with no columns, as used by SELECT without FROM."""


@dataclass(frozen=True)
class Scan:
    key: tuple[str, str]


@dataclass(frozen=True)
class ModelRows:
    key: tuple[str, str]


@dataclass(frozen=True)
class PreviousRows:
    """Rows in the target before the incremental refresh."""


@dataclass(frozen=True)
class RowsRef:
    """A shared-row reference, with its lexical depth for a CTE or grouping input."""

    depth: int | None = None


@dataclass(frozen=True)
class PlanRef:
    cte_id: int


@dataclass(frozen=True)
class LetRows:
    binding: RowsRef
    value: Plan
    body: Plan


@dataclass(frozen=True)
class Join:
    kind: str
    left: Plan
    right: Plan
    predicate: PlanExpr


@dataclass(frozen=True)
class Filter:
    predicate: PlanExpr
    child: Plan


@dataclass(frozen=True)
class Project:
    fields: tuple[PlanExpr, ...]
    child: Plan


@dataclass(frozen=True)
class SetOperation:
    op: str
    all: bool
    left: Plan
    right: Plan


@dataclass(frozen=True)
class Group:
    keys: tuple[PlanExpr, ...]
    aggregates: tuple[Aggregate[Slot], ...]
    child: Plan


@dataclass(frozen=True)
class Window:
    child: Plan
    partition: tuple[PlanExpr, ...]
    order: tuple[SortKey[Slot], ...]
    function: str
    aggregate: Aggregate[Slot] | None


@dataclass(frozen=True)
class Subquery:
    child: Plan
    body: Plan
    scalar: bool
    comparison: PlanExpr | None


@dataclass(frozen=True)
class Distinct:
    child: Plan


@dataclass(frozen=True)
class PlanSlice:
    child: Plan
    keys: tuple[SortKey[Slot], ...]
    offset: int
    limit: int | None


@dataclass(frozen=True)
class Ordered:
    input: Plan
    keys: tuple[SortKey[Slot], ...]
    projection: tuple[PlanExpr, ...]


@dataclass(frozen=True)
class Unordered:
    input: Plan


@dataclass(frozen=True)
class ResultSlice:
    input: Ordered | Unordered
    offset: int
    limit: int | None


@dataclass(frozen=True)
class NamedPlan:
    cte_id: int
    name: str
    plan: Plan


@dataclass(frozen=True)
class LoweredQuery:
    columns: tuple[Column, ...]
    parameters: tuple[Column, ...]
    inputs: tuple[Relation, ...]
    result: Ordered | Unordered | ResultSlice
    definitions: tuple[NamedPlan, ...]
