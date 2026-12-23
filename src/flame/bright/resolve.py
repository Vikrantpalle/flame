"""Binder-local state, lexical CTE frames, and FROM column resolution."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from itertools import count
from pathlib import Path

from pglast import ast

from flame.catalog import Column

from . import block
from .collect import InlineCol
from .errors import binding_error


@dataclass
class BindingContext:
    path: Path
    tables: Mapping[tuple[str, str], block.Relation]
    parameters: tuple[Column, ...]
    previous: block.Relation | None
    ids: count = field(default_factory=count)

    def next_id(self) -> int:
        return next(self.ids)


@dataclass(frozen=True)
class CteEnv:
    """Visible CTE declarations indexed by name and cte_id."""

    by_name: dict[str, block.CteDef] = field(default_factory=dict)
    by_id: dict[int, block.CteDef] = field(default_factory=dict)

    def with_cte(self, cte: block.CteDef) -> CteEnv:
        return CteEnv(
            by_name={**self.by_name, cte.name: cte},
            by_id={**self.by_id, cte.cte_id: cte},
        )

    def lookup(self, name: str) -> block.CteDef | None:
        return self.by_name.get(name)


@dataclass(frozen=True)
class ColumnSource:
    """A resolved FROM relation's columns and SQL qualifier."""

    source_id: int
    qualifier: tuple[str, ...]
    columns: tuple[Column, ...]
    visible: bool = True

    def col(self, index: int) -> block.Col:
        return block.Col(self.source_id, index, self.columns[index].type)

    @property
    def cols(self) -> tuple[block.Col, ...]:
        return tuple(self.col(i) for i in range(len(self.columns)))


@dataclass(frozen=True)
class ColumnScope:
    """Column lookup scope for a single SELECT block's FROM clause."""

    sources: tuple[ColumnSource, ...]
    context: BindingContext
    cte_env: CteEnv = field(default_factory=CteEnv)
    bind_select: Callable[[ast.Node], block.Query] | None = None

    @property
    def path(self) -> Path:
        return self.context.path

    @property
    def parameters(self) -> tuple[Column, ...]:
        return self.context.parameters


def matching_sources(
    scope: ColumnScope,
    qualifier: tuple[str, ...],
    node: ast.Node,
) -> list[ColumnSource]:
    matches = [
        source
        for source in scope.sources
        if (
            source.qualifier[-len(qualifier) :] == qualifier
            if qualifier
            else source.visible
        )
    ]
    if qualifier and len(matches) != 1:
        problem = "ambiguous" if matches else "unknown"
        raise binding_error(
            scope.path, node, f"{problem} relation qualifier {'.'.join(qualifier)!r}"
        )
    return matches


def resolve_column(node: ast.ColumnRef, scope: ColumnScope) -> InlineCol:
    if not 1 <= len(node.fields) <= 3 or any(
        not isinstance(part, ast.String) for part in node.fields
    ):
        raise binding_error(scope.path, node, "unsupported column reference")
    names = tuple(part.sval for part in node.fields)
    matches = [
        source.col(index)
        for source in matching_sources(scope, names[:-1], node)
        for index, column in enumerate(source.columns)
        if column.name == names[-1]
    ]
    if len(matches) != 1:
        problem = "ambiguous" if matches else "unknown"
        raise binding_error(scope.path, node, f"{problem} column {'.'.join(names)!r}")
    return InlineCol(matches[0], node)
