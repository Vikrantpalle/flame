"""Parse, validate, and normalize PostgreSQL CREATE INDEX statements."""

from __future__ import annotations

import hashlib
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path

from pglast import ast, parse_sql
from pglast.parser import ParseError
from pglast.stream import RawStream

from .config import ModelId, ProjectError

INDEX_PREFIX = "flame_idx_"


@dataclass(frozen=True)
class IndexSpec:
    name: str
    sql: str


def compile_index(sql: str, model: ModelId, origin: str | Path) -> IndexSpec:
    """Validate a raw CREATE INDEX statement and assign a managed Flame index name."""
    try:
        statements = parse_sql(sql)
    except ParseError as error:
        raise ProjectError(f"{origin}: invalid index SQL: {error}") from None

    if len(statements) != 1 or not isinstance(statements[0].stmt, ast.IndexStmt):
        raise ProjectError(f"{origin}: index entry must be a single CREATE INDEX statement")

    stmt = statements[0].stmt

    if stmt.primary or stmt.isconstraint or stmt.deferrable or stmt.initdeferred or stmt.excludeOpNames:
        raise ProjectError(f"{origin}: constraint index clauses are not supported")
    if stmt.unique:
        raise ProjectError(f"{origin}: UNIQUE indexes are not supported")
    if stmt.nulls_not_distinct:
        raise ProjectError(f"{origin}: NULLS NOT DISTINCT is not supported")
    if stmt.concurrent:
        raise ProjectError(f"{origin}: CONCURRENTLY is not supported")
    if stmt.idxname is not None:
        raise ProjectError(
            f"{origin}: index name must be omitted (Flame assigns a managed name)"
        )
    if stmt.tableSpace is not None:
        raise ProjectError(f"{origin}: TABLESPACE is not supported")

    relation = stmt.relation
    if relation is None or not relation.inh:
        raise ProjectError(f"{origin}: ON ONLY is not supported")
    if (relation.schemaname, relation.relname) != (model.schema, model.name):
        target = (
            f"{relation.schemaname}.{relation.relname}"
            if relation.schemaname
            else str(relation.relname)
        )
        raise ProjectError(f"{origin}: index must target {model}, got {target}")

    stmt.idxname = None
    stmt.if_not_exists = False
    canonical = RawStream()(stmt)
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()[:16]
    name = f"{INDEX_PREFIX}{digest}"

    stmt.idxname = name
    stmt.if_not_exists = True
    rendered = RawStream()(stmt) + ";"
    return IndexSpec(name=name, sql=rendered)


def compile_indexes(
    raw_indexes: Sequence[str],
    model: ModelId,
    origin: str | Path,
) -> tuple[IndexSpec, ...]:
    """Validate and normalize all CREATE INDEX statements for a model."""
    compiled: list[IndexSpec] = []
    seen: set[str] = set()
    for sql in raw_indexes:
        spec = compile_index(sql, model, origin)
        if spec.name in seen:
            raise ProjectError(f"{origin}: duplicate index definition: {sql}")
        seen.add(spec.name)
        compiled.append(spec)
    return tuple(compiled)
