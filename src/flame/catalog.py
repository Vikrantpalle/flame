"""Catalog types, YAML input validation, discovery, and merging."""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Annotated, Literal, Self

import yaml
from pydantic import AfterValidator, BeforeValidator, Field, ValidationError, model_validator

from flame.utils.lean import lean_name
from flame.utils.validation import InputModel, Omittable, validation_message

from .config import CATALOG_FILE, ProjectConfig, discover_files, is_excluded, relative_posix


class CatalogError(ValueError):
    pass


class SqlType(Enum):
    NUMERIC = "numeric"
    DATE = "date"
    TIMESTAMP = "timestamp"
    TIMESTAMPTZ = "timestamptz"
    TEXT = "text"
    INT8 = "int8"
    INT4 = "int4"
    BOOL = "bool"


class Materialization(str, Enum):
    TABLE = "table"
    VIEW = "view"
    INCREMENTAL = "incremental"


@dataclass(frozen=True)
class ColumnType:
    dtype: SqlType
    nullable: bool = False


INT4 = ColumnType(SqlType.INT4)
BOOL = ColumnType(SqlType.BOOL)


@dataclass(frozen=True)
class Column:
    name: str
    type: ColumnType


CatalogRole = Literal["source", "query"] | Materialization


@dataclass(frozen=True)
class ChangeContract:
    kind: Literal["append_only", "arbitrary", "watermark", "scoped"]
    columns: tuple[str, ...] = ()


@dataclass(frozen=True)
class CatalogEntry:
    schema: str
    name: str
    columns: tuple[Column, ...]
    role: CatalogRole
    logical_name: tuple[str, str]
    primary_key: tuple[str, ...] = ()
    unique: tuple[tuple[str, ...], ...] = ()
    parameters: tuple[Column, ...] = ()
    change_contract: ChangeContract | None = None

    @property
    def key(self) -> tuple[str, str]:
        return self.schema, self.name

    @property
    def materialized(self) -> Materialization | None:
        return self.role if isinstance(self.role, Materialization) else None

    @property
    def is_query(self) -> bool:
        return self.role == "query"

    @property
    def model_namespace(self) -> str:
        return f"Models.{lean_name(self.schema)}.{lean_name(self.name)}"


@dataclass(frozen=True)
class Catalog:
    entries: tuple[CatalogEntry, ...]

    @property
    def sources(self) -> tuple[CatalogEntry, ...]:
        return tuple(entry for entry in self.entries if entry.role == "source")

    @property
    def models(self) -> tuple[CatalogEntry, ...]:
        return tuple(entry for entry in self.entries if entry.role != "source")

    def resolve_relation(self, schema: str, name: str) -> CatalogEntry:
        """Return a SQL-readable declared relation by its schema and name."""
        label = f"{schema}.{name}"
        matches = [entry for entry in self.entries if entry.key == (schema, name)]
        if not matches:
            raise CatalogError(f"unknown catalog relation {label!r}")
        if len(matches) > 1:
            raise CatalogError(f"ambiguous catalog relation {label!r}")
        entry = matches[0]
        if entry.role == "query":
            raise CatalogError(f"cannot read query endpoint {label!r} as a relation")
        return entry


# --- Pydantic schemas for catalog.yaml ---


def _validate_identifier(value: str) -> str:
    if (
        not value
        or "\0" in value
        or any(0xD800 <= ord(char) <= 0xDFFF for char in value)
        or len(value.encode("utf-8")) > 63
    ):
        raise ValueError(f"invalid PostgreSQL identifier {value!r}")
    return value


Identifier = Annotated[str, AfterValidator(_validate_identifier)]
KeyInput = Annotated[list[Identifier], Field(min_length=1)]


class WatermarkInput(InputModel):
    watermark: Identifier


class ScopedInput(InputModel):
    scoped: KeyInput


ChangeInput = Literal["append_only", "arbitrary"] | WatermarkInput | ScopedInput


class ColumnInput(InputModel):
    name: Identifier
    data_type: Annotated[SqlType, BeforeValidator(lambda value: SqlType(value))]
    nullable: bool


class RelationInput(InputModel):
    name: Identifier
    columns: list[ColumnInput]


class TableInput(RelationInput):
    identifier: Omittable[Identifier] = None
    primary_key: Omittable[KeyInput] = None
    unique: list[KeyInput] = Field(default_factory=list)
    change: Omittable[ChangeInput] = None


class SourceInput(InputModel):
    name: Identifier
    schema_name: Omittable[Identifier] = Field(default=None, alias="schema")
    tables: Annotated[list[TableInput], Field(min_length=1)]


class ModelInput(RelationInput):
    schema_name: Identifier = Field(default="public", alias="schema")
    materialized: Annotated[
        Materialization, BeforeValidator(lambda value: Materialization(value))
    ] = Materialization.TABLE
    produces_change: Omittable[ChangeInput] = None


class QueryInput(RelationInput):
    schema_name: Identifier = Field(default="public", alias="schema")
    parameters: list[ColumnInput] = Field(default_factory=list)


class CatalogInput(InputModel):
    sources: Annotated[list[SourceInput], Field(min_length=1)] = Field(default_factory=list)
    models: Annotated[list[ModelInput], Field(min_length=1)] = Field(default_factory=list)
    queries: Annotated[list[QueryInput], Field(min_length=1)] = Field(default_factory=list)

    @model_validator(mode="after")
    def require_section(self) -> Self:
        if not self.model_fields_set:
            raise ValueError("catalog must contain sources, models, or queries")
        return self


# --- Discovery, parsing, and merging ---


def discover_catalog_files(config: ProjectConfig) -> tuple[Path, ...]:
    """Find catalog files configured for a project in project-relative order."""
    if config.paths.catalogs is None:
        paths = [
            path.resolve()
            for path in config.root.rglob(CATALOG_FILE)
            if path.is_file() and not is_excluded(config, path)
        ]
        return tuple(sorted(set(paths), key=lambda p: relative_posix(config.root, p)))

    paths: list[Path] = []
    for candidate in discover_files(config, config.paths.catalogs, suffix=None):
        if candidate.is_dir():
            paths.extend(
                path.resolve()
                for path in candidate.rglob(CATALOG_FILE)
                if path.is_file() and not is_excluded(config, path)
            )
        elif candidate.suffix.lower() in {".yaml", ".yml"}:
            paths.append(candidate.resolve())
    return tuple(sorted(set(paths), key=lambda p: relative_posix(config.root, p)))


def load_project_catalog(config: ProjectConfig) -> tuple[tuple[Path, ...], Catalog]:
    """Discover, parse, and merge all catalog fragments for a project."""
    files = discover_catalog_files(config)
    return files, load_catalog_files(files, root=config.root)


def load_catalog_files(paths: Iterable[Path], *, root: Path | None = None) -> Catalog:
    """Parse and merge catalog fragments using one schema."""
    paths = tuple(paths)
    if not paths:
        raise CatalogError(f"{root}: no catalog files found")
    fragments = []
    for path in paths:
        origin = relative_posix(root, path) if root is not None else str(path)
        try:
            entries = _parse_entries(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as error:
            raise CatalogError(f"{origin}: {error}") from None
        fragments.append((origin, entries))
    catalog = _merge_catalogs(fragments)
    if root is not None and not catalog.sources:
        raise CatalogError(f"{root}: merged catalog contains no physical sources")
    return catalog


def parse_catalog(contents: str) -> Catalog:
    """Parse a single YAML catalog document."""
    return _merge_catalogs((("catalog", _parse_entries(contents)),))


class _CatalogLoader(yaml.SafeLoader):
    def construct_mapping(self, node: yaml.nodes.MappingNode, deep: bool = False):
        self.flatten_mapping(node)
        result = {}
        for key, value in self.construct_pairs(node, deep=deep):
            if not isinstance(key, str):
                raise CatalogError(f"catalog keys must be strings, got {key!r}")
            if key in result:
                raise CatalogError(f"duplicate catalog key {key!r}")
            result[key] = value
        return result


def _merge_catalogs(fragments: Iterable[tuple[str, tuple[CatalogEntry, ...]]]) -> Catalog:
    entries: dict[tuple[str, str], CatalogEntry] = {}
    relation_origins: dict[tuple[str, str], tuple[str, str]] = {}
    logical_origins: dict[tuple[str, str], str] = {}
    lean_origins: dict[str, tuple[str, str]] = {}
    for origin, fragment in fragments:
        for entry in fragment:
            key = entry.key
            name = ".".join(key)
            kind = "source" if entry.role == "source" else "model"
            if key in relation_origins:
                other_kind, other_origin = relation_origins[key]
                if kind == other_kind:
                    raise CatalogError(
                        f"duplicate {kind} {name} in {other_origin} and {origin}"
                    )
                raise CatalogError(
                    f"{name} is declared as both a physical source and a SQL model "
                    f"in {other_origin} and {origin}"
                )
            relation_origins[key] = (kind, origin)

            if kind == "source":
                logical = entry.logical_name
                if logical in logical_origins:
                    raise CatalogError(
                        f"duplicate logical table {'.'.join(logical)} in {logical_origins[logical]} and {origin}"
                    )
                logical_origins[logical] = origin
            else:
                namespace = entry.model_namespace
                if namespace in lean_origins:
                    other, other_origin = lean_origins[namespace]
                    raise CatalogError(
                        f"models {other} in {other_origin} and {name} in {origin} "
                        f"have the same generated Lean name {namespace}"
                    )
                lean_origins[namespace] = (name, origin)
            entries[key] = entry
    return Catalog(tuple(entries[key] for key in sorted(entries)))


def _parse_entries(contents: str) -> tuple[CatalogEntry, ...]:
    try:
        fragment = CatalogInput.model_validate(yaml.load(contents, Loader=_CatalogLoader))
    except yaml.YAMLError as error:
        raise CatalogError(str(error)) from None
    except ValidationError as error:
        raise CatalogError(validation_message(error)) from None

    entries = list(_source_entries(fragment.sources))
    for entry in fragment.models:
        key = (entry.schema_name, entry.name)
        columns = _columns(entry.columns, key)
        entries.append(CatalogEntry(
            *key,
            columns,
            role=entry.materialized,
            logical_name=key,
            change_contract=_change_contract(entry.produces_change, "produces_change", columns),
        ))

    for entry in fragment.queries:
        key = (entry.schema_name, entry.name)
        entries.append(CatalogEntry(
            *key,
            _columns(entry.columns, key),
            role="query",
            logical_name=key,
            parameters=_columns(entry.parameters, key),
        ))
    return tuple(entries)


def _columns(entries: list[ColumnInput], key: tuple[str, str]) -> tuple[Column, ...]:
    columns: dict[str, Column] = {}
    for field in entries:
        if field.name in columns:
            raise CatalogError(f"duplicate column {field.name!r} of {key!r}")
        columns[field.name] = Column(field.name, ColumnType(field.data_type, field.nullable))
    return tuple(columns.values())


def _key(value: list[str], columns: tuple[Column, ...]) -> tuple[str, ...]:
    names = tuple(value)
    if len(set(names)) != len(names) or not set(names) <= {column.name for column in columns}:
        raise CatalogError(f"unknown or repeated column in key {names!r}")
    return names


def _change_contract(
    value: ChangeInput | None, field: str, columns: tuple[Column, ...]
) -> ChangeContract | None:
    if value is None:
        return None
    if isinstance(value, str):
        return ChangeContract(value)
    if isinstance(value, WatermarkInput):
        name = value.watermark
        column = next((column for column in columns if column.name == name), None)
        if column is None:
            raise CatalogError(f"{field}: unknown watermark column {name!r}")
        allowed = (SqlType.INT4, SqlType.INT8, SqlType.DATE, SqlType.TIMESTAMP, SqlType.TIMESTAMPTZ)
        if column.type.dtype not in allowed:
            raise CatalogError(
                f"{field}: watermark column {name!r} has type {column.type.dtype.value}; "
                "expected int4, int8, date, timestamp, or timestamptz"
            )
        return ChangeContract("watermark", (name,))
    try:
        return ChangeContract("scoped", _key(value.scoped, columns))
    except CatalogError as error:
        raise CatalogError(f"{field}: {error}") from None


def _source_entries(sources: list[SourceInput]) -> Iterator[CatalogEntry]:
    source_names: set[str] = set()
    for source in sources:
        source_name = source.name
        schema = source.schema_name or source_name
        if source_name in source_names:
            raise CatalogError(f"duplicate source {source_name!r}")
        source_names.add(source_name)
        names: set[str] = set()
        for entry in source.tables:
            name = entry.name
            if name in names:
                raise CatalogError(
                    f"duplicate table name {name!r} in source {source_name!r}"
                )
            names.add(name)
            key = (schema, entry.identifier or name)
            columns = _columns(entry.columns, key)
            yield CatalogEntry(
                *key,
                columns,
                role="source",
                logical_name=(source_name, name),
                primary_key=_key(entry.primary_key, columns) if entry.primary_key is not None else (),
                unique=tuple(_key(k, columns) for k in entry.unique),
                change_contract=_change_contract(entry.change, "change", columns),
            )
