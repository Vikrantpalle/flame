"""Render deployable PostgreSQL scripts and atomically publish verified SQL."""

from __future__ import annotations

import json
import shutil
import tempfile
from collections.abc import Iterable, Mapping
from pathlib import Path
from typing import Literal
from urllib.parse import quote

from pydantic import BaseModel

from .catalog import CatalogEntry, Column, Materialization
from .config import ProjectError, sha256_bytes
from .translate import Workspace, select_models, upstream_closure
from .verify import ACCEPTED_PROOF_STATUSES, verify_project


class ExportColumn(BaseModel):
    name: str
    data_type: str
    nullable: bool


class ExportFile(BaseModel):
    path: str
    sha256: str


class ExportIncremental(BaseModel):
    strategy: str
    keys: list[str]
    model_inputs: list[str]


class ExportResource(BaseModel):
    kind: Literal["model", "query"]
    materialized: str | None = None
    parameters: list[ExportColumn]
    columns: list[ExportColumn]
    model_inputs: list[str]
    incremental: ExportIncremental | None = None
    files: dict[str, ExportFile]


class ExportBundle(BaseModel):
    dialect: Literal["postgresql"] = "postgresql"
    project: str
    order: list[str]
    resources: dict[str, ExportResource]


def _identifier(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


def _target(model: CatalogEntry) -> str:
    return f"{_identifier(model.schema)}.{_identifier(model.name)}"


def _columns(model: CatalogEntry) -> str:
    return ", ".join(_identifier(column.name) for column in model.columns)


def view_script(model: CatalogEntry, select: str) -> str:
    return f"CREATE OR REPLACE VIEW {_target(model)} ({_columns(model)}) AS\n{select}\n;\n"


def _replace_or_refresh(target: str, columns: str, select: str, write: str) -> str:
    return (
        "BEGIN ISOLATION LEVEL READ COMMITTED;\n"
        f"LOCK TABLE {target} IN SHARE ROW EXCLUSIVE MODE;\n"
        f"CREATE TEMP TABLE flame_batch ({columns}) ON COMMIT DROP AS\n{select}\n;\n"
        f"{write}\n"
        "COMMIT;\n"
    )


def table_scripts(model: CatalogEntry, select: str) -> dict[str, str]:
    target = _target(model)
    columns = _columns(model)
    definitions = []
    for column in model.columns:
        column_type = f"pg_catalog.{_identifier(column.type.dtype.value)}"
        not_null = "" if column.type.nullable else " NOT NULL"
        definitions.append(f"    {_identifier(column.name)} {column_type}{not_null}")

    definitions_sql = ",\n".join(definitions)
    insert = f"INSERT INTO {target} ({columns})"
    return {
        "create": (
            "BEGIN;\n"
            f"CREATE TABLE {target} (\n{definitions_sql}\n);\n"
            f"{insert}\n{select}\n;\n"
            "COMMIT;\n"
        ),
        "rebuild": _replace_or_refresh(
            target,
            columns,
            select,
            f"DELETE FROM {target};\n{insert} SELECT {columns} FROM pg_temp.flame_batch;",
        ),
    }


def refresh_script(model: CatalogEntry, select: str, strategy: str, keys: tuple[str, ...]) -> str:
    target = _target(model)
    columns = _columns(model)
    insert = f"INSERT INTO {target} ({columns}) SELECT {columns} FROM pg_temp.flame_batch;"
    if strategy == "append":
        write = insert
    else:
        match = " AND ".join(f"target.{name} = batch.{name}" for name in map(_identifier, keys))
        if strategy == "delete+insert":
            write = (
                f"DELETE FROM {target} AS target USING pg_temp.flame_batch AS batch\n"
                f"WHERE {match};\n{insert}"
            )
        elif strategy == "merge":
            quoted = [_identifier(column.name) for column in model.columns]
            assignments = ", ".join(f"{name} = batch.{name}" for name in quoted)
            values = ", ".join(f"batch.{name}" for name in quoted)
            write = (
                f"MERGE INTO {target} AS target USING pg_temp.flame_batch AS batch\n"
                f"ON {match}\n"
                f"WHEN MATCHED THEN UPDATE SET {assignments}\n"
                f"WHEN NOT MATCHED THEN INSERT ({columns}) VALUES ({values});"
            )
        else:
            raise ValueError(f"unknown incremental strategy {strategy!r}")
    return _replace_or_refresh(target, columns, select, write)


def _export_column(column: Column) -> ExportColumn:
    return ExportColumn(
        name=column.name,
        data_type=column.type.dtype.value,
        nullable=column.type.nullable,
    )


def export_project_sql(
    workspace: Workspace,
    output: Path | None = None,
    *,
    selected: Iterable[str] = (),
) -> Path:
    """Verify selected resources and publish deployable PostgreSQL scripts."""
    target_dir = (output or workspace.config.export_dir).resolve()
    if (
        target_dir == workspace.config.root
        or workspace.config.artifact_dir.resolve().is_relative_to(target_dir)
    ):
        raise ProjectError("SQL export requires a separate output directory")

    selected_tuple = tuple(selected)
    models = select_models(workspace, selected_tuple)
    if not models:
        raise ProjectError("project declares no SQL resources to export")

    bound, lock = verify_project(
        workspace,
        selected=selected_tuple,
        require_proofs=True,
        fail_on_error=True,
    )

    included = upstream_closure(models, bound.dependencies)
    accepted = {
        model
        for model in included
        if lock.models[str(model)].status in ACCEPTED_PROOF_STATUSES
    }
    for model in models:
        if model not in accepted:
            raise ProjectError(f"{model}: SQL export requires a verified proof")

    resources: dict[str, ExportResource] = {}
    files: dict[str, str] = {}

    for model in sorted(workspace.models):
        if model not in accepted:
            continue
        declaration = workspace.models[model]
        schema = quote(model.schema, safe="")
        name = quote(model.name, safe="")
        source = workspace.queries[model]
        select = source.contents
        model_inputs = [str(dep) for dep in sorted(bound.base_reads[model])]

        incremental_info: ExportIncremental | None = None
        if declaration.is_query:
            paths = {"query": (f"queries/{schema}/{name}.sql", select)}
        else:
            materialized = declaration.materialized
            assert materialized is not None
            scripts: dict[str, str] = {"full": select}
            if materialized is Materialization.VIEW:
                scripts["create"] = view_script(declaration, select)
            elif materialized in {Materialization.TABLE, Materialization.INCREMENTAL}:
                scripts.update(table_scripts(declaration, select))

            refresh = workspace.incremental_queries.get(model)
            if refresh is not None:
                assert refresh.incremental is not None
                strategy = refresh.incremental.strategy
                keys = tuple(refresh.incremental.keys)
                batch = refresh.contents
                scripts["batch"] = batch
                scripts["refresh"] = refresh_script(declaration, batch, strategy, keys)
                incremental_info = ExportIncremental(
                    strategy=strategy,
                    keys=list(keys),
                    model_inputs=[str(dep) for dep in sorted(bound.refresh_reads[model])],
                )

            paths = {
                action: (f"models/{schema}/{name}/{action}.sql", sql)
                for action, sql in scripts.items()
            }

        file_entries = {
            action: ExportFile(path=rel_path, sha256=sha256_bytes(sql.encode("utf-8")))
            for action, (rel_path, sql) in paths.items()
        }
        files.update(paths.values())
        resources[str(model)] = ExportResource(
            kind="query" if declaration.is_query else "model",
            materialized=declaration.materialized.value if declaration.materialized else None,
            parameters=[_export_column(col) for col in declaration.parameters],
            columns=[_export_column(col) for col in declaration.columns],
            model_inputs=model_inputs,
            incremental=incremental_info,
            files=file_entries,
        )

    bundle = ExportBundle(
        project=workspace.config.name,
        order=[str(model) for model in bound.order if model in accepted],
        resources=resources,
    )
    return _publish_sql_snapshot(workspace.config.artifact_dir, target_dir, bundle, files)


def _is_sql_export(directory: Path) -> bool:
    manifest = directory / "manifest.json"
    if not manifest.is_file():
        return False
    try:
        data = json.loads(manifest.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    return (
        isinstance(data, dict)
        and data.get("dialect") == "postgresql"
        and isinstance(data.get("project"), str)
        and isinstance(data.get("order"), list)
        and isinstance(data.get("resources"), dict)
    )


def _stage_sql_snapshot(directory: Path, files: Mapping[str, str]) -> None:
    directory.mkdir()
    for relative, contents in files.items():
        path = directory / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents, encoding="utf-8", newline="\n")


def _publish_sql_snapshot(
    artifact_dir: Path,
    output: Path,
    bundle: ExportBundle,
    files: Mapping[str, str],
) -> Path:
    manifest_text = bundle.model_dump_json(indent=2, exclude_none=True) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=artifact_dir, prefix=".export-") as temporary:
        staging = Path(temporary)
        staged = staging / "export"
        _stage_sql_snapshot(staged, {**files, "manifest.json": manifest_text})
        previous = staging.with_name(f"{staging.name}-previous")
        try:
            if output.exists():
                if not output.is_dir() or (any(output.iterdir()) and not _is_sql_export(output)):
                    raise ProjectError(
                        f"SQL export destination must be empty or a Flame export: {output}"
                    )
                output.rename(previous)
            staged.rename(output)
        except BaseException:
            if previous.is_dir() and not output.exists():
                previous.rename(output)
            raise
        if previous.is_dir():
            shutil.rmtree(previous)
    return output / "manifest.json"
