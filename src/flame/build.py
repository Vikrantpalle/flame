"""Create .flm build packages and check workspace status against them."""

from __future__ import annotations

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

from flame.bright import source_inputs as collect_source_inputs

from .catalog import CatalogEntry, Column
from .config import ProjectError, parse_model_id, sha256_bytes
from .package import (
    PACKAGE_EXTENSION,
    ActionName,
    FlamePackage,
    ModelResource,
    PackageChange,
    PackageColumn,
    PackageFile,
    PackageIncremental,
    PackageIndex,
    PackageManifest,
    PackageProvenance,
    PackageResource,
    PackageSource,
    QueryResource,
    write_package,
)
from .translate import Workspace, select_models, upstream_closure
from .verify import (
    ProofStatus,
    VerificationResult,
    model_schema_fingerprint,
    sources_fingerprint,
    spec_fingerprint,
    verify_project,
)


@dataclass(frozen=True)
class ResourceStatus:
    name: str
    proof_status: ProofStatus | None
    stale_reasons: tuple[str, ...] = ()

    def format_line(self) -> str:
        if self.proof_status is None:
            return f"{self.name}: not built"
        if self.stale_reasons:
            return f"{self.name}: {self.proof_status} (stale: {', '.join(self.stale_reasons)})"
        return f"{self.name}: {self.proof_status}"


def _package_column(column: Column) -> PackageColumn:
    return PackageColumn(
        name=column.name,
        data_type=column.type.dtype.value,
        nullable=column.type.nullable,
    )


def _package_source(entry: CatalogEntry) -> PackageSource:
    change = None
    if entry.change_contract is not None:
        change = PackageChange(
            kind=entry.change_contract.kind,
            columns=list(entry.change_contract.columns),
        )
    return PackageSource(
        schema=entry.schema,
        name=entry.name,
        columns=[_package_column(col) for col in entry.columns],
        primary_key=list(entry.primary_key),
        unique=[list(cols) for cols in entry.unique],
        change=change,
    )


def _quote_ident(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


def render_model_sql(
    model_id: str,
    materialized: str,
    columns: Sequence[PackageColumn],
    action: ActionName,
    select: str,
    *,
    strategy: str | None = None,
    keys: Sequence[str] = (),
) -> str:
    """Compile a model's SELECT query into executable PostgreSQL DDL/DML for an action."""
    schema, name = model_id.split(".", 1)
    target = f"{_quote_ident(schema)}.{_quote_ident(name)}"
    cols = ", ".join(_quote_ident(col.name) for col in columns)
    body = select.rstrip()

    if action == "full":
        if materialized == "view":
            return f"CREATE OR REPLACE VIEW {target} ({cols}) AS\n{body}\n;\n"
        definitions = []
        for col in columns:
            col_type = f"pg_catalog.{_quote_ident(col.data_type)}"
            not_null = "" if col.nullable else " NOT NULL"
            definitions.append(f"    {_quote_ident(col.name)} {col_type}{not_null}")
        definitions_sql = ",\n".join(definitions)
        return (
            f"CREATE TABLE IF NOT EXISTS {target} (\n{definitions_sql}\n);\n\n"
            f"LOCK TABLE {target} IN SHARE ROW EXCLUSIVE MODE;\n\n"
            f"CREATE TEMP TABLE flame_batch ({cols}) ON COMMIT DROP AS\n{body}\n;\n\n"
            f"DELETE FROM {target};\n\n"
            f"INSERT INTO {target} ({cols}) SELECT {cols} FROM pg_temp.flame_batch;\n"
        )

    if action == "incremental":
        if strategy is None:
            raise ValueError(f"model {model_id!r} has no incremental strategy")
        insert_sql = f"INSERT INTO {target} ({cols}) SELECT {cols} FROM pg_temp.flame_batch;\n"
        preamble = (
            f"LOCK TABLE {target} IN SHARE ROW EXCLUSIVE MODE;\n\n"
            f"CREATE TEMP TABLE flame_batch ({cols}) ON COMMIT DROP AS\n{body}\n;\n\n"
        )
        if strategy == "append":
            return preamble + insert_sql
        match = " AND ".join(
            f"target.{_quote_ident(key)} = batch.{_quote_ident(key)}" for key in keys
        )
        if strategy == "delete+insert":
            return (
                preamble
                + f"DELETE FROM {target} AS target USING pg_temp.flame_batch AS batch\n"
                + f"WHERE {match};\n\n"
                + insert_sql
            )
        if strategy == "merge":
            quoted = [_quote_ident(col.name) for col in columns]
            assignments = ", ".join(f"{col_name} = batch.{col_name}" for col_name in quoted)
            values = ", ".join(f"batch.{col_name}" for col_name in quoted)
            return (
                preamble
                + f"MERGE INTO {target} AS target USING pg_temp.flame_batch AS batch\n"
                + f"ON {match}\n"
                + f"WHEN MATCHED THEN UPDATE SET {assignments}\n"
                + f"WHEN NOT MATCHED THEN INSERT ({cols}) VALUES ({values});\n"
            )
        raise ValueError(f"unknown incremental strategy {strategy!r}")

    raise ValueError(f"unknown action {action!r}")


def _resolve_output_path(
    workspace: Workspace,
    output: Path | None,
    target_dir: Path | None = None,
) -> Path:
    filename = f"{workspace.config.name}{PACKAGE_EXTENSION}"
    if output is not None:
        resolved = output.resolve()
        return resolved / filename if resolved.is_dir() else resolved
    if target_dir is not None:
        return target_dir.resolve() / filename
    return workspace.config.package_file.resolve()


def build_package(
    workspace: Workspace,
    output: Path | None = None,
    *,
    target_dir: Path | None = None,
    selected: Iterable[str] = (),
    allow_unverified: bool = False,
) -> tuple[Path, VerificationResult]:
    """Verify selected resources and write them into a .flm build package."""
    target_path = _resolve_output_path(workspace, output, target_dir)

    selected_tuple = tuple(selected)
    models = select_models(workspace, selected_tuple)
    if not models:
        raise ProjectError("project declares no SQL resources to build")

    verification = verify_project(
        workspace,
        selected=selected_tuple,
        require_proofs=not allow_unverified,
        fail_on_error=not allow_unverified,
    )
    bound = verification.bound
    included = upstream_closure(models, bound.dependencies)

    resources: dict[str, PackageResource] = {}
    files: dict[str, str] = {}
    source_entries = {entry.key: entry for entry in workspace.catalog.sources}
    referenced_sources: dict[str, CatalogEntry] = {}

    for model in sorted(bound.models):
        if model not in included:
            continue
        declaration = bound.models[model]
        entry = verification.models[str(model)]
        schema = quote(model.schema, safe="")
        name = quote(model.name, safe="")
        select = workspace.queries[model].contents

        model_inputs = [str(dep) for dep in sorted(bound.base_reads[model])]
        base_sources = collect_source_inputs(bound.bound_queries[model])
        for src in base_sources:
            referenced_sources[f"{src.schema}.{src.name}"] = source_entries[src.key]
        source_input_names = sorted({f"{src.schema}.{src.name}" for src in base_sources})

        provenance = PackageProvenance(
            schema_fingerprint=entry.schema_fingerprint,
            proof_status=entry.status,
            proof_hash=entry.proof_hash,
            spec_hash=entry.spec_hash,
            query_hash=entry.query_hash,
            incremental_hash=entry.incremental_hash,
        )

        if declaration.is_query:
            rel_path = f"queries/{schema}/{name}.sql"
            files[rel_path] = select
            resources[str(model)] = QueryResource(
                parameters=[_package_column(col) for col in declaration.parameters],
                columns=[_package_column(col) for col in declaration.columns],
                model_inputs=model_inputs,
                source_inputs=source_input_names,
                provenance=provenance,
                query=PackageFile(path=rel_path, sha256=sha256_bytes(select.encode("utf-8"))),
            )
            continue

        materialized = declaration.materialized
        assert materialized is not None
        pkg_columns = [_package_column(col) for col in declaration.columns]

        def _pack(rel_path: str, sql_text: str) -> PackageFile:
            files[rel_path] = sql_text
            return PackageFile(path=rel_path, sha256=sha256_bytes(sql_text.encode("utf-8")))

        full_file = _pack(
            f"models/{schema}/{name}/full.sql",
            render_model_sql(str(model), materialized.value, pkg_columns, "full", select),
        )

        incremental_info: PackageIncremental | None = None
        inc_query = workspace.incremental_queries.get(model)
        if inc_query is not None:
            assert inc_query.incremental is not None
            inc_tree, _ = bound.bound_incrementals[model]
            inc_sources = collect_source_inputs(inc_tree)
            for src in inc_sources:
                referenced_sources[f"{src.schema}.{src.name}"] = source_entries[src.key]
            inc_source_names = sorted({f"{src.schema}.{src.name}" for src in inc_sources})

            inc_file = _pack(
                f"models/{schema}/{name}/incremental.sql",
                render_model_sql(
                    str(model),
                    materialized.value,
                    pkg_columns,
                    "incremental",
                    inc_query.contents,
                    strategy=inc_query.incremental.strategy,
                    keys=inc_query.incremental.keys,
                ),
            )
            incremental_info = PackageIncremental(
                strategy=inc_query.incremental.strategy,
                keys=list(inc_query.incremental.keys),
                model_inputs=[str(dep) for dep in sorted(bound.refresh_reads[model])],
                source_inputs=inc_source_names,
                sql=inc_file,
            )

        resources[str(model)] = ModelResource(
            materialized=materialized.value,
            columns=pkg_columns,
            indexes=[
                PackageIndex(name=idx.name, sql=idx.sql)
                for idx in workspace.queries[model].indexes
            ],
            model_inputs=model_inputs,
            source_inputs=source_input_names,
            incremental=incremental_info,
            provenance=provenance,
            full=full_file,
        )

    sources = {
        key: _package_source(entry) for key, entry in sorted(referenced_sources.items())
    }
    manifest = PackageManifest(
        project=workspace.config.name,
        sources_fingerprint=verification.sources_fingerprint,
        sources=sources,
        order=[str(model) for model in bound.order if model in included],
        resources=resources,
    )
    pkg_path = write_package(workspace.config.artifact_dir, target_path, manifest, files)
    return pkg_path, verification


def package_status(
    workspace: Workspace,
    package_path: Path | None = None,
    *,
    target_dir: Path | None = None,
    selected: Iterable[str] = (),
) -> list[ResourceStatus]:
    """Compare the current workspace against a built .flm package without invoking Lean."""
    target_path = _resolve_output_path(workspace, package_path, target_dir)
    if not target_path.is_file():
        raise ProjectError(f"package not found: {target_path}; run 'flame build' first")

    pkg = FlamePackage.open(target_path)
    sources_changed = sources_fingerprint(workspace.catalog) != pkg.manifest.sources_fingerprint

    reasons_by_name: dict[str, list[str]] = {}
    for name in pkg.manifest.order:
        resource = pkg.manifest.resources[name]
        prov = resource.provenance
        model = parse_model_id(name, target_path)
        reasons: list[str] = []

        if model not in workspace.queries:
            reasons.append("removed from workspace")
        else:
            if sources_changed:
                reasons.append("sources changed")
            if model in workspace.models and (
                model_schema_fingerprint(workspace.models[model]) != prov.schema_fingerprint
            ):
                reasons.append("schema changed")
            if workspace.queries[model].checksum != prov.query_hash:
                reasons.append("query changed")
            refresh = workspace.incremental_queries.get(model)
            current_inc = refresh.checksum if refresh is not None else None
            if current_inc != prov.incremental_hash:
                reasons.append("incremental query changed")
            spec = workspace.specs.get(model)
            current_spec = (
                spec_fingerprint(workspace, model) if spec is not None else None
            )
            if current_spec != prov.spec_hash:
                reasons.append("spec changed")
            proof = workspace.proofs.get(model)
            current_proof = proof.checksum if proof is not None else None
            if current_proof != prov.proof_hash:
                reasons.append("proof changed")

        deps = set(resource.model_inputs)
        if isinstance(resource, ModelResource) and resource.incremental is not None:
            deps.update(resource.incremental.model_inputs)
        deps.discard(name)
        if any(reasons_by_name.get(dep) for dep in deps):
            reasons.append("upstream changed")

        reasons_by_name[name] = reasons

    statuses: list[ResourceStatus] = []
    for model in select_models(workspace, selected):
        name = str(model)
        resource = pkg.manifest.resources.get(name)
        if resource is None:
            statuses.append(ResourceStatus(name=name, proof_status=None))
        else:
            statuses.append(
                ResourceStatus(
                    name=name,
                    proof_status=resource.provenance.proof_status,
                    stale_reasons=tuple(reasons_by_name.get(name, ())),
                )
            )
    return statuses
