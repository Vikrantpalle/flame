"""Discover project resources, bind SQL into a DAG, and emit Lean modules."""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Annotated, Any, Literal, Self, TypeVar

import yaml
from pydantic import BeforeValidator, Field, ValidationError, model_validator

from flame.bright import (
    ParsedQuery,
    Relation,
    TranslationError,
    bind_query,
    emit_lean as bright_emit_lean,
    lower_query,
    parse_sql_text,
    relation_inputs,
)
from flame.bright.parse import syntax_children
from flame.utils.lean import lean_schema
from flame.utils.validation import InputModel, validation_message
from pglast import ast

from .catalog import (
    Catalog,
    CatalogEntry,
    CatalogError,
    ChangeInput,
    Column,
    Materialization,
    load_project_catalog,
    parse_change_contract,
)
from .catalog_emit import (
    emit_catalog_lean,
    key_extractor,
    key_type,
    scoped_source_parameters,
)
from .config import (
    ModelId,
    ModelName,
    ProjectConfig,
    ProjectError,
    discover_files,
    ensure_ignored_directory,
    module_for_path,
    namespace_for_model,
    parse_model_id,
    relative_posix,
    sha256_bytes,
)
from .indexes import IndexSpec, compile_indexes
from .utils.validation import Omittable

MODEL_HEADER = re.compile(r"^--\s*model:\s*([^\s]+)\s*$")
SQL_HEADER_BLOCK = re.compile(r"\A\s*/\*\s*---\s*(.*?)\s*---\s*\*/", re.DOTALL)
ModelKey = TypeVar("ModelKey", ModelId, str)


class IncrementalConfig(InputModel):
    strategy: Literal["append", "merge", "delete+insert"]
    keys: list[str] = Field(default_factory=list)

    @model_validator(mode="after")
    def validate_keys(self) -> Self:
        if self.strategy == "append":
            if "keys" in self.model_fields_set:
                raise ValueError("append does not take keys")
            return self
        if not self.keys or any(not key for key in self.keys):
            raise ValueError("expected keys: [column, ...]")
        if len(set(self.keys)) != len(self.keys):
            raise ValueError("duplicate incremental key")
        return self

    def lean_strategy(self, columns: Sequence[Column]) -> str:
        if self.strategy == "append":
            return ".append"
        slots = {column.name: i for i, column in enumerate(columns)}
        terms = []
        for key in self.keys:
            if key not in slots:
                raise ValueError(f"unknown incremental key {key!r}")
            terms.append(f"(ColumnRef.at {slots[key]}).keyMatches a b")
        constructor = "merge" if self.strategy == "merge" else "deleteInsert"
        return f"(.{constructor} (fun a b => {' && '.join(terms)}))"


class SqlHeader(InputModel):
    model: ModelName
    materialized: Omittable[
        Annotated[Materialization, BeforeValidator(lambda value: Materialization(value))]
    ] = None
    incremental: Omittable[IncrementalConfig] = None
    produces_change: Omittable[ChangeInput] = None
    indexes: Omittable[list[str]] = None


@dataclass(frozen=True)
class Resource:
    kind: str
    model: ModelId
    path: Path
    relative_path: str
    contents: str
    checksum: str
    module: str
    materialized: Materialization | None = None
    incremental: IncrementalConfig | None = None
    produces_change: ChangeInput | None = None
    indexes: tuple[IndexSpec, ...] = ()


@dataclass(frozen=True)
class Workspace:
    config: ProjectConfig
    catalog_files: tuple[Path, ...]
    catalog: Catalog
    models: dict[ModelId, CatalogEntry]
    queries: dict[ModelId, Resource]
    incremental_queries: dict[ModelId, Resource]
    specs: dict[ModelId, Resource]
    proofs: dict[ModelId, Resource]


@dataclass(frozen=True)
class SqlDag:
    queries: dict[ModelId, Any]
    tables: dict[tuple[str, str], Relation]
    deps: dict[ModelId, list[ModelId]]
    reads: dict[ModelId, set[ModelId]]
    order: list[ModelId]


@dataclass(frozen=True)
class BoundProject:
    catalog: Catalog
    models: dict[ModelId, CatalogEntry]
    bound_queries: dict[ModelId, Any]
    bound_incrementals: dict[ModelId, tuple[Any, str]]
    base_deps: dict[ModelId, list[ModelId]]
    base_reads: dict[ModelId, set[ModelId]]
    refresh_deps: dict[ModelId, list[ModelId]]
    refresh_reads: dict[ModelId, set[ModelId]]
    dependencies: dict[ModelId, set[ModelId]]
    order: list[ModelId]
    spec_dag: SqlDag


@dataclass(frozen=True)
class GeneratedArtifacts:
    catalog_path: Path
    catalog_module: str
    query_paths: dict[ModelId, Path]
    spec_paths: dict[ModelId, Path]
    goal_paths: dict[ModelId, Path]


def parse_model_header(
    contents: str, path: str | Path, *, required: bool = True
) -> ModelId | None:
    first = next((line.strip() for line in contents.splitlines() if line.strip()), "")
    match = MODEL_HEADER.fullmatch(first)
    if not match:
        if required:
            raise ProjectError(f"{path}: first nonblank line must be '-- model: schema.name'")
        return None
    return parse_model_id(match.group(1), path)


def parse_sql_header(
    contents: str, path: str | Path, *, required: bool = True
) -> tuple[ModelId, SqlHeader] | None:
    match = SQL_HEADER_BLOCK.match(contents)
    if not match:
        if required:
            raise ProjectError(
                f"{path}: SQL file must start with a '/* --- ... --- */' YAML header block"
            )
        return None
    try:
        raw = yaml.safe_load(match.group(1))
    except yaml.YAMLError as error:
        raise ProjectError(f"{path}: invalid YAML header: {error}") from None
    try:
        header = SqlHeader.model_validate(raw)
    except ValidationError as error:
        raise ProjectError(f"{path}: {validation_message(error)}") from None
    return parse_model_id(header.model, path), header


def _discover_resources(
    config: ProjectConfig,
    kind: str,
    patterns: Iterable[str],
    suffix: str,
    incremental_out: dict[ModelId, Resource] | None = None,
    raw_indexes_out: dict[ModelId, list[str]] | None = None,
) -> dict[ModelId, Resource]:
    resources: dict[ModelId, Resource] = {}
    for path in discover_files(config, patterns, suffix=suffix):
        if path.is_dir() or path.suffix.lower() != suffix:
            continue
        relative = relative_posix(config.root, path)
        try:
            raw = path.read_bytes()
            contents = raw.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
        except (OSError, UnicodeError) as error:
            raise ProjectError(f"{relative}: {error}") from None

        materialized: Materialization | None = None
        incremental: IncrementalConfig | None = None
        produces_change: ChangeInput | None = None
        raw_indexes: list[str] | None = None
        if kind in ("query", "spec"):
            parsed_header = parse_sql_header(contents, relative)
            assert parsed_header is not None
            model, header = parsed_header
            module = ""
            materialized = header.materialized
            incremental = header.incremental
            produces_change = header.produces_change
            raw_indexes = header.indexes
            if kind == "spec" and (
                materialized is not None
                or incremental is not None
                or produces_change is not None
                or raw_indexes is not None
            ):
                raise ProjectError(
                    f"{relative}: specs only accept 'model' in their header"
                )
            if produces_change is not None and incremental is None:
                raise ProjectError(
                    f"{relative}: produces_change can only be declared on an incremental refresh file"
                )
            if raw_indexes is not None and incremental is not None:
                raise ProjectError(
                    f"{relative}: indexes can only be declared on the full model file"
                )
        else:
            model = parse_model_header(contents, relative)
            assert model is not None
            module = module_for_path(config.root, path)

        role = "incremental" if incremental is not None else kind
        target = (
            incremental_out
            if (incremental is not None and incremental_out is not None)
            else resources
        )
        resource = Resource(
            role,
            model,
            path.resolve(),
            relative,
            contents,
            sha256_bytes(raw),
            module,
            materialized,
            incremental,
            produces_change,
        )
        if model in target:
            raise ProjectError(
                f"duplicate {role} for {model}: {target[model].relative_path} and {relative}"
            )
        target[model] = resource
        if raw_indexes is not None and raw_indexes_out is not None:
            raw_indexes_out[model] = raw_indexes
    return resources


def discover_workspace(config: ProjectConfig) -> Workspace:
    """Discover and cross-validate catalog, SQL queries, specs, and proofs."""
    try:
        catalog_files, catalog = load_project_catalog(config)
    except CatalogError as error:
        raise ProjectError(str(error)) from None
    models = {ModelId(*entry.key): entry for entry in catalog.models}

    incremental_queries: dict[ModelId, Resource] = {}
    raw_indexes: dict[ModelId, list[str]] = {}
    queries = _discover_resources(
        config,
        "query",
        config.paths.queries,
        ".sql",
        incremental_queries,
        raw_indexes,
    )
    specs = _discover_resources(config, "spec", config.paths.specs, ".sql")
    proofs = _discover_resources(config, "proof", config.paths.proofs, ".lean")

    # Ensure no file is assigned to multiple roles.
    roles: dict[Path, str] = {}
    for kind, group in (
        ("query", queries),
        ("incremental", incremental_queries),
        ("spec", specs),
        ("proof", proofs),
    ):
        for resource in group.values():
            previous = roles.get(resource.path)
            if previous:
                raise ProjectError(
                    f"{resource.relative_path}: file matches both {previous} and {kind} paths"
                )
            roles[resource.path] = kind

    for model in sorted(incremental_queries.keys() - queries.keys()):
        raise ProjectError(
            f"{incremental_queries[model].relative_path}: missing full query for {model}"
        )

    source_keys = {table.key for table in catalog.sources}
    collisions = source_keys & {model.key for model in queries}
    if collisions:
        key = min(collisions)
        raise ProjectError(f"{'.'.join(key)} is declared as both a physical source and a SQL model")

    spec_source_collisions = source_keys & {model.key for model in specs}
    if spec_source_collisions:
        key = min(spec_source_collisions)
        raise ProjectError(f"{'.'.join(key)} is declared as both a physical source and a spec")

    missing_sql = set(models) - set(queries)
    if missing_sql:
        raise ProjectError(f"catalog model {min(missing_sql)} has no SQL query")

    missing_specs = set(models) - set(specs)
    if missing_specs:
        raise ProjectError(f"catalog model {min(missing_specs)} has no spec")

    orphan_proofs = set(proofs) - set(queries)
    if orphan_proofs:
        model = min(orphan_proofs)
        raise ProjectError(f"{proofs[model].relative_path}: proof references unknown model {model}")

    lean_origins: dict[str, ModelId] = {}
    for model in sorted(queries):
        ns = namespace_for_model("Models", model)
        if ns in lean_origins:
            raise ProjectError(
                f"models {lean_origins[ns]} and {model} have the same generated Lean name {ns}"
            )
        lean_origins[ns] = model

    for model, resource in sorted(queries.items()):
        declaration = models.get(model)
        inc_resource = incremental_queries.get(model)
        declared_indexes = raw_indexes.get(model)
        if declaration is not None and declaration.is_query:
            if resource.materialized is not None:
                raise ProjectError(
                    f"{resource.relative_path}: query endpoint {model} cannot declare materialized"
                )
            if inc_resource is not None:
                raise ProjectError(
                    f"{inc_resource.relative_path}: query endpoint {model} cannot have an incremental refresh query"
                )
            if declared_indexes is not None:
                raise ProjectError(
                    f"{resource.relative_path}: query endpoint {model} cannot declare indexes"
                )
        else:
            if resource.materialized is None:
                raise ProjectError(
                    f"{resource.relative_path}: query {model} requires a catalog.yaml 'queries' entry "
                    "(or set 'materialized: table | view | incremental')"
                )
            if (
                resource.materialized is Materialization.INCREMENTAL
                and inc_resource is None
            ):
                raise ProjectError(f"{model}: incremental materialization requires a refresh query")
            if (
                inc_resource is not None
                and resource.materialized is not Materialization.INCREMENTAL
            ):
                raise ProjectError(
                    f"{inc_resource.relative_path}: incremental refresh query requires "
                    f"'materialized: incremental' on {resource.relative_path}"
                )
            if declared_indexes is not None:
                if resource.materialized is Materialization.VIEW:
                    raise ProjectError(
                        f"{resource.relative_path}: view {model} cannot declare indexes"
                    )
                queries[model] = replace(
                    resource,
                    indexes=compile_indexes(declared_indexes, model, resource.relative_path),
                )

    return Workspace(
        config=config,
        catalog_files=catalog_files,
        catalog=catalog,
        models=models,
        queries=queries,
        incremental_queries=incremental_queries,
        specs=specs,
        proofs=proofs,
    )


def select_models(workspace: Workspace, selected: Iterable[str] = ()) -> set[ModelId]:
    names = tuple(selected) or workspace.config.default_models
    if not names:
        return set(workspace.queries)
    result: set[ModelId] = set()
    for value in names:
        model = parse_model_id(value, "selection")
        if model not in workspace.queries:
            raise ProjectError(f"unknown model {model}")
        result.add(model)
    return result


def _output_mismatch(resource: Resource, expected: Sequence[Column], actual: Sequence[Column]) -> str:
    def show(columns: Sequence[Column]) -> list[tuple[str, str, bool]]:
        return [(column.name, column.type.dtype.value, column.type.nullable) for column in columns]

    return (
        f"{resource.relative_path}: SQL output does not match catalog model {resource.model}\n"
        f"  expected: {show(expected)}\n"
        f"  actual:   {show(actual)}"
    )


def extract_table_refs(parsed: ParsedQuery) -> set[ModelId]:
    """Extract all schema-qualified table references from a parsed SELECT."""
    refs: set[ModelId] = set()
    pending: list[object] = [parsed.statement]
    while pending:
        node = pending.pop()
        if isinstance(node, ast.RangeVar) and node.schemaname and node.relname:
            refs.add(ModelId(node.schemaname, node.relname))
        pending.extend(syntax_children(node))
    return refs


def bind_sql_dag(
    sources: Sequence[CatalogEntry],
    resources: Mapping[ModelId, Resource],
    declared_models: Mapping[ModelId, CatalogEntry],
) -> SqlDag:
    """Parse SQL resources, topologically sort by table refs, bind, and verify schemas."""
    parsed: dict[ModelId, ParsedQuery] = {}
    reads: dict[ModelId, set[ModelId]] = {}
    resource_ids = set(resources)

    for model, resource in sorted(resources.items()):
        try:
            query = parse_sql_text(resource.contents, Path(resource.relative_path))
        except TranslationError as error:
            raise ProjectError(str(error)) from None
        parsed[model] = query
        model_reads = extract_table_refs(query) & resource_ids
        for ref in sorted(model_reads):
            target_decl = declared_models.get(ref)
            if target_decl is not None and target_decl.is_query:
                raise ProjectError(
                    f"{resource.relative_path}: cannot read query endpoint '{ref}' as a relation"
                )
        reads[model] = model_reads

    order = topological_sort(sorted(resources), reads)
    tables: dict[tuple[str, str], Relation] = {
        src.key: Relation(src.schema, src.name, src.columns, is_source=True)
        for src in sources
    }
    bound: dict[ModelId, Any] = {}
    deps: dict[ModelId, list[ModelId]] = {}

    for model in order:
        declaration = declared_models.get(model)
        parameters = declaration.parameters if declaration is not None else ()
        try:
            tree = bind_query(parsed[model], tables, parameters=parameters)
        except TranslationError as error:
            raise ProjectError(str(error)) from None
        bound[model] = tree
        deps[model] = sorted(
            ModelId(rel.schema, rel.name) for rel in relation_inputs(tree)
        )
        if declaration is None or not declaration.is_query:
            tables[model.key] = Relation(
                model.schema, model.name, tree.columns, is_source=False
            )

    for model in order:
        declaration = declared_models.get(model)
        if declaration is not None and bound[model].columns != declaration.columns:
            raise ProjectError(
                _output_mismatch(resources[model], declaration.columns, bound[model].columns)
            )

    return SqlDag(queries=bound, tables=tables, deps=deps, reads=reads, order=order)


def topological_sort(
    models: Iterable[ModelId],
    dependencies: Mapping[ModelId, Iterable[ModelId]],
) -> list[ModelId]:
    result: list[ModelId] = []
    visited: set[ModelId] = set()
    visiting: set[ModelId] = set()

    def visit(model: ModelId) -> None:
        if model in visited:
            return
        if model in visiting:
            raise ProjectError(f"model cycle involving {model}")
        visiting.add(model)
        for dep in sorted(dependencies.get(model, ())):
            visit(dep)
        visiting.remove(model)
        visited.add(model)
        result.append(model)

    for model in models:
        visit(model)
    return result


def upstream_closure(
    direct: Iterable[ModelKey],
    dependencies: Mapping[ModelKey, Iterable[ModelKey]],
) -> set[ModelKey]:
    pending = list(direct)
    found: set[ModelKey] = set()
    while pending:
        upstream = pending.pop()
        if upstream not in found:
            found.add(upstream)
            pending.extend(dependencies[upstream])
    return found


def bind_workspace(workspace: Workspace) -> BoundProject:
    """Bind implementation queries and the spec mirror workspace into DAGs."""
    impl_dag = bind_sql_dag(
        workspace.catalog.sources,
        workspace.queries,
        workspace.models,
    )

    bound_models: dict[ModelId, CatalogEntry] = {}
    for model in sorted(workspace.queries):
        full_res = workspace.queries[model]
        inc_res = workspace.incremental_queries.get(model)
        columns = impl_dag.queries[model].columns
        declaration = workspace.models.get(model)
        if declaration is not None and declaration.is_query:
            bound_models[model] = declaration
            continue
        raw_change = inc_res.produces_change if inc_res is not None else None
        change_origin = inc_res.relative_path if inc_res is not None else full_res.relative_path
        try:
            header_contract = parse_change_contract(raw_change, "produces_change", columns)
        except CatalogError as error:
            raise ProjectError(f"{change_origin}: {error}") from None

        materialized = full_res.materialized
        assert materialized is not None
        bound_models[model] = CatalogEntry(
            *model.key,
            columns,
            role=materialized,
            logical_name=model.key,
            change_contract=header_contract,
        )

    bound_catalog = Catalog(
        (*workspace.catalog.sources, *(bound_models[m] for m in sorted(bound_models)))
    )

    bound_incrementals: dict[ModelId, tuple[Any, str]] = {}
    refresh_deps: dict[ModelId, list[ModelId]] = {}
    refresh_reads: dict[ModelId, set[ModelId]] = {}
    dependencies: dict[ModelId, set[ModelId]] = {
        model: set(upstream) for model, upstream in impl_dag.reads.items()
    }
    query_ids = set(workspace.queries)

    for model, resource in sorted(workspace.incremental_queries.items()):
        target = bound_models[model]
        if target.materialized not in {Materialization.TABLE, Materialization.INCREMENTAL}:
            raise ProjectError(f"{model}: incremental SQL requires a table model")
        try:
            parsed = parse_sql_text(resource.contents, Path(resource.relative_path))
        except TranslationError as error:
            raise ProjectError(str(error)) from None
        raw_reads = (extract_table_refs(parsed) & query_ids) - {model}
        for ref in sorted(raw_reads):
            target_decl = bound_models.get(ref)
            if target_decl is not None and target_decl.is_query:
                raise ProjectError(
                    f"{resource.relative_path}: cannot read query endpoint '{ref}' as a relation"
                )
        try:
            tree = bind_query(
                parsed,
                impl_dag.tables,
                previous=impl_dag.tables[model.key],
            )
        except TranslationError as error:
            raise ProjectError(str(error)) from None
        if tree.columns != target.columns:
            raise ProjectError(_output_mismatch(resource, target.columns, tree.columns))
        assert resource.incremental is not None
        try:
            strategy = resource.incremental.lean_strategy(target.columns)
        except ValueError as error:
            raise ProjectError(f"{resource.relative_path}: {error}") from None
        bound_incrementals[model] = (tree, strategy)
        refresh_deps[model] = sorted(
            ModelId(rel.schema, rel.name) for rel in relation_inputs(tree)
        )
        refresh_reads[model] = raw_reads
        dependencies[model].update(raw_reads)

    order = topological_sort(sorted(workspace.queries), dependencies)

    spec_dag = bind_sql_dag(
        workspace.catalog.sources,
        workspace.specs,
        bound_models,
    )
    target_specs = set(workspace.specs) & set(bound_models)
    used_specs = upstream_closure(target_specs, spec_dag.reads)
    unused_specs = set(workspace.specs) - used_specs
    if unused_specs:
        model = min(unused_specs)
        raise ProjectError(
            f"{workspace.specs[model].relative_path}: spec {model} is neither a target model "
            "nor referenced by any target spec"
        )

    return BoundProject(
        catalog=bound_catalog,
        models=bound_models,
        bound_queries=impl_dag.queries,
        bound_incrementals=bound_incrementals,
        base_deps=impl_dag.deps,
        base_reads=impl_dag.reads,
        refresh_deps=refresh_deps,
        refresh_reads=refresh_reads,
        dependencies=dependencies,
        order=order,
        spec_dag=spec_dag,
    )


def _generated_header(model: ModelId | None) -> str:
    association = f"-- model: {model}\n" if model else ""
    return association + "-- generated: do not edit\n\n"


def _quantify(binders: Sequence[str], proposition: str) -> str:
    return "∀ " + "\n    ".join(binders) + ",\n  " + proposition if binders else proposition


def _params_type(models: Mapping[ModelId, CatalogEntry], model: ModelId, catalog_module: str) -> str | None:
    if models[model].parameters:
        return f"{catalog_module}.{namespace_for_model('Models', model)}.Params"
    return None


def _input_binders(
    dependencies: Sequence[ModelId],
    input_names: Mapping[ModelId, str],
    catalog_module: str,
) -> dict[tuple[str, str], tuple[str, str]]:
    return {
        model.key: (
            input_names[model],
            f"{catalog_module}.{namespace_for_model('Models', model)}.OutputSchema",
        )
        for model in dependencies
    }


def _write_if_changed(path: Path, contents: str) -> None:
    if path.is_file():
        try:
            if path.read_text(encoding="utf-8") == contents:
                return
        except (OSError, UnicodeError):
            pass
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(contents, encoding="utf-8", newline="\n")


def _prune_stale_lean(directory: Path, keep: set[Path]) -> None:
    if not directory.is_dir():
        return
    resolved_keep = {path.resolve() for path in keep}
    for path in list(directory.rglob("*.lean")):
        if path.resolve() not in resolved_keep:
            path.unlink(missing_ok=True)
    for child in sorted(directory.rglob("*"), reverse=True):
        if child.is_dir():
            try:
                child.rmdir()
            except OSError:
                pass


def emit_catalog_file(workspace: Workspace, catalog: Catalog | None = None) -> tuple[Path, str]:
    artifact_dir = workspace.config.artifact_dir
    ensure_ignored_directory(artifact_dir)
    catalog_path = artifact_dir / "Catalog.lean"
    catalog_module = module_for_path(artifact_dir, catalog_path)
    source = _generated_header(None) + emit_catalog_lean(
        catalog or workspace.catalog, module=catalog_module
    )
    _write_if_changed(catalog_path, source)
    return catalog_path, catalog_module


def emit_lean(workspace: Workspace, bound: BoundProject) -> GeneratedArtifacts:
    """Emit Catalog.lean, Queries/*.lean, Specs/*.lean, and Goals/*.lean into the artifact directory."""
    artifact_dir = workspace.config.artifact_dir
    catalog_path, catalog_module = emit_catalog_file(workspace, bound.catalog)
    input_names = {model: f"input{i}" for i, model in enumerate(sorted(bound.models))}
    positions = {model: i for i, model in enumerate(bound.order)}

    def upstreams(
        direct: Iterable[ModelId],
        graph: Mapping[ModelId, Iterable[ModelId]],
        order_positions: Mapping[ModelId, int] = positions,
    ) -> list[ModelId]:
        return sorted(upstream_closure(direct, graph), key=order_positions.__getitem__)

    query_paths: dict[ModelId, Path] = {}
    for model in bound.order:
        query_namespace = namespace_for_model("Queries", model)
        query_path = artifact_dir / "Queries" / model.lean_parts[0] / f"{model.lean_parts[1]}.lean"
        query_paths[model] = query_path
        query_source = _generated_header(model) + bright_emit_lean(
            lower_query(bound.bound_queries[model]),
            bound.catalog,
            catalog_module=catalog_module,
            namespace=query_namespace,
            model_inputs=_input_binders(bound.base_deps[model], input_names, catalog_module),
            params_type_name=_params_type(bound.models, model, catalog_module),
        )
        _write_if_changed(query_path, query_source)

    spec_dag = bound.spec_dag
    spec_input_names = {
        model: f"specInput{i}" for i, model in enumerate(sorted(spec_dag.queries))
    }
    spec_positions = {model: i for i, model in enumerate(spec_dag.order)}
    spec_paths: dict[ModelId, Path] = {}
    for spec_model in spec_dag.order:
        spec_namespace = namespace_for_model("Specs", spec_model)
        spec_path = (
            artifact_dir
            / "Specs"
            / spec_model.lean_parts[0]
            / f"{spec_model.lean_parts[1]}.lean"
        )
        spec_paths[spec_model] = spec_path
        spec_model_inputs = {
            dep.key: (
                spec_input_names[dep],
                lean_schema(spec_dag.tables[dep.key].columns),
            )
            for dep in spec_dag.deps[spec_model]
        }
        spec_params = (
            _params_type(bound.models, spec_model, catalog_module)
            if spec_model in bound.models
            else None
        )
        spec_source = _generated_header(spec_model) + bright_emit_lean(
            lower_query(spec_dag.queries[spec_model]),
            bound.catalog,
            catalog_module=catalog_module,
            namespace=spec_namespace,
            model_inputs=spec_model_inputs,
            params_type_name=spec_params,
        )
        _write_if_changed(spec_path, spec_source)

    goal_paths: dict[ModelId, Path] = {}
    for model in bound.order:
        spec = workspace.specs.get(model)
        refresh = workspace.incremental_queries.get(model)
        if spec is None and refresh is None:
            continue
        goal_path = artifact_dir / "Goals" / model.lean_parts[0] / f"{model.lean_parts[1]}.lean"
        goal_paths[model] = goal_path
        linked = upstreams(bound.dependencies[model], bound.base_reads)
        spec_upstreams = (
            upstreams(spec_dag.deps[model], spec_dag.deps, spec_positions)
            if spec is not None
            else []
        )
        refresh_source = ""
        refresh_inputs = bound.refresh_deps.get(model, [])
        if refresh is not None:
            tree, strategy = bound.bound_incrementals[model]
            refresh_namespace = namespace_for_model("Incremental", model)
            schema = f"{catalog_module}.{namespace_for_model('Models', model)}.OutputSchema"
            refresh_source = bright_emit_lean(
                lower_query(tree),
                bound.catalog,
                namespace=refresh_namespace,
                catalog_module=catalog_module,
                model_inputs=_input_binders(refresh_inputs, input_names, catalog_module),
                previous_schema=schema,
            )
            refresh_source += (
                f"\nopen FlameCore in\ndef {refresh_namespace}.strategy : "
                f"IncrementalStrategy (Row {schema}) :=\n  {strategy}\n"
            )
        goal_source = _goal_source(
            bound,
            model,
            spec is not None,
            catalog_module,
            bound.base_deps,
            input_names,
            linked=linked,
            full_upstreams=upstreams(bound.base_deps[model], bound.base_deps),
            spec_dag=spec_dag,
            spec_input_names=spec_input_names,
            spec_upstreams=spec_upstreams,
            refresh_source=refresh_source,
            refresh_dependencies=refresh_inputs,
            incremental_upstreams=(
                upstreams([*bound.base_deps[model], *refresh_inputs], bound.base_deps)
                if refresh
                else ()
            ),
        )
        _write_if_changed(goal_path, goal_source)

    _prune_stale_lean(artifact_dir / "Queries", set(query_paths.values()))
    _prune_stale_lean(artifact_dir / "Specs", set(spec_paths.values()))
    _prune_stale_lean(artifact_dir / "Goals", set(goal_paths.values()))

    return GeneratedArtifacts(
        catalog_path=catalog_path,
        catalog_module=catalog_module,
        query_paths=query_paths,
        spec_paths=spec_paths,
        goal_paths=goal_paths,
    )


def _goal_source(
    bound: BoundProject,
    model: ModelId,
    has_spec: bool,
    catalog_module: str,
    base_dependencies: Mapping[ModelId, Sequence[ModelId]],
    input_names: Mapping[ModelId, str],
    *,
    linked: Sequence[ModelId],
    full_upstreams: Sequence[ModelId],
    spec_dag: SqlDag,
    spec_input_names: Mapping[ModelId, str],
    spec_upstreams: Sequence[ModelId],
    refresh_source: str,
    refresh_dependencies: Sequence[ModelId],
    incremental_upstreams: Sequence[ModelId],
) -> str:
    query_namespace = namespace_for_model("Queries", model)
    namespace = namespace_for_model("Goals", model)
    imports = [query_namespace, *(namespace_for_model("Queries", dep) for dep in linked)]
    if has_spec:
        imports.append(namespace_for_model("Specs", model))
        imports.extend(namespace_for_model("Specs", dep) for dep in spec_upstreams)
    source = _generated_header(model) + "".join(f"import {module}\n" for module in imports)
    source += refresh_source + f"\nnamespace {namespace}\n\nopen FlameCore\n"

    def call_query(target: ModelId, suffix: str = "", *, params: bool = False) -> str:
        args = ["params"] if params else []
        args.extend(input_names[dep] + suffix for dep in base_dependencies[target])
        query = f"{namespace_for_model('Queries', target)}.query"
        return f"({query} {' '.join(args)})" if args else query

    def call_spec(target: ModelId, *, params: bool = False) -> str:
        args = ["params"] if params else []
        args.extend(spec_input_names[dep] for dep in spec_dag.deps[target])
        spec_query = f"{namespace_for_model('Specs', target)}.query"
        return f"({spec_query} {' '.join(args)})" if args else spec_query

    def row_binders(upstreams: Sequence[ModelId], suffix: str = "") -> list[str]:
        return [
            f"({name}{suffix} : Bag (Row {schema}))"
            for name, schema in _input_binders(upstreams, input_names, catalog_module).values()
        ]

    def spec_row_binders(upstreams: Sequence[ModelId]) -> list[str]:
        return [
            f"({spec_input_names[dep]} : Bag (Row {lean_schema(spec_dag.tables[dep.key].columns)}))"
            for dep in upstreams
        ]

    def valid_instance(
        upstreams: Sequence[ModelId],
        spec_ups: Sequence[ModelId] = (),
        suffix: str = "",
    ) -> str:
        valid = f"{catalog_module}.ValidInstance"
        if not upstreams and not spec_ups:
            return valid
        conditions = [f"{valid} db"]
        conditions.extend(
            f"{call_query(dep, suffix)}.asRelation db {input_names[dep]}{suffix}"
            for dep in upstreams
        )
        conditions.extend(
            f"{call_spec(dep)}.asRelation db {spec_input_names[dep]}"
            for dep in spec_ups
        )
        return "(fun db => " + " ∧\n      ".join(conditions) + ")"

    params_type = _params_type(bound.models, model, catalog_module)
    goals: list[tuple[str, str]] = []

    def add_goal(name: str, binders: Sequence[str], proposition: str) -> None:
        goals.append((name, _quantify(binders, proposition)))

    if has_spec:
        spec_namespace = namespace_for_model("Specs", model)
        binders = row_binders(full_upstreams) + spec_row_binders(spec_upstreams)
        if params_type:
            binders.insert(0, f"(params : {params_type})")
        add_goal(
            "FullGoal",
            binders,
            (
                f"{call_query(model, params=bool(params_type))}.RefinesUnder\n"
                f"    {query_namespace}.columnNames\n"
                f"    {call_spec(model, params=bool(params_type))}\n"
                f"    {spec_namespace}.columnNames\n"
                f"    {valid_instance(full_upstreams, spec_upstreams)}"
            ),
        )

    if refresh_source:
        source_changes = list(scoped_source_parameters(bound.catalog.sources))
        binders = [f"({name} : {dtype} → Bool)" for name, dtype in source_changes]
        valid_change = f"{catalog_module}.ValidChange"
        if source_changes:
            valid_change = "(" + " ".join([valid_change, *(name for name, _ in source_changes)]) + ")"
        base = f"(Transition.mk {catalog_module}.ValidInstance {catalog_module}.ValidInstance {valid_change})"

        def wrap_transition(body: str) -> str:
            if not incremental_upstreams:
                return body.replace("t.", f"{base}.", 1)
            lines = []
            for i, dep in enumerate(incremental_upstreams):
                receiver = base if i == 0 else "t"
                name = input_names[dep]
                dep_before = call_query(dep, "Before")
                dep_after = call_query(dep, "After")
                step = f"{catalog_module}.{bound.models[dep].model_namespace}.changeStep"
                lines.append(
                    f"{receiver}.derive {dep_before} {dep_after} {step} fun {name}Before {name}After t =>"
                )
            lines.append(body)
            return "\n  ".join(lines)

        full_before = call_query(model, "Before")
        full_after = call_query(model, "After")
        refresh = namespace_for_model("Incremental", model)
        refresh_args = "".join(f" {input_names[dep]}After" for dep in refresh_dependencies)
        refresh_query = f"({refresh}.query{refresh_args})" if refresh_args else f"{refresh}.query"
        strategy = f"{refresh}.strategy"
        after_query = f" {full_after}" if base_dependencies[model] else ""
        add_goal(
            "IncrementalGoal",
            binders,
            wrap_transition(f"t.preserves {full_before} {refresh_query} {strategy}{after_query}"),
        )

        target = bound.models[model]
        contract = target.change_contract
        if contract is not None and contract.kind != "arbitrary":
            output_change = f"{catalog_module}.{target.model_namespace}.producesChange"
            if contract.kind == "scoped":
                key = key_extractor(target.columns, contract.columns)
                output_change = (
                    "(fun incrementalRows previous result =>\n"
                    f"      let keyOf : Row {catalog_module}.{target.model_namespace}.OutputSchema "
                    f"→ Option {key_type(target.columns, contract.columns)} :=\n"
                    + "\n".join("        " + line for line in key.splitlines())
                    + f"\n      {output_change} "
                    "(fun key => incrementalRows.any (fun row => decide (keyOf row = some key))) "
                    "previous result)"
                )
                method = "producesChangeWithBatch"
            else:
                method = "producesChange"
            add_goal(
                "ProducesChangeGoal",
                binders,
                wrap_transition(f"t.{method} {full_before} {refresh_query} {strategy}\n    {output_change}"),
            )

    definitions = "".join(f"\ndef {name} : Prop :=\n  {prop}\n" for name, prop in goals)
    conjunction = " ∧ ".join(name for name, _ in goals)
    return source + definitions + f"\ndef Goal : Prop := {conjunction}\n\nend {namespace}\n"


def referenced_specs(workspace: Workspace, model: ModelId) -> list[Resource]:
    """Return the target spec and all transitively referenced upstream spec files."""
    if model not in workspace.specs:
        return []
    found: dict[ModelId, Resource] = {}
    pending = [model]
    while pending:
        current = pending.pop()
        if current in found or current not in workspace.specs:
            continue
        resource = workspace.specs[current]
        found[current] = resource
        try:
            parsed = parse_sql_text(resource.contents, Path(resource.relative_path))
        except TranslationError:
            continue
        for ref in extract_table_refs(parsed):
            if ref in workspace.specs and ref not in found:
                pending.append(ref)
    return [found[key] for key in sorted(found)]
