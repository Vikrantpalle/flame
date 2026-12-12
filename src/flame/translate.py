"""Discover project resources, bind SQL into a DAG, and emit Lean modules."""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal, Self, TypeVar

import yaml
from pydantic import Field, ValidationError, model_validator

from flame.bright import (
    TranslationError,
    bind_query,
    emit_lean as bright_emit_lean,
    lower_query,
    parse_sql_text,
    relation_inputs,
)
from flame.bright.parse import SqlBindings
from flame.utils.validation import InputModel, validation_message

from .catalog import (
    Catalog,
    CatalogEntry,
    CatalogError,
    Column,
    Materialization,
    load_project_catalog,
)
from .catalog_emit import (
    emit_catalog_lean,
    key_extractor,
    key_type,
    scoped_source_parameters,
)
from .config import (
    ModelId,
    ProjectConfig,
    ProjectError,
    discover_files,
    ensure_ignored_directory,
    file_hash,
    module_for_path,
    namespace_for_model,
    parse_model_id,
    relative_posix,
    sha256_bytes,
)

MODEL_HEADER = re.compile(r"^--\s*model:\s*([^\s]+)\s*$")
ModelKey = TypeVar("ModelKey", ModelId, str)


class IncrementalConfig(InputModel):
    strategy: Literal["append", "merge", "delete+insert"]
    keys: list[str] = Field(default_factory=list)

    @model_validator(mode="after")
    def validate_keys(self) -> Self:
        if self.strategy == "append":
            if "keys" in self.model_fields_set:
                raise ValueError("append does not take incremental_keys")
            return self
        if not self.keys or any(not key for key in self.keys):
            raise ValueError("expected incremental_keys: [column, ...]")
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


@dataclass(frozen=True)
class Resource:
    kind: str
    model: ModelId
    path: Path
    relative_path: str
    contents: str
    checksum: str
    module: str
    incremental: IncrementalConfig | None = None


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
class BoundProject:
    bound_queries: dict[ModelId, Any]
    bound_incrementals: dict[ModelId, tuple[Any, str]]
    base_deps: dict[ModelId, list[ModelId]]
    base_reads: dict[ModelId, set[ModelId]]
    refresh_deps: dict[ModelId, list[ModelId]]
    refresh_reads: dict[ModelId, set[ModelId]]
    dependencies: dict[ModelId, set[ModelId]]
    order: list[ModelId]


@dataclass(frozen=True)
class GeneratedArtifacts:
    catalog_path: Path
    catalog_module: str
    query_paths: dict[ModelId, Path]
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


def _parse_incremental_headers(contents: str) -> IncrementalConfig | None:
    fields: dict[str, str] = {}
    for line in contents.splitlines():
        stripped = line.strip()
        if not stripped:
            continue
        if not stripped.startswith("--"):
            break
        name, _, value = stripped[2:].partition(":")
        name = name.strip()
        if name in ("incremental", "incremental_keys"):
            if name in fields:
                raise ValueError(f"duplicate {name} header")
            fields[name] = value.strip()
    if not fields:
        return None

    payload: dict[str, object] = {"strategy": fields.get("incremental")}
    if "incremental_keys" in fields:
        try:
            payload["keys"] = yaml.safe_load(fields["incremental_keys"])
        except yaml.YAMLError as error:
            raise ValueError("expected incremental_keys: [column, ...]") from error
    try:
        return IncrementalConfig.model_validate(payload)
    except ValidationError as error:
        raise ValueError(validation_message(error)) from None


def _discover_resources(
    config: ProjectConfig,
    kind: str,
    patterns: Iterable[str],
    suffix: str,
    incremental_out: dict[ModelId, Resource] | None = None,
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

        model = parse_model_header(contents, relative)
        assert model is not None
        module = "" if kind == "query" else module_for_path(config.root, path)
        incremental = None
        if kind == "query":
            try:
                incremental = _parse_incremental_headers(contents)
            except ValueError as error:
                raise ProjectError(f"{relative}: {error}") from None

        role = "incremental" if incremental is not None else kind
        target = incremental_out if (incremental is not None and incremental_out is not None) else resources
        resource = Resource(role, model, path.resolve(), relative, contents, sha256_bytes(raw), module, incremental)
        if model in target:
            raise ProjectError(
                f"duplicate {role} for {model}: {target[model].relative_path} and {relative}"
            )
        target[model] = resource
    return resources


def discover_workspace(config: ProjectConfig) -> Workspace:
    """Discover and cross-validate catalog, SQL queries, specs, and proofs."""
    try:
        catalog_files, catalog = load_project_catalog(config)
    except CatalogError as error:
        raise ProjectError(str(error)) from None
    models = {ModelId(*entry.key): entry for entry in catalog.models}

    incremental_queries: dict[ModelId, Resource] = {}
    queries = _discover_resources(config, "query", config.paths.queries, ".sql", incremental_queries)
    specs = _discover_resources(config, "spec", config.paths.specs, ".lean")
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

    undeclared = set(queries) - set(models)
    if undeclared:
        model = min(undeclared)
        raise ProjectError(f"{queries[model].relative_path}: model {model} is missing catalog metadata")

    missing_sql = set(models) - set(queries)
    if missing_sql:
        raise ProjectError(f"catalog model {min(missing_sql)} has no SQL query")

    for kind, group in (("spec", specs), ("proof", proofs)):
        orphan = set(group) - set(models)
        if orphan:
            model = min(orphan)
            raise ProjectError(f"{group[model].relative_path}: {kind} references unknown model {model}")

    for model, declaration in models.items():
        if declaration.materialized is Materialization.INCREMENTAL and model not in incremental_queries:
            raise ProjectError(f"{model}: incremental materialization requires a refresh query")
        contract = declaration.change_contract
        if contract is not None and contract.kind != "arbitrary" and model not in incremental_queries:
            raise ProjectError(f"{model}: produces_change requires a refresh query")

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


def _bind_resource(
    workspace: Workspace,
    resource: Resource,
    *,
    previous: CatalogEntry | None = None,
    sql_bindings: SqlBindings | None = None,
):
    declaration = workspace.models[resource.model]
    try:
        parsed = parse_sql_text(resource.contents, Path(resource.relative_path))
        tree = bind_query(
            parsed,
            workspace.catalog,
            parameters=declaration.parameters,
            previous=previous,
            sql_bindings=sql_bindings,
        )
    except TranslationError as error:
        raise ProjectError(str(error)) from None
    if tree.columns != declaration.columns:
        raise ProjectError(_output_mismatch(resource, declaration.columns, tree.columns))
    return parsed, tree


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
    """Bind all SQL queries against the catalog and construct the model DAG."""
    bound_queries: dict[ModelId, Any] = {}
    base_deps: dict[ModelId, list[ModelId]] = {}
    base_reads: dict[ModelId, set[ModelId]] = {}

    for model, resource in sorted(workspace.queries.items()):
        sql_bindings = SqlBindings()
        _, tree = _bind_resource(workspace, resource, sql_bindings=sql_bindings)
        bound_queries[model] = tree
        base_deps[model] = sorted(ModelId(entry.schema, entry.name) for entry in relation_inputs(tree))
        base_reads[model] = {ModelId(*entry.key) for _, entry in sql_bindings.relations}

    bound_incrementals: dict[ModelId, tuple[Any, str]] = {}
    refresh_deps: dict[ModelId, list[ModelId]] = {}
    refresh_reads: dict[ModelId, set[ModelId]] = {}
    dependencies: dict[ModelId, set[ModelId]] = {
        model: set(upstream) for model, upstream in base_reads.items()
    }

    for model, resource in sorted(workspace.incremental_queries.items()):
        target = workspace.models[model]
        if target.materialized not in {Materialization.TABLE, Materialization.INCREMENTAL}:
            raise ProjectError(f"{model}: incremental SQL requires a table model")
        sql_bindings = SqlBindings()
        _, tree = _bind_resource(workspace, resource, previous=target, sql_bindings=sql_bindings)
        assert resource.incremental is not None
        try:
            strategy = resource.incremental.lean_strategy(target.columns)
        except ValueError as error:
            raise ProjectError(f"{resource.relative_path}: {error}") from None
        bound_incrementals[model] = (tree, strategy)
        refresh_deps[model] = sorted(
            ModelId(entry.schema, entry.name) for entry in relation_inputs(tree)
        )
        refresh_reads[model] = {ModelId(*entry.key) for _, entry in sql_bindings.relations}
        dependencies[model].update(refresh_reads[model])

    order = topological_sort(sorted(workspace.queries), dependencies)
    return BoundProject(
        bound_queries=bound_queries,
        bound_incrementals=bound_incrementals,
        base_deps=base_deps,
        base_reads=base_reads,
        refresh_deps=refresh_deps,
        refresh_reads=refresh_reads,
        dependencies=dependencies,
        order=order,
    )


def _generated_header(model: ModelId | None) -> str:
    association = f"-- model: {model}\n" if model else ""
    return association + "-- generated: do not edit\n\n"


def _quantify(binders: Sequence[str], proposition: str) -> str:
    return "∀ " + "\n    ".join(binders) + ",\n  " + proposition if binders else proposition


def _params_type(workspace: Workspace, model: ModelId, catalog_module: str) -> str | None:
    if workspace.models[model].parameters:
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


def emit_catalog_file(workspace: Workspace) -> tuple[Path, str]:
    artifact_dir = workspace.config.artifact_dir
    ensure_ignored_directory(artifact_dir)
    catalog_path = artifact_dir / "Catalog.lean"
    catalog_module = module_for_path(artifact_dir, catalog_path)
    source = _generated_header(None) + emit_catalog_lean(workspace.catalog, module=catalog_module)
    _write_if_changed(catalog_path, source)
    return catalog_path, catalog_module


def emit_lean(workspace: Workspace, bound: BoundProject) -> GeneratedArtifacts:
    """Emit Catalog.lean, Queries/*.lean, and Goals/*.lean into the artifact directory."""
    artifact_dir = workspace.config.artifact_dir
    catalog_path, catalog_module = emit_catalog_file(workspace)
    input_names = {model: f"input{i}" for i, model in enumerate(sorted(workspace.models))}
    positions = {model: i for i, model in enumerate(bound.order)}

    def upstreams(direct: Iterable[ModelId], graph: Mapping[ModelId, Iterable[ModelId]]) -> list[ModelId]:
        return sorted(upstream_closure(direct, graph), key=positions.__getitem__)

    query_paths: dict[ModelId, Path] = {}
    for model in bound.order:
        query_namespace = namespace_for_model("Queries", model)
        query_path = artifact_dir / "Queries" / model.lean_parts[0] / f"{model.lean_parts[1]}.lean"
        query_paths[model] = query_path
        query_source = _generated_header(model) + bright_emit_lean(
            lower_query(bound.bound_queries[model]),
            workspace.catalog,
            catalog_module=catalog_module,
            namespace=query_namespace,
            model_inputs=_input_binders(bound.base_deps[model], input_names, catalog_module),
            params_type_name=_params_type(workspace, model, catalog_module),
        )
        _write_if_changed(query_path, query_source)

    goal_paths: dict[ModelId, Path] = {}
    for model in bound.order:
        spec = workspace.specs.get(model)
        refresh = workspace.incremental_queries.get(model)
        if spec is None and refresh is None:
            continue
        goal_path = artifact_dir / "Goals" / model.lean_parts[0] / f"{model.lean_parts[1]}.lean"
        goal_paths[model] = goal_path
        linked = upstreams(bound.dependencies[model], bound.base_reads)
        refresh_source = ""
        refresh_inputs = bound.refresh_deps.get(model, [])
        if refresh is not None:
            tree, strategy = bound.bound_incrementals[model]
            refresh_namespace = namespace_for_model("Incremental", model)
            schema = f"{catalog_module}.{namespace_for_model('Models', model)}.OutputSchema"
            refresh_source = bright_emit_lean(
                lower_query(tree),
                workspace.catalog,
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
            workspace,
            model,
            spec.module if spec else None,
            catalog_module,
            bound.base_deps,
            input_names,
            linked=linked,
            full_upstreams=upstreams(bound.base_deps[model], bound.base_deps),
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
    _prune_stale_lean(artifact_dir / "Goals", set(goal_paths.values()))

    return GeneratedArtifacts(
        catalog_path=catalog_path,
        catalog_module=catalog_module,
        query_paths=query_paths,
        goal_paths=goal_paths,
    )


def _goal_source(
    workspace: Workspace,
    model: ModelId,
    spec_module: str | None,
    catalog_module: str,
    base_dependencies: Mapping[ModelId, Sequence[ModelId]],
    input_names: Mapping[ModelId, str],
    *,
    linked: Sequence[ModelId],
    full_upstreams: Sequence[ModelId],
    refresh_source: str,
    refresh_dependencies: Sequence[ModelId],
    incremental_upstreams: Sequence[ModelId],
) -> str:
    query_namespace = namespace_for_model("Queries", model)
    namespace = namespace_for_model("Goals", model)
    imports = [query_namespace, *(namespace_for_model("Queries", dep) for dep in linked)]
    if spec_module is not None:
        imports.append(spec_module)
    source = _generated_header(model) + "".join(f"import {module}\n" for module in imports)
    source += refresh_source + f"\nnamespace {namespace}\n\nopen FlameCore\n"

    def call_query(target: ModelId, suffix: str = "", *, params: bool = False) -> str:
        args = ["params"] if params else []
        args.extend(input_names[dep] + suffix for dep in base_dependencies[target])
        query = f"{namespace_for_model('Queries', target)}.query"
        return f"({query} {' '.join(args)})" if args else query

    def row_binders(upstreams: Sequence[ModelId], suffix: str = "") -> list[str]:
        return [
            f"({name}{suffix} : List (Row {schema}))"
            for name, schema in _input_binders(upstreams, input_names, catalog_module).values()
        ]

    def valid_instance(upstreams: Sequence[ModelId], suffix: str = "") -> str:
        valid = f"{catalog_module}.ValidInstance"
        if not upstreams:
            return valid
        conditions = [f"{valid} db"]
        conditions.extend(
            f"{call_query(dep, suffix)}.asRelation db {input_names[dep]}{suffix}"
            for dep in upstreams
        )
        return "(fun db => " + " ∧\n      ".join(conditions) + ")"

    params_type = _params_type(workspace, model, catalog_module)
    goals: list[tuple[str, str]] = []

    def add_goal(name: str, binders: Sequence[str], proposition: str) -> None:
        goals.append((name, _quantify(binders, proposition)))

    if spec_module is not None:
        spec = f"{namespace_for_model('Specs', model)}.spec"
        binders = row_binders(full_upstreams)
        if params_type:
            binders.insert(0, f"(params : {params_type})")
            spec = f"({spec} params)"
        add_goal(
            "FullGoal",
            binders,
            (
                f"{call_query(model, params=bool(params_type))}.SatisfiesUnder\n"
                f"    {query_namespace}.columnNames\n"
                f"    {spec}\n"
                f"    {valid_instance(full_upstreams)}"
            ),
        )

    if refresh_source:
        source_changes = list(scoped_source_parameters(workspace.catalog.sources))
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
                step = f"{catalog_module}.{workspace.models[dep].model_namespace}.changeStep"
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

        target = workspace.models[model]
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


def local_import_hashes(root: Path, path: Path) -> dict[str, str]:
    found: dict[str, str] = {}
    pending = [path]
    seen = {path.resolve()}
    while pending:
        current = pending.pop()
        try:
            contents = current.read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            continue
        for line in contents.splitlines():
            match = re.match(r"^\s*import\s+(.+?)\s*$", line)
            if not match:
                continue
            for module in match.group(1).split():
                imported = root / Path(*module.split(".")).with_suffix(".lean")
                if imported.is_file() and imported.resolve() not in seen:
                    seen.add(imported.resolve())
                    pending.append(imported.resolve())
                    found[relative_posix(root, imported)] = file_hash(imported)
    return found
