"""Lean spec/proof verification, flame.lock generation, and boundary snapshots."""

from __future__ import annotations

import re
import subprocess
import uuid
from collections.abc import Iterable, Sequence
from datetime import datetime, timezone
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, ValidationError

from flame.utils.validation import InputModel, Omittable, validation_message

from .catalog import Catalog, CatalogEntry
from .catalog_emit import fingerprint, table_ids
from .config import (
    ModelId,
    ProjectError,
    hash_json,
    module_for_path,
    namespace_for_model,
    parse_model_id,
)
from .translate import (
    BoundProject,
    Resource,
    Workspace,
    bind_workspace,
    emit_lean,
    local_import_hashes,
    select_models,
    upstream_closure,
)

ProofStatus = Literal["verified", "missing", "invalid", "skipped"]
ACCEPTED_PROOF_STATUSES = {"verified", "skipped"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


class ModelLockEntry(BaseModel):
    query_file: str
    query_hash: str
    incremental_file: str | None = None
    incremental_hash: str | None = None
    spec_file: str | None = None
    spec_hash: str | None = None
    proof_file: str | None = None
    proof_hash: str | None = None
    status: ProofStatus
    diagnostic: str | None = None


class FlameLock(BaseModel):
    project: str
    generated_at: str
    config_hash: str
    sources_fingerprint: str
    model_order: list[str]
    models: dict[str, ModelLockEntry]


class BoundaryModelEntry(InputModel):
    schema_fingerprint: Omittable[str] = None
    spec_hash: str | None = None


class BoundarySnapshot(InputModel):
    sources_fingerprint: Omittable[str] = None
    models: dict[str, BoundaryModelEntry] = Field(default_factory=dict)


def sources_fingerprint(catalog: Catalog) -> str:
    tables = sorted(catalog.sources, key=lambda entry: entry.key)
    return "sha256:" + fingerprint(tables, table_ids(tables))


def model_schema_fingerprint(entry: CatalogEntry) -> str:
    return hash_json({
        "schema": entry.schema,
        "name": entry.name,
        "role": entry.role if isinstance(entry.role, str) else entry.role.value,
        "columns": [
            [col.name, col.type.dtype.value, col.type.nullable]
            for col in entry.columns
        ],
        "parameters": [
            [param.name, param.type.dtype.value, param.type.nullable]
            for param in entry.parameters
        ],
    })


def spec_fingerprint(root: Path, spec: Resource) -> str:
    return hash_json({"files": {spec.relative_path: spec.checksum, **local_import_hashes(root, spec.path)}})


def create_boundary(
    workspace: Workspace,
    selected: Sequence[str] = (),
) -> BoundarySnapshot:
    if selected:
        target_models = sorted(select_models(workspace, selected))
    elif workspace.config.boundary_models is not None:
        for model in workspace.config.boundary_models:
            if model not in workspace.models:
                raise ProjectError(f"unknown boundary model {model}")
        target_models = sorted(workspace.config.boundary_models)
    else:
        target_models = sorted(workspace.specs)

    models_map: dict[str, BoundaryModelEntry] = {}
    for model in target_models:
        spec = workspace.specs.get(model)
        models_map[str(model)] = BoundaryModelEntry(
            schema_fingerprint=model_schema_fingerprint(workspace.models[model]),
            spec_hash=spec_fingerprint(workspace.config.root, spec) if spec is not None else None,
        )

    return BoundarySnapshot(
        sources_fingerprint=(
            sources_fingerprint(workspace.catalog) if workspace.config.boundary.sources else None
        ),
        models=models_map,
    )


def check_boundary(workspace: Workspace, boundary_path: Path) -> None:
    try:
        expected = BoundarySnapshot.model_validate_json(boundary_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeError) as error:
        raise ProjectError(f"{boundary_path}: {error}") from None
    except ValidationError as error:
        raise ProjectError(f"{boundary_path}: {validation_message(error)}") from None

    failures: list[str] = []
    if (
        expected.sources_fingerprint is not None
        and sources_fingerprint(workspace.catalog) != expected.sources_fingerprint
    ):
        failures.append("sources fingerprint does not match locked boundary")

    for name, entry in expected.models.items():
        model = parse_model_id(name, boundary_path)
        if model not in workspace.models:
            failures.append(f"locked model {name} is missing")
            continue
        if (
            entry.schema_fingerprint is not None
            and model_schema_fingerprint(workspace.models[model]) != entry.schema_fingerprint
        ):
            failures.append(f"locked model {name}: schema changed")
        if "spec_hash" in entry.model_fields_set:
            spec = workspace.specs.get(model)
            current_spec = (
                spec_fingerprint(workspace.config.root, spec) if spec is not None else None
            )
            if current_spec != entry.spec_hash:
                failures.append(f"locked model {name}: spec changed")

    if failures:
        raise ProjectError(
            "boundary check failed:\n" + "\n".join(f"  - {item}" for item in failures)
        )


def _build_modules(workspace: Workspace, modules: Iterable[str]) -> subprocess.CompletedProcess[str]:
    command = [workspace.config.lake_bin, "build", *(f"+{module}" for module in modules)]
    return subprocess.run(
        command,
        cwd=workspace.config.root,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )


def _check_module(workspace: Workspace, module: str) -> None:
    run = _build_modules(workspace, [module])
    if run.returncode:
        raise ProjectError(run.stdout.rstrip() or f"failed to build {module}")


def _audit_proof(workspace: Workspace, model: ModelId, proof: Resource, built_modules: bool) -> None:
    if not built_modules:
        _check_module(workspace, proof.module)
    proof_namespace = namespace_for_model("Proofs", model)
    goal_namespace = namespace_for_model("Goals", model)
    audit = (
        f"import {proof.module}\n\n"
        f"#check ({proof_namespace}.correct : {goal_namespace}.Goal)\n"
        f"#print axioms {proof_namespace}.correct\n"
    )
    audit_path = workspace.config.artifact_dir / f".proof-audit-{uuid.uuid4().hex}.lean"
    try:
        audit_path.write_text(audit, encoding="utf-8", newline="\n")
        command = [workspace.config.lake_bin, "env", "lean", str(audit_path)]
        run = subprocess.run(
            command,
            cwd=workspace.config.root,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        if run.returncode:
            raise ProjectError(run.stdout.rstrip() or f"failed to audit proof for {model}")
        match = re.search(r"depends on axioms:\s*\[([^]]*)\]", run.stdout)
        if match:
            axioms = {item.strip() for item in match.group(1).split(",") if item.strip()}
            rejected = sorted(axioms - ALLOWED_AXIOMS)
            if rejected:
                raise ProjectError(
                    f"{proof.relative_path}: proof uses unapproved axioms: {', '.join(rejected)}"
                )
    finally:
        audit_path.unlink(missing_ok=True)


def verify_project(
    workspace: Workspace,
    *,
    selected: Iterable[str] = (),
    require_proofs: bool = False,
    fail_on_error: bool = True,
    boundary_path: Path | None = None,
) -> tuple[BoundProject, FlameLock]:
    """Bind SQL, emit Lean, compile specs and proofs, and write flame.lock."""
    if boundary_path is not None:
        check_boundary(workspace, boundary_path)

    selected_models = select_models(workspace, selected)
    bound = bind_workspace(workspace)
    artifacts = emit_lean(workspace, bound)
    required_models = upstream_closure(selected_models, bound.dependencies)

    artifact_dir = workspace.config.artifact_dir
    check_paths = {m: artifacts.goal_paths.get(m, artifacts.query_paths[m]) for m in sorted(required_models)}

    # Build specs, goals/queries, and proofs in one Lake invocation.
    modules: list[str] = []
    for model in sorted(required_models):
        if model in workspace.specs:
            modules.append(workspace.specs[model].module)
        modules.append(module_for_path(artifact_dir, check_paths[model]))
        if model in artifacts.goal_paths and model in workspace.proofs:
            modules.append(workspace.proofs[model].module)

    built_modules = True
    if modules:
        built_modules = _build_modules(workspace, dict.fromkeys(modules)).returncode == 0

    failures: list[str] = []
    spec_errors: dict[ModelId, str] = {}
    if not built_modules:
        # Compile specs first so spec errors are reported clearly before goal/proof errors.
        for model in sorted(required_models):
            spec = workspace.specs.get(model)
            if spec is not None:
                try:
                    _check_module(workspace, spec.module)
                except ProjectError as error:
                    spec_errors[model] = str(error)
                    failures.append(str(error))

        for model, path in check_paths.items():
            if model in spec_errors:
                continue
            try:
                _check_module(workspace, module_for_path(artifact_dir, path))
            except ProjectError as error:
                spec_errors[model] = str(error)
                failures.append(str(error))

    positions = {model: i for i, model in enumerate(bound.order)}
    lock_models: dict[str, ModelLockEntry] = {}
    statuses: dict[ModelId, ProofStatus] = {}

    for model in bound.order:
        query = workspace.queries[model]
        incremental = workspace.incremental_queries.get(model)
        spec = workspace.specs.get(model)
        proof = workspace.proofs.get(model)
        diagnostic: str | None = None

        if model in spec_errors:
            status: ProofStatus = "invalid"
            diagnostic = spec_errors[model]
        elif model not in artifacts.goal_paths:
            status = "skipped"
        else:
            upstream_models = sorted(
                upstream_closure(bound.dependencies[model], bound.dependencies),
                key=positions.__getitem__,
            )
            blocked = [str(dep) for dep in upstream_models if statuses[dep] not in ACCEPTED_PROOF_STATUSES]
            if proof is None:
                status = "missing"
                if require_proofs and model in required_models:
                    failures.append(f"{model}: proof is missing")
            elif model in required_models:
                try:
                    _audit_proof(workspace, model, proof, built_modules)
                except ProjectError as error:
                    status = "invalid"
                    diagnostic = str(error)
                    failures.append(diagnostic)
                else:
                    status = "verified"
            else:
                status = "missing"

            if blocked and status != "invalid":
                status = "invalid"
                diagnostic = "Unverified dependencies: " + ", ".join(blocked)
                if require_proofs and model in required_models:
                    failures.append(f"{model}: {diagnostic}")

        statuses[model] = status
        lock_models[str(model)] = ModelLockEntry(
            query_file=query.relative_path,
            query_hash=query.checksum,
            incremental_file=incremental.relative_path if incremental else None,
            incremental_hash=incremental.checksum if incremental else None,
            spec_file=spec.relative_path if spec else None,
            spec_hash=spec_fingerprint(workspace.config.root, spec) if spec else None,
            proof_file=proof.relative_path if proof else None,
            proof_hash=proof.checksum if proof else None,
            status=status,
            diagnostic=diagnostic,
        )

    lock = FlameLock(
        project=workspace.config.name,
        generated_at=datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        config_hash=workspace.config.checksum,
        sources_fingerprint=sources_fingerprint(workspace.catalog),
        model_order=[str(model) for model in bound.order],
        models=dict(sorted(lock_models.items())),
    )

    lock_file = workspace.config.lock_file
    lock_file.parent.mkdir(parents=True, exist_ok=True)
    lock_file.write_text(
        lock.model_dump_json(indent=2, exclude_none=True) + "\n",
        encoding="utf-8",
        newline="\n",
    )

    if fail_on_error and failures:
        raise ProjectError("\n".join(dict.fromkeys(failures)))
    return bound, lock
