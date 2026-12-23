"""Lean spec and proof verification."""

from __future__ import annotations

import re
import subprocess
import uuid
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from .catalog import Catalog, CatalogEntry
from .catalog_emit import fingerprint, table_ids
from .config import (
    ModelId,
    ProjectError,
    hash_json,
    module_for_path,
    namespace_for_model,
)
from .translate import (
    BoundProject,
    Resource,
    Workspace,
    bind_workspace,
    emit_lean,
    referenced_specs,
    select_models,
    upstream_closure,
)

ProofStatus = Literal["verified", "missing", "invalid", "skipped"]
ACCEPTED_PROOF_STATUSES = {"verified", "skipped"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


@dataclass(frozen=True)
class ModelVerification:
    query_hash: str
    schema_fingerprint: str
    incremental_hash: str | None = None
    spec_hash: str | None = None
    proof_hash: str | None = None
    status: ProofStatus = "missing"
    diagnostic: str | None = None


@dataclass(frozen=True)
class VerificationResult:
    bound: BoundProject
    sources_fingerprint: str
    models: dict[str, ModelVerification]


def sources_fingerprint(catalog: Catalog) -> str:
    tables = sorted(catalog.sources, key=lambda entry: entry.key)
    return "sha256:" + fingerprint(tables, table_ids(tables))


def model_schema_fingerprint(entry: CatalogEntry) -> str:
    return hash_json({
        "schema": entry.schema,
        "name": entry.name,
        "role": "query" if entry.is_query else "model",
        "columns": [
            [col.name, col.type.dtype.value, col.type.nullable]
            for col in entry.columns
        ],
        "parameters": [
            [param.name, param.type.dtype.value, param.type.nullable]
            for param in entry.parameters
        ],
    })


def spec_fingerprint(workspace: Workspace, model: ModelId) -> str:
    files = {
        resource.relative_path: resource.checksum
        for resource in referenced_specs(workspace, model)
    }
    return hash_json({"files": files})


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
) -> VerificationResult:
    """Bind SQL, emit Lean, and compile/audit specs and proofs."""
    selected_models = select_models(workspace, selected)
    bound = bind_workspace(workspace)
    artifacts = emit_lean(workspace, bound)
    required_models = upstream_closure(selected_models, bound.dependencies)

    artifact_dir = workspace.config.artifact_dir
    check_paths = {m: artifacts.goal_paths.get(m, artifacts.query_paths[m]) for m in sorted(required_models)}

    # Build goals/queries (which import generated Specs) and proofs in one Lake invocation.
    modules: list[str] = []
    for model in sorted(required_models):
        modules.append(module_for_path(artifact_dir, check_paths[model]))
        if model in artifacts.goal_paths and model in workspace.proofs:
            modules.append(workspace.proofs[model].module)

    built_modules = True
    if modules:
        built_modules = _build_modules(workspace, dict.fromkeys(modules)).returncode == 0

    failures: list[str] = []
    spec_errors: dict[ModelId, str] = {}
    if not built_modules:
        # Compile generated specs first so spec errors are reported clearly before goal/proof errors.
        for model in sorted(required_models):
            spec_path = artifacts.spec_paths.get(model)
            if spec_path is not None:
                try:
                    _check_module(workspace, module_for_path(artifact_dir, spec_path))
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
    results: dict[str, ModelVerification] = {}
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
        results[str(model)] = ModelVerification(
            query_hash=query.checksum,
            schema_fingerprint=model_schema_fingerprint(bound.models[model]),
            incremental_hash=incremental.checksum if incremental else None,
            spec_hash=spec_fingerprint(workspace, model) if spec else None,
            proof_hash=proof.checksum if proof else None,
            status=status,
            diagnostic=diagnostic,
        )

    if fail_on_error and failures:
        raise ProjectError("\n".join(dict.fromkeys(failures)))
    return VerificationResult(
        bound=bound,
        sources_fingerprint=sources_fingerprint(workspace.catalog),
        models=dict(sorted(results.items())),
    )
