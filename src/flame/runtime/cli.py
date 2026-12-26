"""CLI subcommands (`flame run ...`) for executing and observing verified .flm packages."""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path

import click

from flame.package import FlamePackage, PackageError
from flame.verify import ACCEPTED_PROOF_STATUSES

_PKG_PATH = click.Path(exists=True, dir_okay=False, path_type=Path)
_REQUIRED_RUNTIME_MODULES = ("dagster", "psycopg")
_DOT_KEY_RE = re.compile(r"(?<=[A-Za-z0-9_])\.(?=[A-Za-z0-9_*])")


def _normalize_selector(expr: str) -> str:
    """Translate Flame schema.model selectors to Dagster schema/model syntax."""
    return _DOT_KEY_RE.sub("/", expr)


def _require_runtime() -> None:
    missing = [mod for mod in _REQUIRED_RUNTIME_MODULES if importlib.util.find_spec(mod) is None]
    if missing:
        raise RuntimeError(
            "Flame runtime dependencies are not installed "
            f"(missing: {', '.join(missing)}). Install with: pip install 'flame[runtime]'"
        )


@click.group(
    name="run",
    help="inspect and execute verified .flm packages (requires flame[runtime])",
)
def run_group() -> None:
    _require_runtime()


@run_group.command("inspect", help="verify package integrity and display its contents")
@click.argument("package", type=_PKG_PATH)
def inspect_cmd(package: Path) -> None:
    pkg = FlamePackage.open(package)
    m = pkg.manifest
    click.echo(f"Package:  {pkg.path}")
    click.echo(f"Project:  {m.project} ({m.dialect})")
    click.echo(f"SHA-256:  {pkg.sha256}")
    click.echo(f"Sources:  {len(m.sources)} ({m.sources_fingerprint})")
    for src_id, src in sorted(m.sources.items()):
        pk = f" pk=[{', '.join(src.primary_key)}]" if src.primary_key else ""
        change = f" change={src.change.kind}" if src.change else ""
        click.echo(f"  - {src_id}{pk}{change}")

    click.echo(f"Models:   {len(pkg.models)}")
    for model_id in pkg.models:
        res = m.resources[model_id]
        inc = f" ({res.incremental.strategy})" if res.incremental else ""
        idx_summary = f" indexes={len(res.indexes)}" if res.indexes else ""
        click.echo(
            f"  - {model_id} [{res.materialized}{inc}] "
            f"proof={res.provenance.proof_status}{idx_summary}"
        )
        for idx in res.indexes:
            click.echo(f"      index: {idx.sql}")

    click.echo(f"Queries:  {len(pkg.queries)}")
    for query_id in pkg.queries:
        res = m.resources[query_id]
        params = ", ".join(f"{p.name}:{p.data_type}" for p in res.parameters)
        click.echo(
            f"  - {query_id}({params}) proof={res.provenance.proof_status}"
        )


@run_group.command("exec", help="materialize verified models from a .flm package")
@click.argument("package", type=_PKG_PATH)
@click.option(
    "--database-url",
    envvar="FLAME_DATABASE_URL",
    required=True,
    help="PostgreSQL connection URI (or set FLAME_DATABASE_URL)",
)
@click.option(
    "--select",
    "selected",
    multiple=True,
    metavar="SELECTOR",
    help=(
        "model selector(s) to materialize, supporting +upstream/downstream+, "
        "group:<schema>, and wildcards (defaults to all models in package)"
    ),
)
@click.option("--full", is_flag=True, help="force full build instead of incremental")
@click.option("--force", is_flag=True, help="allow executing models with unverified proofs")
def exec_cmd(
    package: Path,
    database_url: str,
    selected: tuple[str, ...],
    full: bool,
    force: bool,
) -> None:
    import dagster

    from .loader import load_package

    pkg = FlamePackage.open(package)
    if not pkg.models:
        click.echo("Package contains no materialized models to run.")
        return

    defs = load_package(package, database_url=database_url)
    model_keys = {dagster.AssetKey(m.split(".", 1)): m for m in pkg.models}

    if selected:
        asset_graph = defs.resolve_asset_graph()
        selection = dagster.AssetSelection.from_string(
            _normalize_selector(selected[0]), include_sources=True
        )
        for expr in selected[1:]:
            selection = selection | dagster.AssetSelection.from_string(
                _normalize_selector(expr), include_sources=True
            )
        resolved_keys = {k for k in selection.resolve(asset_graph) if k in model_keys}
        if not resolved_keys:
            raise PackageError(f"selection matched no models: {', '.join(selected)}")
    else:
        resolved_keys = set(model_keys)

    target_models = [m for m in pkg.models if dagster.AssetKey(m.split(".", 1)) in resolved_keys]
    if not force:
        unverified = [
            f"{m} ({pkg.manifest.resources[m].provenance.proof_status})"
            for m in target_models
            if pkg.manifest.resources[m].provenance.proof_status not in ACCEPTED_PROOF_STATUSES
        ]
        if unverified:
            raise RuntimeError(
                "refusing to execute unverified model(s): "
                f"{', '.join(unverified)}; pass --force to override"
            )

    job = defs.resolve_implicit_global_asset_job_def().get_subset(asset_selection=resolved_keys)
    op_config = {"full": full, "force": force}
    run_config = {
        "ops": {node.name: {"config": op_config} for node in job.graph.node_defs}
    }

    result = job.execute_in_process(run_config=run_config)
    if not result.success:
        raise RuntimeError("Flame runtime execution failed")

    for event in result.get_asset_materialization_events():
        mat = event.asset_materialization
        if mat is None:
            continue
        asset_name = ".".join(mat.asset_key.path)
        meta = mat.metadata
        action = meta["action"].value if "action" in meta else "?"
        latency = meta["latency_ms"].value if "latency_ms" in meta else 0.0
        rows = meta["rows_affected"].value if "rows_affected" in meta else 0
        click.echo(f"{asset_name}: action={action} latency={latency:.1f}ms rows={rows}")
