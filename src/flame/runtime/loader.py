"""Dagster asset loader for .flm build packages."""

from __future__ import annotations

import os
from collections.abc import Callable, Sequence
from pathlib import Path
from typing import Any

try:
    import dagster
except ImportError as error:
    raise RuntimeError(
        "The Flame runtime requires Dagster: install 'flame[runtime]'."
    ) from error

from flame.package import FlamePackage, ModelResource

from .executor import execute_model


class FlameRunConfig(dagster.Config):
    full: bool = False
    force: bool = False


def _asset_key(relation_id: str) -> dagster.AssetKey:
    schema, name = relation_id.split(".", 1)
    return dagster.AssetKey([schema, name])


def load_package(
    package_path: str | Path,
    *,
    database_url: str | None = None,
    extra_assets: Sequence[Any] = (),
    record_history: bool = True,
) -> dagster.Definitions:
    """Open a verified .flm package and build Dagster Definitions for its models and sources."""
    pkg = FlamePackage.open(package_path)

    def _resolve_db_url() -> str:
        url = database_url or os.environ.get("FLAME_DATABASE_URL")
        if not url:
            raise RuntimeError(
                "Database URL not configured: pass database_url or set FLAME_DATABASE_URL"
            )
        return url

    assets: list[Any] = list(extra_assets)

    extra_keys = {
        key
        for item in extra_assets
        for key in (getattr(item, "keys", None) or ())
    }

    for source_id, source in sorted(pkg.manifest.sources.items()):
        source_key = _asset_key(source_id)
        if source_key not in extra_keys:
            assets.append(
                dagster.AssetSpec(
                    key=source_key,
                    group_name="sources",
                    metadata={
                        "primary_key": source.primary_key,
                        "change_contract": source.change.kind if source.change else "arbitrary",
                    },
                )
            )

    for model_id in pkg.models:
        resource = pkg.manifest.resources[model_id]
        assert isinstance(resource, ModelResource)
        assets.append(
            _make_model_asset(
                pkg=pkg,
                model_id=model_id,
                resource=resource,
                resolve_db_url=_resolve_db_url,
                record_history=record_history,
            )
        )

    return dagster.Definitions(assets=assets)


def _make_model_asset(
    *,
    pkg: FlamePackage,
    model_id: str,
    resource: ModelResource,
    resolve_db_url: Callable[[], str],
    record_history: bool,
) -> dagster.AssetsDefinition:
    dep_ids = set(resource.model_inputs) | set(resource.source_inputs)
    if resource.incremental is not None:
        dep_ids.update(resource.incremental.model_inputs)
        dep_ids.update(resource.incremental.source_inputs)
    dep_ids.discard(model_id)

    deps = [_asset_key(dep_id) for dep_id in sorted(dep_ids)]
    schema, _ = model_id.split(".", 1)

    @dagster.asset(
        key=_asset_key(model_id),
        deps=deps,
        group_name=schema,
        kinds={"postgresql", "flame"},
        metadata={
            "materialized": resource.materialized or "table",
            "proof_status": resource.provenance.proof_status,
            "proof_hash": resource.provenance.proof_hash or "",
            "schema_fingerprint": resource.provenance.schema_fingerprint,
        },
    )
    def _asset(config: FlameRunConfig) -> dagster.MaterializeResult:
        metrics = execute_model(
            pkg,
            model_id,
            resolve_db_url(),
            full=config.full,
            force=config.force,
            record_history=record_history,
        )
        return dagster.MaterializeResult(
            metadata={
                "action": dagster.MetadataValue.text(metrics.action),
                "strategy": dagster.MetadataValue.text(metrics.strategy or "full"),
                "latency_ms": dagster.MetadataValue.float(metrics.latency_ms),
                "rows_affected": dagster.MetadataValue.int(metrics.rows_affected),
                "proof_status": dagster.MetadataValue.text(metrics.proof_status),
                "proof_hash": dagster.MetadataValue.text(metrics.proof_hash or ""),
                "package_sha256": dagster.MetadataValue.text(metrics.package_sha256),
            }
        )

    return _asset
