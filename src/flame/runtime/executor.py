"""PostgreSQL executor for .flm build packages."""

from __future__ import annotations

import time
from dataclasses import dataclass
from typing import Any

from flame.indexes import INDEX_PREFIX
from flame.package import ActionName, FlamePackage, ModelResource, PackageError
from flame.verify import ACCEPTED_PROOF_STATUSES


def _require_psycopg() -> Any:
    try:
        import psycopg
    except ImportError as error:
        raise RuntimeError(
            "PostgreSQL execution requires the Flame runtime extra: "
            "install 'flame[runtime]' (or psycopg)."
        ) from error
    return psycopg


def _quote_ident(name: str) -> str:
    return '"' + name.replace('"', '""') + '"'


@dataclass(frozen=True)
class ExecutionMetrics:
    model_id: str
    action: ActionName
    strategy: str | None
    latency_ms: float
    rows_affected: int
    proof_status: str
    proof_hash: str | None
    schema_fingerprint: str
    package_sha256: str


def _ensure_history_table(cur: Any) -> None:
    cur.execute("CREATE SCHEMA IF NOT EXISTS flame_meta")
    cur.execute(
        """
        CREATE TABLE IF NOT EXISTS flame_meta.run_history (
            id BIGSERIAL PRIMARY KEY,
            executed_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
            project TEXT NOT NULL,
            model_id TEXT NOT NULL,
            action TEXT NOT NULL,
            strategy TEXT,
            latency_ms DOUBLE PRECISION NOT NULL,
            rows_affected BIGINT NOT NULL,
            proof_status TEXT NOT NULL,
            proof_hash TEXT,
            package_sha256 TEXT NOT NULL
        )
        """
    )


def _choose_action(
    cur: Any,
    model_id: str,
    resource: ModelResource,
    *,
    full: bool,
) -> ActionName:
    if resource.materialized == "view" or full or resource.incremental is None:
        return "full"

    schema, name = model_id.split(".", 1)
    cur.execute("SELECT to_regclass(format('%I.%I', %s, %s))", (schema, name))
    exists = cur.fetchone()[0] is not None
    return "incremental" if exists else "full"


def _execute_script(cur: Any, sql: str) -> int:
    """Execute a pre-compiled SQL script and return the final write statement's row count."""
    rows_affected = 0
    cur.execute(sql)
    while True:
        if cur.rowcount is not None and cur.rowcount >= 0:
            rows_affected = cur.rowcount
        if not cur.nextset():
            break
    return rows_affected


def _sync_indexes(
    cur: Any,
    model_id: str,
    resource: ModelResource,
    *,
    action: ActionName,
) -> None:
    """Apply declared indexes, dropping stale Flame-managed indexes on full runs."""
    if resource.materialized == "view":
        return

    schema, name = model_id.split(".", 1)
    desired = {idx.name for idx in resource.indexes}

    if action == "full":
        cur.execute(
            """
            SELECT indexname
            FROM pg_indexes
            WHERE schemaname = %s AND tablename = %s AND indexname LIKE %s
            ORDER BY indexname
            """,
            (schema, name, f"{INDEX_PREFIX}%"),
        )
        for (existing_name,) in cur.fetchall():
            if existing_name not in desired:
                cur.execute(
                    f"DROP INDEX IF EXISTS {_quote_ident(schema)}.{_quote_ident(existing_name)}"
                )

    for idx in resource.indexes:
        cur.execute(idx.sql)


def execute_model(
    pkg: FlamePackage,
    model_id: str,
    database_url: str,
    *,
    full: bool = False,
    force: bool = False,
    record_history: bool = True,
) -> ExecutionMetrics:
    """Execute one model from a FlamePackage and return collected metrics."""
    resource = pkg.manifest.resources.get(model_id)
    if not isinstance(resource, ModelResource):
        raise PackageError(f"{pkg.path}: unknown model {model_id!r}")

    if not force and resource.provenance.proof_status not in ACCEPTED_PROOF_STATUSES:
        raise RuntimeError(
            f"{model_id}: refusing to execute unverified model "
            f"(proof_status={resource.provenance.proof_status!r}); pass --force to override"
        )

    psycopg = _require_psycopg()
    schema, _ = model_id.split(".", 1)

    with psycopg.connect(database_url, autocommit=False) as conn:
        with conn.cursor() as cur:
            if record_history:
                _ensure_history_table(cur)
            cur.execute(f"CREATE SCHEMA IF NOT EXISTS {_quote_ident(schema)}")
            action = _choose_action(cur, model_id, resource, full=full)
            conn.commit()

        sql = pkg.model_sql(model_id, action)

        t_start = time.perf_counter()
        with conn.cursor() as cur:
            if resource.materialized != "view":
                cur.execute("SET TRANSACTION ISOLATION LEVEL READ COMMITTED")
            cur.execute("SET LOCAL application_name = %s", (f"flame:{model_id}",))

            rows_affected = _execute_script(cur, sql)
            _sync_indexes(cur, model_id, resource, action=action)
            latency_ms = (time.perf_counter() - t_start) * 1000.0
            strategy = (
                resource.incremental.strategy
                if action == "incremental" and resource.incremental is not None
                else None
            )

            if record_history:
                cur.execute(
                    """
                    INSERT INTO flame_meta.run_history (
                        project, model_id, action, strategy,
                        latency_ms, rows_affected,
                        proof_status, proof_hash, package_sha256
                    ) VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s)
                    """,
                    (
                        pkg.manifest.project,
                        model_id,
                        action,
                        strategy,
                        latency_ms,
                        rows_affected,
                        resource.provenance.proof_status,
                        resource.provenance.proof_hash,
                        pkg.sha256,
                    ),
                )
        conn.commit()

    return ExecutionMetrics(
        model_id=model_id,
        action=action,
        strategy=strategy,
        latency_ms=round(latency_ms, 3),
        rows_affected=rows_affected,
        proof_status=resource.provenance.proof_status,
        proof_hash=resource.provenance.proof_hash,
        schema_fingerprint=resource.provenance.schema_fingerprint,
        package_sha256=pkg.sha256,
    )
