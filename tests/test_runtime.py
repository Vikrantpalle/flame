import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from click.testing import CliRunner

from flame.cli import cli
from flame.config import sha256_bytes
from flame.package import (
    FlamePackage,
    ModelResource,
    PackageColumn,
    PackageFile,
    PackageManifest,
    PackageProvenance,
    PackageSource,
    write_package,
)
from flame.runtime.cli import _normalize_selector
from flame.runtime.executor import _execute_script, execute_model


def _make_sample_package(root: Path, *, proof_status: str = "verified") -> Path:
    sql = 'CREATE OR REPLACE VIEW "analytics"."v" ("id") AS\nSELECT 1 AS id\n;\n'
    digest = sha256_bytes(sql.encode("utf-8"))
    manifest = PackageManifest(
        project="demo",
        sources_fingerprint="sha256:abcd",
        sources={
            "raw.events": PackageSource(
                schema="raw",
                name="events",
                columns=[PackageColumn(name="id", data_type="int4", nullable=False)],
                primary_key=["id"],
            )
        },
        order=["analytics.v"],
        resources={
            "analytics.v": ModelResource(
                materialized="view",
                columns=[PackageColumn(name="id", data_type="int4", nullable=False)],
                source_inputs=["raw.events"],
                provenance=PackageProvenance(
                    schema_fingerprint="sha256:ef01",
                    proof_status=proof_status,
                    proof_hash="sha256:9999" if proof_status == "verified" else None,
                    query_hash=digest,
                ),
                full=PackageFile(path="models/analytics/v/full.sql", sha256=digest),
            )
        },
    )
    return write_package(
        root / ".flame",
        root / "demo.flm",
        manifest,
        {"models/analytics/v/full.sql": sql},
    )


class _FakeCursor:
    def __init__(self, rowcounts: list[int]) -> None:
        self._rowcounts = rowcounts
        self._index = 0
        self.executed: list[str] = []

    @property
    def rowcount(self) -> int:
        return self._rowcounts[self._index]

    def execute(self, sql: str) -> None:
        self.executed.append(sql)
        self._index = 0

    def nextset(self) -> bool:
        if self._index + 1 < len(self._rowcounts):
            self._index += 1
            return True
        return False


class RuntimeTests(unittest.TestCase):
    def test_normalize_selector_translates_schema_dot_model(self):
        self.assertEqual(_normalize_selector("analytics.mart"), "analytics/mart")
        self.assertEqual(_normalize_selector("+analytics.mart+"), "+analytics/mart+")
        self.assertEqual(_normalize_selector("1+analytics.mart"), "1+analytics/mart")
        self.assertEqual(_normalize_selector("analytics.*"), "analytics/*")
        self.assertEqual(_normalize_selector("group:analytics"), "group:analytics")
        self.assertEqual(
            _normalize_selector("group:analytics and not analytics.scratch"),
            "group:analytics and not analytics/scratch",
        )

    def test_execute_script_returns_final_write_rowcount(self):
        cur = _FakeCursor([-1, 10, 4, 10])
        self.assertEqual(_execute_script(cur, "LOCK; CTAS; DELETE; INSERT;"), 10)
        self.assertEqual(_execute_script(_FakeCursor([-1]), "CREATE VIEW;"), 0)

    def test_flame_run_rejects_when_runtime_deps_missing(self):
        with tempfile.TemporaryDirectory() as directory:
            pkg_path = _make_sample_package(Path(directory))
            runner = CliRunner()
            with patch("flame.runtime.cli.importlib.util.find_spec", return_value=None):
                result = runner.invoke(cli, ["run", "inspect", str(pkg_path)])
            self.assertNotEqual(result.exit_code, 0)
            self.assertIsInstance(result.exception, RuntimeError)
            self.assertIn("flame[runtime]", str(result.exception))

    def test_flame_run_inspect_when_runtime_deps_present(self):
        with tempfile.TemporaryDirectory() as directory:
            pkg_path = _make_sample_package(Path(directory))
            runner = CliRunner()
            with patch("flame.runtime.cli.importlib.util.find_spec", return_value=object()):
                result = runner.invoke(cli, ["run", "inspect", str(pkg_path)])
            self.assertEqual(result.exit_code, 0, result.output)
            self.assertIn("Project:  demo (postgresql)", result.output)
            self.assertIn("raw.events pk=[id]", result.output)
            self.assertIn("analytics.v [view] proof=verified", result.output)

    def test_execute_model_rejects_unverified_without_force(self):
        with tempfile.TemporaryDirectory() as directory:
            pkg_path = _make_sample_package(Path(directory), proof_status="missing")
            pkg = FlamePackage.open(pkg_path)
            with self.assertRaisesRegex(RuntimeError, "refusing to execute unverified model"):
                execute_model(pkg, "analytics.v", "postgresql:///unused", force=False)
            with (
                patch(
                    "flame.runtime.executor._require_psycopg",
                    side_effect=RuntimeError("reached_db"),
                ),
                self.assertRaisesRegex(RuntimeError, "reached_db"),
            ):
                execute_model(pkg, "analytics.v", "postgresql:///unused", force=True)
