import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from pglast import parse_sql
from support import workspace, write

from flame.build import package_status, render_model_sql
from flame.config import ProjectError, sha256_bytes
from flame.package import (
    FlamePackage,
    ModelResource,
    PackageColumn,
    PackageError,
    PackageFile,
    PackageIncremental,
    PackageManifest,
    PackageProvenance,
    QueryResource,
    write_package,
)
from flame.verify import model_schema_fingerprint, sources_fingerprint, spec_fingerprint


def _dummy_manifest(rel_path: str, sql: str) -> PackageManifest:
    digest = sha256_bytes(sql.encode("utf-8"))
    return PackageManifest(
        project="warehouse",
        sources_fingerprint="sha256:0000",
        order=["analytics.report"],
        resources={
            "analytics.report": QueryResource(
                provenance=PackageProvenance(
                    schema_fingerprint="sha256:1111",
                    proof_status="verified",
                    query_hash=digest,
                ),
                query=PackageFile(path=rel_path, sha256=digest),
            )
        },
    )


class BuildPackageTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.artifact = self.root / ".flame"
        self.artifact.mkdir()
        self.output = self.root / "target" / "warehouse.flm"

    def test_failed_publish_preserves_previous_package(self):
        old_path = "queries/analytics/report.sql"
        old_sql = "SELECT 0\n"
        pkg_path = write_package(
            self.artifact,
            self.output,
            _dummy_manifest(old_path, old_sql),
            {old_path: old_sql},
        )
        previous_bytes = pkg_path.read_bytes()

        new_sql = "SELECT 1\n"
        with (
            patch("flame.package.os.replace", side_effect=OSError("interrupted publication")),
            self.assertRaisesRegex(OSError, "interrupted publication"),
        ):
            write_package(
                self.artifact,
                self.output,
                _dummy_manifest(old_path, new_sql),
                {old_path: new_sql},
            )

        self.assertEqual(pkg_path.read_bytes(), previous_bytes)
        loaded = FlamePackage.open(pkg_path)
        self.assertEqual(loaded.query_sql("analytics.report"), old_sql)

        write_package(
            self.artifact,
            self.output,
            _dummy_manifest(old_path, new_sql),
            {old_path: new_sql},
        )
        self.assertEqual(FlamePackage.open(pkg_path).query_sql("analytics.report"), new_sql)

    def test_package_rejects_tampered_or_extra_entries(self):
        rel_path = "queries/analytics/report.sql"
        sql = "SELECT 1\n"
        pkg_path = write_package(
            self.artifact,
            self.output,
            _dummy_manifest(rel_path, sql),
            {rel_path: sql},
        )

        tampered = self.root / "tampered.flm"
        with zipfile.ZipFile(pkg_path, "r") as src, zipfile.ZipFile(tampered, "w") as dst:
            for item in src.infolist():
                data = b"SELECT 999\n" if item.filename == rel_path else src.read(item.filename)
                dst.writestr(item, data)
        with self.assertRaisesRegex(PackageError, "digest mismatch"):
            FlamePackage.open(tampered)

        extra = self.root / "extra.flm"
        with zipfile.ZipFile(pkg_path, "r") as src, zipfile.ZipFile(extra, "w") as dst:
            for item in src.infolist():
                dst.writestr(item, src.read(item.filename))
            dst.writestr("queries/analytics/sneaky.sql", b"SELECT 42\n")
        with self.assertRaisesRegex(PackageError, "unexpected unreferenced"):
            FlamePackage.open(extra)

    def test_package_status_detects_clean_stale_and_unbuilt(self):
        write(self.root, "flame.toml", 'name = "warehouse"\n')
        write(
            self.root,
            "catalog.yaml",
            """
sources:
  - name: raw
    tables:
      - name: events
        columns: &fields [{name: id, data_type: int4, nullable: false}]
models:
  - {schema: analytics, name: base, columns: *fields}
queries:
  - {schema: analytics, name: report, columns: *fields}
""",
        )
        write(
            self.root,
            "queries/base.sql",
            "/* ---\nmodel: analytics.base\nmaterialized: table\n--- */\nSELECT id FROM raw.events\n",
        )
        write(self.root, "queries/report.sql", "/* --- model: analytics.report --- */\nSELECT id FROM analytics.base\n")
        write(self.root, "specs/base.sql", "/* --- model: analytics.base --- */\nSELECT id FROM raw.events\n")
        write(self.root, "specs/report.sql", "/* --- model: analytics.report --- */\nSELECT id FROM raw.events\n")

        project = workspace(self.root)
        with self.assertRaisesRegex(ProjectError, "package not found"):
            package_status(project)

        base_sql = (self.root / "queries/base.sql").read_text(encoding="utf-8")
        report_sql = (self.root / "queries/report.sql").read_text(encoding="utf-8")
        base_id = next(m for m in project.models if str(m) == "analytics.base")
        report_id = next(m for m in project.models if str(m) == "analytics.report")

        manifest = PackageManifest(
            project="warehouse",
            sources_fingerprint=sources_fingerprint(project.catalog),
            order=["analytics.base", "analytics.report"],
            resources={
                "analytics.base": ModelResource(
                    materialized="table",
                    provenance=PackageProvenance(
                        schema_fingerprint=model_schema_fingerprint(project.models[base_id]),
                        proof_status="verified",
                        query_hash=project.queries[base_id].checksum,
                        spec_hash=spec_fingerprint(project, base_id),
                    ),
                    full=PackageFile(
                        path="models/analytics/base/full.sql",
                        sha256=sha256_bytes(base_sql.encode("utf-8")),
                    ),
                ),
                "analytics.report": QueryResource(
                    model_inputs=["analytics.base"],
                    provenance=PackageProvenance(
                        schema_fingerprint=model_schema_fingerprint(project.models[report_id]),
                        proof_status="verified",
                        query_hash=project.queries[report_id].checksum,
                        spec_hash=spec_fingerprint(project, report_id),
                    ),
                    query=PackageFile(
                        path="queries/analytics/report.sql",
                        sha256=sha256_bytes(report_sql.encode("utf-8")),
                    ),
                ),
            },
        )
        write_package(
            self.artifact,
            self.output,
            manifest,
            {
                "models/analytics/base/full.sql": base_sql,
                "queries/analytics/report.sql": report_sql,
            },
        )

        clean = {item.name: item.format_line() for item in package_status(workspace(self.root))}
        self.assertEqual(
            clean,
            {
                "analytics.base": "analytics.base: verified",
                "analytics.report": "analytics.report: verified",
            },
        )

        # Edit upstream SQL -> both upstream and downstream report as stale.
        write(
            self.root,
            "queries/base.sql",
            "/* ---\nmodel: analytics.base\nmaterialized: table\n--- */\nSELECT id + 1 AS id FROM raw.events\n",
        )
        stale = {item.name: item.format_line() for item in package_status(workspace(self.root))}
        self.assertEqual(stale["analytics.base"], "analytics.base: verified (stale: query changed)")
        self.assertEqual(stale["analytics.report"], "analytics.report: verified (stale: upstream changed)")

    def test_postgresql_rendered_sql_shapes(self):
        select = "SELECT 1 AS id, NULL::int4 AS total"
        cols = [
            PackageColumn(name="id", data_type="int4", nullable=False),
            PackageColumn(name="total", data_type="int4", nullable=True),
        ]

        cases = [
            ("view", "view", None, (), "full", ["ViewStmt"]),
            (
                "table_full",
                "table",
                None,
                (),
                "full",
                ["CreateStmt", "LockStmt", "CreateTableAsStmt", "DeleteStmt", "InsertStmt"],
            ),
            (
                "append",
                "incremental",
                "append",
                (),
                "incremental",
                ["LockStmt", "CreateTableAsStmt", "InsertStmt"],
            ),
            (
                "delete+insert",
                "incremental",
                "delete+insert",
                ("id",),
                "incremental",
                ["LockStmt", "CreateTableAsStmt", "DeleteStmt", "InsertStmt"],
            ),
            (
                "merge",
                "incremental",
                "merge",
                ("id",),
                "incremental",
                ["LockStmt", "CreateTableAsStmt", "MergeStmt"],
            ),
        ]
        for label, materialized, strategy, keys, action, expected_stmts in cases:
            with self.subTest(action=label):
                sql = render_model_sql(
                    "analytics.orders",
                    materialized,
                    cols,
                    action,
                    select,
                    strategy=strategy,
                    keys=keys,
                )
                actual = [type(stmt.stmt).__name__ for stmt in parse_sql(sql)]
                self.assertEqual(actual, expected_stmts)
