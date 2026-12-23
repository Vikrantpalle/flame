import hashlib
import tempfile
import unittest
from pathlib import Path

from support import FIXTURES, configure_lake, run_flame, write

from flame.package import FlamePackage

CATALOG = """\
sources:
  - name: raw
    tables:
      - name: events
        columns: [{name: id, data_type: int4, nullable: false}]
models:
  - schema: analytics
    name: upstream
    columns: &columns [{name: id, data_type: int4, nullable: false}]
queries:
  - schema: analytics
    name: report
    columns: *columns
"""


class VerificationTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        configure_lake(self.root)
        write(self.root, "flame.toml", 'name = "warehouse"\n')
        write(self.root, "catalog.yaml", CATALOG)
        self.query("upstream", "SELECT 1 AS id")
        self.query("report", "SELECT id FROM analytics.upstream")
        for model in ("upstream", "report"):
            write(
                self.root,
                f"specs/{model}.sql",
                f"/* --- model: analytics.{model} --- */\nSELECT 1 AS id\n",
            )

    def query(self, name: str, sql: str) -> Path:
        extra = "\nmaterialized: table" if name == "upstream" else ""
        return write(
            self.root,
            f"queries/{name}.sql",
            f"/* ---\nmodel: analytics.{name}{extra}\n--- */\n{sql}\n",
        )

    def install_proofs(self):
        for model in ("upstream", "report"):
            proof = (FIXTURES / f"{model}_proof.lean").read_text(encoding="utf-8")
            write(self.root, f"proofs/{model.title()}.lean", proof)

    def package_path(self) -> Path:
        return self.root / "target" / "warehouse.flm"

    def flame(self, *args: str, success: bool = True):
        result = run_flame(self.root, *args, "analytics.report")
        self.assertEqual(
            result.returncode, 0 if success else 1, result.stdout + result.stderr
        )
        return result

    def test_cli_builds_package_and_tracks_status(self):
        check = self.flame("check")
        self.assertIn("analytics.report: invalid", check.stdout)
        self.assertFalse(self.package_path().exists())

        missing = self.flame("build", success=False)
        self.assertIn("analytics.upstream: proof is missing", missing.stderr)
        self.assertFalse(self.package_path().exists())

        self.install_proofs()
        build = self.flame("build")
        self.assertIn("analytics.report: verified", build.stdout)
        self.assertTrue(self.package_path().is_file())

        pkg = FlamePackage.open(self.package_path())
        self.assertEqual(
            pkg.manifest.order, ["analytics.upstream", "analytics.report"]
        )
        self.assertEqual(
            {
                name: res.provenance.proof_status
                for name, res in pkg.manifest.resources.items()
            },
            {"analytics.upstream": "verified", "analytics.report": "verified"},
        )
        status = self.flame("status")
        self.assertEqual(status.stdout.strip(), "analytics.report: verified")

        report_sql = pkg.query_sql("analytics.report").encode("utf-8")
        self.assertEqual(report_sql, (self.root / "queries/report.sql").read_bytes())
        self.assertEqual(
            pkg.manifest.resources["analytics.report"].provenance.query_hash,
            f"sha256:{hashlib.sha256(report_sql).hexdigest()}",
        )
        upstream_src = (self.root / "queries/upstream.sql").read_bytes()
        self.assertEqual(
            pkg.manifest.resources["analytics.upstream"].provenance.query_hash,
            f"sha256:{hashlib.sha256(upstream_src).hexdigest()}",
        )
        self.assertIn("SELECT 1 AS id", pkg.model_sql("analytics.upstream", "full"))

        published = self.package_path().read_bytes()
        self.query("upstream", "SELECT 2 AS id")

        stale = self.flame("status")
        self.assertIn("analytics.report: verified (stale: upstream changed)", stale.stdout)

        self.flame("build", success=False)
        self.assertEqual(self.package_path().read_bytes(), published)

        unverified = self.flame("build", "--allow-unverified")
        self.assertIn("analytics.report: invalid", unverified.stdout)
        rebuilt = FlamePackage.open(self.package_path())
        self.assertEqual(
            rebuilt.manifest.resources["analytics.upstream"].provenance.proof_status,
            "invalid",
        )
        self.assertEqual(
            rebuilt.manifest.resources["analytics.report"].provenance.proof_status,
            "invalid",
        )

    def test_proof_audit_rejects_sorry_and_custom_axioms(self):
        self.install_proofs()
        for declaration, axiom in (
            ("theorem correct : Goals.Analytics.Report.Goal := by sorry", "sorryAx"),
            (
                "axiom correct : Goals.Analytics.Report.Goal",
                "Proofs.Analytics.Report.correct",
            ),
        ):
            with self.subTest(axiom=axiom):
                write(
                    self.root,
                    "proofs/Report.lean",
                    f"""\
-- model: analytics.report
import Goals.Analytics.Report
namespace Proofs.Analytics.Report
{declaration}
end Proofs.Analytics.Report
""",
                )
                result = self.flame("build", success=False)
                self.assertIn(f"proof uses unapproved axioms: {axiom}", result.stderr)
