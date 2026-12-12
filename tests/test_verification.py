import hashlib
import json
import tempfile
import unittest
from pathlib import Path

from support import FIXTURES, configure_lake, run_flame, write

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
        write(self.root, "flame.toml", 'name = "warehouse"\nexport-path = "export"\n')
        write(self.root, "catalog.yaml", CATALOG)
        self.query("upstream", "SELECT 1 AS id")
        self.query("report", "SELECT id FROM analytics.upstream")
        for model in ("upstream", "report"):
            spec = (FIXTURES / f"{model}_spec.lean").read_text(encoding="utf-8")
            write(self.root, f"specs/{model.title()}.lean", spec)

    def query(self, name: str, sql: str) -> Path:
        return write(
            self.root, f"queries/{name}.sql", f"-- model: analytics.{name}\n{sql}\n"
        )

    def install_proofs(self):
        for model in ("upstream", "report"):
            proof = (FIXTURES / f"{model}_proof.lean").read_text(encoding="utf-8")
            write(self.root, f"proofs/{model.title()}.lean", proof)

    def lock(self) -> dict:
        return json.loads((self.root / "flame.lock").read_text(encoding="utf-8"))

    def flame(self, command: str, *, success: bool = True):
        result = run_flame(self.root, command, "analytics.report")
        self.assertEqual(
            result.returncode, 0 if success else 1, result.stdout + result.stderr
        )
        return result

    def test_cli_verifies_and_exports_current_sql(self):
        check = self.flame("check")
        self.assertIn("analytics.report: invalid", check.stdout)
        self.assertEqual(
            self.lock()["models"]["analytics.upstream"]["status"], "missing"
        )
        missing = self.flame("build", success=False)
        self.assertIn("analytics.upstream: proof is missing", missing.stderr)

        self.install_proofs()
        build = self.flame("build")
        self.assertIn("analytics.report: verified", build.stdout)
        lock = self.lock()
        self.assertEqual(
            lock["model_order"], ["analytics.upstream", "analytics.report"]
        )
        self.assertEqual(
            {name: entry["status"] for name, entry in lock["models"].items()},
            {"analytics.upstream": "verified", "analytics.report": "verified"},
        )
        status = self.flame("status")
        self.assertEqual(status.stdout.strip(), "analytics.report: verified")

        manifest = Path(self.flame("export").stdout.strip())
        self.assertEqual(manifest, self.root / "export/manifest.json")
        bundle = json.loads(manifest.read_bytes())
        self.assertEqual(bundle["order"], lock["model_order"])
        for model, action in (("upstream", "full"), ("report", "query")):
            with self.subTest(model=model):
                entry = bundle["resources"][f"analytics.{model}"]["files"][action]
                sql = (manifest.parent / entry["path"]).read_bytes()
                self.assertEqual(sql, (self.root / f"queries/{model}.sql").read_bytes())
                expected = f"sha256:{hashlib.sha256(sql).hexdigest()}"
                self.assertEqual(entry["sha256"], expected)
                self.assertEqual(
                    lock["models"][f"analytics.{model}"]["query_hash"], expected
                )

        published = {
            path.relative_to(manifest.parent): path.read_bytes()
            for path in manifest.parent.rglob("*")
            if path.is_file()
        }
        self.query("upstream", "SELECT 2 AS id")
        self.flame("export", success=False)
        updated = self.lock()["models"]
        self.assertEqual(updated["analytics.upstream"]["status"], "invalid")
        self.assertEqual(updated["analytics.report"]["status"], "invalid")
        self.assertIn(
            "Unverified dependencies: analytics.upstream",
            updated["analytics.report"]["diagnostic"],
        )
        self.assertEqual(
            published,
            {
                path.relative_to(manifest.parent): path.read_bytes()
                for path in manifest.parent.rglob("*")
                if path.is_file()
            },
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
                self.assertEqual(
                    self.lock()["models"]["analytics.report"]["status"], "invalid"
                )
