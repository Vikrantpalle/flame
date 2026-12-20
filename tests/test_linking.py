import tempfile
import unittest
from pathlib import Path

from support import FIXTURES, configure_lake, run_flame, write

from flame.package import FlamePackage


class ModelLinkingTests(unittest.TestCase):
    def test_consumer_proof_tracks_transitive_upstream_sql(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)

            configure_lake(root)
            write(root, "flame.toml", 'name = "warehouse"\n')
            write(
                root,
                "catalog.yaml",
                """
sources:
  - name: raw
    tables:
      - name: events
        columns: &fields [{name: id, data_type: int4, nullable: false}]
models:
  - {schema: analytics, name: extracted, columns: *fields}
  - {schema: analytics, name: intermediate, columns: *fields}
  - {schema: analytics, name: mart, columns: *fields}
  - {schema: analytics, name: unrelated, columns: *fields}
""",
            )
            extracted = "-- model: analytics.extracted\n"
            write(
                root, "queries/extracted.sql", extracted + "SELECT id FROM raw.events"
            )
            write(
                root,
                "queries/intermediate.sql",
                "-- model: analytics.intermediate\nSELECT id FROM analytics.extracted",
            )
            write(
                root,
                "queries/mart.sql",
                "-- model: analytics.mart\nSELECT id FROM analytics.intermediate",
            )
            write(
                root,
                "queries/unrelated.sql",
                "-- model: analytics.unrelated\nSELECT 0 AS id",
            )
            write(
                root,
                "specs/Mart.lean",
                (FIXTURES / "mart_spec.lean").read_text(encoding="utf-8"),
            )
            write(
                root,
                "proofs/Mart.lean",
                (FIXTURES / "mart_proof.lean").read_text(encoding="utf-8"),
            )
            result = run_flame(root, "build", "analytics.mart")
            self.assertEqual(result.returncode, 0, result.stderr)
            pkg = FlamePackage.open(root / "target" / "warehouse.flm")
            self.assertEqual(
                pkg.manifest.order,
                [
                    "analytics.extracted",
                    "analytics.intermediate",
                    "analytics.mart",
                ],
            )

            write(
                root,
                "queries/extracted.sql",
                extracted + "SELECT id + 1 AS id FROM raw.events",
            )
            result = run_flame(root, "build", "analytics.mart")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("proofs/Mart.lean", result.stderr)
