import json
import tempfile
import unittest
from pathlib import Path

from support import run_flame, workspace, write

from flame.config import ProjectError
from flame.verify import check_boundary, create_boundary


class BoundaryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for folder in ("sources", "marts", "intermediate", "queries", "specs"):
            (self.root / folder).mkdir()
        self.write(
            "flame.toml",
            """
name = "warehouse"

[boundary]
sources = true
models = ["analytics.mart"]
""",
        )
        self.write(
            "sources/catalog.yaml",
            """
sources:
  - name: raw
    tables:
      - name: events
        change: append_only
        columns: &fields [{name: id, data_type: int4, nullable: false}]
""",
        )
        self.write(
            "marts/catalog.yaml",
            """
models:
  - {schema: analytics, name: mart, columns: [{name: id, data_type: int4, nullable: false}]}
""",
        )
        self.write(
            "queries/mart.sql", "-- model: analytics.mart\nSELECT id FROM raw.events"
        )
        self.write(
            "specs/Mart.lean",
            """-- model: analytics.mart
import Catalog
namespace Specs.Analytics.Mart
open FlameCore Catalog Catalog.Models.Analytics.Mart
def spec : ResultSpec catalog OutputSchema :=
  { columnNames, allows := fun db rows => rows.Perm (db .raw_events) }
end Specs.Analytics.Mart
""",
        )

    def write(self, name: str, text: str):
        write(self.root, name, text)

    def test_boundary_distinguishes_omitted_and_null_spec_hashes(self):
        project = workspace(self.root)
        snapshot = self.root / "boundary.json"

        self.write("boundary.json", '{"models":{"analytics.mart":{}}}')
        check_boundary(project, snapshot)

        self.write("boundary.json", '{"models":{"analytics.mart":{"spec_hash":null}}}')
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.mart: spec changed"
        ):
            check_boundary(project, snapshot)

        self.write(
            "boundary.json", '{"models":{"analytics.mart":{"schema_fingerprint":null}}}'
        )
        with self.assertRaisesRegex(
            ProjectError, r"models\.analytics\.mart\.schema_fingerprint"
        ):
            check_boundary(project, snapshot)

    def test_boundary_allows_intermediate_edits_and_blocks_source_or_spec_changes(self):
        snapshot = self.root / "boundary.json"
        run = run_flame(self.root, "boundary", "-o", str(snapshot))
        self.assertEqual(run.returncode, 0, run.stderr)
        data = json.loads(snapshot.read_text(encoding="utf-8"))
        self.assertIn("sources_fingerprint", data)
        self.assertEqual(set(data["models"]), {"analytics.mart"})
        self.assertIsNotNone(data["models"]["analytics.mart"]["spec_hash"])

        # Adding an intermediate model in a separate catalog fragment must still pass.
        self.write(
            "intermediate/catalog.yaml",
            """
models:
  - {schema: analytics, name: stg, columns: [{name: id, data_type: int4, nullable: false}]}
""",
        )
        self.write(
            "queries/stg.sql", "-- model: analytics.stg\nSELECT id FROM raw.events"
        )
        self.write(
            "queries/mart.sql", "-- model: analytics.mart\nSELECT id FROM analytics.stg"
        )
        check_boundary(workspace(self.root), snapshot)

        # Sneaking a new source into an intermediate catalog must fail.
        self.write(
            "intermediate/catalog.yaml",
            """
sources:
  - name: sneaky
    tables:
      - name: fake
        columns: [{name: id, data_type: int4, nullable: false}]
models:
  - {schema: analytics, name: stg, columns: [{name: id, data_type: int4, nullable: false}]}
""",
        )
        with self.assertRaisesRegex(ProjectError, "sources fingerprint does not match"):
            check_boundary(workspace(self.root), snapshot)

        # Restore intermediate catalog, then tamper with the locked mart spec.
        self.write(
            "intermediate/catalog.yaml",
            """
models:
  - {schema: analytics, name: stg, columns: [{name: id, data_type: int4, nullable: false}]}
""",
        )
        self.write(
            "specs/Mart.lean",
            (self.root / "specs/Mart.lean").read_text() + "\n-- edited\n",
        )
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.mart: spec changed"
        ):
            check_boundary(workspace(self.root), snapshot)

        # CLI check --boundary returns non-zero on mismatch.
        check = run_flame(self.root, "check", "--boundary", str(snapshot))
        self.assertNotEqual(check.returncode, 0)
        self.assertIn("boundary check failed", check.stderr)

    def test_boundary_locks_model_schema_and_imported_spec_helpers(self):
        spec = self.root / "specs/Mart.lean"
        self.write("Shared.lean", "def helper := True\n")
        self.write(
            "specs/Mart.lean",
            spec.read_text(encoding="utf-8").replace(
                "import Catalog", "import Catalog\nimport Shared"
            ),
        )
        snapshot = self.root / "boundary.json"
        self.write(
            "boundary.json", create_boundary(workspace(self.root)).model_dump_json()
        )
        check_boundary(workspace(self.root), snapshot)

        self.write("Shared.lean", "def helper := False\n")
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.mart: spec changed"
        ):
            check_boundary(workspace(self.root), snapshot)

        self.write("Shared.lean", "def helper := True\n")
        catalog = self.root / "marts/catalog.yaml"
        self.write(
            "marts/catalog.yaml",
            catalog.read_text(encoding="utf-8").replace(
                "nullable: false", "nullable: true"
            ),
        )
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.mart: schema changed"
        ):
            check_boundary(workspace(self.root), snapshot)
