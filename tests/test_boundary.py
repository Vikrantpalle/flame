import tempfile
import unittest
from pathlib import Path

from support import run_flame, workspace, write

from flame.config import ProjectError
from flame.verify import (
    FlameLock,
    ModelLockEntry,
    check_boundary,
    model_schema_fingerprint,
    sources_fingerprint,
    spec_fingerprint,
)


def make_lock(project) -> FlameLock:
    models = {}
    for model in sorted(project.models):
        query = project.queries[model]
        spec = project.specs.get(model)
        models[str(model)] = ModelLockEntry(
            query_file=query.relative_path,
            query_hash=query.checksum,
            schema_fingerprint=model_schema_fingerprint(project.models[model]),
            spec_file=spec.relative_path if spec else None,
            spec_hash=spec_fingerprint(project.config.root, spec) if spec else None,
            status="verified" if spec else "skipped",
        )
    return FlameLock(
        project=project.config.name,
        generated_at="2026-01-01T00:00:00Z",
        config_hash=project.config.checksum,
        sources_fingerprint=sources_fingerprint(project.catalog),
        model_order=list(models),
        models=models,
    )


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
  { columnNames, allows := fun db rows => Bag.ofList rows = db .raw_events }
end Specs.Analytics.Mart
""",
        )

    def write(self, name: str, text: str):
        write(self.root, name, text)

    def write_baseline(self, name: str = "baseline.lock") -> Path:
        lock = make_lock(workspace(self.root))
        self.write(name, lock.model_dump_json(indent=2, exclude_none=True) + "\n")
        return self.root / name

    def test_boundary_allows_intermediate_edits_and_blocks_source_or_spec_changes(self):
        baseline = self.write_baseline()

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
        check_boundary(workspace(self.root), baseline)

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
            check_boundary(workspace(self.root), baseline)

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
            check_boundary(workspace(self.root), baseline)

        # CLI check --boundary returns non-zero on mismatch.
        check = run_flame(self.root, "check", "--boundary", str(baseline))
        self.assertNotEqual(check.returncode, 0)
        self.assertIn("boundary check failed", check.stderr)

    def test_boundary_defaults_to_specced_models_and_allows_removing_intermediates(self):
        self.write("flame.toml", 'name = "warehouse"\n')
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
        baseline = self.write_baseline()

        # Removing an unspecced intermediate model is allowed when boundary.models is unset.
        (self.root / "intermediate/catalog.yaml").unlink()
        (self.root / "queries/stg.sql").unlink()
        check_boundary(workspace(self.root), baseline)

    def test_boundary_locks_model_schema_and_imported_spec_helpers(self):
        spec = self.root / "specs/Mart.lean"
        self.write("Shared.lean", "def helper := True\n")
        self.write(
            "specs/Mart.lean",
            spec.read_text(encoding="utf-8").replace(
                "import Catalog", "import Catalog\nimport Shared"
            ),
        )
        baseline = self.write_baseline()
        check_boundary(workspace(self.root), baseline)

        self.write("Shared.lean", "def helper := False\n")
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.mart: spec changed"
        ):
            check_boundary(workspace(self.root), baseline)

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
            check_boundary(workspace(self.root), baseline)

    def test_boundary_reports_missing_model_from_lockfile(self):
        baseline = self.write_baseline()
        self.write(
            "flame.toml",
            """
name = "warehouse"

[boundary]
models = ["analytics.mart", "analytics.other"]
""",
        )
        with self.assertRaisesRegex(
            ProjectError, "locked model analytics.other is missing from boundary lockfile"
        ):
            check_boundary(workspace(self.root), baseline)
