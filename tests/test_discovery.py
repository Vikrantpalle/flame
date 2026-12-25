import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

from support import ROOT, run_flame, workspace, write

from flame.catalog import Materialization
from flame.config import ModelId, ProjectConfig, ProjectError
from flame.translate import bind_workspace
from flame.verify import spec_fingerprint

CONFIG = 'name = "warehouse"\n'
SOURCES = """
sources:
  - name: sales
    tables:
      - name: orders
        columns:
          - {name: id, data_type: int4, nullable: false}
          - {name: active, data_type: bool, nullable: true}
"""

MODELS = """
models:
  - name: active_orders
    schema: analytics
    columns:
      - {name: id, data_type: int4, nullable: false}
  - name: paid_orders
    schema: analytics
    columns:
      - {name: id, data_type: int4, nullable: false}
"""


class DiscoveryTests(unittest.TestCase):
    def test_project_config_validates_external_names_and_types(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            config = root / "flame.toml"
            config.write_text(CONFIG + 'artifact-path = "build"\ntarget-dir = "dist"\n')
            loaded = ProjectConfig.load(config)
            self.assertEqual(loaded.artifact_dir, root / "build")
            self.assertEqual(loaded.target_dir, root / "dist")
            self.assertEqual(loaded.package_file, root / "dist" / "warehouse.flm")

            for setting, location in (
                ("[paths]\nqueries = []\n", r"paths\.queries"),
                ('artifact_path = "build"\n', "artifact_path"),
            ):
                with self.subTest(setting=setting):
                    config.write_text(CONFIG + setting)
                    with self.assertRaisesRegex(ProjectError, location):
                        ProjectConfig.load(config)

    def test_project_root_requires_flame_toml(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            marker = root / "flame.toml"
            marker.rename(root / "project.toml")
            result = run_flame(root, "catalog")
            self.assertEqual(result.returncode, 1)
            self.assertIn("could not find flame.toml", result.stderr)

            (root / "project.toml").rename(marker)
            nested = root / "queries"
            flame = [sys.executable, "-m", "flame"]
            catalog = [*flame, "catalog", "--module", "Catalog"]
            found = subprocess.run(
                catalog,
                cwd=nested,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(found.returncode, 0, found.stderr)
            self.assertIn("namespace Models.Analytics.ActiveOrders", found.stdout)

            for command in (catalog, [*flame, "status"]):
                with self.subTest(command=command):
                    explicit = subprocess.run(
                        [*command, "--project-dir", str(nested)],
                        cwd=root,
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(explicit.returncode, 1, explicit.stderr)
                    self.assertIn(str(nested / "flame.toml"), explicit.stderr)

    def test_catalog_cli_emits_all_fragments_without_sql_or_specs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "sources").mkdir()
            fragment = root / "sources/catalog.yaml"
            fragment.write_text(SOURCES, encoding="utf-8")
            (root / "other").mkdir()
            (root / "other/inventory.yml").write_text(
                SOURCES.replace("sales", "inventory").replace("orders", "items"),
                encoding="utf-8",
            )
            (root / "models").mkdir()
            (root / "models/catalog.yaml").write_text(
                MODELS.replace(
                    "  - name: paid_orders",
                    """queries:
  - name: paid_orders
    parameters:
      - {name: enabled, data_type: bool, nullable: true}""",
                ),
                encoding="utf-8",
            )
            (root / "catalog.yaml").write_text(SOURCES, encoding="utf-8")
            (root / "flame.toml").write_text(
                CONFIG
                + '\n[paths]\ncatalogs = ["sources", "models/catalog.yaml", "other/*.yml"]\n',
                encoding="utf-8",
            )
            command = [sys.executable, "-m", "flame", "catalog", "--module", "Catalog"]
            generated = subprocess.check_output(
                [*command, "--project-dir", str(root)],
                cwd=ROOT,
                text=True,
                encoding="utf-8",
            )
            from_project = subprocess.check_output(
                command, cwd=fragment.parent, text=True, encoding="utf-8"
            )
            self.assertEqual(generated, from_project)
            self.assertIn("TableId.sales_orders", generated)
            self.assertIn("TableId.inventory_items", generated)
            self.assertIn("namespace Models.Analytics.ActiveOrders", generated)
            self.assertIn("namespace Models.Analytics.PaidOrders", generated)
            self.assertIn("def Params.«enabled»", generated)

            query = root / "query.sql"
            query.write_text("SELECT id FROM inventory.items", encoding="utf-8")
            translated = subprocess.check_output(
                [
                    sys.executable,
                    "-m",
                    "flame",
                    "bright",
                    "--project-dir",
                    str(root),
                    str(query),
                ],
                cwd=ROOT,
                text=True,
                encoding="utf-8",
            )
            self.assertIn(".scan (c := catalog) TableId.inventory_items", translated)

    def test_catalog_conflicts_fail_before_catalog_output_or_query_discovery(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            (root / "queries/active.sql").write_text(
                "invalid project query", encoding="utf-8"
            )
            (root / "extra").mkdir()
            extra = root / "extra/catalog.yaml"
            conflicts = (
                (
                    SOURCES.replace(
                        "name: sales", "name: storefront\n    schema: sales"
                    ),
                    "duplicate source sales.orders",
                    "domains/sales/catalog.yaml",
                ),
                (
                    SOURCES.replace(
                        "name: sales", "name: sales\n    schema: storefront"
                    ),
                    "duplicate logical table sales.orders",
                    "domains/sales/catalog.yaml",
                ),
                (
                    MODELS,
                    "duplicate model analytics.active_orders",
                    "queries/catalog.yaml",
                ),
                (
                    MODELS.replace("analytics", "sales").replace(
                        "active_orders", "orders"
                    ),
                    "declared as both a physical source",
                    "domains/sales/catalog.yaml",
                ),
                (
                    MODELS.replace("active_orders", "active__orders").replace(
                        "paid_orders", "shipped_orders"
                    ),
                    "same generated Lean name",
                    "queries/catalog.yaml",
                ),
            )
            for contents, error, other in conflicts:
                with self.subTest(error=error):
                    extra.write_text(contents, encoding="utf-8")
                    commands = (
                        (
                            "catalog",
                            "--module",
                            "Catalog",
                            "-o",
                            str(root / "Catalog.lean"),
                        ),
                        ("bright", "missing.sql"),
                        ("check", "analytics.paid_orders"),
                    )
                    for command in commands:
                        run = run_flame(root, *command)
                        self.assertEqual(run.returncode, 1, run)
                        self.assertIn(error, run.stderr)
                        self.assertIn("extra/catalog.yaml", run.stderr)
                        self.assertIn(other, run.stderr)
                        self.assertFalse((root / "Catalog.lean").exists())
                        self.assertFalse((root / ".flame").exists())

    def make_project(self, root):
        root.joinpath("flame.toml").write_text(CONFIG, encoding="utf-8")
        root.joinpath("domains/sales").mkdir(parents=True)
        root.joinpath("domains/sales/catalog.yaml").write_text(
            SOURCES, encoding="utf-8"
        )
        root.joinpath("queries").mkdir()
        root.joinpath("queries/catalog.yaml").write_text(MODELS, encoding="utf-8")
        root.joinpath("queries/active.sql").write_text(
            textwrap.dedent("""\
            /* ---
            model: analytics.active_orders
            materialized: table
            --- */
            SELECT id FROM sales.orders WHERE active
        """),
            encoding="utf-8",
        )
        root.joinpath("queries/paid.sql").write_text(
            textwrap.dedent("""\
            /* ---
            model: analytics.paid_orders
            materialized: table
            --- */
            SELECT id FROM analytics.active_orders
        """),
            encoding="utf-8",
        )
        root.joinpath("specs").mkdir()
        for name, model in (
            ("active_orders", "active_orders"),
            ("paid_orders", "paid_orders"),
        ):
            root.joinpath("specs", name + ".sql").write_text(
                f"/* --- model: analytics.{model} --- */\nSELECT id FROM sales.orders WHERE active\n",
                encoding="utf-8",
            )

    def test_custom_paths_are_recursive_and_artifacts_are_excluded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            nested = root / "queries/nested"
            nested.mkdir()
            (root / "queries/paid.sql").rename(nested / "paid.sql")
            (nested / "ignored.sql").write_text("SELECT 0", encoding="utf-8")
            artifact = root / ".flame"
            artifact.mkdir()
            (artifact / "old.sql").write_text("SELECT 0", encoding="utf-8")
            (root / "flame.toml").write_text(
                CONFIG
                + '\n[paths]\nqueries = ["queries/**/*.sql"]\nexclude = ["**/ignored.sql"]\n',
                encoding="utf-8",
            )

            discovered = workspace(root)
            self.assertEqual(
                {resource.relative_path for resource in discovered.queries.values()},
                {"queries/active.sql", "queries/nested/paid.sql"},
            )

    def test_rejects_catalog_output_mismatch_and_missing_headers(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            root.joinpath("queries/paid.sql").write_text(
                "/* ---\nmodel: analytics.paid_orders\nmaterialized: table\n--- */\nSELECT active FROM sales.orders\n",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ProjectError, "SQL output does not match"):
                bind_workspace(workspace(root))

            root.joinpath("queries/paid.sql").write_text(
                "SELECT id FROM analytics.active_orders\n", encoding="utf-8"
            )
            with self.assertRaisesRegex(ProjectError, "YAML header block"):
                workspace(root)

    def test_parameters_are_positional_and_scoped_to_the_model(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            catalog = root / "queries/catalog.yaml"
            catalog.write_text(
                MODELS.replace(
                    "  - name: paid_orders",
                    """queries:
  - name: paid_orders
    parameters:
      - {name: enabled, data_type: bool, nullable: true}
      - {name: customer_id, data_type: int4, nullable: false}""",
                )
            )
            query = root / "queries/paid.sql"
            header = "/* --- model: analytics.paid_orders --- */\n"
            query.write_text(
                header
                + "SELECT id FROM analytics.active_orders WHERE $1 AND (id = $2 OR id > $2)"
            )
            bind_workspace(workspace(root))
            for predicate, error in [
                ("id = $3", "undeclared query parameter"),
                ("id = $1", "type"),
            ]:
                query.write_text(
                    header + "SELECT id FROM analytics.active_orders WHERE " + predicate
                )
                with self.assertRaisesRegex(ProjectError, error):
                    bind_workspace(workspace(root))
            root.joinpath("queries/active.sql").write_text(
                "/* ---\nmodel: analytics.active_orders\nmaterialized: table\n--- */\nSELECT id FROM analytics.paid_orders"
            )
            with self.assertRaisesRegex(ProjectError, "cannot read query endpoint"):
                bind_workspace(workspace(root))

    def test_rejects_model_cycles(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            (root / "queries/active.sql").write_text(
                "/* ---\nmodel: analytics.active_orders\nmaterialized: table\n--- */\nSELECT id FROM analytics.paid_orders",
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                ProjectError, "model cycle involving analytics"
            ):
                bind_workspace(workspace(root))

    def test_undeclared_intermediate_models_infer_schema_and_materialization(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            # Only declare the pinned target paid_orders in catalog.yaml;
            # active_orders and a new staging view are undeclared intermediates.
            (root / "queries/catalog.yaml").write_text(
                """
models:
  - name: paid_orders
    schema: analytics
    columns:
      - {name: id, data_type: int4, nullable: false}
""",
                encoding="utf-8",
            )
            (root / "specs/active_orders.sql").unlink()
            write(
                root,
                "queries/staging.sql",
                "/* ---\nmodel: staging.orders_view\nmaterialized: view\n--- */\nSELECT id, active FROM sales.orders\n",
            )
            write(
                root,
                "queries/active.sql",
                "/* ---\nmodel: analytics.active_orders\nmaterialized: table\n--- */\nSELECT id FROM staging.orders_view WHERE active\n",
            )
            bound = bind_workspace(workspace(root))
            self.assertEqual(
                bound.models[ModelId("staging", "orders_view")].materialized,
                Materialization.VIEW,
            )
            self.assertEqual(
                bound.models[ModelId("analytics", "active_orders")].materialized,
                Materialization.TABLE,
            )
            self.assertEqual(
                bound.order,
                [
                    ModelId("staging", "orders_view"),
                    ModelId("analytics", "active_orders"),
                    ModelId("analytics", "paid_orders"),
                ],
            )

            # Without materialized, an undeclared SQL file defaults to a query and requires catalog.yaml.
            write(
                root,
                "queries/active.sql",
                "/* --- model: analytics.active_orders --- */\nSELECT id FROM staging.orders_view WHERE active\n",
            )
            with self.assertRaisesRegex(ProjectError, "requires a catalog.yaml 'queries' entry"):
                workspace(root)

    def test_spec_mirror_dag_and_validation(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.make_project(root)
            (root / "specs/active_orders.sql").unlink()
            with self.assertRaisesRegex(ProjectError, "catalog model analytics.active_orders has no spec"):
                workspace(root)

            # Remove active_orders from catalog.yaml so it is an undeclared intermediate (no spec required).
            (root / "queries/catalog.yaml").write_text(
                """
models:
  - name: paid_orders
    schema: analytics
    columns:
      - {name: id, data_type: int4, nullable: false}
""",
                encoding="utf-8",
            )
            write(
                root,
                "specs/base_orders.sql",
                "/* --- model: spec_helpers.base_orders --- */\nSELECT id FROM sales.orders WHERE active\n",
            )
            write(
                root,
                "specs/paid_orders.sql",
                "/* --- model: analytics.paid_orders --- */\nSELECT id FROM spec_helpers.base_orders\n",
            )
            ws = workspace(root)
            bound = bind_workspace(ws)
            self.assertEqual(
                bound.spec_dag.order,
                [
                    ModelId("spec_helpers", "base_orders"),
                    ModelId("analytics", "paid_orders"),
                ],
            )
            before_fp = spec_fingerprint(ws, ModelId("analytics", "paid_orders"))
            write(
                root,
                "specs/base_orders.sql",
                "/* --- model: spec_helpers.base_orders --- */\nSELECT id FROM sales.orders WHERE active = TRUE\n",
            )
            after_fp = spec_fingerprint(workspace(root), ModelId("analytics", "paid_orders"))
            self.assertNotEqual(before_fp, after_fp)

            # Unused non-target spec file is rejected (catches typos).
            write(
                root,
                "specs/typo.sql",
                "/* --- model: analytics.paid_orderz --- */\nSELECT id FROM sales.orders\n",
            )
            with self.assertRaisesRegex(ProjectError, "neither a target model"):
                bind_workspace(workspace(root))
            (root / "specs/typo.sql").unlink()

            # Spec cannot read an implementation model that is not in specs/.
            write(
                root,
                "specs/paid_orders.sql",
                "/* --- model: analytics.paid_orders --- */\nSELECT id FROM analytics.active_orders\n",
            )
            with self.assertRaisesRegex(ProjectError, "unknown relation"):
                bind_workspace(workspace(root))

            # Spec cycle is rejected.
            write(
                root,
                "specs/base_orders.sql",
                "/* --- model: spec_helpers.base_orders --- */\nSELECT id FROM analytics.paid_orders\n",
            )
            write(
                root,
                "specs/paid_orders.sql",
                "/* --- model: analytics.paid_orders --- */\nSELECT id FROM spec_helpers.base_orders\n",
            )
            with self.assertRaisesRegex(ProjectError, "model cycle"):
                bind_workspace(workspace(root))

            # Spec colliding with a physical source is rejected.
            write(
                root,
                "specs/source_collision.sql",
                "/* --- model: sales.orders --- */\nSELECT id FROM sales.orders\n",
            )
            with self.assertRaisesRegex(ProjectError, "both a physical source and a spec"):
                workspace(root)
