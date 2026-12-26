import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from pglast import parse_sql
from support import workspace, write

from flame.build import build_package, package_status
from flame.config import ModelId, ProjectError
from flame.indexes import INDEX_PREFIX, compile_index, compile_indexes
from flame.package import FlamePackage, ModelResource
from flame.translate import bind_workspace
from flame.verify import (
    ModelVerification,
    VerificationResult,
    model_schema_fingerprint,
    sources_fingerprint,
    spec_fingerprint,
)

CONFIG = 'name = "warehouse"\n'
CATALOG = """
sources:
  - name: raw
    tables:
      - name: events
        columns:
          - {name: id, data_type: int4, nullable: false}
          - {name: customer_id, data_type: int4, nullable: false}
          - {name: status, data_type: text, nullable: false}
models:
  - schema: analytics
    name: orders
    columns:
      - {name: id, data_type: int4, nullable: false}
      - {name: customer_id, data_type: int4, nullable: false}
      - {name: status, data_type: text, nullable: false}
queries:
  - schema: analytics
    name: order_lookup
    columns:
      - {name: id, data_type: int4, nullable: false}
"""


class IndexCompileTests(unittest.TestCase):
    def setUp(self):
        self.model = ModelId("analytics", "orders")

    def test_valid_indexes_normalize_and_assign_managed_names(self):
        cases = (
            "CREATE INDEX ON analytics.orders (customer_id, id DESC NULLS LAST)",
            "CREATE INDEX ON analytics.orders USING brin (id) WITH (pages_per_range = 32)",
            "CREATE INDEX ON analytics.orders (lower(status) text_pattern_ops) INCLUDE (id) WHERE status = 'paid'",
        )
        for sql in cases:
            with self.subTest(sql=sql):
                spec = compile_index(sql, self.model, "queries/orders.sql")
                self.assertTrue(spec.name.startswith(INDEX_PREFIX))
                self.assertLessEqual(len(spec.name.encode("utf-8")), 63)
                reparsed = parse_sql(spec.sql)
                self.assertEqual(len(reparsed), 1)
                self.assertEqual(reparsed[0].stmt.idxname, spec.name)
                self.assertTrue(reparsed[0].stmt.if_not_exists)

    def test_whitespace_and_case_normalization_share_name(self):
        a = compile_index("create index on analytics.orders (customer_id)", self.model, "a.sql")
        b = compile_index("CREATE   INDEX  ON  analytics.orders ( customer_id )", self.model, "b.sql")
        c = compile_index("CREATE INDEX ON analytics.orders (customer_id, id)", self.model, "c.sql")
        self.assertEqual(a.name, b.name)
        self.assertEqual(a.sql, b.sql)
        self.assertNotEqual(a.name, c.name)

    def test_duplicate_index_rejected(self):
        with self.assertRaisesRegex(ProjectError, "duplicate index"):
            compile_indexes(
                [
                    "CREATE INDEX ON analytics.orders (customer_id)",
                    "create index on analytics.orders ( customer_id )",
                ],
                self.model,
                "queries/orders.sql",
            )

    def test_disallowed_index_forms_rejected(self):
        cases = (
            ("NOT VALID SQL", "invalid index SQL"),
            ("DROP TABLE analytics.orders", "single CREATE INDEX"),
            (
                "CREATE INDEX ON analytics.orders (id); DROP TABLE analytics.orders",
                "single CREATE INDEX",
            ),
            ("CREATE UNIQUE INDEX ON analytics.orders (id)", "UNIQUE"),
            ("CREATE INDEX CONCURRENTLY ON analytics.orders (id)", "CONCURRENTLY"),
            ("CREATE INDEX my_idx ON analytics.orders (id)", "index name must be omitted"),
            (
                "CREATE INDEX ON analytics.orders (id) TABLESPACE fast_ssd",
                "TABLESPACE",
            ),
            ("CREATE INDEX ON ONLY analytics.orders (id)", "ON ONLY"),
            ("CREATE INDEX ON raw.events (id)", "must target analytics.orders"),
            ("CREATE INDEX ON orders (id)", "must target analytics.orders"),
        )
        for sql, pattern in cases:
            with self.subTest(sql=sql):
                with self.assertRaisesRegex(ProjectError, pattern):
                    compile_index(sql, self.model, "queries/orders.sql")


class IndexDiscoveryAndPackagingTests(unittest.TestCase):
    def _base_project(self, root: Path) -> None:
        write(root, "flame.toml", CONFIG)
        write(root, "catalog.yaml", CATALOG)
        write(
            root,
            "queries/orders.sql",
            """/* ---
model: analytics.orders
materialized: table
indexes:
  - CREATE INDEX ON analytics.orders (customer_id)
  - CREATE INDEX ON analytics.orders (status) WHERE status = 'paid'
--- */
SELECT id, customer_id, status FROM raw.events
""",
        )
        write(
            root,
            "queries/order_lookup.sql",
            "/* --- model: analytics.order_lookup --- */\nSELECT id FROM analytics.orders\n",
        )
        write(
            root,
            "specs/orders.sql",
            "/* --- model: analytics.orders --- */\nSELECT id, customer_id, status FROM raw.events\n",
        )
        write(
            root,
            "specs/order_lookup.sql",
            "/* --- model: analytics.order_lookup --- */\nSELECT id FROM raw.events\n",
        )

    def test_indexes_discovered_and_rejected_on_non_table_roles(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self._base_project(root)
            ws = workspace(root)
            orders = ModelId("analytics", "orders")
            self.assertEqual(len(ws.queries[orders].indexes), 2)

            # View cannot declare indexes.
            write(
                root,
                "queries/orders.sql",
                """/* ---
model: analytics.orders
materialized: view
indexes:
  - CREATE INDEX ON analytics.orders (customer_id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            with self.assertRaisesRegex(ProjectError, "view analytics.orders cannot declare indexes"):
                workspace(root)

            # Restore table, reject on query endpoint.
            self._base_project(root)
            write(
                root,
                "queries/order_lookup.sql",
                """/* ---
model: analytics.order_lookup
indexes:
  - CREATE INDEX ON analytics.order_lookup (id)
--- */
SELECT id FROM analytics.orders
""",
            )
            with self.assertRaisesRegex(
                ProjectError, "query endpoint analytics.order_lookup cannot declare indexes"
            ):
                workspace(root)

            # Restore query, reject on spec.
            self._base_project(root)
            write(
                root,
                "specs/orders.sql",
                """/* ---
model: analytics.orders
indexes:
  - CREATE INDEX ON analytics.orders (id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            with self.assertRaisesRegex(ProjectError, "specs only accept 'model'"):
                workspace(root)

            # Restore spec, reject on incremental refresh file.
            self._base_project(root)
            write(
                root,
                "queries/orders.sql",
                """/* ---
model: analytics.orders
materialized: incremental
indexes:
  - CREATE INDEX ON analytics.orders (customer_id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            write(
                root,
                "queries/orders_inc.sql",
                """/* ---
model: analytics.orders
incremental:
  strategy: append
indexes:
  - CREATE INDEX ON analytics.orders (id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            with self.assertRaisesRegex(
                ProjectError, "indexes can only be declared on the full model file"
            ):
                workspace(root)

            # Incremental refresh file without materialized: incremental on full file is rejected.
            self._base_project(root)
            write(
                root,
                "queries/orders_inc.sql",
                """/* ---
model: analytics.orders
incremental:
  strategy: append
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            with self.assertRaisesRegex(
                ProjectError, "incremental refresh query requires 'materialized: incremental'"
            ):
                workspace(root)

            # Incremental model with materialized: incremental and indexes on full file succeeds.
            write(
                root,
                "queries/orders.sql",
                """/* ---
model: analytics.orders
materialized: incremental
indexes:
  - CREATE INDEX ON analytics.orders (customer_id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            self.assertEqual(len(workspace(root).queries[orders].indexes), 1)

    def test_indexes_packaged_in_flm_and_tracked_by_status(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self._base_project(root)
            ws = workspace(root)
            bound = bind_workspace(ws)
            fake_verification = VerificationResult(
                bound=bound,
                sources_fingerprint=sources_fingerprint(ws.catalog),
                models={
                    str(model): ModelVerification(
                        query_hash=ws.queries[model].checksum,
                        schema_fingerprint=model_schema_fingerprint(bound.models[model]),
                        spec_hash=spec_fingerprint(ws, model),
                        status="verified",
                    )
                    for model in bound.order
                },
            )
            with patch("flame.build.verify_project", return_value=fake_verification):
                pkg_path, _ = build_package(ws)
            pkg = FlamePackage.open(pkg_path)
            resource = pkg.manifest.resources["analytics.orders"]
            self.assertIsInstance(resource, ModelResource)
            assert isinstance(resource, ModelResource)
            self.assertEqual(len(resource.indexes), 2)
            for idx in resource.indexes:
                self.assertTrue(idx.name.startswith(INDEX_PREFIX))
                self.assertIn("CREATE INDEX IF NOT EXISTS", idx.sql)

            # Editing an index marks the model stale in package_status.
            write(
                root,
                "queries/orders.sql",
                """/* ---
model: analytics.orders
materialized: table
indexes:
  - CREATE INDEX ON analytics.orders (customer_id, id)
--- */
SELECT id, customer_id, status FROM raw.events
""",
            )
            statuses = {item.name: item for item in package_status(workspace(root), pkg_path)}
            self.assertIn("query changed", statuses["analytics.orders"].stale_reasons)
