import unittest
from pathlib import Path

import yaml
from pglast.parser import get_postgresql_version
from support import CATALOG

from flame.bright import (
    TranslationError,
    bind_query,
    block,
    lower_query,
    parse_sql_text,
    plan,
    relations_from_catalog,
)
from flame.catalog import CatalogError, parse_catalog


class BindingTests(unittest.TestCase):
    def setUp(self):
        self.catalog = parse_catalog(yaml.safe_dump(CATALOG))

    def bind(self, sql, catalog=None):
        tables = relations_from_catalog(catalog or self.catalog)
        return bind_query(parse_sql_text(sql, Path("query.sql")), tables)

    def test_pinned_postgresql_grammar(self):
        self.assertEqual(get_postgresql_version()[:1], (18,))

    def test_rejects_wall_clock_time(self):
        for expression in (
            "NOW()",
            "pg_catalog.now()",
            "CURRENT_TIMESTAMP",
            "CURRENT_TIMESTAMP(2)",
            "CURRENT_DATE",
            "LOCALTIME",
            "LOCALTIMESTAMP(2)",
        ):
            with (
                self.subTest(expression=expression),
                self.assertRaisesRegex(
                    TranslationError, "wall-clock time functions are not supported"
                ),
            ):
                self.bind(f"SELECT {expression}")
        with self.assertRaisesRegex(
            TranslationError, "wall-clock time functions are not supported"
        ):
            self.bind("SELECT count(*), min(now()) FROM flame_fixture.orders")

    def test_yaml_catalog_binds_physical_names_and_rejects_duplicate_keys(self):
        yaml = """
sources:
  - name: sales
    schema: raw
    tables:
      - name: orders
        identifier: api_orders
        columns:
          - {name: id, data_type: int4, nullable: false}
"""
        catalog = parse_catalog(yaml)
        self.assertEqual(catalog.entries[0].logical_name, ("sales", "orders"))
        tree = self.bind("SELECT id FROM raw.api_orders", catalog)
        self.assertEqual(
            tree.body.select[0],
            block.Col(tree.body.source.source_id, 0, tree.body.source.columns[0].type),
        )
        self.assertEqual(lower_query(tree).result.input.node.fields[0].index, 0)
        with self.assertRaisesRegex(CatalogError, "duplicate catalog key 'sources'"):
            parse_catalog("sources: []\n" + yaml)
        with self.assertRaisesRegex(
            CatalogError, "version: Extra inputs are not permitted"
        ):
            parse_catalog("version: 1\n" + yaml)
        with self.assertRaisesRegex(
            CatalogError, r"sources\.0\.tables\.0\.columns\.0\.nullable"
        ):
            parse_catalog(yaml.replace("nullable: false", 'nullable: "false"'))

    def test_rejects_unmodeled_sql(self):
        source = "flame_fixture.orders"
        cases = [
            ("select id from orders", "unknown CTE"),
            (f"select absent from {source}", "unknown column"),
            (f"select orders.id from {source} as o", "unknown relation qualifier"),
            (
                f"select id from {source} a join {source} b on a.id = b.id",
                "ambiguous column",
            ),
            (
                f"select a.id from {source} a join {source} a on true",
                "duplicate relation",
            ),
            (f"select id as j from {source} where j = 0", "unknown column"),
            (f"select id from {source} where id", "expected bool"),
            (f"select id = true from {source}", "incompatible SQL types"),
            (f"select z.* from {source}", "unknown relation qualifier"),
            (f"select id from {source} limit -1", "LIMIT"),
            (f"select distinct on (id) id from {source}", "DISTINCT ON"),
            (f"select customer_id from {source} group by id", "GROUP BY"),
            (f"select count(distinct id, active) from {source}", "one argument"),
            (f"select id from {source} for update", "locking"),
            (f"select id from {source} order by active", "expected int4"),
            (f"select id from {source} order by 2", "outside the select list"),
            (
                f"select a.id from {source} a left join {source} b using (absent)",
                "unknown column",
            ),
            (
                f"select q.id from (select id from {source} order by id limit -1) q",
                "LIMIT",
            ),
            (f"select 2147483648::int4 from {source}", "outside the signed range"),
            (f"select id from {source} where id = $1", "undeclared query parameter"),
            (f"select id from {source}; select 1", "exactly one SELECT"),
            (f"select id from {source}\0select 1", "NUL character"),
        ]
        for sql, message in cases:
            with (
                self.subTest(sql=sql),
                self.assertRaisesRegex(TranslationError, message),
            ):
                self.bind(sql)

    def test_subqueries_have_separate_row_scopes(self):
        source = "flame_fixture.orders"
        for sql, message in (
            (
                f"SELECT EXISTS(SELECT 1 FROM {source} i WHERE i.id = o.id) FROM {source} o",
                "unknown relation qualifier",
            ),
            (f"SELECT (SELECT id) FROM {source} o", "unknown column"),
            (f"SELECT * FROM {source} o CROSS JOIN LATERAL (SELECT o.id) i", "LATERAL"),
        ):
            with (
                self.subTest(sql=sql),
                self.assertRaisesRegex(TranslationError, message),
            ):
                self.bind(sql)

        tree = self.bind(
            f"WITH ids AS (SELECT id FROM {source}) "
            f"SELECT EXISTS(SELECT 1 FROM ids same WHERE same.id = 10) FROM {source} same"
        )
        self.assertEqual(tree.columns[0].name, "exists")

    def test_qualified_reference_checks_relation_before_column(self):
        catalog = parse_catalog(
            yaml.safe_dump(
                {
                    "sources": CATALOG["sources"]
                    + [
                        {
                            "name": "other",
                            "tables": [
                                {
                                    "name": "orders",
                                    "columns": [
                                        {
                                            "name": "enabled",
                                            "data_type": "bool",
                                            "nullable": False,
                                        },
                                    ],
                                },
                            ],
                        },
                    ],
                }
            )
        )
        source = "flame_fixture.orders JOIN other.orders ON true"
        with self.assertRaisesRegex(TranslationError, "ambiguous relation qualifier"):
            self.bind(f"SELECT orders.id FROM {source}", catalog)
        tree = self.bind(
            f"SELECT flame_fixture.orders.id, other.orders.enabled FROM {source}",
            catalog,
        )
        self.assertEqual([field.index for field in tree.body.select], [0, 0])
        self.assertNotEqual(
            tree.body.select[0].source_id, tree.body.select[1].source_id
        )
        projected = lower_query(tree).result.input.node
        self.assertEqual([field.index for field in projected.fields], [0, 3])

    def test_lowering_keeps_hidden_window_and_sort_inputs(self):
        tree = self.bind(
            "SELECT customer_id, rank() OVER (ORDER BY id) AS r "
            "FROM flame_fixture.orders WHERE id > 10 ORDER BY id LIMIT 2"
        )
        sel = tree.body
        self.assertIsInstance(sel, block.SelectBlock)
        self.assertEqual(len(sel.windows), 1)
        self.assertIsInstance(sel.windows[0], block.RankWindow)
        self.assertEqual(sel.select[1], block.WindowRef(0, sel.windows[0].type))
        self.assertEqual(
            sel.windows[0].order[0].expr,
            block.Col(sel.source.source_id, 0, sel.source.columns[0].type),
        )
        self.assertIsNotNone(sel.where)

        result = lower_query(tree).result
        self.assertIsInstance(result, plan.ResultSlice)
        self.assertEqual(result.limit, 2)
        ordered = result.input
        self.assertIsInstance(ordered, plan.Ordered)
        self.assertEqual([field.index for field in ordered.projection], [1, 3])
        self.assertEqual(ordered.keys[0].expr.index, 0)
        lowered_window = ordered.input.node
        self.assertIsInstance(lowered_window, plan.Window)
        self.assertIsInstance(lowered_window.child.node, plan.Filter)

    def test_self_join_binds_each_table_occurrence_before_assigning_slots(self):
        tree = self.bind(
            "SELECT a.id, b.id FROM flame_fixture.orders a "
            "LEFT JOIN flame_fixture.orders b ON a.customer_id = b.customer_id"
        )
        left, right = tree.body.select
        self.assertNotEqual(left.source_id, right.source_id)
        self.assertEqual((left.index, right.index), (0, 0))
        self.assertFalse(left.type.nullable)
        self.assertTrue(right.type.nullable)
        fields = lower_query(tree).result.input.node.fields
        self.assertEqual([field.index for field in fields], [0, 3])

    def test_lowering_exposes_shared_sliced_cte_rows(self):
        tree = self.bind(
            "WITH picked AS (SELECT id FROM flame_fixture.orders LIMIT 1) "
            "SELECT a.id, b.id FROM picked a CROSS JOIN picked b"
        )
        shared = lower_query(tree).result.input.node.child.node
        self.assertIsInstance(shared, plan.LetRows)
        join = shared.body.node
        self.assertEqual(join.left.node, shared.binding)
        self.assertEqual(join.right.node, shared.binding)

    def test_equal_row_number_windows_share_a_numbering(self):
        tree = self.bind(
            "SELECT ROW_NUMBER() OVER (ORDER BY customer_id) AS a, "
            "ROW_NUMBER() OVER (ORDER BY customer_id) AS b FROM flame_fixture.orders "
            "ORDER BY ROW_NUMBER() OVER (ORDER BY customer_id)"
        )
        self.assertEqual(len(tree.body.windows), 1)
        self.assertEqual(tree.body.select[0], tree.body.select[1])
        result = lower_query(tree).result
        self.assertEqual(result.projection, (result.keys[0].expr,) * 2)
        self.assertEqual(result.input.node.function, "rowNumber")

    def test_lowering_shares_row_number_choices_across_cte_reads(self):
        tree = self.bind(
            "WITH ranked AS (SELECT id, ROW_NUMBER() OVER () AS rn FROM flame_fixture.orders) "
            "SELECT a.id, b.id FROM ranked a CROSS JOIN ranked b"
        )
        joined = lower_query(tree).result.input.node.child.node
        self.assertIsInstance(joined, plan.LetRows)
        self.assertEqual(joined.body.node.left.node, joined.binding)
        self.assertEqual(joined.body.node.right.node, joined.binding)

    def test_tuple_in_subquery_and_literal_tuples(self):
        tree = self.bind(
            "SELECT id FROM flame_fixture.orders "
            "WHERE (id, customer_id) IN (SELECT id, customer_id FROM flame_fixture.orders)"
        )
        subq = tree.body.where_subqueries[0]
        self.assertIsInstance(subq, block.InSubquery)
        self.assertEqual(subq.comparison.left.right.index, 0)
        self.assertEqual(subq.comparison.right.right.index, 1)
        lowered = lower_query(tree).result.input.node.child.node.child.node
        self.assertIsInstance(lowered, plan.Subquery)
        self.assertEqual(lowered.comparison.left.right.index, 3)
        self.assertEqual(lowered.comparison.right.right.index, 4)

        self.bind(
            "SELECT id FROM flame_fixture.orders "
            "WHERE (id, customer_id) IN ((10, 7), (11, NULL)) "
            "AND (id, customer_id) NOT IN ((12, 8), (13, 9)) "
            "AND ROW(id) IN (ROW(10), ROW(11)) "
            "AND (id, NULL) IN (SELECT id, customer_id FROM flame_fixture.orders)"
        )

        with self.assertRaisesRegex(
            TranslationError, "IN subquery tuple length must match subquery columns"
        ):
            self.bind(
                "SELECT id FROM flame_fixture.orders "
                "WHERE (id, customer_id) IN (SELECT id FROM flame_fixture.orders)"
            )
        with self.assertRaisesRegex(
            TranslationError, "IN tuple items must be tuples of matching length"
        ):
            self.bind(
                "SELECT id FROM flame_fixture.orders "
                "WHERE (id, customer_id) IN ((10, 7), (11, 8, 9))"
            )
        with self.assertRaisesRegex(
            TranslationError, "IN tuple items must be tuples of matching length"
        ):
            self.bind(
                "SELECT id FROM flame_fixture.orders "
                "WHERE (id, customer_id) IN (10, 11)"
            )
