import unittest
from pathlib import Path

import yaml
from support import CATALOG, FIXTURES, check_lean

from flame.bright import (
    bind_query,
    emit_lean,
    lower_query,
    parse_sql_text,
    relations_from_catalog,
)
from flame.bright.emit import emit_queries
from flame.catalog import CatalogError, parse_catalog
from flame.catalog_emit import emit_catalog_lean

ABOVE = """
SELECT sub.customer
FROM (SELECT o.customer_id AS customer FROM flame_fixture.orders AS o) AS sub
WHERE sub.customer > 1
"""
BELOW = """
SELECT sub.customer
FROM (
  SELECT o.customer_id AS customer FROM flame_fixture.orders AS o
  WHERE o.customer_id > 1
) AS sub
"""
JOIN = """
SELECT a.id AS outer_id, b.id AS inner_id, a.customer_id
FROM flame_fixture.orders a JOIN flame_fixture.orders b
  ON a.customer_id = b.customer_id
WHERE NOT b.active OR b.active IS NULL
ORDER BY b.id DESC, outer_id ASC
"""
ORDERED = """
SELECT customer_id AS id, active
FROM flame_fixture.orders
ORDER BY id DESC, flame_fixture.orders.id DESC NULLS LAST, 1
"""
MINIMUM = """
SELECT -2147483648 AS minimum, active AND true AS a, active IS NOT NULL AS present
FROM flame_fixture.orders
"""
EMPTY = """
SELECT id, customer_id FROM flame_fixture.orders WHERE false
"""
QUOTED = """
SELECT "o"."customer_id" AS "𝜆""q", id AS "x\ty"
FROM flame_fixture.orders AS "o" WHERE id = 10
"""
TIES = """
SELECT id FROM flame_fixture.orders WHERE customer_id = 7 ORDER BY customer_id
"""


class BrightLeanTests(unittest.TestCase):
    def test_numeric_order_temporal_distinct_and_row_number_ties(self):
        table = "flame_fixture.orders"
        cases = [
            f"SELECT id, ROW_NUMBER() OVER (ORDER BY customer_id) AS rn FROM {table}",
            f"SELECT id FROM {table} ORDER BY 1.25 * customer_id DESC NULLS LAST, id",
            f"SELECT rank() OVER (ORDER BY 1.25 * customer_id) FROM {table}",
        ]
        for dtype, value in (
            ("date", "'2025-01-01'"),
            ("timestamp", "'2025-01-01 12:00:00'"),
            ("timestamptz", "'2025-01-01 12:00:00+00:00'"),
        ):
            source = (
                f"(SELECT CASE WHEN active THEN {value}::{dtype} ELSE NULL END "
                f"AS created_at FROM {table}) dates"
            )
            cases.append(
                f"SELECT DISTINCT created_at FROM {source} ORDER BY created_at"
            )
            cases.append(
                f"SELECT v FROM (SELECT DISTINCT created_at AS v FROM {source} "
                f"ORDER BY v LIMIT 1) picked"
            )
        self.check_sql_queries(cases, "ordering.lean")

    def test_factored_ctes_compile_with_parameters_model_and_previous_rows(self):
        schema = "[⟨.int4, false⟩]"
        catalog = parse_catalog(
            yaml.safe_dump(
                {
                    "models": [
                        {
                            "name": name,
                            "schema": "app",
                            "columns": [
                                {"name": "id", "data_type": "int4", "nullable": False}
                            ],
                        }
                        for name in ("upstream", "target")
                    ]
                }
            )
        )
        tables = relations_from_catalog(catalog)
        previous = tables[("app", "target")]
        parsed = parse_sql_text(
            "WITH candidates AS (SELECT m.id FROM app.upstream m JOIN app.target p "
            "ON m.id = p.id WHERE m.id > $1), selected AS (SELECT id FROM candidates) "
            "SELECT a.id FROM selected a JOIN selected b ON a.id = b.id",
            Path("refresh.sql"),
        )
        tree = lower_query(
            bind_query(parsed, tables, parameters=previous.columns, previous=previous)
        )
        self.assertEqual(
            [definition.name for definition in tree.definitions],
            ["candidates", "selected"],
        )
        generated = emit_lean(
            tree,
            catalog,
            catalog_module=None,
            previous_schema=schema,
            model_inputs={("app", "upstream"): ("upstream", schema)},
        )
        for name in ("relation0_candidates", "relation1_selected"):
            self.assertIn(f"private def {name} (params", generated)
            self.assertIn(f"({name} params upstream previous)", generated)

        check_lean(self, generated)

    def test_key_constraints_compile_and_distinguish_nulls(self):
        source = CATALOG["sources"][0]
        base_table = source["tables"][0]
        entry = dict(base_table, primary_key=["id", "customer_id"], unique=[["active"]])

        def generate(table):
            catalog = parse_catalog(
                yaml.safe_dump({"sources": [dict(source, tables=[table])]})
            )
            return emit_catalog_lean(catalog, module="KeyFixture")

        generated = generate(entry)
        self.assertNotEqual(
            generated.split("def fingerprint")[1],
            generate(base_table).split("def fingerprint")[1],
        )
        with self.assertRaisesRegex(CatalogError, "unknown or repeated"):
            generate(dict(entry, primary_key=["absent"]))
        proof = """
namespace KeyFixture
open FlameCore
abbrev S := (table .flame_fixture_orders).schema
def item (id : Int32) (customer : Option Int32) (active : Option Bool) : Row S :=
  .cons id (.cons customer (.cons active .nil))
def fixture (rows : Bag (Row S)) : DatabaseInstance catalog
  | .flame_fixture_orders => rows
example : ValidInstance (fixture bag[item 1 (some 2) none, item 1 (some 3) none]) := by
  constructor <;> simp [PrimaryKey, UniqueKey, fixture] <;> decide
example (h : ValidInstance (fixture bag[item 1 none none])) : False := by
  have hp := h.flame_fixture_orders_primary.1
  have impossible := hp (item 1 none none) (by simp [fixture])
  contradiction
example (h : ValidInstance (fixture bag[item 1 (some 2) (some true), item 2 (some 3) (some true)])) : False := by
  have hu := h.flame_fixture_orders_unique0
  change [true, true].Nodup at hu
  simp at hu
end KeyFixture
"""
        check_lean(self, generated + proof)

    def test_sql_corpus_compiles(self):
        sql_queries = [ABOVE, BELOW, JOIN, ORDERED, MINIMUM, EMPTY, QUOTED, TIES]
        table = "flame_fixture.orders"
        for kind in ("LEFT", "RIGHT OUTER", "FULL"):
            sql_queries.append(
                f"SELECT a.customer_id AS a, b.customer_id AS b FROM {table} a "
                f"{kind} JOIN {table} b ON a.customer_id = b.customer_id"
            )
        sql_queries.append(
            f"SELECT a.id FROM {table} a LEFT JOIN "
            f"(SELECT id FROM {table} WHERE false) b ON true "
            f"LEFT JOIN {table} c ON b.id = c.id WHERE c.id IS NULL"
        )
        for kind in ("LEFT", "RIGHT", "FULL"):
            sql_queries.append(
                f"SELECT a.id AS a, b.id AS b FROM {table} a "
                f"{kind} JOIN {table} b ON false"
            )
        sql_queries.append(f"SELECT count(*) FROM {table} a CROSS JOIN {table} b")
        sql_queries.append(
            f"SELECT q.*, a.* FROM (SELECT id AS v, customer_id AS v FROM {table}) q "
            f"JOIN {table} a ON a.id = 10 ORDER BY 1"
        )
        sql_queries.extend(
            [
                f"SELECT customer_id IS NULL AS missing, count(*) FROM {table} GROUP BY missing",
                f"SELECT customer_id IS NULL AS missing, count(*) FROM {table} GROUP BY 1",
                f"SELECT customer_id IS NULL AS missing, count(*) FROM {table} GROUP BY customer_id IS NULL",
            ]
        )
        sql_queries.append(
            f"SELECT count(*) FILTER (WHERE active), sum(id) FILTER (WHERE false), "
            f"count(id) FROM {table}"
        )
        sql_queries.append(
            f"SELECT count(DISTINCT customer_id), sum(DISTINCT customer_id), "
            f"count(DISTINCT customer_id) FILTER (WHERE active) FROM {table}"
        )
        sql_queries.append(f"SELECT DISTINCT customer_id FROM {table} ORDER BY 1")
        for op in (
            "UNION ALL",
            "UNION",
            "INTERSECT ALL",
            "INTERSECT",
            "EXCEPT ALL",
            "EXCEPT",
        ):
            sql_queries.append(
                f"SELECT customer_id FROM {table} {op} "
                f"SELECT customer_id FROM {table} WHERE active ORDER BY 1"
            )
        sql_queries.append(
            f"SELECT CASE WHEN active THEN customer_id ELSE id END AS chosen, "
            f"COALESCE(customer_id, id) AS filled FROM {table} ORDER BY id"
        )
        sql_queries.append(
            f"SELECT customer_id, a.customer_id, b.customer_id FROM {table} a FULL JOIN "
            f"(SELECT customer_id FROM {table} WHERE active) b USING (customer_id)"
        )
        sql_queries.append(
            f"SELECT customer_id, count(*) FROM {table} GROUP BY GROUPING SETS ((customer_id), (), ())"
        )
        sql_queries.append(
            f"SELECT a.id, EXISTS(SELECT b.id FROM {table} b WHERE b.customer_id = 7), "
            f"a.id IN (SELECT customer_id FROM {table}) AS matched FROM {table} a ORDER BY 1"
        )
        sql_queries.append(
            f"SELECT (SELECT count(*) FROM {table} b WHERE b.customer_id = 7) AS n "
            f"FROM {table} a ORDER BY a.id"
        )
        sql_queries.append(
            f"SELECT customer_id FROM {table} ORDER BY id LIMIT 2 OFFSET 2"
        )
        sql_queries.append(
            f"SELECT rank() OVER (ORDER BY customer_id), dense_rank() OVER (ORDER BY customer_id), "
            f"count(*) OVER (PARTITION BY customer_id) FROM {table} ORDER BY id"
        )
        sql_queries.append(f"""SELECT label FROM (SELECT CASE id WHEN 10 THEN 'aa' WHEN 11 THEN 'a'
                            ELSE 'λ' END AS label FROM {table}) t ORDER BY label COLLATE "C" DESC""")
        sql_queries.append(
            f"SELECT DATE '2000-02-29' > DATE '1999-12-31' AS later, "
            f"TIMESTAMPTZ '2000-01-01 02:00:00+02:00' = TIMESTAMPTZ '2000-01-01 00:00:00Z' AS same "
            f"FROM {table} WHERE id = 10"
        )
        sql_queries.append(
            f"SELECT (-1.255)::numeric(4,2) = -1.26 AS rounded, 2.00 = 2 AS exact, "
            f"'NaN'::numeric > 1.0 AS high FROM {table} WHERE id = 10"
        )
        sql_queries.append(
            f"SELECT CASE WHEN active THEN 1 ELSE id END, (SELECT count(*) FROM {table}), "
            f"DATE '2020-01-01' = DATE '2020-01-01' FROM {table} WHERE false"
        )
        sql_queries.append(
            f"SELECT 2147483648, -9223372036854775808, '9223372036854775807'::bigint "
            f"FROM {table} WHERE id = 10"
        )
        sql_queries.append(
            f"SELECT id BETWEEN 10 AND 11, id IN (10,NULL), id NOT IN (11,NULL), "
            f"id <> 10 FROM {table} WHERE id <= 11 ORDER BY id"
        )
        sql_queries.append(
            f"WITH ranked AS (SELECT id, ROW_NUMBER() OVER (PARTITION BY customer_id ORDER BY id DESC) AS rn "
            f"FROM {table}) SELECT id,rn FROM ranked WHERE rn <= 2 ORDER BY rn DESC,id"
        )
        sql_queries.append(
            f"SELECT sum(id * 1.25) = 93.75 AS revenue, avg(id) = 12.5 AS average, "
            f"sum(id::bigint) = 75 AS total, sum(id / NULLIF(customer_id,7)) = 6 AS ratio FROM {table}"
        )
        sql_queries.append(f"""SELECT lower(trim('  AbC  ') COLLATE "C") || 'λ' AS label,
                           'Abλ' LIKE 'A_%' AS matched, 'λ' NOT LIKE '__' AS short, 'λ' COLLATE "C" >= 'z' AS after_z FROM {table} WHERE id=10""")
        sql_queries.append(
            f"SELECT date_trunc('month', TIMESTAMP '2024-02-29 08:42:00') = TIMESTAMP '2024-02-01 00:00:00' AS month, "
            f"DATE '2024-03-01' - INTERVAL '1 day' = TIMESTAMP '2024-02-29 00:00:00' AS leap, "
            f"date_trunc('year', TIMESTAMPTZ '2023-12-31 23:30:00-02:00', 'UTC') = "
            f"TIMESTAMPTZ '2024-01-01 00:00:00Z' AS utc FROM {table} WHERE id=10"
        )
        sql_queries.append(
            f"SELECT AVG(id::numeric(10,2)) = 12.5 AS avg, "
            f"1.000000000000000000000000 / 3 = 0.333333333333333333333333 AS rounded "
            f"FROM {table}"
        )
        sql_queries.append(f"""WITH items AS (
              SELECT customer_id, id AS qty, 1.25 AS price, CASE WHEN active THEN 'paid' ELSE 'void' END AS status,
                     TIMESTAMP '2025-01-01 12:00:00' AS ordered_at FROM {table})
            SELECT customer_id, SUM(qty * price) = 12.50 AS ten_units FROM items
            WHERE status IN ('paid', 'shipped') AND ordered_at >= DATE '2025-01-01'
            GROUP BY customer_id ORDER BY customer_id""")
        sql_queries.append(
            f"SELECT id FROM {table} ORDER BY ROW_NUMBER() OVER "
            f"(PARTITION BY customer_id ORDER BY id DESC) DESC, id"
        )
        sql_queries.extend(
            [
                f"SELECT customer_id, count(*), count(active) FROM {table} GROUP BY customer_id",
                f"SELECT count(id) FROM {table} WHERE false HAVING count(*) = 0",
                f"SELECT customer_id FROM {table} WHERE false GROUP BY customer_id",
                f"SELECT active FROM {table} GROUP BY active HAVING count(customer_id) > 1",
                (
                    f"SELECT a.id, count(*), count(b.id) FROM {table} a LEFT JOIN {table} b "
                    "ON false GROUP BY a.id HAVING count(b.id) = 0"
                ),
            ]
        )
        sql_queries.extend(
            [
                f"SELECT sum(customer_id), min(customer_id), max(customer_id) FROM {table}",
                f"SELECT sum(id), min(id), max(id) FROM {table} WHERE false",
                f"SELECT sum(customer_id), min(customer_id), max(customer_id) FROM {table} WHERE customer_id IS NULL",
                (
                    f"SELECT q.label, sum(q.id) FROM (SELECT 'O''Brien λ' AS label, id FROM {table}) q "
                    "WHERE q.label = 'O''Brien λ' GROUP BY q.label HAVING sum(q.id) > 70"
                ),
                f"SELECT sum(2147483647) FROM {table}",
                f"SELECT customer_id, count(*) AS n FROM {table} GROUP BY customer_id ORDER BY n DESC",
                f"SELECT customer_id FROM {table} GROUP BY customer_id ORDER BY sum(customer_id) NULLS FIRST",
            ]
        )
        self.check_sql_queries(sql_queries, "translation.lean")

    def test_nested_slices_and_shared_cte_choices(self):
        table = "flame_fixture.orders"
        tied = f"SELECT id FROM {table} ORDER BY customer_id LIMIT 1"
        cases = [
            f"WITH q AS ({tied}) SELECT a.id, b.id FROM q a CROSS JOIN q b",
            f"WITH q AS NOT MATERIALIZED ({tied}) SELECT a.id, b.id FROM q a CROSS JOIN q b",
            f"SELECT q.id FROM (SELECT id FROM {table} ORDER BY id DESC LIMIT 1 OFFSET 1) q",
            f"SELECT id, ({tied}) AS picked FROM {table}",
            (
                f"WITH q AS MATERIALIZED ({tied}), r AS (SELECT id FROM q LIMIT 1) "
                "SELECT a.id, b.id FROM r a CROSS JOIN q b ORDER BY a.id"
            ),
            (
                f"WITH q AS ({tied}), r AS (WITH q AS ({tied}) SELECT id FROM q) "
                "SELECT a.id, b.id FROM r a CROSS JOIN q b"
            ),
            f"SELECT id FROM (SELECT DISTINCT id FROM {table} ORDER BY id LIMIT 1) q",
            f"({tied}) UNION ALL (SELECT id FROM {table} LIMIT 2)",
            f"SELECT id, count(*) FROM ({tied}) q GROUP BY ROLLUP (id)",
            f"SELECT id FROM {table} WHERE id IN ({tied})",
            f"SELECT q.id FROM (SELECT id FROM {table} ORDER BY id DESC) q",
            f"SELECT q.id FROM (SELECT id FROM {table} ORDER BY id DESC OFFSET 1) q",
            f"SELECT ROW_NUMBER() OVER () FROM ({tied}) q",
        ]
        self.check_sql_queries(cases, "nested_slices.lean")

    def test_outer_join_counts_and_bag_multiplicity(self):
        table = "flame_fixture.orders"
        self.check_sql_queries(
            [
                (
                    f"SELECT a.id, count(*) AS total, count(b.id) AS matches "
                    f"FROM {table} a LEFT JOIN {table} b ON false GROUP BY a.id"
                ),
                f"SELECT id FROM {table} UNION ALL SELECT id FROM {table}",
                f"SELECT id FROM {table} UNION SELECT id FROM {table}",
            ],
            "bags.lean",
        )

    def test_tuple_in_subquery_and_literal_tuples_evaluate_in_lean(self):
        table = "flame_fixture.orders"
        catalog = parse_catalog(yaml.safe_dump(CATALOG))
        sql_queries = [
            (
                f"SELECT id, (id, customer_id) IN ((10, 7), (11, NULL)) AS in_lit, "
                f"(id, customer_id) NOT IN ((10, 7), (11, NULL)) AS not_in_lit "
                f"FROM {table} ORDER BY id"
            ),
            (
                f"SELECT a.id, "
                f"(a.id, a.customer_id) IN (SELECT b.id, b.customer_id FROM {table} b WHERE b.active) AS in_subq, "
                f"(a.id, a.customer_id) NOT IN (SELECT b.id, b.customer_id FROM {table} b WHERE b.active) AS not_in_subq "
                f"FROM {table} a ORDER BY a.id"
            ),
        ]
        tables = relations_from_catalog(catalog)
        queries = [
            lower_query(
                bind_query(parse_sql_text(sql, Path(f"query{i}.sql")), tables)
            )
            for i, sql in enumerate(sql_queries)
        ]
        generated = emit_queries(queries, catalog, numbered=True)
        proof = """
namespace GeneratedSQL
open FlameCore

private def tupleRows : List (Row [⟨.int4, false⟩, ⟨.int4, true⟩, ⟨.bool, true⟩]) :=
  [ .cons (10 : Int32) (.cons (some (7 : Int32)) (.cons (some true) .nil))
  , .cons (11 : Int32) (.cons (some (7 : Int32)) (.cons (some false) .nil))
  , .cons (11 : Int32) (.cons none (.cons (some true) .nil))
  , .cons (12 : Int32) (.cons none (.cons (some false) .nil)) ]

private def tupleFixture : DatabaseInstance catalog
  | .flame_fixture_orders => Bag.ofList tupleRows

private def outRow (id : Int32) (a b : Option Bool) :
    Row [⟨.int4, false⟩, ⟨.bool, true⟩, ⟨.bool, true⟩] :=
  .cons id (.cons a (.cons b .nil))

-- (10, 7) matches (10, 7) -> (true, false)
-- (11, 7) vs (11, NULL) -> (none, none)
-- (11, NULL) vs (11, NULL) -> (none, none)
-- (12, NULL) mismatches both first components -> (false, true)
example : query0.Allows tupleFixture
    [ outRow 10 (some true) (some false)
    , outRow 11 none none
    , outRow 11 none none
    , outRow 12 (some false) (some true) ] := by
  refine ⟨tupleRows, ?_, by decide, rfl⟩
  rfl

-- Active rows in tupleFixture are (10, 7) and (11, NULL).
example : query1.Allows tupleFixture
    [ outRow 10 (some true) (some false)
    , outRow 11 none none
    , outRow 11 none none
    , outRow 12 (some false) (some true) ] := by
  have hInner :
      (Plan.project
        (Projection.cons (ScalarExpr.col (ColumnRef.at 0))
          (Projection.cons (ScalarExpr.col (ColumnRef.at 1)) .nil))
        (Plan.filter (ScalarExpr.col (ColumnRef.at 2))
          (Plan.scan (c := catalog) .flame_fixture_orders))).Allows
      tupleFixture
      bag[ .cons (10 : Int32) (.cons (some (7 : Int32)) .nil)
         , .cons (11 : Int32) (.cons none .nil) ] :=
    ⟨bag[tupleRows[0], tupleRows[2]], ⟨Bag.ofList tupleRows, rfl, rfl⟩, rfl⟩
  let step1 : List (Row ([⟨.int4, false⟩, ⟨.int4, true⟩, ⟨.bool, true⟩] ++ [⟨.bool, true⟩])) :=
    [ tupleRows[0].append (.cons (some true) .nil)
    , tupleRows[1].append (.cons none .nil)
    , tupleRows[2].append (.cons none .nil)
    , tupleRows[3].append (.cons (some false) .nil) ]
  let step2 : List (Row (([⟨.int4, false⟩, ⟨.int4, true⟩, ⟨.bool, true⟩] ++ [⟨.bool, true⟩]) ++ [⟨.bool, true⟩])) :=
    [ step1[0].append (.cons (some true) .nil)
    , step1[1].append (.cons none .nil)
    , step1[2].append (.cons none .nil)
    , step1[3].append (.cons (some false) .nil) ]
  refine ⟨step2, ?_, by decide, rfl⟩
  refine ⟨Bag.ofList step1, ⟨Bag.ofList tupleRows, rfl, tupleRows, step1, rfl, rfl, ?_⟩, step1, step2, rfl, rfl, ?_⟩
  · exact ⟨⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, trivial⟩
  · exact ⟨⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, ⟨_, _, hInner, rfl, rfl⟩, trivial⟩

end GeneratedSQL
"""
        check_lean(self, generated + "\n" + proof)

    def check_sql_queries(self, sql_queries: list[str], fixture: str) -> None:
        catalog = parse_catalog(yaml.safe_dump(CATALOG))
        tables = relations_from_catalog(catalog)
        queries = [
            lower_query(
                bind_query(parse_sql_text(sql, Path(f"query{index}.sql")), tables)
            )
            for index, sql in enumerate(sql_queries)
        ]
        generated = emit_queries(queries, catalog, numbered=True)
        proof = (FIXTURES / fixture).read_text(encoding="utf-8")
        check_lean(self, generated + "\n" + proof)
