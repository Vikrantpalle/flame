import unittest

import yaml
from support import check_lean

from flame.catalog import CatalogError, ChangeContract, parse_catalog
from flame.catalog_emit import emit_catalog_lean, fingerprint, table_ids

COLUMNS = [
    {"name": "id", "data_type": "int4", "nullable": False},
    {"name": "site", "data_type": "text", "nullable": True},
]
MISSING = object()


def entry(name, field, value, columns=COLUMNS):
    result = {"name": name, "columns": columns}
    if value is not MISSING:
        result[field] = value
    return result


def catalog_with(value=MISSING):
    return parse_catalog(
        yaml.safe_dump(
            {
                "sources": [
                    {"name": "raw", "tables": [entry("events", "change", value)]}
                ],
                "models": [entry("events", "produces_change", value)],
            }
        )
    )


class ChangeContractTests(unittest.TestCase):
    def test_parse_contracts(self):
        for value, expected in (
            (MISSING, None),
            ("arbitrary", ChangeContract("arbitrary")),
            ("append_only", ChangeContract("append_only")),
            ({"watermark": "id"}, ChangeContract("watermark", ("id",))),
            ({"scoped": ["site", "id"]}, ChangeContract("scoped", ("site", "id"))),
        ):
            with self.subTest(value=value):
                catalog = catalog_with(value)
                self.assertEqual(catalog.sources[0].change_contract, expected)
                self.assertEqual(catalog.models[0].change_contract, expected)

    def test_reject_invalid_contracts_on_sources_and_models(self):
        cases = [
            (None, "omit the field"),
            ("watermark", "append_only"),
            ({"watermark": "id", "scoped": ["id"]}, "Extra inputs are not permitted"),
            ({"watermark": ["id"]}, "watermark: Input should be a valid string"),
            ({"watermark": "unknown"}, "unknown watermark column"),
            ({"scoped": "id"}, "scoped: Input should be a valid list"),
            ({"scoped": []}, "scoped: List should have at least 1 item"),
            ({"scoped": ["unknown"]}, "unknown or repeated"),
            ({"scoped": ["id", "id"]}, "unknown or repeated"),
        ]
        for dtype in ("bool", "text", "numeric"):
            cases.append(({"watermark": dtype}, f"has type {dtype}"))
        columns = COLUMNS + [
            {"name": dtype, "data_type": dtype, "nullable": False}
            for dtype in ("bool", "text", "numeric")
        ]
        for value, message in cases:
            for field in ("change", "produces_change"):
                declaration = entry("events", field, value, columns)
                data = (
                    {"sources": [{"name": "raw", "tables": [declaration]}]}
                    if field == "change"
                    else {"models": [declaration]}
                )
                with (
                    self.subTest(field=field, value=value),
                    self.assertRaisesRegex(CatalogError, message),
                ):
                    parse_catalog(yaml.safe_dump(data))

    def test_queries_cannot_declare_produces_change(self):
        data = {"queries": [entry("events", "produces_change", "append_only")]}
        with self.assertRaises(CatalogError):
            parse_catalog(yaml.safe_dump(data))

    def test_fingerprint_records_only_constrained_changes(self):
        def identity(value=MISSING):
            sources = catalog_with(value).sources
            return fingerprint(sources, table_ids(sources))

        self.assertEqual(identity(), identity("arbitrary"))
        self.assertEqual(
            emit_catalog_lean(catalog_with()),
            emit_catalog_lean(catalog_with("arbitrary")),
        )
        self.assertIn(
            "def ValidChange (_ _ : DatabaseInstance catalog) : Prop := True",
            emit_catalog_lean(catalog_with()),
        )
        self.assertEqual(
            len(
                {
                    identity(),
                    identity("append_only"),
                    identity({"watermark": "id"}),
                    identity({"scoped": ["id", "site"]}),
                    identity({"scoped": ["site", "id"]}),
                }
            ),
            5,
        )

    def test_generated_contracts_compile(self):
        tables = []
        models = []
        for name, value in (
            ("appended", "append_only"),
            ("scoped", {"scoped": ["site", "id"]}),
            ("single", {"scoped": ["id"]}),
            ("unconstrained", "arbitrary"),
        ):
            tables.append(entry(name, "change", value))
            models.append(entry(name, "produces_change", value))
        for dtype in ("int4", "int8", "date", "timestamp", "timestamptz"):
            value = {"watermark": "mark"}
            required = COLUMNS + [
                {"name": "mark", "data_type": dtype, "nullable": False}
            ]
            nullable = COLUMNS + [
                {"name": "mark", "data_type": dtype, "nullable": True}
            ]
            tables.append(entry(dtype, "change", value, required))
            models.append(entry(dtype, "produces_change", value, nullable))

        catalog = parse_catalog(
            yaml.safe_dump(
                {
                    "sources": [{"name": "raw", "tables": tables}],
                    "models": models,
                }
            )
        )
        checks = """
open FlameCore Catalog
#check Catalog.ValidChange
#check Catalog.ValidChange.raw_int4_change
#check Catalog.ValidChange.raw_scoped_change
#check Catalog.Models.Public.Appended.producesChange
#check Catalog.Models.Public.Int4.producesChange
#check Catalog.Models.Public.Scoped.producesChange

example (cs : (String × Int32) → Bool) (ci : Int32 → Bool)
    (before after : DatabaseInstance catalog)
    (h : Catalog.ValidChange cs ci before after) :
    ChangeContract.appendOnly (before .raw_appended) (after .raw_appended) :=
  h.raw_appended_change

open Catalog.Models.Public.Scoped in
example (h : producesChange (fun _ => false) bag[.cons (1 : Int32) (.cons (some "a") .nil)] ∅) : False := by
  have impossible := congrArg Bag.length h
  change 1 = 0 at impossible
  contradiction
"""
        check_lean(self, emit_catalog_lean(catalog) + checks)
