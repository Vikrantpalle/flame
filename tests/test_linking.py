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
  - {schema: analytics, name: mart, columns: *fields}
  - {schema: analytics, name: unrelated, columns: *fields}
""",
            )
            extracted = "/* ---\nmodel: analytics.extracted\nmaterialized: table\n--- */\n"
            write(
                root, "queries/extracted.sql", extracted + "SELECT id FROM raw.events"
            )
            write(
                root,
                "queries/intermediate.sql",
                "/* ---\nmodel: analytics.intermediate\nmaterialized: table\n--- */\nSELECT id FROM analytics.extracted",
            )
            write(
                root,
                "queries/mart.sql",
                "/* ---\nmodel: analytics.mart\nmaterialized: table\n--- */\nSELECT id FROM analytics.intermediate",
            )
            write(
                root,
                "queries/unrelated.sql",
                "/* ---\nmodel: analytics.unrelated\nmaterialized: table\n--- */\nSELECT 0 AS id",
            )
            write(
                root,
                "specs/mart.sql",
                "/* --- model: analytics.mart --- */\nSELECT id FROM raw.events\n",
            )
            write(
                root,
                "specs/unrelated.sql",
                "/* --- model: analytics.unrelated --- */\nSELECT 0 AS id\n",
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

    def test_spec_mirror_intermediate_model_verifies_in_lean(self):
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
  - {schema: analytics, name: mart, columns: *fields}
""",
            )
            write(
                root,
                "queries/mart.sql",
                "/* ---\nmodel: analytics.mart\nmaterialized: table\n--- */\nSELECT id FROM raw.events\n",
            )
            write(
                root,
                "specs/stage.sql",
                "/* --- model: spec_stage.events --- */\nSELECT id FROM raw.events\n",
            )
            write(
                root,
                "specs/mart.sql",
                "/* --- model: analytics.mart --- */\nSELECT id FROM spec_stage.events\n",
            )
            write(
                root,
                "proofs/Mart.lean",
                """-- model: analytics.mart
import Goals.Analytics.Mart

namespace Proofs.Analytics.Mart
open FlameCore Catalog Catalog.Models.Analytics.Mart

private theorem projectRow (row : Row OutputSchema) :
    Row.cons (row.get (ColumnRef.at 0)) .nil = row := by
  cases row with | cons _ tail => cases tail; rfl

private theorem scan (q : Plan catalog OutputSchema) (db : DatabaseInstance catalog)
    (input output : Bag (Row OutputSchema))
    (h : ∀ rows, q.Allows db rows ↔ rows = input) :
    (Plan.project (.cons (.col (ColumnRef.at 0)) .nil) q).Allows db output ↔
      output = input := by
  change (∃ rows : Bag (Row OutputSchema), q.Allows db rows ∧
    output = rows.map (fun row => .cons (row.get (ColumnRef.at 0)) .nil)) ↔ _
  have mapProject (rows : Bag (Row OutputSchema)) :
      rows.map (fun row => Row.cons (row.get (ColumnRef.at 0)) .nil) = rows := by
    have hfn : (fun (row : Row OutputSchema) => Row.cons (row.get (ColumnRef.at 0)) .nil) = id :=
      funext projectRow
    rw [hfn, Bag.map_id]
  simp only [mapProject]
  exact ⟨fun ⟨rows, hrows, ho⟩ => ho.trans ((h rows).mp hrows),
    fun ho => ⟨input, (h input).mpr rfl, ho⟩⟩

theorem correct : Goals.Analytics.Mart.Goal := by
  intro specInput0
  refine ⟨rfl, ?_⟩
  intro db ⟨_, hSpecStage⟩ rows hQuery
  simp only [Specs.SpecStage.Events.query, QueryResult.asRelation_unordered] at hSpecStage
  have hs : specInput0 = db .raw_events :=
    (scan (.scan (c := catalog) TableId.raw_events) db _ specInput0 (fun _ => Iff.rfl)).mp hSpecStage
  have hr : Bag.ofList rows = db .raw_events :=
    (scan (.scan (c := catalog) TableId.raw_events) db _ (Bag.ofList rows) (fun _ => Iff.rfl)).mp hQuery
  exact (scan (.rows specInput0) db specInput0 (Bag.ofList rows) (fun _ => Iff.rfl)).mpr (hr.trans hs.symm)

end Proofs.Analytics.Mart
""",
            )
            result = run_flame(root, "build", "analytics.mart")
            self.assertEqual(result.returncode, 0, result.stderr)
