import json
import subprocess
import tempfile
import unittest
from pathlib import Path

from pglast import parse_sql
from support import FIXTURES, LAKE, configure_lake, workspace, write

from flame.build import build_package
from flame.config import ProjectError
from flame.package import FlamePackage, ModelResource
from flame.translate import bind_workspace, emit_lean
from flame.verify import verify_project

SQL_HEADER = "/* ---\nmodel: reporting.events\nmaterialized: incremental\n--- */\n"
TABLE_HEADER = "/* ---\nmodel: reporting.events\nmaterialized: table\n--- */\n"
SPEC_HEADER = "/* --- model: reporting.events --- */\n"
LEAN_HEADER = "-- model: reporting.events\n"
CATALOG = """
sources:
  - name: sales
    tables:
      - name: events
        change: append_only
        columns: &fields [{name: id, data_type: int4, nullable: true}]
      - name: arrivals
        columns: *fields
models:
  - {schema: reporting, name: events, columns: *fields}
"""
SPEC = "SELECT NULL::int4 AS id\n"
PROOF = (FIXTURES / "incremental_proof.lean").read_text(encoding="utf-8")


class IncrementalTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for folder in ("queries", "specs", "proofs"):
            (self.root / folder).mkdir()
        self.write("flame.toml", 'name = "demo"\n')
        self.write("catalog.yaml", CATALOG)
        self.write("queries/events.sql", SQL_HEADER + "SELECT id FROM sales.events")
        self.write("specs/events.sql", SPEC_HEADER + SPEC)
        self.write("proofs/Events.lean", LEAN_HEADER + PROOF)
        configure_lake(self.root)

    def write(self, name, text):
        write(self.root, name, text)

    def refresh(self, incremental_yaml, select):
        self.write(
            "queries/events.incremental.sql",
            f"/* ---\nmodel: reporting.events\n{incremental_yaml}\n--- */\n{select}\n",
        )

    def test_refresh_proof_and_invalidation(self):
        self.write("queries/events.sql", SQL_HEADER + "SELECT NULL::int4 AS id")
        self.refresh(
            "incremental:\n  strategy: append\nproduces_change: append_only",
            "SELECT NULL::int4 AS id WHERE false",
        )
        project = workspace(self.root)
        package_path, _ = build_package(project, selected=["reporting.events"])
        pkg = FlamePackage.open(package_path)
        self.assertEqual(pkg.manifest.order, ["reporting.events"])
        resource = pkg.manifest.resources["reporting.events"]
        self.assertEqual(resource.kind, "model")
        self.assertIsNotNone(resource.incremental)
        assert resource.incremental is not None
        self.assertEqual(resource.incremental.strategy, "append")
        self.assertEqual(resource.incremental.keys, [])
        self.assertEqual(resource.incremental.model_inputs, [])
        self.assertIsInstance(resource, ModelResource)
        assert isinstance(resource, ModelResource)
        for action_name in ("full", "incremental"):
            with self.subTest(action=action_name):
                self.assertTrue(parse_sql(pkg.model_sql("reporting.events", action_name)))
        self.refresh("incremental:\n  strategy: append", "SELECT id FROM reporting.events")
        project = workspace(self.root)
        verification = verify_project(project, fail_on_error=False)
        entry = verification.models["reporting.events"]
        self.assertEqual(entry.status, "invalid")
        self.assertIsNotNone(entry.incremental_hash)
        self.assertIn(
            ".rows previous",
            (self.root / ".flame/Goals/Reporting/Events.lean").read_text(),
        )
        with self.assertRaises(ProjectError):
            verify_project(project, require_proofs=True)

    def test_keyed_writes(self):
        (self.root / "specs/events.sql").unlink()
        self.write(
            "catalog.yaml",
            CATALOG.split("models:", 1)[0].replace(
                "{name: id, data_type: int4, nullable: true}",
                "{name: site, data_type: int4, nullable: false}, {name: id, data_type: int4, nullable: true}, "
                "{name: amount, data_type: int4, nullable: false}",
            ),
        )
        self.write(
            "queries/events.sql",
            "/* ---\nmodel: reporting.events\nmaterialized: incremental\n--- */\nSELECT * FROM sales.events",
        )
        for name, duplicate, repeated_target in [
            ("merge", "none", "some bag[updated, updated]"),
            ("delete+insert", "some bag[b, updated, updated]", "some bag[updated]"),
        ]:
            with self.subTest(strategy=name):
                self.refresh(
                    f"incremental:\n  strategy: {name}\n  keys: [site, id]",
                    "WITH stored AS (SELECT * FROM reporting.events) SELECT * FROM stored",
                )
                project = workspace(self.root)
                emit_lean(project, bind_workspace(project))
                goal = (self.root / ".flame/Goals/Reporting/Events.lean").read_text()
                self.assertIn("def Goal : Prop := IncrementalGoal\n", goal)
                # Check concrete results using the generated strategy and the actual self-read.
                path = self.root / "Check.lean"
                path.write_text(
                    f"""
import Goals.Reporting.Events
open FlameCore Catalog Catalog.Models.Reporting.Events Incremental.Reporting.Events
private def row (site : Int32) (id : Option Int32) (amount : Int32) : Row OutputSchema :=
  .cons site (.cons id (.cons amount .nil))
private abbrev a := row 1 (some 1) 10
private abbrev b := row 2 (some 1) 10
private abbrev updated := row 1 (some 1) 20
private abbrev missingId := row 1 none 10
example : strategy.apply bag[b, a] bag[updated] = some bag[b, updated] := by decide
example : strategy.apply bag[b, a] bag[updated, updated] = {duplicate} := by decide
example : strategy.apply bag[a, a] bag[updated] = {repeated_target} := by decide
example : strategy.apply bag[b] bag[a] = some bag[b, a] := by decide
example : strategy.apply bag[a] bag[] = some bag[a] := by decide
example : strategy.apply bag[missingId] bag[missingId] = some bag[missingId, missingId] := by decide
example : (query bag[b, a]).Allows (fun _ => ∅) [b, a] :=
  ⟨bag[b, a], ⟨bag[b, a], rfl, rfl⟩, rfl⟩
""",
                    encoding="utf-8",
                )
                pkg_path, _ = build_package(
                    project, selected=["reporting.events"], allow_unverified=True
                )
                pkg = FlamePackage.open(pkg_path)
                inc_sql = pkg.model_sql("reporting.events", "incremental")
                self.assertIn(
                    'target."site" = batch."site" AND target."id" = batch."id"', inc_sql
                )
                self.assertTrue(parse_sql(inc_sql))
                subprocess.run(
                    [LAKE, "build", "+Goals.Reporting.Events"],
                    cwd=self.root,
                    check=True,
                )
                subprocess.run(
                    [LAKE, "env", "lean", str(path)], cwd=self.root, check=True
                )

    def test_incremental_proof_without_a_spec(self):
        (self.root / "specs/events.sql").unlink()
        self.write("catalog.yaml", CATALOG.split("models:", 1)[0])
        self.write("queries/events.sql", SQL_HEADER + "SELECT NULL::int4 AS id")
        self.refresh(
            "incremental:\n  strategy: append\nproduces_change: append_only",
            "SELECT NULL::int4 AS id WHERE false",
        )
        self.write(
            "proofs/Events.lean",
            LEAN_HEADER
            + PROOF.split("theorem correct", 1)[0]
            + """
theorem correct : Goals.Reporting.Events.Goal := ⟨preserves, produces⟩
end Proofs.Reporting.Events
""",
        )
        project = workspace(self.root)
        verification = verify_project(project, require_proofs=True)
        entry = verification.models["reporting.events"]
        self.assertIsNone(entry.spec_hash)
        self.assertEqual(entry.status, "verified")
        generated = (self.root / ".flame/Goals/Reporting/Events.lean").read_text()
        self.assertIn(".preserves Queries.Reporting.Events.query", generated)
        self.assertIn("Catalog.ValidChange", generated)
        self.assertIn(
            "def Goal : Prop := IncrementalGoal ∧ ProducesChangeGoal", generated
        )

    def test_scoped_output_goal_uses_batch_keys(self):
        (self.root / "specs/events.sql").unlink()
        self.write(
            "catalog.yaml",
            CATALOG.split("models:", 1)[0].replace(
                "{name: id, data_type: int4, nullable: true}",
                "{name: site, data_type: int4, nullable: false}, "
                "{name: id, data_type: int4, nullable: false}",
            ),
        )
        self.write(
            "queries/events.sql",
            "/* ---\nmodel: reporting.events\nmaterialized: incremental\n--- */\nSELECT 1 AS site, 1 AS id",
        )
        self.refresh(
            "incremental:\n  strategy: merge\n  keys: [site]\nproduces_change: {scoped: [id]}",
            "SELECT 1 AS site, 2 AS id",
        )
        project = workspace(self.root)
        emit_lean(project, bind_workspace(project))
        subprocess.run(
            [LAKE, "build", "+Goals.Reporting.Events"], cwd=self.root, check=True
        )
        self.write(
            "Check.lean",
            """
import Goals.Reporting.Events
open FlameCore Catalog Catalog.Models.Reporting.Events
private def db : DatabaseInstance catalog := fun _ => ∅
private def item (id : Int32) : Row OutputSchema := .cons (1 : Int32) (.cons id .nil)

-- The merge updates site 1, but removes an old row with id 1 even though
-- the batch only contains id 2. That violates the declared output scope.
example : ¬ Goals.Reporting.Events.ProducesChangeGoal := by
  intro goal
  have full : Queries.Reporting.Events.query.asRelation db bag[item 1] :=
    ⟨[item 1], ⟨bag[.nil], rfl, rfl⟩, rfl⟩
  have batch : (Incremental.Reporting.Events.query bag[item 1]).asRelation db bag[item 2] :=
    ⟨[item 2], ⟨bag[.nil], rfl, rfl⟩, rfl⟩
  have h := goal db db trivial trivial ⟨⟨∅, rfl⟩⟩ bag[item 1] full bag[item 2] batch bag[item 2] (by decide)
  have impossible := congrArg Bag.length h
  change 1 = 0 at impossible
  contradiction
""",
        )
        subprocess.run([LAKE, "env", "lean", "Check.lean"], cwd=self.root, check=True)

    def test_invalid_headers_and_schema(self):
        for header, sql, error in [
            (
                "incremental:\n  strategy: upsert",
                "SELECT id FROM sales.events",
                "strategy: Input should be",
            ),
            (
                "incremental:\n  strategy: merge",
                "SELECT id FROM sales.events",
                "expected keys",
            ),
            (
                "incremental:\n  strategy: append\n  keys: [id]",
                "SELECT id FROM sales.events",
                "append",
            ),
            (
                "incremental:\n  strategy: merge\n  keys: [missing]",
                "SELECT id FROM sales.events",
                "unknown incremental key",
            ),
            (
                "incremental:\n  strategy: append",
                "SELECT 1 AS other FROM sales.events",
                "SQL output",
            ),
        ]:
            with self.subTest(header=header):
                self.refresh(header, sql)
                with self.assertRaisesRegex(ProjectError, error):
                    bind_workspace(workspace(self.root))

    def test_output_contract_requires_refresh(self):
        self.write(
            "queries/events.sql",
            "/* ---\nmodel: reporting.events\nmaterialized: table\nproduces_change: append_only\n--- */\n"
            "SELECT id FROM sales.events",
        )
        with self.assertRaisesRegex(
            ProjectError,
            "produces_change can only be declared on an incremental refresh file",
        ):
            workspace(self.root)
        self.write("queries/events.sql", TABLE_HEADER + "SELECT id FROM sales.events")
        self.assertFalse(workspace(self.root).incremental_queries)

    def test_incremental_tracks_linked_model_contract(self):
        self.write(
            "catalog.yaml",
            CATALOG.replace("change: append_only", "change: {scoped: [id]}")
            + "  - {schema: reporting, name: batch, columns: *fields}\n",
        )
        self.write(
            "queries/batch.sql",
            "/* ---\nmodel: reporting.batch\nmaterialized: incremental\n--- */\nSELECT id FROM sales.arrivals",
        )
        self.write(
            "queries/batch.incremental.sql",
            "/* ---\nmodel: reporting.batch\nincremental:\n  strategy: append\nproduces_change: {scoped: [id]}\n--- */\nSELECT id FROM sales.arrivals WHERE false",
        )
        self.write("queries/events.sql", SQL_HEADER + "SELECT id FROM reporting.batch")
        self.write(
            "specs/batch.sql",
            "/* --- model: reporting.batch --- */\n" + SPEC,
        )
        self.refresh(
            "incremental:\n  strategy: append",
            "SELECT id FROM reporting.batch WHERE id > 1 "
            "UNION ALL SELECT id FROM reporting.events WHERE false",
        )
        project = workspace(self.root)
        bound = bind_workspace(project)
        emit_lean(project, bound)
        self.assertEqual(
            [str(model) for model in bound.order],
            ["reporting.batch", "reporting.events"],
        )
        generated = (self.root / ".flame/Goals/Reporting/Events.lean").read_text()
        self.assertIn("Catalog.ValidChange changed_sales_events", generated)
        self.assertIn(
            ".derive Queries.Reporting.Batch.query Queries.Reporting.Batch.query "
            "Catalog.Models.Reporting.Batch.changeStep fun input0Before input0After t =>",
            generated,
        )
        self.assertIn("(Queries.Reporting.Events.query input0After)", generated)
        self.assertNotIn("Specs.Reporting.Batch", generated)
        subprocess.run(
            [LAKE, "build", "+Goals.Reporting.Events"], cwd=self.root, check=True
        )
