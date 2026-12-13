import subprocess
import tempfile
import unittest
from pathlib import Path

from support import LAKE, ROOT, write


def build_std() -> None:
    result = subprocess.run(
        [LAKE, "build", "FlameStd"],
        check=False,
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise RuntimeError(result.stdout)


def run_lean(source: str) -> subprocess.CompletedProcess[str]:
    build_std()
    with tempfile.TemporaryDirectory() as directory:
        path = write(Path(directory), "CheckStd.lean", source)
        return subprocess.run(
            [LAKE, "env", "lean", path],
            check=False,
            cwd=ROOT,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )


BASE_CATALOG = """\
import FlameStd.Spec

namespace StdTest
open FlameCore FlameStd

inductive TableId where
  | events
  | shots

def table : TableId → TableDef
  | .events =>
    ⟨"raw.events",
     [⟨.int8, false⟩, ⟨.text, false⟩, ⟨.int4, false⟩, ⟨.int8, true⟩],
     #v["match_id", "event_id", "event_index", "team_id"]⟩
  | .shots =>
    ⟨"raw.shots",
     [⟨.int8, false⟩, ⟨.text, false⟩, ⟨.numeric, true⟩, ⟨.int4, false⟩],
     #v["match_id", "event_id", "xg", "outcome_id"]⟩

def catalog : Catalog := ⟨TableId, table⟩

def fixture : DatabaseInstance catalog
  | .events =>
    [ row[(1 : Int), "e1", (1 : Int32), some (10 : Int)]
    , row[(1 : Int), "e2", (2 : Int32), some (10 : Int)]
    , row[(1 : Int), "e3", (3 : Int32), none] ]
  | .shots =>
    [ row[(1 : Int), "e1", some (PgNumeric.ofScaled 25 2), (97 : Int32)]
    , row[(1 : Int), "e2", some (PgNumeric.ofScaled 50 2), (100 : Int32)] ]
"""


class FlameStdTests(unittest.TestCase):
    def test_spec_primitives_and_macros(self):
        source = (
            BASE_CATALOG
            + """
-- col! elaborates directly to literal `r.inner.get (ColumnRef.at i)` (zero unfolding)
example (r : NamedRow (table .events).schema (table .events).columnNames.toList) :
    col! r "event_index" = r.inner.get (ColumnRef.at 2) := rfl

example : colRef! (table .shots) "xg" = ColumnRef.at 2 := rfl

-- row[...] and row[...; tail]
example : (row[(1 : Int), "a"] : Row [⟨.int8, false⟩, ⟨.text, false⟩]) =
    (Row.cons (1 : Int) (Row.cons "a" Row.nil) : Row [⟨.int8, false⟩, ⟨.text, false⟩]) := rfl
example :
    let tail : Row [⟨.int4, false⟩] := row[(5 : Int32)]
    (row[(1 : Int), "a"; tail] : Row [⟨.int8, false⟩, ⟨.text, false⟩, ⟨.int4, false⟩]) =
      (Row.cons (1 : Int) (Row.cons "a" (Row.cons (5 : Int32) Row.nil)) :
        Row [⟨.int8, false⟩, ⟨.text, false⟩, ⟨.int4, false⟩]) := rfl

-- innerJoin + col! + row! (with out-of-order named fields) + Spec.unordered
abbrev OutSchema : RowSchema :=
  [⟨.int8, false⟩, ⟨.text, false⟩, ⟨.numeric, true⟩, ⟨.numeric, true⟩]

def outNames : Vector String OutSchema.length :=
  #v["match_id", "event_id", "xg", "cum_xg"]

def timelineSpec : ResultSpec catalog OutSchema :=
  Spec.unordered outNames fun db =>
    let events := (fromTable db .events).as "e"
    let shots  := (fromTable db .shots).as "s"
    whenExists events <|
      let joined := innerJoin events shots
        (fun e => (col! e "e.match_id", col! e "e.event_id"))
        (fun s => (col! s "s.match_id", col! s "s.event_id"))
      joined.map fun r =>
        let cum :=
          (runningWindow joined (fun x => col! x "e.team_id") (fun x => col! x "e.event_index") r)
            |>.bind (fun grp => sumNumericAll (grp.map fun x => col! x "s.xg"))
        -- Supply fields out of order and mix ident & string keys:
        row! outNames {
          cum_xg   := cum,
          "xg"     := col! r "s.xg",
          event_id := col! r "e.event_id",
          match_id := col! r "e.match_id",
        }

example : timelineSpec.allows fixture
    [ row[(1 : Int), "e2", some (PgNumeric.ofScaled 50 2), some (PgNumeric.ofScaled 75 2)]
    , row[(1 : Int), "e1", some (PgNumeric.ofScaled 25 2), some (PgNumeric.ofScaled 25 2)] ] := by
  change List.Perm _ _
  decide

-- leftJoin automatically makes right-hand columns nullable and pads unmatched rows with none
def leftJoinedOutcomes (db : DatabaseInstance catalog) : List (String × Option Int32) :=
  let events := (fromTable db .events).as "e"
  let shots  := (fromTable db .shots).as "s"
  (leftJoin events shots
    (fun e => (col! e "e.match_id", col! e "e.event_id"))
    (fun s => (col! s "s.match_id", col! s "s.event_id"))).map fun r =>
      (col! r "e.event_id", col! r "s.outcome_id")

example : leftJoinedOutcomes fixture =
    [("e1", some 97), ("e2", some 100), ("e3", none)] := by
  decide

-- whereIn, whereNotIn, groupBy, count, countIf, sumInt, sumNumeric, between
example :
    let events := fromTable fixture .events
    let shots  := fromTable fixture .shots
    (whereIn events shots (fun e => col! e "event_id") (fun s => col! s "event_id")).length = 2 ∧
    (whereNotIn events shots (fun e => col! e "event_id") (fun s => col! s "event_id")).length = 1 := by
  decide

example :
    let events := fromTable fixture .events
    let groups := groupBy events (fun e => col! e "team_id")
    groups.map (fun (k, g) => (k, count g)) = [(some (10 : Int), 2), (none, 1)] := by
  decide

example :
    let shots := fromTable fixture .shots
    countIf shots (fun s => col! s "outcome_id" == 97) = 1 ∧
    sumInt [1, 2, 3] = 6 ∧
    sumNumeric [some (PgNumeric.ofScaled 25 2), none, some (PgNumeric.ofScaled 50 2)] =
      some (PgNumeric.ofScaled 75 2) ∧
    sumNumeric [none, none] = none ∧
    sumNumericAll [some (PgNumeric.ofScaled 25 2), none] = none ∧
    sumNumericAll [] = some PgNumeric.zero ∧
    between (2 : Int32) 1 4 = true ∧
    between (5 : Int32) 1 4 = false := by
  decide

-- project + select! creates a clean NamedTable (like a SQL CTE) that can be aliased & joined again
def shotSummaryCte (db : DatabaseInstance catalog) :=
  let events := (fromTable db .events).as "e"
  let shots  := (fromTable db .shots).as "s"
  let joined := innerJoin events shots
    (fun e => (col! e "e.match_id", col! e "e.event_id"))
    (fun s => (col! s "s.match_id", col! s "s.event_id"))
  project joined fun r =>
    select! {
      event_id := col! r "e.event_id",
      xg       := col! r "s.xg",
    }

example :
    let cte := (shotSummaryCte fixture).as "c"
    let ev  := (fromTable fixture .events).as "e"
    let rejoined := innerJoin cte ev (fun c => col! c "c.event_id") (fun e => col! e "e.event_id")
    rejoined.map (fun r => (col! r "c.event_id", col! r "c.xg", col! r "e.event_index")) =
      [ ("e1", some (PgNumeric.ofScaled 25 2), (1 : Int32))
      , ("e2", some (PgNumeric.ofScaled 50 2), (2 : Int32)) ] := by
  decide

-- Spec.ordered, Spec.exact, assuming
def orderedIds : ResultSpec catalog [⟨.text, false⟩] :=
  let base : ResultSpec catalog [⟨.text, false⟩] :=
    Spec.ordered (c := catalog) (s := [⟨.text, false⟩]) #v["event_id"]
      (fun db => (fromTable db .events).map fun e => row[col! e "event_id"])
      (fun a b =>
        let sa : String := a.get (ColumnRef.at 0)
        let sb : String := b.get (ColumnRef.at 0)
        decide (sa ≤ sb))
  base.assuming (fun _ => True)

example : orderedIds.allows fixture [row["e1"], row["e2"], row["e3"]] := by
  simp [orderedIds]
  decide

end StdTest
"""
        )
        result = run_lean(source)
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_col_macro_rejects_unknown_column(self):
        source = (
            BASE_CATALOG
            + """
def bad (r : NamedRow (table .events).schema (table .events).columnNames.toList) :=
  col! r "nonexistent"
end StdTest
"""
        )
        result = run_lean(source)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('column "nonexistent" not found', result.stdout)

    def test_row_macro_rejects_missing_unknown_and_duplicate_columns(self):
        missing = (
            BASE_CATALOG
            + """
def bad : Row [⟨.int8, false⟩, ⟨.text, false⟩] :=
  row! #v["match_id", "event_id"] { match_id := (1 : Int) }
end StdTest
"""
        )
        res = run_lean(missing)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn("missing columns in row!", res.stdout)

        unknown = (
            BASE_CATALOG
            + """
def bad : Row [⟨.int8, false⟩] :=
  row! #v["match_id"] { match_id := (1 : Int), extra := (2 : Int) }
end StdTest
"""
        )
        res = run_lean(unknown)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn('unknown column "extra"', res.stdout)

        dup = (
            BASE_CATALOG
            + """
def bad : Row [⟨.int8, false⟩] :=
  row! #v["match_id"] { match_id := (1 : Int), match_id := (2 : Int) }
end StdTest
"""
        )
        res = run_lean(dup)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn('duplicate column "match_id"', res.stdout)

    def test_col_macro_rejects_ambiguous_column_and_select_rejects_duplicates(self):
        ambiguous = (
            BASE_CATALOG
            + """
def bad (db : DatabaseInstance catalog) :=
  let joined := innerJoin (fromTable db .events) (fromTable db .shots)
    (fun e => col! e "event_id") (fun s => col! s "event_id")
  joined.map fun r => col! r "match_id"
end StdTest
"""
        )
        res = run_lean(ambiguous)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn('ambiguous column "match_id"', res.stdout)

        dup_select = (
            BASE_CATALOG
            + """
def bad :=
  select! { a := (1 : Int), a := (2 : Int) }
end StdTest
"""
        )
        res = run_lean(dup_select)
        self.assertNotEqual(res.returncode, 0)
        self.assertIn('duplicate column "a" in select!', res.stdout)
