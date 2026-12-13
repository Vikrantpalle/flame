import FlameCore.Model.Rows

namespace FlameStd

open FlameCore

/-- Count rows as SQL `int8` (`Int`). -/
def count (xs : List α) : Int :=
  Int.ofNat xs.length

/-- Count rows matching a predicate as SQL `int8` (`Int`). -/
def countIf (xs : List α) (p : α → Bool) : Int :=
  Int.ofNat (xs.countP p)

/-- Sum a list of integers (`0` on empty). -/
def sumInt (xs : List Int) : Int :=
  xs.foldl (· + ·) 0

/-- Standard SQL `SUM(numeric)`: ignores `NULL`s and returns `none` if no non-null values exist. -/
def sumNumeric (xs : List (Option PgNumeric)) : Option PgNumeric :=
  match xs.filterMap id with
  | [] => none
  | y :: ys => some (ys.foldl PgNumeric.add y)

/-- All-present numeric sum: returns `some 0` on empty, propagates `none` if any value is `none`. -/
def sumNumericAll (xs : List (Option PgNumeric)) : Option PgNumeric :=
  xs.foldr (fun x acc => do
    let v ← x
    let total ← acc
    pure (v.add total)) (some PgNumeric.zero)

/-- Inclusive range check `lo ≤ x ∧ x ≤ hi` (like SQL `BETWEEN`). -/
def between [LE α] [DecidableRel ((· : α) ≤ ·)] (x lo hi : α) : Bool :=
  decide (lo ≤ x ∧ x ≤ hi)

end FlameStd
