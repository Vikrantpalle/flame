import FlameCore.Model.Bag
import FlameCore.Model.Rows

namespace FlameStd

open FlameCore

/-- Count rows as SQL `int8` (`Int`). -/
def count (xs : Bag α) : Int :=
  Int.ofNat xs.length

/-- Count rows matching a predicate as SQL `int8` (`Int`). -/
def countIf (xs : Bag α) (p : α → Bool) : Int :=
  Int.ofNat (xs.countP p)

/-- Sum a bag of integers (`0` on empty). -/
def sumInt (xs : Bag Int) : Int :=
  xs.sumInt

/-- Standard SQL `SUM(numeric)`: ignores `NULL`s and returns `none` if no non-null values exist. -/
def sumNumeric (xs : Bag (Option PgNumeric)) : Option PgNumeric :=
  (xs.filterMap id).fold1 PgNumeric.add PgNumeric.add_comm PgNumeric.add_assoc

private theorem sumNumericAll_step_comm (a b acc : Option PgNumeric) :
    (do let v ← a; let total ← (do let v' ← b; let t ← acc; pure (v'.add t)); pure (v.add total)) =
    (do let v ← b; let total ← (do let v' ← a; let t ← acc; pure (v'.add t)); pure (v.add total)) := by
  cases a <;> cases b <;> cases acc <;> simp [Bind.bind, Option.bind, Pure.pure]
  rename_i x y z
  rw [← PgNumeric.add_assoc, PgNumeric.add_comm x y, PgNumeric.add_assoc]

/-- All-present numeric sum: returns `some 0` on empty, propagates `none` if any value is `none`. -/
def sumNumericAll (xs : Bag (Option PgNumeric)) : Option PgNumeric :=
  xs.foldr (fun x acc => do
    let v ← x
    let total ← acc
    pure (v.add total)) sumNumericAll_step_comm (some PgNumeric.zero)

/-- Inclusive range check `lo ≤ x ∧ x ≤ hi` (like SQL `BETWEEN`). -/
def between [LE α] [DecidableRel ((· : α) ≤ ·)] (x lo hi : α) : Bool :=
  decide (lo ≤ x ∧ x ≤ hi)

end FlameStd
