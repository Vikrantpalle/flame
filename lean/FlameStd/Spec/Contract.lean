import FlameCore.Spec

namespace FlameStd

open FlameCore

namespace Spec

/-- Unordered query spec: allows any output list whose bag equals `expected db`. -/
def unordered (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s)) : ResultSpec c s :=
  { columnNames, allows := fun db rows => Bag.ofList rows = expected db }

/-- Ordered query spec (ties unconstrained): allows any output list whose bag equals `expected db`
and that is pairwise ordered by `precedes`. -/
def ordered (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s))
    (precedes : Row s → Row s → Bool) : ResultSpec c s :=
  { columnNames
    allows := fun db rows =>
      Bag.ofList rows = expected db ∧ rows.Pairwise (fun a b => precedes a b = true) }

/-- Exact sequence spec: allows only the exact expected row list. -/
def exact (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → List (Row s)) : ResultSpec c s :=
  { columnNames, allows := fun db rows => rows = expected db }

@[simp] theorem unordered_allows (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s))
    (db : DatabaseInstance c) (rows : List (Row s)) :
    (unordered columnNames expected).allows db rows ↔ Bag.ofList rows = expected db :=
  Iff.rfl

@[simp] theorem ordered_allows (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s))
    (precedes : Row s → Row s → Bool)
    (db : DatabaseInstance c) (rows : List (Row s)) :
    (ordered columnNames expected precedes).allows db rows ↔
      Bag.ofList rows = expected db ∧ rows.Pairwise (fun a b => precedes a b = true) :=
  Iff.rfl

@[simp] theorem exact_allows (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → List (Row s))
    (db : DatabaseInstance c) (rows : List (Row s)) :
    (exact columnNames expected).allows db rows ↔ rows = expected db :=
  Iff.rfl

/-- Every `Spec.unordered` contract is satisfiable on any database instance. -/
theorem unordered_satisfiable (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s)) (db : DatabaseInstance c) :
    ∃ output, (unordered columnNames expected).allows db output := by
  obtain ⟨xs, hxs⟩ := Bag.exists_rep (expected db)
  exact ⟨xs, hxs.symm⟩

/-- Every `Spec.exact` contract is satisfiable on any database instance. -/
theorem exact_satisfiable (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → List (Row s)) (db : DatabaseInstance c) :
    ∃ output, (exact columnNames expected).allows db output :=
  ⟨expected db, rfl⟩

/-- Reading an unordered spec as a relation leaves its allowed bags unchanged. -/
theorem unordered_asRelation (columnNames : Vector String s.length)
    (expected : DatabaseInstance c → Bag (Row s))
    (db : DatabaseInstance c) (rows : List (Row s)) :
    (unordered columnNames expected).asRelation.allows db rows ↔ Bag.ofList rows = expected db :=
  ResultSpec.asRelation_allows_of_perm_closed _ db rows (fun _ _ hp h => hp.trans h)

end Spec

/-- Produce `rows` only when `witness` is non-empty, otherwise `∅` (like SQL `EXISTS`). -/
def whenExists (witness : Bag α) (rows : Bag β) : Bag β :=
  if witness.isEmpty then ∅ else rows

@[simp] theorem whenExists_empty (rows : Bag β) :
    whenExists (∅ : Bag α) rows = ∅ := rfl

@[simp] theorem whenExists_cons (x : α) (xs : Bag α) (rows : Bag β) :
    whenExists (Bag.cons x xs) rows = rows := by
  simp [whenExists]

end FlameStd
