import FlameCore.Model.Results

namespace FlameCore

/-- Read a query's visible output as a bag, preserving duplicate counts. -/
def QueryResult.asRelation (query : QueryResult c s) (db : DatabaseInstance c)
    (rows : Bag (Row s)) : Prop :=
  ∃ output, query.Allows db output ∧ Bag.ofList output = rows

/-- For an unordered query, reading as a relation is identical to the underlying plan's bag semantics. -/
@[simp] theorem QueryResult.asRelation_unordered (p : Plan c s) (db : DatabaseInstance c)
    (rows : Bag (Row s)) :
    (QueryResult.unordered p).asRelation db rows ↔ p.Allows db rows := by
  constructor
  · rintro ⟨output, h, rfl⟩
    exact h
  · intro h
    obtain ⟨xs, rfl⟩ := Bag.exists_rep rows
    exact ⟨xs, h, rfl⟩

/-- Every result allowed by `impl` must be allowed by `spec`, with equal column labels. -/
def QueryResult.Refines (impl : QueryResult c s) (implNames : List String)
    (spec : QueryResult c s) (specNames : List String) : Prop :=
  implNames = specNames ∧
    ∀ db rows, impl.Allows db rows → spec.Allows db rows

/-- Query refinement on database instances satisfying the catalog assumptions. -/
def QueryResult.RefinesUnder (impl : QueryResult c s) (implNames : List String)
    (spec : QueryResult c s) (specNames : List String)
    (valid : DatabaseInstance c → Prop) : Prop :=
  implNames = specNames ∧
    ∀ db, valid db → ∀ rows, impl.Allows db rows → spec.Allows db rows

end FlameCore
