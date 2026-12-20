import FlameCore.Model.Results

namespace FlameCore

/-- A query contract with output labels and the result sequences allowed for each database. -/
structure ResultSpec (c : Catalog) (s : RowSchema) where
  columnNames : Vector String s.length
  allows : DatabaseInstance c → List (Row s) → Prop
  assumptions : Option (DatabaseInstance c → Prop) := none

/-- Restrict a claim to the snapshots admitted by the declared assumptions. -/
def ResultSpec.onDatabase (spec : ResultSpec c s) (db : DatabaseInstance c) (claim : Prop) : Prop :=
  match spec.assumptions with
  | none => claim
  | some valid => valid db → claim

/-- Evidence required to use a conditional correctness theorem on a snapshot. -/
def ResultSpec.AssumptionsHold (spec : ResultSpec c s) (db : DatabaseInstance c) : Prop :=
  spec.assumptions.elim True (fun valid => valid db)

theorem ResultSpec.onDatabase_apply {spec : ResultSpec c s} {db : DatabaseInstance c} {claim : Prop}
    (h : spec.onDatabase db claim) (valid : spec.AssumptionsHold db) : claim := by
  cases ha : spec.assumptions <;> simp [onDatabase, AssumptionsHold, ha] at h valid <;> solve_by_elim

/-- Attach or conjoin a database assumption to a `ResultSpec`. -/
def ResultSpec.assuming (spec : ResultSpec c s)
    (valid : DatabaseInstance c → Prop) : ResultSpec c s :=
  { spec with
    assumptions := some fun db =>
      match spec.assumptions with
      | none => valid db
      | some prev => prev db ∧ valid db }

@[simp] theorem ResultSpec.assuming_allows (spec : ResultSpec c s)
    (valid : DatabaseInstance c → Prop) (db : DatabaseInstance c) (rows : List (Row s)) :
    (spec.assuming valid).allows db rows ↔ spec.allows db rows :=
  Iff.rfl

/-- Read the visible output as a table, preserving labels and duplicate rows. -/
def ResultSpec.asRelation (spec : ResultSpec c s) : ResultSpec c s :=
  { spec with allows := fun db rows =>
      ∃ output, spec.allows db output ∧ Bag.ofList rows = Bag.ofList output }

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

/-- For an exact ordered output, table reads allow exactly its permutations. -/
theorem ResultSpec.asRelation_allows_of_exact (spec : ResultSpec c s)
    (db : DatabaseInstance c) (expected rows : List (Row s))
    (exactOutput : ∀ xs, spec.allows db xs ↔ xs = expected) :
    spec.asRelation.allows db rows ↔ Bag.ofList rows = Bag.ofList expected := by
  constructor
  · rintro ⟨xs, hx, hp⟩
    exact (exactOutput xs |>.mp hx) ▸ hp
  · intro hp
    exact ⟨expected, (exactOutput expected).mpr rfl, hp⟩

theorem ResultSpec.asRelation_allows_of_perm_closed (spec : ResultSpec c s)
    (db : DatabaseInstance c) (rows : List (Row s))
    (closed : ∀ (xs ys : List (Row s)), Bag.ofList xs = Bag.ofList ys → spec.allows db ys → spec.allows db xs) :
    spec.asRelation.allows db rows ↔ spec.allows db rows :=
  ⟨fun ⟨ys, h, p⟩ => closed rows ys p h, fun h => ⟨rows, h, rfl⟩⟩

/-- Every result allowed by the query must be allowed by the spec, with equal column labels. -/
def QueryResult.Satisfies (query : QueryResult c s) (columnNames : List String)
    (spec : ResultSpec c s) : Prop :=
  columnNames = spec.columnNames.toList ∧
    ∀ db, spec.onDatabase db (∀ rows, query.Allows db rows → spec.allows db rows)

/-- Query refinement on database instances satisfying the catalog assumptions. -/
def QueryResult.SatisfiesUnder (query : QueryResult c s) (columnNames : List String)
    (spec : ResultSpec c s) (valid : DatabaseInstance c → Prop) : Prop :=
  columnNames = spec.columnNames.toList ∧
    ∀ db, valid db → spec.onDatabase db (∀ rows, query.Allows db rows → spec.allows db rows)

end FlameCore
