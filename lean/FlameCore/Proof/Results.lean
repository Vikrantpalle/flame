import FlameCore.Spec

namespace FlameCore

theorem Plan.allows_perm (db : DatabaseInstance c) (p : Plan c s) :
    ∀ {xs ys}, xs.Perm ys → p.Allows db ys → p.Allows db xs := by
  induction p <;> intro xs ys hp valid
  case scan | rows =>
    exact hp.trans valid
  case filter | project | distinctRows | group =>
    obtain ⟨input, hi, ho⟩ := valid
    exact ⟨input, hi, hp.trans ho⟩
  case window part keys f child ih =>
    obtain ⟨input, hi, ho⟩ := valid
    refine ⟨input, hi, ?_⟩
    cases f with
    | rowNumber =>
      obtain ⟨sorted, hperm, hs, hr⟩ := ho
      exact ⟨sorted, hperm, hs, hp.trans hr⟩
    | rank | denseRank | aggregate =>
      exact hp.trans ho
  case setOp | innerJoin | outerJoin =>
    obtain ⟨ls, rs, hl, hr, ho⟩ := valid
    exact ⟨ls, rs, hl, hr, hp.trans ho⟩
  case subquery =>
    obtain ⟨input, hi, results, hm, ho⟩ := valid
    exact ⟨input, hi, results, hm, hp.trans ho⟩
  case slice =>
    obtain ⟨sorted, hi, hs, ho⟩ := valid
    exact ⟨sorted, hi, hs, hp.trans ho⟩
  case letRows child body ihChild ihBody =>
    obtain ⟨picked, hi, ho⟩ := valid
    exact ⟨picked, hi, ihBody picked hp ho⟩

private local instance : Std.Irrefl (fun a b : Int => a < b) := ⟨by omega⟩
private local instance : Std.Asymm (fun a b : Int => a < b) := ⟨by intros; omega⟩
private local instance : Std.Antisymm (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩
private local instance : Trans (fun a b : Int => ¬a < b) (fun a b : Int => ¬a < b)
    (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩
private local instance : Std.Total (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩

private theorem sorted_perm_witness (keys : List (SortKey s)) (xs : List (Row s)) :
    ∃ sorted : List (Row s), sorted.Perm xs ∧ sorted.Pairwise (fun a b => precedes keys a b = true) := by
  refine ⟨xs.mergeSort (precedes keys), List.mergeSort_perm _ _,
    List.sorted_mergeSort ?_ ?_ _⟩
  · intro a b c hab hbc
    simp only [precedes, decide_eq_true_eq] at *
    exact List.le_trans hab hbc
  · intro a b
    simpa [precedes] using List.le_total (sortValues keys a) (sortValues keys b)

private theorem sorted_witness (db : DatabaseInstance c) (p : Plan c s) (keys : List (SortKey s))
    (xs : List (Row s)) (hi : p.Allows db xs) :
    ∃ sorted, p.Allows db sorted ∧ sorted.Pairwise (fun a b => precedes keys a b = true) := by
  obtain ⟨sorted, hp, hs⟩ := sorted_perm_witness keys xs
  exact ⟨sorted, p.allows_perm db hp hi, hs⟩

private theorem mapAllows_exists {f : α → β → Prop} (total : ∀ a, ∃ b, f a b)
    (xs : List α) : ∃ ys, Plan.mapAllows f xs ys := by
  induction xs with
  | nil => exact ⟨[], trivial⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := total x
    obtain ⟨ys, hys⟩ := ih
    exact ⟨y :: ys, hy, hys⟩

theorem Plan.exists_allowed (db : DatabaseInstance c) (p : Plan c s) :
    ∃ rows, p.Allows db rows := by
  induction p with
  | scan id => exact ⟨db id, List.Perm.refl _⟩
  | rows values => exact ⟨values, List.Perm.refl _⟩
  | filter p child ih | project p child ih | distinctRows child ih
    | group p counts child ih =>
    obtain ⟨input, hi⟩ := ih
    exact ⟨_, input, hi, List.Perm.refl _⟩
  | window part keys f child ih =>
    obtain ⟨input, hi⟩ := ih
    cases f with
    | rowNumber =>
      obtain ⟨sorted, hp, hs⟩ := sorted_perm_witness keys input
      exact ⟨_, input, hi, sorted, hp, hs, List.Perm.refl _⟩
    | rank | denseRank | aggregate =>
      exact ⟨_, input, hi, List.Perm.refl _⟩
  | setOp op all left right ihl ihr | innerJoin p left right ihl ihr
    | outerJoin kind p left right ihl ihr =>
    obtain ⟨ls, hl⟩ := ihl
    obtain ⟨rs, hr⟩ := ihr
    exact ⟨_, ls, rs, hl, hr, List.Perm.refl _⟩
  | subquery test child body ihChild ihBody =>
    obtain ⟨input, hi⟩ := ihChild
    have choices : ∀ row, ∃ result, ∃ inner, (body row).Allows db inner ∧
        result = row.append (.cons (test.eval row inner) .nil) := by
      intro row
      obtain ⟨inner, h⟩ := ihBody row
      exact ⟨_, inner, h, rfl⟩
    obtain ⟨results, hr⟩ := mapAllows_exists choices input
    exact ⟨results, input, hi, results, hr, List.Perm.refl _⟩
  | slice offset limit keys child ih =>
    obtain ⟨rows, hr⟩ := ih
    obtain ⟨sorted, hi, hs⟩ := sorted_witness db child keys rows hr
    exact ⟨_, sorted, hi, hs, List.Perm.refl _⟩
  | letRows child body ihChild ihBody =>
    obtain ⟨picked, hi⟩ := ihChild
    obtain ⟨output, ho⟩ := ihBody picked
    exact ⟨output, picked, hi, ho⟩

theorem QueryResult.exists_allowed (db : DatabaseInstance c) (q : QueryResult c s) :
    ∃ rows, q.Allows db rows := by
  induction q with
  | slice offset limit child ih =>
    obtain ⟨rows, hr⟩ := ih
    exact ⟨_, rows, hr, rfl⟩
  | unordered p => exact p.exists_allowed db
  | ordered p keys fields =>
    obtain ⟨rows, hr⟩ := p.exists_allowed db
    obtain ⟨sorted, hi, hs⟩ := sorted_witness db p keys rows hr
    exact ⟨_, sorted, hi, hs, rfl⟩

/-- Apply an upstream correctness theorem to a particular database and output. -/
theorem QueryResult.Satisfies.allows {query : QueryResult c s} {spec : ResultSpec c s}
    (h : query.Satisfies names spec) (db : DatabaseInstance c) (rows : List (Row s))
    (hs : spec.AssumptionsHold db := by trivial) :
    query.Allows db rows → spec.allows db rows :=
  ResultSpec.onDatabase_apply (h.2 db) hs rows

theorem QueryResult.Satisfies.asRelation_of_allows {query : QueryResult c s} {spec : ResultSpec c s}
    (h : query.Satisfies names spec) (db : DatabaseInstance c)
    {rows : List (Row s)} (hr : query.Allows db rows)
    (hs : spec.AssumptionsHold db := by trivial) :
    spec.asRelation.allows db rows := by
  exact ⟨rows, h.allows db _ hs hr, List.Perm.refl _⟩

theorem QueryResult.SatisfiesUnder.allows {query : QueryResult c s} {spec : ResultSpec c s}
    (h : query.SatisfiesUnder names spec valid) (db : DatabaseInstance c) (hv : valid db)
    (rows : List (Row s)) (hs : spec.AssumptionsHold db := by trivial) :
    query.Allows db rows → spec.allows db rows :=
  ResultSpec.onDatabase_apply (h.2 db hv) hs rows

theorem QueryResult.SatisfiesUnder.asRelation_of_allows {query : QueryResult c s} {spec : ResultSpec c s}
    (h : query.SatisfiesUnder names spec valid) (db : DatabaseInstance c) (hv : valid db)
    {rows : List (Row s)} (hr : query.Allows db rows)
    (hs : spec.AssumptionsHold db := by trivial) :
    spec.asRelation.allows db rows :=
  ⟨rows, h.allows db hv _ hs hr, List.Perm.refl _⟩

end FlameCore
