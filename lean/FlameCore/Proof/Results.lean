import FlameCore.Spec

namespace FlameCore

private local instance : Std.Irrefl (fun a b : Int => a < b) := ⟨by omega⟩
private local instance : Std.Asymm (fun a b : Int => a < b) := ⟨by intros; omega⟩
private local instance : Std.Antisymm (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩
private local instance : Trans (fun a b : Int => ¬a < b) (fun a b : Int => ¬a < b)
    (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩
private local instance : Std.Total (fun a b : Int => ¬a < b) := ⟨by intros; omega⟩

private theorem sorted_bag_witness (keys : List (SortKey s)) (b : Bag (Row s)) :
    ∃ sorted : List (Row s), Bag.ofList sorted = b ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) := by
  obtain ⟨xs, rfl⟩ := Bag.exists_rep b
  refine ⟨xs.mergeSort (precedes keys), Bag.sound (List.mergeSort_perm _ _),
    List.sorted_mergeSort ?_ ?_ _⟩
  · intro a b c hab hbc
    simp only [precedes, decide_eq_true_eq] at *
    exact List.le_trans hab hbc
  · intro a b
    simpa [precedes] using List.le_total (sortValues keys a) (sortValues keys b)

private theorem sorted_witness (db : DatabaseInstance c) (p : Plan c s) (keys : List (SortKey s))
    (b : Bag (Row s)) (hi : p.Allows db b) :
    ∃ sorted : List (Row s), p.Allows db (Bag.ofList sorted) ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) := by
  obtain ⟨sorted, hbag, hs⟩ := sorted_bag_witness keys b
  exact ⟨sorted, hbag ▸ hi, hs⟩

theorem Plan.exists_allowed (db : DatabaseInstance c) (p : Plan c s) :
    ∃ rows, p.Allows db rows := by
  induction p with
  | scan id => exact ⟨db id, rfl⟩
  | rows values => exact ⟨values, rfl⟩
  | filter p child ih | project p child ih | distinctRows child ih
    | group p counts child ih =>
    obtain ⟨input, hi⟩ := ih
    exact ⟨_, input, hi, rfl⟩
  | window part keys f child ih =>
    obtain ⟨input, hi⟩ := ih
    cases f with
    | rowNumber =>
      obtain ⟨sorted, hbag, hs⟩ := sorted_bag_witness keys input
      exact ⟨_, input, hi, sorted, hbag, hs, rfl⟩
    | rank | denseRank | aggregate =>
      exact ⟨_, input, hi, rfl⟩
  | setOp op all left right ihl ihr | innerJoin p left right ihl ihr
    | outerJoin kind p left right ihl ihr =>
    obtain ⟨ls, hl⟩ := ihl
    obtain ⟨rs, hr⟩ := ihr
    exact ⟨_, ls, rs, hl, hr, rfl⟩
  | subquery test child body ihChild ihBody =>
    obtain ⟨input, hi⟩ := ihChild
    have choices : ∀ row, ∃ result, ∃ inner val, (body row).Allows db inner ∧
        test.Allows row inner val ∧ result = row.append (.cons val .nil) := by
      intro row
      obtain ⟨inner, h⟩ := ihBody row
      cases test with
      | firstValue col =>
        obtain ⟨xs, rfl⟩ := Bag.exists_rep inner
        cases xs with
        | nil => exact ⟨_, ∅, none, h, Or.inl ⟨rfl, rfl⟩, rfl⟩
        | cons r rs =>
          exact ⟨_, Bag.ofList (r :: rs), _, h, Or.inr ⟨r, List.mem_cons_self .., rfl⟩, rfl⟩
      | existsRows => exact ⟨_, inner, !inner.isEmpty, h, rfl, rfl⟩
      | member eq => exact ⟨_, inner, SubqueryTest.evalMember row inner eq, h, rfl, rfl⟩
    obtain ⟨output, hrel⟩ := Bag.mapRel_exists choices input
    exact ⟨output, input, hi, hrel⟩
  | slice offset limit keys child ih =>
    obtain ⟨rows, hr⟩ := ih
    obtain ⟨sorted, hi, hs⟩ := sorted_witness db child keys rows hr
    exact ⟨_, sorted, hi, hs, rfl⟩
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
  | unordered p =>
    obtain ⟨b, hb⟩ := p.exists_allowed db
    obtain ⟨xs, rfl⟩ := Bag.exists_rep b
    exact ⟨xs, hb⟩
  | ordered p keys fields =>
    obtain ⟨b, hr⟩ := p.exists_allowed db
    obtain ⟨sorted, hi, hs⟩ := sorted_witness db p keys b hr
    exact ⟨_, sorted, hi, hs, rfl⟩

theorem QueryResult.refines_refl (query : QueryResult c s) (names : List String) :
    query.Refines names query names :=
  ⟨rfl, fun _ _ hr => hr⟩

theorem QueryResult.refinesUnder_refl (query : QueryResult c s) (names : List String)
    (valid : DatabaseInstance c → Prop) :
    query.RefinesUnder names query names valid :=
  ⟨rfl, fun _ _ _ hr => hr⟩

/-- Apply an upstream refinement theorem to a particular database and output. -/
theorem QueryResult.Refines.allows {impl spec : QueryResult c s}
    (h : impl.Refines implNames spec specNames) (db : DatabaseInstance c) (rows : List (Row s)) :
    impl.Allows db rows → spec.Allows db rows :=
  h.2 db rows

theorem QueryResult.Refines.asRelation_of_allows {impl spec : QueryResult c s}
    (h : impl.Refines implNames spec specNames) (db : DatabaseInstance c)
    {rows : List (Row s)} (hr : impl.Allows db rows) :
    spec.asRelation db (Bag.ofList rows) :=
  ⟨rows, h.allows db rows hr, rfl⟩

theorem QueryResult.RefinesUnder.allows {impl spec : QueryResult c s}
    (h : impl.RefinesUnder implNames spec specNames valid) (db : DatabaseInstance c)
    (hv : valid db) (rows : List (Row s)) :
    impl.Allows db rows → spec.Allows db rows :=
  h.2 db hv rows

theorem QueryResult.RefinesUnder.asRelation_of_allows {impl spec : QueryResult c s}
    (h : impl.RefinesUnder implNames spec specNames valid) (db : DatabaseInstance c)
    (hv : valid db) {rows : List (Row s)} (hr : impl.Allows db rows) :
    spec.asRelation db (Bag.ofList rows) :=
  ⟨rows, h.allows db hv rows hr, rfl⟩

end FlameCore
