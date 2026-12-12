namespace GeneratedSQL
open FlameCore

private abbrev InputSchema := (table .flame_fixture_orders).schema
private abbrev IdSchema : RowSchema := [⟨.int4, false⟩]
private def item (id : Int32) : Row InputSchema :=
  .cons id (.cons (some (7 : Int32)) (.cons (some true) .nil))
private def ident (id : Int32) : Row IdSchema := .cons id .nil
private def pair (a b : Int32) : Row (IdSchema ++ IdSchema) := (ident a).append (ident b)
private def tied : DatabaseInstance catalog
  | .flame_fixture_orders => [item 10, item 11]

example : query0.Allows tied [pair 10 10] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  exact ⟨[pair 10 10], ⟨[ident 10], ⟨[item 10], ⟨[item 10, item 11], .refl _, by decide, .refl _⟩,
    .refl _⟩, [ident 10], [ident 10], .refl _, .refl _, .refl _⟩, .refl _⟩

example : query0.Allows tied [pair 11 11] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  exact ⟨[pair 11 11], ⟨[ident 11], ⟨[item 11], ⟨[item 11, item 10], .swap _ _ _, by decide, .refl _⟩,
    .refl _⟩, [ident 11], [ident 11], .refl _, .refl _, .refl _⟩, .refl _⟩

example : ¬ query0.Allows tied [pair 10 11] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  rintro ⟨joined, ⟨picked, ⟨cut, ⟨sorted, hscan, _, hcut⟩, hpick⟩, ls, rs, hl, hr, hj⟩, ho⟩
  cases sorted with
  | nil => simpa [tied] using hscan.length_eq
  | cons head tail =>
    rw [show cut = [head] from List.perm_singleton.mp hcut] at hpick
    obtain rfl : picked = [_] := List.perm_singleton.mp hpick
    obtain rfl : ls = [_] := List.perm_singleton.mp hl
    obtain rfl : rs = [_] := List.perm_singleton.mp hr
    obtain rfl : joined = [_] := List.perm_singleton.mp hj
    have same := List.cons.inj (List.perm_singleton.mp ho) |>.1
    have hleft := congrArg (fun row : Row (IdSchema ++ IdSchema) => row.get (ColumnRef.at 0)) same
    have hright := congrArg (fun row : Row (IdSchema ++ IdSchema) => row.get (ColumnRef.at 1)) same
    have h : (10 : Int32) = 11 := hleft.trans hright.symm
    exact (by decide : (10 : Int32) ≠ 11) h

example : query1.Allows tied [pair 10 11] := by
  simp only [query1, plan1, QueryResult.Allows, Plan.Allows]
  exact ⟨[pair 10 11], ⟨[ident 10], [ident 11],
    ⟨[item 10], ⟨[item 10, item 11], .refl _, by decide, .refl _⟩, .refl _⟩,
    ⟨[item 11], ⟨[item 11, item 10], .swap _ _ _, by decide, .refl _⟩, .refl _⟩,
    .refl _⟩, .refl _⟩

example : query2.Allows tied [ident 10] := by
  simp only [query2, plan2, QueryResult.Allows, Plan.Allows]
  exact ⟨[ident 10], ⟨[item 10], ⟨[item 11, item 10], .swap _ _ _, by decide, .refl _⟩,
    .refl _⟩, .refl _⟩

example : ¬ query2.Allows tied [ident 11] := by
  simp only [query2, plan2, QueryResult.Allows, Plan.Allows]
  rintro ⟨middle, ⟨cut, ⟨ordered, hscan, horder, hcut⟩, hm⟩, ho⟩
  have len : ordered.length = 2 := hscan.length_eq
  cases ordered with
  | nil => simp at len
  | cons first rest =>
    cases rest with
    | nil => simp at len
    | cons second rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      have hf := hscan.mem_iff.mp (show first ∈ [first, second] by simp)
      have hs := hscan.mem_iff.mp (show second ∈ [first, second] by simp)
      change first ∈ [item 10, item 11] at hf
      change second ∈ [item 10, item 11] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hs
      rcases hf with rfl | rfl <;> rcases hs with rfl | rfl
      · have member := hscan.mem_iff.mpr (show item 11 ∈ [item 10, item 11] by simp)
        exact (by decide : item 11 ∉ [item 10, item 10]) member
      · have orderedPair := (List.pairwise_cons.mp horder).1 (item 11) (by simp)
        exact (by decide : precedes [.int4 false (.col (ColumnRef.at 0)) .desc .first]
          (item 10) (item 11) ≠ true) orderedPair
      · obtain rfl : cut = [item 10] := List.perm_singleton.mp hcut
        obtain rfl : middle = [ident 10] := List.perm_singleton.mp hm
        exact (by decide : [ident 11] ≠ [ident 10]) (List.perm_singleton.mp ho)
      · have member := hscan.mem_iff.mpr (show item 10 ∈ [item 10, item 11] by simp)
        exact (by decide : item 10 ∉ [item 11, item 11]) member

end GeneratedSQL
