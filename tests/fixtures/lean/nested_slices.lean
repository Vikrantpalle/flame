namespace GeneratedSQL
open FlameCore

private abbrev InputSchema := (table .flame_fixture_orders).schema
private abbrev IdSchema : RowSchema := [⟨.int4, false⟩]
private def item (id : Int32) : Row InputSchema :=
  .cons id (.cons (some (7 : Int32)) (.cons (some true) .nil))
private def ident (id : Int32) : Row IdSchema := .cons id .nil
private def pair (a b : Int32) : Row (IdSchema ++ IdSchema) := (ident a).append (ident b)
private def tied : DatabaseInstance catalog
  | .flame_fixture_orders => bag[item 10, item 11]

example : query0.Allows tied [pair 10 10] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  exact ⟨bag[pair 10 10], ⟨bag[ident 10], ⟨bag[item 10], ⟨[item 10, item 11], rfl, by decide, rfl⟩,
    rfl⟩, bag[ident 10], bag[ident 10], rfl, rfl, rfl⟩, rfl⟩

example : query0.Allows tied [pair 11 11] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  exact ⟨bag[pair 11 11], ⟨bag[ident 11], ⟨bag[item 11], ⟨[item 11, item 10], Bag.sound (.swap _ _ _), by decide, rfl⟩,
    rfl⟩, bag[ident 11], bag[ident 11], rfl, rfl, rfl⟩, rfl⟩

example : ¬ query0.Allows tied [pair 10 11] := by
  simp only [query0, plan0, QueryResult.Allows, Plan.Allows]
  rintro ⟨joined, ⟨picked, ⟨cut, ⟨sorted, hscan, _, rfl⟩, rfl⟩, ls, rs, rfl, rfl, rfl⟩, ho⟩
  have hperm : sorted.Perm [item 10, item 11] := Bag.exact hscan
  cases sorted with
  | nil => simpa using hperm.length_eq
  | cons head tail =>
    simp only [sliceRows, List.drop, List.take, Bag.map_ofList, Bag.flatMap_ofList,
      Bag.filter_ofList, Bag.add_empty, List.map, List.filter, List.foldr,
      ScalarExpr.keeps, ScalarExpr.eval, Cell.toOption, Option.getD, Projection.eval,
      Row.append, Row.get, ColumnRef.at, Bag.ofList_eq_iff, List.perm_singleton] at ho
    have same := List.cons.inj ho |>.1
    have hleft := congrArg (fun row : Row (IdSchema ++ IdSchema) => row.get (ColumnRef.at 0)) same
    have hright := congrArg (fun row : Row (IdSchema ++ IdSchema) => row.get (ColumnRef.at 1)) same
    have h : (10 : Int32) = 11 := hleft.trans hright.symm
    exact (by decide : (10 : Int32) ≠ 11) h

example : query1.Allows tied [pair 10 11] := by
  simp only [query1, plan1, QueryResult.Allows, Plan.Allows]
  exact ⟨bag[pair 10 11], ⟨bag[ident 10], bag[ident 11],
    ⟨bag[item 10], ⟨[item 10, item 11], rfl, by decide, rfl⟩, rfl⟩,
    ⟨bag[item 11], ⟨[item 11, item 10], Bag.sound (.swap _ _ _), by decide, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩

example : query2.Allows tied [ident 10] := by
  simp only [query2, plan2, QueryResult.Allows, Plan.Allows]
  exact ⟨bag[ident 10], ⟨bag[item 10], ⟨[item 11, item 10], Bag.sound (.swap _ _ _), by decide, rfl⟩,
    rfl⟩, rfl⟩

example : ¬ query2.Allows tied [ident 11] := by
  simp only [query2, plan2, QueryResult.Allows, Plan.Allows]
  rintro ⟨middle, ⟨cut, ⟨ordered, hscan, horder, rfl⟩, rfl⟩, ho⟩
  have hperm : ordered.Perm [item 10, item 11] := Bag.exact hscan
  have len : ordered.length = 2 := hperm.length_eq
  cases ordered with
  | nil => simp at len
  | cons first rest =>
    cases rest with
    | nil => simp at len
    | cons second rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst rest
      have hf := hperm.mem_iff.mp (show first ∈ [first, second] by simp)
      have hs := hperm.mem_iff.mp (show second ∈ [first, second] by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hs
      rcases hf with rfl | rfl <;> rcases hs with rfl | rfl
      · have member := hperm.mem_iff.mpr (show item 11 ∈ [item 10, item 11] by simp)
        exact (by decide : item 11 ∉ [item 10, item 10]) member
      · have orderedPair := (List.pairwise_cons.mp horder).1 (item 11) (by simp)
        exact (by decide : precedes [.int4 false (.col (ColumnRef.at 0)) .desc .first]
          (item 10) (item 11) ≠ true) orderedPair
      · exact (by decide : bag[ident 11] ≠ bag[ident 10]) ho
      · have member := hperm.mem_iff.mpr (show item 10 ∈ [item 10, item 11] by simp)
        exact (by decide : item 10 ∉ [item 11, item 11]) member

end GeneratedSQL
