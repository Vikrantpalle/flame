namespace GeneratedSQL
open FlameCore

private abbrev Input := (table .flame_fixture_orders).schema
private def item (id : Int32) (customer : Int32 := 7) : Row Input :=
  .cons id (.cons (some customer) (.cons (some true) .nil))
private def tied : DatabaseInstance catalog
  | .flame_fixture_orders => bag[item 10, item 11]
private def numbered (id : Int32) (rn : Int) (customer : Int32 := 7) :=
  (item id customer).append (.cons (t := ⟨.int8,false⟩) rn .nil)
private def result (id : Int32) (rn : Int) : Row [⟨.int4,false⟩, ⟨.int8,false⟩] :=
  .cons id (.cons rn .nil)

example : query0.Allows tied [result 10 1, result 11 2] :=
  ⟨bag[numbered 10 1, numbered 11 2], ⟨_, rfl, [item 10, item 11], rfl, by decide, rfl⟩, rfl⟩

example : query0.Allows tied [result 11 1, result 10 2] :=
  ⟨bag[numbered 11 1, numbered 10 2], ⟨_, rfl, [item 11, item 10], Bag.sound (.swap _ _ _), by decide, rfl⟩, rfl⟩

example : WindowFunction.Allows (.cons (.col (ColumnRef.at 1)) .nil)
    [] bag[item 10, item 11 8, item 12] (.rowNumber : WindowFunction Input ⟨.int8,false⟩)
    bag[numbered 10 1, numbered 11 1 8, numbered 12 2] :=
  ⟨[item 10, item 11 8, item 12], rfl, by decide, rfl⟩

example : ¬ WindowFunction.Allows (.nil : Projection Input []) [] bag[item 10, item 10]
    (.rowNumber : WindowFunction Input ⟨.int8,false⟩) bag[numbered 10 1, numbered 10 1] := by
  rintro ⟨sorted, hp, _, ho⟩
  have h : sorted = List.replicate 2 (item 10) := List.perm_replicate.mp (Bag.exact hp)
  subst sorted
  exact (by decide : bag[numbered 10 1, numbered 10 1] ≠ bag[numbered 10 1, numbered 10 2]) ho

private abbrev NumericRow := Row [⟨.numeric,true⟩, ⟨.int4,false⟩]
private def nrow (value : Option PgNumeric) (id : Int32 := 0) : NumericRow :=
  .cons value (.cons id .nil)
private def ascending : List (SortKey [⟨.numeric,true⟩, ⟨.int4,false⟩]) :=
  [.numeric true (.col .here) .asc .last, .int4 false (.col (.there .here)) .asc .last]

example : [nrow (some .negInf), nrow (some (.ofScaled (-1201) 3)),
    nrow (some (.ofScaled (-12) 1)), nrow (some (.ofScaled (-3) 4)), nrow (some (.ofScaled 0 0)),
    nrow (some (.ofScaled 125 2)) (-5), nrow (some (.ofScaled 1250 3)) 5,
    nrow (some (.ofScaled 12501 4)) (-5), nrow (some (.ofScaled 10 0)),
    nrow (some .posInf), nrow (some .nan), nrow none].Pairwise
    (fun a b => precedes ascending a b = true) := by decide

example : [nrow none, nrow (some .nan), nrow (some .posInf), nrow (some (.ofScaled 1001 3)),
    nrow (some (.ofScaled 1 0)), nrow (some .negInf)].Pairwise (fun a b =>
      precedes [.numeric true (.col .here) .desc .first] a b = true) := by decide

example : precedes ascending (nrow (some .nan)) (nrow (some .posInf)) = false := by decide
example : precedes ascending (nrow (some (.ofScaled 1250 3)) 5)
    (nrow (some (.ofScaled 125 2)) (-5)) = false := by decide

end GeneratedSQL
