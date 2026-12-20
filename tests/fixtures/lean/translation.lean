namespace GeneratedSQL
open FlameCore

private theorem project_congr (fields : Projection s t) {left right : Plan c s}
    (h : left.BagEquivalent right) : (left.project fields).BagEquivalent (right.project fields) := by
  intro db output
  simp only [Plan.Allows]
  constructor
  · rintro ⟨input, hinput, hout⟩
    exact ⟨input, (h db input).mp hinput, hout⟩
  · rintro ⟨input, hinput, hout⟩
    exact ⟨input, (h db input).mpr hinput, hout⟩

example : Plan.BagEquivalent plan0 plan1 := by
  apply project_congr
  exact Plan.pushFilter _ _ _

private def tiedRows : List (Row [⟨.int4, false⟩, ⟨.int4, true⟩, ⟨.bool, true⟩]) :=
  [.cons (10 : Int32) (.cons (some (7 : Int32)) (.cons (some true) .nil)),
   .cons (11 : Int32) (.cons (some (7 : Int32)) (.cons (some false) .nil))]

-- Two different visible IDs tie on query7's hidden customer_id sort key.
private def tiedFixture : DatabaseInstance catalog
  | .flame_fixture_orders => Bag.ofList tiedRows

private def visibleId (i : Int32) : Row [⟨.int4,false⟩] := .cons i .nil

example : (QueryResult.slice 0 (some 1) query7).Allows tiedFixture [visibleId 10] ∧
          (QueryResult.slice 0 (some 1) query7).Allows tiedFixture [visibleId 11] := by
  constructor
  · refine ⟨[visibleId 10, visibleId 11], ?_, rfl⟩
    exact ⟨tiedRows, ⟨Bag.ofList tiedRows, rfl, rfl⟩, by decide, rfl⟩
  · refine ⟨[visibleId 11, visibleId 10], ?_, rfl⟩
    exact ⟨tiedRows.reverse, ⟨Bag.ofList tiedRows, rfl, Bag.sound (List.reverse_perm _)⟩, by decide, rfl⟩

end GeneratedSQL
