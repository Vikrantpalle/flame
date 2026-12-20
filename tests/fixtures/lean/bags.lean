namespace GeneratedSQL
open FlameCore

private abbrev Input := (table .flame_fixture_orders).schema

private def order (id : Int32) : Row Input :=
  .cons id (.cons none (.cons none .nil))

private def orders : Bag (Row Input) := bag[order 10, order 10, order 11]

private def db : DatabaseInstance catalog
  | .flame_fixture_orders => orders

private def counts (id : Int32) (total matched : Int) :
    Row [⟨.int4, false⟩, ⟨.int8, false⟩, ⟨.int8, false⟩] :=
  .cons id (.cons total (.cons matched .nil))

private def idRow (id : Int32) : Row [⟨.int4, false⟩] := .cons id .nil

-- An unmatched left row counts toward COUNT(*) but never COUNT(b.id).
example : query0.Allows db [counts 10 2 0, counts 11 1 0] := by
  refine ⟨_, ⟨_, ⟨orders, orders, rfl, rfl, rfl⟩, rfl⟩, ?_⟩
  decide

example : query1.Allows db [idRow 10, idRow 10, idRow 11, idRow 10, idRow 10, idRow 11] := by
  refine ⟨_, ⟨_, _, ⟨orders, rfl, rfl⟩, ⟨orders, rfl, rfl⟩, rfl⟩, ?_⟩
  decide

example : query2.Allows db [idRow 10, idRow 11] := by
  refine ⟨_, ⟨_, _, ⟨orders, rfl, rfl⟩, ⟨orders, rfl, rfl⟩, rfl⟩, ?_⟩
  decide

end GeneratedSQL
