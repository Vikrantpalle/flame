import FlameCore.Model.Plans

namespace FlameCore

inductive QueryResult (c : Catalog) : RowSchema → Type where
  | slice : Nat → Option Nat → QueryResult c s → QueryResult c s
  | unordered : Plan c s → QueryResult c s
  | ordered : Plan c s → List (SortKey s) → Projection s visible → QueryResult c visible

/-- All sequences allowed by the result contract, including ties on hidden keys. -/
def QueryResult.Allows (db : DatabaseInstance c) : QueryResult c s → List (Row s) → Prop
  | .slice offset limit child, rows =>
    ∃ input, child.Allows db input ∧ sliceRows offset limit input = rows
  | .unordered q, rows => q.Allows db (Bag.ofList rows)
  | .ordered (s := input) q keys fields, rows =>
    ∃ sorted : List (Row input), q.Allows db (Bag.ofList sorted) ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) ∧
      sorted.map fields.eval = rows

def QueryResult.Equivalent (a b : QueryResult c s) : Prop :=
  ∀ db rows, a.Allows db rows ↔ b.Allows db rows

end FlameCore
