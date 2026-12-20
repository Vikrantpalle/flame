import FlameStd.Spec.Row

namespace FlameStd

open FlameCore

/-- Equi-join two `NamedTable`s on matching keys, preserving bag multiplicity
and combining both schemas and column names automatically. -/
def innerJoin [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (leftKey : NamedRow s₁ n₁ → κ) (rightKey : NamedRow s₂ n₂ → κ) :
    NamedTable (s₁ ++ s₂) (n₁ ++ n₂) :=
  left.flatMap fun l =>
    let k := leftKey l
    right.filterMap fun r =>
      if rightKey r == k then some (l.append r) else none

/-- Left outer equi-join of two `NamedTable`s. Unmatched left rows are padded with
`NULL`s on the right, making right-hand columns nullable while keeping their names. -/
def leftJoin [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (leftKey : NamedRow s₁ n₁ → κ) (rightKey : NamedRow s₂ n₂ → κ) :
    NamedTable (s₁ ++ s₂.asNullable) (n₁ ++ n₂) :=
  left.flatMap fun l =>
    let k := leftKey l
    let hits := right.filter (fun r => rightKey r == k)
    if hits.isEmpty then Bag.singleton (l.append (NamedRow.nulls s₂ n₂))
    else hits.map (fun r => l.append r.asNullable)

/-- Keep rows in `left` whose key matches at least one row in `right` (no fan-out). -/
def whereIn [BEq κ] (left : Bag α) (right : Bag β)
    (leftKey : α → κ) (rightKey : β → κ) : Bag α :=
  left.filter fun l =>
    let k := leftKey l
    right.any (fun r => rightKey r == k)

/-- Keep rows in `left` whose key does not match any row in `right` (no fan-out). -/
def whereNotIn [BEq κ] (left : Bag α) (right : Bag β)
    (leftKey : α → κ) (rightKey : β → κ) : Bag α :=
  left.filter fun l =>
    let k := leftKey l
    !right.any (fun r => rightKey r == k)

/-- Group rows by key, preserving distinct keys and per-group bag multiplicity. -/
def groupBy [BEq κ] [LawfulBEq κ] (rows : Bag α) (key : α → κ) : Bag (κ × Bag α) :=
  (rows.map key).eraseDups.map fun k =>
    (k, rows.filter (fun r => key r == k))

/-- Partitioned running window: all rows in the same partition as `current` with
`order row ≤ order current`. Returns `none` when `current`'s partition key is `none`. -/
def runningWindow [BEq κ] [LE τ] [DecidableRel ((· : τ) ≤ ·)]
    (rows : Bag α) (partition : α → Option κ) (order : α → τ)
    (current : α) : Option (Bag α) :=
  match partition current with
  | none => none
  | some p =>
    some (rows.filter fun r =>
      partition r == some p && decide (order r ≤ order current))

end FlameStd
