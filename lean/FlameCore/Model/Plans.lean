import FlameCore.Model.Catalog
import FlameCore.Model.Expressions

namespace FlameCore

inductive OuterJoinKind where | left | right | full

def OuterJoinKind.schema : OuterJoinKind → RowSchema → RowSchema → RowSchema
  | .left, l, r => l ++ r.asNullable
  | .right, l, r => l.asNullable ++ r
  | .full, l, r => l.asNullable ++ r.asNullable

/-- Emit one row per matching pair, plus one padded row per unmatched
occurrence on each preserved side. Test isMatch before padding. -/
def outerRows (isMatch : α → β → Bool) (pair : α → β → γ)
    (leftOnly : α → List γ) (rightOnly : β → List γ)
    (ls : List α) (rs : List β) : List γ :=
  (ls.flatMap fun l =>
    let hits := rs.filter (isMatch l)
    if hits.isEmpty then leftOnly l else hits.map (pair l)) ++
  ((rs.filter fun r => !(ls.any fun l => isMatch l r)).flatMap rightOnly)

def OuterJoinKind.rows (kind : OuterJoinKind) (isMatch : Row l → Row r → Bool)
    (ls : List (Row l)) (rs : List (Row r)) : List (Row (kind.schema l r)) :=
  match kind with
  | .left => outerRows isMatch (fun x y => x.append y.asNullable)
      (fun x => [x.append (Row.nulls r)]) (fun _ => []) ls rs
  | .right => outerRows isMatch (fun x y => x.asNullable.append y)
      (fun _ => []) (fun y => [(Row.nulls l).append y]) ls rs
  | .full => outerRows isMatch (fun x y => x.asNullable.append y.asNullable)
      (fun x => [x.asNullable.append (Row.nulls r)])
      (fun y => [(Row.nulls l).append y.asNullable]) ls rs

/-- Aggregate outputs in a group. The count constructor takes a non-null predicate. -/
inductive Aggregates : RowSchema → RowSchema → Type where
  | nil : Aggregates input []
  | cons : ScalarExpr input ⟨.bool,false⟩ → Aggregates input tail →
      Aggregates input (⟨.int8,false⟩ :: tail)
  | distinctArg : ScalarExpr input a → Aggregates [a] [t] → Aggregates input tail →
      Aggregates input (t :: tail)
  | filtered : ScalarExpr input ⟨.bool,n⟩ → Aggregates input [t] → Aggregates input tail →
      Aggregates input (t :: tail)
  | sumNumeric : ScalarExpr input ⟨.numeric,n⟩ → Aggregates input tail → Aggregates input (⟨.numeric,true⟩ :: tail)
  | avgNumeric (scale : Nat) : ScalarExpr input ⟨.numeric,n⟩ → Aggregates input tail → Aggregates input (⟨.numeric,true⟩ :: tail)
  | avgBig : ScalarExpr input ⟨.int8,n⟩ → Aggregates input tail → Aggregates input (⟨.numeric,true⟩ :: tail)
  | sumInt : ScalarExpr input ⟨.int4,n⟩ → Aggregates input tail → Aggregates input (⟨.int8,true⟩ :: tail)
  | minInt : ScalarExpr input ⟨.int4,n⟩ → Aggregates input tail → Aggregates input (⟨.int4,true⟩ :: tail)
  | maxInt : ScalarExpr input ⟨.int4,n⟩ → Aggregates input tail → Aggregates input (⟨.int4,true⟩ :: tail)

abbrev Counts := Aggregates

private def presentInts (e : ScalarExpr s ⟨.int4,n⟩) (rows : List (Row s)) : List Int32 :=
  rows.filterMap fun row => Cell.toOption (α := Int32) n (e.eval row)

/-- Combine SQL partial sums. An empty or all-NULL partition contributes no value. -/
def mergeSums : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (a + b)

def sumValues (xs : List Int32) : Option Int :=
  xs.foldr (fun x subtotal => mergeSums (some x.toInt) subtotal) none

def Aggregates.eval (rows : List (Row s)) : Aggregates s t → Row t
  | .nil => .nil
  | .cons pred rest => .cons (Int.ofNat (rows.countP pred.keeps)) (rest.eval rows)
  | .distinctArg e agg rest =>
    let args := rows.map fun row => Row.cons (e.eval row) Row.nil
    .cons ((agg.eval args.eraseDups).get .here) (rest.eval rows)
  | .filtered p agg rest =>
    let value := (agg.eval (rows.filter p.keeps)).get .here
    .cons value (rest.eval rows)
  | .sumNumeric (n := n) e rest =>
    let xs := rows.filterMap fun r => Cell.toOption (α := PgNumeric) n (e.eval r)
    .cons (xs.head?.map fun x => xs.tail.foldl PgNumeric.add x) (rest.eval rows)
  | .avgNumeric (n := n) scale e rest =>
    let xs := rows.filterMap fun r => Cell.toOption (α := PgNumeric) n (e.eval r)
    let total := xs.foldl PgNumeric.add (PgNumeric.ofScaled 0 0)
    .cons (if xs.isEmpty then none else some (total.divide scale (.ofScaled xs.length 0))) (rest.eval rows)
  | .avgBig (n := n) e rest =>
    let xs := rows.filterMap fun r => Cell.toOption (α := Int) n (e.eval r)
    .cons (if xs.isEmpty then none else some (PgNumeric.divide 0 (.ofScaled xs.sum 0) (.ofScaled xs.length 0))) (rest.eval rows)
  | .sumInt e rest =>
    .cons (sumValues (presentInts e rows)) (rest.eval rows)
  | .minInt e rest => .cons ((presentInts e rows).min?) (rest.eval rows)
  | .maxInt e rest => .cons ((presentInts e rows).max?) (rest.eval rows)

def groupRows (keys : Projection s k) (counts : Aggregates s t) (rows : List (Row s)) :
    List (Row (k ++ t)) :=
  match keys with
  | .nil => [(counts.eval rows)]
  | .cons key rest =>
    let keyOf := (Projection.cons key rest).eval
    ((rows.map keyOf).eraseDups).map fun k =>
      k.append (counts.eval (rows.filter fun row => keyOf row == k))

inductive SetOp where | union | intersect | exceptRows

def SetOp.rows (op : SetOp) (all : Bool) (left right : List (Row s)) : List (Row s) :=
  match op with
  | .union => if all then left ++ right else (left ++ right).eraseDups
  | .intersect | .exceptRows =>
    left.eraseDups.flatMap fun row =>
      let l := left.count row
      let r := right.count row
      let copies := match op with
        | .intersect => if all then min l r else min 1 r
        | .exceptRows => if all then l - r else if r == 0 then 1 else 0
        | .union => 0
      List.replicate copies row

inductive WindowFunction (s : RowSchema) : ColumnType → Type where
  | rowNumber : WindowFunction s ⟨.int8,false⟩
  | rank : WindowFunction s ⟨.int8,false⟩
  | denseRank : WindowFunction s ⟨.int8,false⟩
  | aggregate : Aggregates s [t] → WindowFunction s t

private def windowRows (part : Projection s k) (rows : List (Row s))
    (value : List (Row s) → Row s → Value t) : List (Row (s ++ [t])) :=
  rows.map fun r =>
    let partition := rows.filter fun p => part.eval p == part.eval r
    r.append (.cons (value partition r) .nil)

/-- ROW_NUMBER chooses one ordering of tied occurrences and numbers from one
within each partition. A global sort is a witness for all partition orders. -/
def WindowFunction.Allows (part : Projection s k) (keys : List (SortKey s))
    (rows : List (Row s)) : WindowFunction s t → List (Row (s ++ [t])) → Prop
  | .rowNumber, output =>
    ∃ sorted : List (Row s), sorted.Perm rows ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) ∧
      output.Perm (sorted.zipIdx.map fun (r, i) =>
        let earlier := (sorted.take i).countP fun p => part.eval p == part.eval r
        r.append (.cons (Int.ofNat (1 + earlier)) .nil))
  | .rank, output =>
    output.Perm (windowRows part rows fun partition r =>
      Int.ofNat (1 + partition.countP fun p => decide (sortValues keys p < sortValues keys r)))
  | .denseRank, output =>
    output.Perm (windowRows part rows fun partition r =>
      let earlier := (partition.map (sortValues keys)).filter fun p => decide (p < sortValues keys r)
      Int.ofNat (1 + earlier.eraseDups.length))
  | .aggregate agg, output =>
    output.Perm (windowRows part rows fun partition r =>
      (agg.eval (partition.filter fun p => precedes keys p r)).get .here)

inductive SubqueryTest (outer inner : RowSchema) : ColumnType → Type where
  | firstValue : ColumnRef inner t → SubqueryTest outer inner ⟨t.dtype,true⟩
  | existsRows : SubqueryTest outer inner ⟨.bool,false⟩
  | member : ScalarExpr (outer ++ inner) ⟨.bool,n⟩ → SubqueryTest outer inner ⟨.bool,true⟩

def SubqueryTest.eval (row : Row s) (rows : List (Row t)) : SubqueryTest s t col → Value col
  | .firstValue (t := t) col => rows.head?.bind fun r => Cell.toOption t.nullable (r.get col)
  | .existsRows => !rows.isEmpty
  | .member (n := n) eq => rows.foldl (fun acc r =>
      sqlOr acc (Cell.toOption (α := Bool) n (eq.eval (row.append r)))) (some false)

def sliceRows (offset : Nat) (limit : Option Nat) (rows : List α) : List α :=
  let rest := rows.drop offset
  match limit with
  | some n => rest.take n
  | none => rest

inductive Plan (c : Catalog) : RowSchema → Type where
  /-- Slice rows in any order consistent with the keys. Empty keys allow any order. -/
  | slice : Nat → Option Nat → List (SortKey s) → Plan c s → Plan c s
  /-- Choose the input bag once and make it available to the whole body. -/
  | letRows : Plan c input → (List (Row input) → Plan c output) → Plan c output
  | window : Projection s k → List (SortKey s) → WindowFunction s t → Plan c s → Plan c (s ++ [t])
  | subquery : SubqueryTest s t col → Plan c s → (Row s → Plan c t) → Plan c (s ++ [col])
  | setOp : SetOp → Bool → Plan c s → Plan c s → Plan c s
  | distinctRows : Plan c s → Plan c s
  | group : Projection s k → Aggregates s t → Plan c s → Plan c (k ++ t)
  | scan (id : c.TableId) : Plan c (c.table id).schema
  | rows (values : List (Row s)) : Plan c s
  | filter : ScalarExpr s ⟨.bool,n⟩ → Plan c s → Plan c s
  | project : Projection s t → Plan c s → Plan c t
  | innerJoin : ScalarExpr (l ++ r) ⟨.bool,n⟩ → Plan c l → Plan c r → Plan c (l ++ r)
  | outerJoin (kind : OuterJoinKind) : ScalarExpr (l ++ r) ⟨.bool,n⟩ →
      Plan c l → Plan c r → Plan c (kind.schema l r)

/-- Relate one result to each row in an input list. -/
def Plan.mapAllows (f : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => f a b ∧ mapAllows f as bs
  | _, _ => False

/-- The output bags permitted by a plan on the given database. -/
def Plan.Allows (db : DatabaseInstance c) : Plan c s → List (Row s) → Prop
  | .window part keys f child, output =>
    ∃ rows, child.Allows db rows ∧ f.Allows part keys rows output
  | .subquery test child body, output =>
    ∃ input, child.Allows db input ∧
      ∃ computed, mapAllows (fun row result =>
        ∃ inner, (body row).Allows db inner ∧
          result = row.append (.cons (test.eval row inner) .nil)) input computed ∧
        output.Perm computed
  | .setOp op all left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧ output.Perm (op.rows all ls rs)
  | .distinctRows child, output =>
    ∃ rows, child.Allows db rows ∧ output.Perm rows.eraseDups
  | .group keys counts child, output =>
    ∃ rows, child.Allows db rows ∧ output.Perm (groupRows keys counts rows)
  | .scan id, output => output.Perm (db id)
  | .rows values, output => output.Perm values
  | .filter p child, output =>
    ∃ rows, child.Allows db rows ∧ output.Perm (rows.filter p.keeps)
  | .project fields child, output =>
    ∃ rows, child.Allows db rows ∧ output.Perm (rows.map fields.eval)
  | .innerJoin p left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧
      output.Perm (ls.flatMap fun l => (rs.map l.append).filter p.keeps)
  | .outerJoin kind p left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧
      output.Perm (kind.rows (fun l r => p.keeps (l.append r)) ls rs)
  | .slice offset limit keys child, output =>
    ∃ sorted, child.Allows db sorted ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) ∧
      output.Perm (sliceRows offset limit sorted)
  | .letRows child body, output =>
    ∃ selected, child.Allows db selected ∧ (body selected).Allows db output

/-- Plans agree when they admit the same output bags. -/
def Plan.BagEquivalent (a b : Plan c s) : Prop :=
  ∀ db rows, a.Allows db rows ↔ b.Allows db rows

end FlameCore
