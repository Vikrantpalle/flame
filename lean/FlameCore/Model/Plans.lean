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
    (leftOnly : α → Bag γ) (rightOnly : β → Bag γ)
    (ls : Bag α) (rs : Bag β) : Bag γ :=
  (ls.flatMap fun l =>
    let hits := rs.filter (isMatch l)
    if hits.isEmpty then leftOnly l else hits.map (pair l)) +
  ((rs.filter fun r => !(ls.any fun l => isMatch l r)).flatMap rightOnly)

def OuterJoinKind.rows (kind : OuterJoinKind) (isMatch : Row l → Row r → Bool)
    (ls : Bag (Row l)) (rs : Bag (Row r)) : Bag (Row (kind.schema l r)) :=
  match kind with
  | .left => outerRows isMatch (fun x y => x.append y.asNullable)
      (fun x => Bag.singleton (x.append (Row.nulls r))) (fun _ => ∅) ls rs
  | .right => outerRows isMatch (fun x y => x.asNullable.append y)
      (fun _ => ∅) (fun y => Bag.singleton ((Row.nulls l).append y)) ls rs
  | .full => outerRows isMatch (fun x y => x.asNullable.append y.asNullable)
      (fun x => Bag.singleton (x.asNullable.append (Row.nulls r)))
      (fun y => Bag.singleton ((Row.nulls l).append y.asNullable)) ls rs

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

private def presentInts (e : ScalarExpr s ⟨.int4,n⟩) (rows : Bag (Row s)) : Bag Int32 :=
  rows.filterMap fun row => Cell.toOption (α := Int32) n (e.eval row)

/-- Combine SQL partial sums. An empty or all-NULL partition contributes no value. -/
def mergeSums : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (a + b)

private theorem mergeSums_left_comm (a b : Int32) (acc : Option Int) :
    mergeSums (some a.toInt) (mergeSums (some b.toInt) acc) =
    mergeSums (some b.toInt) (mergeSums (some a.toInt) acc) := by
  cases acc <;> simp [mergeSums] <;> omega

def sumValues (xs : Bag Int32) : Option Int :=
  xs.foldr (fun x subtotal => mergeSums (some x.toInt) subtotal) mergeSums_left_comm none

private def minInt32 (a b : Int32) : Int32 :=
  if a ≤ b then a else b

private def maxInt32 (a b : Int32) : Int32 :=
  if a ≤ b then b else a

private theorem minInt32_comm (a b : Int32) : minInt32 a b = minInt32 b a := by
  unfold minInt32
  simp only [Int32.le_iff_toInt_le]
  split <;> split <;> try rfl
  · exact Int32.toInt_inj.mp (by omega)
  · omega

private theorem minInt32_assoc (a b c : Int32) : minInt32 (minInt32 a b) c = minInt32 a (minInt32 b c) := by
  unfold minInt32
  simp only [Int32.le_iff_toInt_le]
  by_cases h1 : a.toInt ≤ b.toInt <;> by_cases h2 : b.toInt ≤ c.toInt <;>
    by_cases h3 : a.toInt ≤ c.toInt <;> simp [h1, h2, h3] <;> omega

private theorem maxInt32_comm (a b : Int32) : maxInt32 a b = maxInt32 b a := by
  unfold maxInt32
  simp only [Int32.le_iff_toInt_le]
  split <;> split <;> try rfl
  · exact Int32.toInt_inj.mp (by omega)
  · omega

private theorem maxInt32_assoc (a b c : Int32) : maxInt32 (maxInt32 a b) c = maxInt32 a (maxInt32 b c) := by
  unfold maxInt32
  simp only [Int32.le_iff_toInt_le]
  by_cases h1 : a.toInt ≤ b.toInt <;> by_cases h2 : b.toInt ≤ c.toInt <;>
    by_cases h3 : a.toInt ≤ c.toInt <;> simp [h1, h2, h3] <;> omega

def Aggregates.eval (rows : Bag (Row s)) : Aggregates s t → Row t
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
    .cons (xs.fold1 PgNumeric.add PgNumeric.add_comm PgNumeric.add_assoc) (rest.eval rows)
  | .avgNumeric (n := n) scale e rest =>
    let xs := rows.filterMap fun r => Cell.toOption (α := PgNumeric) n (e.eval r)
    let total := xs.fold PgNumeric.add
      (fun acc a b => by rw [PgNumeric.add_assoc, PgNumeric.add_comm a b, ← PgNumeric.add_assoc])
      (PgNumeric.ofScaled 0 0)
    .cons (if xs.isEmpty then none else some (total.divide scale (.ofScaled xs.length 0))) (rest.eval rows)
  | .avgBig (n := n) e rest =>
    let xs := rows.filterMap fun r => Cell.toOption (α := Int) n (e.eval r)
    .cons (if xs.isEmpty then none else some (PgNumeric.divide 0 (.ofScaled xs.sumInt 0) (.ofScaled xs.length 0))) (rest.eval rows)
  | .sumInt e rest =>
    .cons (sumValues (presentInts e rows)) (rest.eval rows)
  | .minInt e rest =>
    .cons ((presentInts e rows).fold1 minInt32 minInt32_comm minInt32_assoc) (rest.eval rows)
  | .maxInt e rest =>
    .cons ((presentInts e rows).fold1 maxInt32 maxInt32_comm maxInt32_assoc) (rest.eval rows)

def groupRows (keys : Projection s k) (counts : Aggregates s t) (rows : Bag (Row s)) :
    Bag (Row (k ++ t)) :=
  match keys with
  | .nil => Bag.singleton (counts.eval rows)
  | .cons key rest =>
    let keyOf := (Projection.cons key rest).eval
    ((rows.map keyOf).eraseDups).map fun k =>
      k.append (counts.eval (rows.filter fun row => keyOf row == k))

inductive SetOp where | union | intersect | exceptRows

def SetOp.rows (op : SetOp) (all : Bool) (left right : Bag (Row s)) : Bag (Row s) :=
  match op with
  | .union => if all then left + right else (left + right).eraseDups
  | .intersect | .exceptRows =>
    left.eraseDups.flatMap fun row =>
      let l := left.count row
      let r := right.count row
      let copies := match op with
        | .intersect => if all then min l r else min 1 r
        | .exceptRows => if all then l - r else if r == 0 then 1 else 0
        | .union => 0
      Bag.replicate copies row

inductive WindowFunction (s : RowSchema) : ColumnType → Type where
  | rowNumber : WindowFunction s ⟨.int8,false⟩
  | rank : WindowFunction s ⟨.int8,false⟩
  | denseRank : WindowFunction s ⟨.int8,false⟩
  | aggregate : Aggregates s [t] → WindowFunction s t

private def windowRows (part : Projection s k) (rows : Bag (Row s))
    (value : Bag (Row s) → Row s → Value t) : Bag (Row (s ++ [t])) :=
  rows.map fun r =>
    let partition := rows.filter fun p => part.eval p == part.eval r
    r.append (.cons (value partition r) .nil)

/-- ROW_NUMBER chooses one ordering of tied occurrences and numbers from one
within each partition. A global sort is a witness for all partition orders. -/
def WindowFunction.Allows (part : Projection s k) (keys : List (SortKey s))
    (rows : Bag (Row s)) : WindowFunction s t → Bag (Row (s ++ [t])) → Prop
  | .rowNumber, output =>
    ∃ sorted : List (Row s), Bag.ofList sorted = rows ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) ∧
      output = Bag.ofList (sorted.zipIdx.map fun (r, i) =>
        let earlier := (sorted.take i).countP fun p => part.eval p == part.eval r
        r.append (.cons (Int.ofNat (1 + earlier)) .nil))
  | .rank, output =>
    output = windowRows (t := ⟨.int8, false⟩) part rows fun partition r =>
      Int.ofNat (1 + partition.countP fun p => decide (sortValues keys p < sortValues keys r))
  | .denseRank, output =>
    output = windowRows (t := ⟨.int8, false⟩) part rows fun partition r =>
      let earlier := (partition.map (sortValues keys)).filter fun p => decide (p < sortValues keys r)
      Int.ofNat (1 + earlier.eraseDups.length)
  | .aggregate agg, output =>
    output = windowRows part rows fun partition r =>
      (agg.eval (partition.filter fun p => precedes keys p r)).get .here

inductive SubqueryTest (outer inner : RowSchema) : ColumnType → Type where
  | firstValue : ColumnRef inner t → SubqueryTest outer inner ⟨t.dtype,true⟩
  | existsRows : SubqueryTest outer inner ⟨.bool,false⟩
  | member : ScalarExpr (outer ++ inner) ⟨.bool,n⟩ → SubqueryTest outer inner ⟨.bool,true⟩

private theorem sqlOr_comm (a b : Option Bool) : sqlOr a b = sqlOr b a := by
  cases a with
  | none => cases b with | none => rfl | some b => cases b <;> rfl
  | some a => cases a <;> (cases b with | none => rfl | some b => cases b <;> rfl)

private theorem sqlOr_assoc (a b c : Option Bool) : sqlOr (sqlOr a b) c = sqlOr a (sqlOr b c) := by
  cases a with
  | none => cases b with
    | none => cases c with | none => rfl | some c => cases c <;> rfl
    | some b => cases b <;> (cases c with | none => rfl | some c => cases c <;> rfl)
  | some a => cases a <;> (cases b with
    | none => cases c with | none => rfl | some c => cases c <;> rfl
    | some b => cases b <;> (cases c with | none => rfl | some c => cases c <;> rfl))

/-- Evaluate a `member` subquery predicate over a bag of inner rows. -/
def SubqueryTest.evalMember (row : Row s) (rows : Bag (Row t))
    (eq : ScalarExpr (s ++ t) ⟨.bool, n⟩) : Option Bool :=
  rows.fold
    (fun acc r => sqlOr acc (Cell.toOption (α := Bool) n (eq.eval (row.append r))))
    (fun acc a b => by
      dsimp only
      rw [sqlOr_assoc, sqlOr_comm (Cell.toOption n (eq.eval (row.append a))), ← sqlOr_assoc])
    (some false)

/-- Values permitted by a subquery test on an inner result bag.
`existsRows` and `member` are deterministic; `firstValue` permits any inner element when non-empty. -/
def SubqueryTest.Allows (row : Row s) (rows : Bag (Row t)) :
    SubqueryTest s t col → Value col → Prop
  | .firstValue (t := t) col, val =>
    (rows = ∅ ∧ val = none) ∨
      (∃ r ∈ rows, val = Cell.toOption t.nullable (r.get col))
  | .existsRows, val => val = !rows.isEmpty
  | .member eq, val => val = SubqueryTest.evalMember row rows eq

def sliceRows (offset : Nat) (limit : Option Nat) (rows : List α) : List α :=
  let rest := rows.drop offset
  match limit with
  | some n => rest.take n
  | none => rest

inductive Plan (c : Catalog) : RowSchema → Type where
  /-- Slice rows in any order consistent with the keys. Empty keys allow any order. -/
  | slice : Nat → Option Nat → List (SortKey s) → Plan c s → Plan c s
  /-- Choose the input bag once and make it available to the whole body. -/
  | letRows : Plan c input → (Bag (Row input) → Plan c output) → Plan c output
  | window : Projection s k → List (SortKey s) → WindowFunction s t → Plan c s → Plan c (s ++ [t])
  | subquery : SubqueryTest s t col → Plan c s → (Row s → Plan c t) → Plan c (s ++ [col])
  | setOp : SetOp → Bool → Plan c s → Plan c s → Plan c s
  | distinctRows : Plan c s → Plan c s
  | group : Projection s k → Aggregates s t → Plan c s → Plan c (k ++ t)
  | scan (id : c.TableId) : Plan c (c.table id).schema
  | rows (values : Bag (Row s)) : Plan c s
  | filter : ScalarExpr s ⟨.bool,n⟩ → Plan c s → Plan c s
  | project : Projection s t → Plan c s → Plan c t
  | innerJoin : ScalarExpr (l ++ r) ⟨.bool,n⟩ → Plan c l → Plan c r → Plan c (l ++ r)
  | outerJoin (kind : OuterJoinKind) : ScalarExpr (l ++ r) ⟨.bool,n⟩ →
      Plan c l → Plan c r → Plan c (kind.schema l r)

/-- The output bags permitted by a plan on the given database. -/
def Plan.Allows (db : DatabaseInstance c) : Plan c s → Bag (Row s) → Prop
  | .window part keys f child, output =>
    ∃ rows, child.Allows db rows ∧ f.Allows part keys rows output
  | .subquery test child body, output =>
    ∃ input, child.Allows db input ∧
      Bag.MapRel (fun row result =>
        ∃ inner val, (body row).Allows db inner ∧ test.Allows row inner val ∧
          result = row.append (.cons val .nil)) input output
  | .setOp op all left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧ output = op.rows all ls rs
  | .distinctRows child, output =>
    ∃ rows, child.Allows db rows ∧ output = rows.eraseDups
  | .group keys counts child, output =>
    ∃ rows, child.Allows db rows ∧ output = groupRows keys counts rows
  | .scan id, output => output = db id
  | .rows values, output => output = values
  | .filter p child, output =>
    ∃ rows, child.Allows db rows ∧ output = rows.filter p.keeps
  | .project fields child, output =>
    ∃ rows, child.Allows db rows ∧ output = rows.map fields.eval
  | .innerJoin p left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧
      output = ls.flatMap fun l => (rs.map l.append).filter p.keeps
  | .outerJoin kind p left right, output =>
    ∃ ls rs, left.Allows db ls ∧ right.Allows db rs ∧
      output = kind.rows (fun l r => p.keeps (l.append r)) ls rs
  | .slice offset limit keys child, output =>
    ∃ sorted : List (Row s), child.Allows db (Bag.ofList sorted) ∧
      sorted.Pairwise (fun a b => precedes keys a b = true) ∧
      output = Bag.ofList (sliceRows offset limit sorted)
  | .letRows child body, output =>
    ∃ selected, child.Allows db selected ∧ (body selected).Allows db output

/-- Plans agree when they admit the same output bags. -/
def Plan.BagEquivalent (a b : Plan c s) : Prop :=
  ∀ db rows, a.Allows db rows ↔ b.Allows db rows

end FlameCore
