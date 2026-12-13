import Std

namespace FlameCore

inductive SqlType where
  | int4 | int8 | bool | text | date | timestamp | timestamptz | numeric
  deriving DecidableEq, Repr

structure ColumnType where
  dtype : SqlType
  nullable : Bool
  deriving DecidableEq, Repr

-- Shorthands for nullable columns in the original examples.
abbrev ColumnType.int4 : ColumnType := ⟨.int4, true⟩
abbrev ColumnType.bool : ColumnType := ⟨.bool, true⟩
abbrev RowSchema := List ColumnType

/-- Ordered temporal codes reserve 0 and the last code for PostgreSQL's infinities.
Finite codes count days or microseconds from Julian day zero, starting at 1. -/
abbrev PgDate := Fin (2147483494 + 2)
abbrev PgTimestamp := Fin (109203528 * 86400000000 + 2)

inductive PgNumeric where
  | negInf
  | finite (coefficient : Int) (scale : Nat) (canonical : scale = 0 ∨ coefficient % 10 ≠ 0)
  | posInf
  | nan
  deriving DecidableEq

def PgNumeric.ofScaled (c : Int) : Nat → PgNumeric
  | 0 => .finite c 0 (Or.inl rfl)
  | s+1 => if h : c % 10 = 0 then ofScaled (c / 10) s else .finite c (s+1) (Or.inr h)

/-- Zero as a PostgreSQL `NUMERIC`. -/
def PgNumeric.zero : PgNumeric :=
  PgNumeric.ofScaled 0 0

def PgNumeric.neg : PgNumeric → PgNumeric
  | .finite c s _ => ofScaled (-c) s
  | .nan => .nan
  | .negInf => .posInf
  | .posInf => .negInf

def PgNumeric.add : PgNumeric → PgNumeric → PgNumeric
  | .finite a s _, .finite b t _ =>
    let k := max s t
    ofScaled (a * 10^(k-s) + b * 10^(k-t)) k
  | .nan, _ | _, .nan | .negInf, .posInf | .posInf, .negInf => .nan
  | .negInf, _ | _, .negInf => .negInf
  | _, _ => .posInf

def PgNumeric.mul : PgNumeric → PgNumeric → PgNumeric
  | .finite a s _, .finite b t _ => ofScaled (a*b) (s+t)
  | .nan, _ | _, .nan => .nan
  | .finite a _ _, i | i, .finite a _ _ => if a == 0 then .nan else if a < 0 then i.neg else i
  | .negInf, .posInf | .posInf, .negInf => .negInf
  | _, _ => .posInf

private def roundedRatio (n d : Int) (scale : Nat) : PgNumeric :=
  let rounded := (2 * n.natAbs * 10^scale + d.natAbs) / (2*d.natAbs)
  PgNumeric.ofScaled (if decide (n < 0) != decide (d < 0) then -(rounded : Int) else rounded) scale

private def leadingGroup (c : Int) (scale : Nat) : Int × Nat :=
  if c == 0 then (0, 0) else
    let w := (((toString c.natAbs).length : Int) - 1 - scale) / 4
    let shift := 4*w + scale
    (w, c.natAbs * 10^(-shift).toNat / 10^shift.toNat)

/-- PostgreSQL chooses the quotient scale from base-10000 weights and both display scales. -/
def PgNumeric.divide (displayScale : Nat) : PgNumeric → PgNumeric → PgNumeric
  | .finite a s _, .finite b t _ =>
    let (wa, da) := leadingGroup a s
    let (wb, db) := leadingGroup b t
    let qw := wa - wb - (if da ≤ db then 1 else 0)
    let scale := min 1000 (max displayScale (16 - 4*qw).toNat)
    roundedRatio (a * 10^t) (b * 10^s) scale
  | .nan, _ | _, .nan => .nan
  | .finite .., _ => ofScaled 0 0
  | i, .finite b _ _ => if b < 0 then i.neg else i
  | _, _ => .nan

def PgNumeric.roundScale (target : Int) : PgNumeric → PgNumeric
  | .finite c s _ =>
    let dropped := ((s : Int) - target).toNat
    if dropped == 0 then ofScaled c s else
      let d := 10^dropped
      let rounded : Int := Int.ofNat ((2*c.natAbs + d) / (2*d))
      ofScaled ((if c < 0 then -rounded else rounded) * 10^(-target).toNat) target.toNat
  | x => x

def PgNumeric.greater : PgNumeric → PgNumeric → Bool
  | .nan, .nan => false
  | .nan, _ => true
  | _, .nan => false
  | .posInf, .posInf => false
  | .posInf, _ => true
  | _, .posInf => false
  | .finite a s _, .finite b t _ => decide (a * 10^t > b * 10^s)
  | .finite .., .negInf => true
  | .negInf, _ => false

/-- A lexicographic sort key for PostgreSQL NUMERIC. Nonzero finite values sort
first by their decimal exponent, then by their digits. The terminating zero
separates this key from subsequent sort columns. -/
def PgNumeric.orderKey : PgNumeric → List Int
  | .negInf => [-2]
  | .posInf => [2]
  | .nan => [3]
  | .finite coefficient scale _ =>
    if coefficient == 0 then [0] else
      let digits := (toString coefficient.natAbs).toList
      let magnitude := ((digits.length : Int) - scale) ::
        (digits.map (fun d => (d.toNat - '0'.toNat : Int) + 1) ++ [0])
      if coefficient < 0 then -1 :: magnitude.map Int.neg else 1 :: magnitude

def SqlType.scalar : SqlType → Type
  | .int4 => Int32
  | .int8 => Int
  | .numeric => PgNumeric
  | .date => PgDate
  | .timestamp | .timestamptz => PgTimestamp
  | .text => String
  | .bool => Bool

def Cell (α : Type) : Bool → Type
  | true => Option α
  | false => α

abbrev Value (t : ColumnType) := Cell t.dtype.scalar t.nullable

def Cell.toOption {α} : (n : Bool) → Cell α n → Option α
  | true, x => x
  | false, x => some x

instance : (t : ColumnType) → DecidableEq (Value t)
  | ⟨.int4, false⟩ => inferInstanceAs (DecidableEq Int32)
  | ⟨.int4, true⟩ => inferInstanceAs (DecidableEq (Option Int32))
  | ⟨.int8, false⟩ => inferInstanceAs (DecidableEq Int)
  | ⟨.int8, true⟩ => inferInstanceAs (DecidableEq (Option Int))
  | ⟨.numeric, false⟩ => inferInstanceAs (DecidableEq PgNumeric)
  | ⟨.numeric, true⟩ => inferInstanceAs (DecidableEq (Option PgNumeric))
  | ⟨.date, false⟩ => inferInstanceAs (DecidableEq PgDate)
  | ⟨.date, true⟩ => inferInstanceAs (DecidableEq (Option PgDate))
  | ⟨.timestamp, false⟩ => inferInstanceAs (DecidableEq PgTimestamp)
  | ⟨.timestamp, true⟩ => inferInstanceAs (DecidableEq (Option PgTimestamp))
  | ⟨.timestamptz, false⟩ => inferInstanceAs (DecidableEq PgTimestamp)
  | ⟨.timestamptz, true⟩ => inferInstanceAs (DecidableEq (Option PgTimestamp))
  | ⟨.text, false⟩ => inferInstanceAs (DecidableEq String)
  | ⟨.text, true⟩ => inferInstanceAs (DecidableEq (Option String))
  | ⟨.bool, false⟩ => inferInstanceAs (DecidableEq Bool)
  | ⟨.bool, true⟩ => inferInstanceAs (DecidableEq (Option Bool))

inductive Row : RowSchema → Type where
  | nil : Row []
  | cons : Value t → Row ts → Row (t :: ts)
  deriving DecidableEq

inductive ColumnRef : RowSchema → ColumnType → Type where
  | here : ColumnRef (t :: ts) t
  | there : ColumnRef ts t → ColumnRef (u :: ts) t

/-- Build a typed reference from a zero-based slot in the input schema. -/
def ColumnRef.at (i : Nat) {s : RowSchema} (h : i < s.length := by decide) :
    ColumnRef s (s[i]'h) :=
  match s, i with
  | [], _ => nomatch h
  | _ :: _, 0 => .here
  | _ :: ts, j + 1 => .there (ColumnRef.at j (s := ts) (Nat.lt_of_succ_lt_succ h))

def Row.get : Row ts → ColumnRef ts t → Value t
  | .cons v _, .here => v
  | .cons _ r, .there i => r.get i

def Row.append : Row xs → Row ys → Row (xs ++ ys)
  | .nil, right => right
  | .cons v rest, right => .cons v (rest.append right)

def RowSchema.asNullable (s : RowSchema) : RowSchema :=
  s.map fun t => { t with nullable := true }

@[simp] theorem RowSchema.asNullable_idem (s : RowSchema) :
    s.asNullable.asNullable = s.asNullable := by
  simp [asNullable, List.map_map, Function.comp_def]

def Row.asNullable : Row s → Row s.asNullable
  | .nil => .nil
  | .cons (t := t) x xs => .cons (Cell.toOption t.nullable x) xs.asNullable

def Row.nulls : (s : RowSchema) → Row s.asNullable
  | [] => .nil
  | _ :: ts => .cons none (Row.nulls ts)

end FlameCore
