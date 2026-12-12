import FlameCore.Model.Temporal

namespace FlameCore

def sqlAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def sqlOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Select the required result representation when both operands are required. -/
private def liftBinary {α β : Type} (required : α → α → β)
    (nullable : Option α → Option α → Option β) :
    (a b : Bool) → Cell α a → Cell α b → Cell β (a || b)
  | false, false, x, y => required x y
  | false, true, x, y => nullable (some x) y
  | true, false, x, y => nullable x (some y)
  | true, true, x, y => nullable x y

private def strictBinary (f : α → α → β) (a b : Bool) :=
  liftBinary f (fun x y => x.bind fun i => y.map (f i)) a b

private def likeChars : List Char → List Char → Bool
  | [], value => value.isEmpty
  | '%' :: rest, value => (List.range (value.length + 1)).any fun i => likeChars rest (value.drop i)
  | '_' :: rest, _ :: value => likeChars rest value
  | '\\' :: c :: rest, x :: value => c == x && likeChars rest value
  | c :: rest, x :: value => c == x && likeChars rest value
  | _, [] => false

inductive BinaryOp : ColumnType → ColumnType → ColumnType → Type where
  | addInt4 : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.int4,a || b⟩
  | subInt4 : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.int4,a || b⟩
  | mulInt4 : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.int4,a || b⟩
  | divInt4 : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.int4,a || b⟩
  | addInt8 : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.int8,a || b⟩
  | subInt8 : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.int8,a || b⟩
  | mulInt8 : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.int8,a || b⟩
  | divInt8 : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.int8,a || b⟩
  | addNumeric : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.numeric,a || b⟩
  | subNumeric : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.numeric,a || b⟩
  | mulNumeric : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.numeric,a || b⟩
  | divNumeric (scale : Nat) : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.numeric,a || b⟩
  | concatText : BinaryOp ⟨.text,a⟩ ⟨.text,b⟩ ⟨.text,a || b⟩
  | likeText : BinaryOp ⟨.text,a⟩ ⟨.text,b⟩ ⟨.bool,a || b⟩
  | coalesce : BinaryOp ⟨d,true⟩ ⟨d,n⟩ ⟨d,n⟩
  | eqInt : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.bool,a || b⟩
  | gtInt : BinaryOp ⟨.int4,a⟩ ⟨.int4,b⟩ ⟨.bool,a || b⟩
  | eqNumeric : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.bool,a || b⟩
  | gtNumeric : BinaryOp ⟨.numeric,a⟩ ⟨.numeric,b⟩ ⟨.bool,a || b⟩
  | eqBool : BinaryOp ⟨.bool,a⟩ ⟨.bool,b⟩ ⟨.bool,a || b⟩
  | gtTextC : BinaryOp ⟨.text,a⟩ ⟨.text,b⟩ ⟨.bool,a || b⟩
  | gtBool : BinaryOp ⟨.bool,a⟩ ⟨.bool,b⟩ ⟨.bool,a || b⟩
  | eqText : BinaryOp ⟨.text,a⟩ ⟨.text,b⟩ ⟨.bool,a || b⟩
  | eqBig : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.bool,a || b⟩
  | gtBig : BinaryOp ⟨.int8,a⟩ ⟨.int8,b⟩ ⟨.bool,a || b⟩
  | and : BinaryOp ⟨.bool,a⟩ ⟨.bool,b⟩ ⟨.bool,a || b⟩
  | or : BinaryOp ⟨.bool,a⟩ ⟨.bool,b⟩ ⟨.bool,a || b⟩

private def compareCells (cmp : Int32 → Int32 → Bool) (a b : Bool) :=
  liftBinary cmp (fun x y => x.bind fun i => y.map (cmp i)) a b

def BinaryOp.eval : BinaryOp l r t → Value l → Value r → Value t
  | .addInt4 => strictBinary (α := Int32) (· + ·) _ _
  | .subInt4 => strictBinary (α := Int32) (· - ·) _ _
  | .mulInt4 => strictBinary (α := Int32) (· * ·) _ _
  | .divInt4 => strictBinary (α := Int32) (· / ·) _ _
  | .addInt8 => strictBinary (α := Int) (· + ·) _ _
  | .subInt8 => strictBinary (α := Int) (· - ·) _ _
  | .mulInt8 => strictBinary (α := Int) (· * ·) _ _
  | .divInt8 => strictBinary (α := Int) Int.tdiv _ _
  | .addNumeric => strictBinary (α := PgNumeric) PgNumeric.add _ _
  | .subNumeric => strictBinary (α := PgNumeric) (fun a b => a.add b.neg) _ _
  | .mulNumeric => strictBinary (α := PgNumeric) PgNumeric.mul _ _
  | .divNumeric s => strictBinary (PgNumeric.divide s) _ _
  | .concatText => strictBinary (α := String) (· ++ ·) _ _
  | .likeText => strictBinary (α := String) (fun x pat => likeChars pat.toList x.toList) _ _
  | .coalesce (n := false) => fun x y => x.getD y
  | .coalesce (n := true) => fun x y => x.orElse fun _ => y
  | .eqInt => compareCells (· == ·) _ _
  | .gtInt => compareCells (fun i j => decide (i > j)) _ _
  | .eqNumeric => liftBinary (α := PgNumeric) (· == ·) (fun x y => x.bind fun i => y.map (i == ·)) _ _
  | .gtNumeric => liftBinary PgNumeric.greater (fun x y => x.bind fun i => y.map (PgNumeric.greater i)) _ _
  | .eqBool => liftBinary (α := Bool) (· == ·) (fun x y => x.bind fun i => y.map (i == ·)) _ _
  | .gtTextC => strictBinary (α := String) (fun x y => decide (x.toUTF8.data.toList > y.toUTF8.data.toList)) _ _
  | .gtBool => strictBinary (α := Bool) (fun x y => x && !y) _ _
  | .eqText => liftBinary (α := String) (· == ·) (fun x y => x.bind fun i => y.map (i == ·)) _ _
  | .eqBig => liftBinary (α := Int) (· == ·) (fun x y => x.bind fun i => y.map (i == ·)) _ _
  | .gtBig => liftBinary (α := Int) (fun i j => decide (i > j)) (fun x y => x.bind fun i => y.map fun j => decide (i > j)) _ _
  | .and => liftBinary (· && ·) sqlAnd _ _
  | .or => liftBinary (· || ·) sqlOr _ _

inductive UnaryOp : ColumnType → ColumnType → Type where
  | roundNumeric (scale : Int) : UnaryOp ⟨.numeric,n⟩ ⟨.numeric,n⟩
  | dateCompareKey : UnaryOp ⟨.date,n⟩ ⟨.int8,n⟩
  | timestampCompareKey : UnaryOp ⟨.timestamp,n⟩ ⟨.int8,n⟩
  | dateMidnight : UnaryOp ⟨.date,n⟩ ⟨.timestamp,n⟩
  | truncTs (unit : TruncUnit) : UnaryOp ⟨.timestamp,n⟩ ⟨.timestamp,n⟩
  | truncUtc (unit : TruncUnit) : UnaryOp ⟨.timestamptz,n⟩ ⟨.timestamptz,n⟩
  | shiftTs (delta : Int) : UnaryOp ⟨.timestamp,n⟩ ⟨.timestamp,n⟩
  | shiftUtc (delta : Int) : UnaryOp ⟨.timestamptz,n⟩ ⟨.timestamptz,n⟩
  | collateC : UnaryOp ⟨.text,n⟩ ⟨.text,n⟩
  | lowerC : UnaryOp ⟨.text,n⟩ ⟨.text,n⟩
  | trimSpace : UnaryOp ⟨.text,n⟩ ⟨.text,n⟩
  | toNumeric : UnaryOp ⟨.int8,n⟩ ⟨.numeric,n⟩
  | dateKey : UnaryOp ⟨.date,n⟩ ⟨.int8,n⟩
  | timestampKey : UnaryOp ⟨.timestamp,n⟩ ⟨.int8,n⟩
  | timestamptzKey : UnaryOp ⟨.timestamptz,n⟩ ⟨.int8,n⟩
  | nullable : UnaryOp ⟨d,false⟩ ⟨d,true⟩
  | widen : UnaryOp ⟨.int4,n⟩ ⟨.int8,n⟩
  | not : UnaryOp ⟨.bool,n⟩ ⟨.bool,n⟩
  | isNull : UnaryOp t ⟨.bool,false⟩

private def mapCell (f : α → β) : (n : Bool) → Cell α n → Cell β n
  | false, x => f x
  | true, x => x.map f

def UnaryOp.eval : UnaryOp s t → Value s → Value t
  | .roundNumeric s => mapCell (PgNumeric.roundScale s) _
  | .dateCompareKey => mapCell FlameCore.dateCompareKey _
  | .timestampCompareKey => mapCell FlameCore.timestampCompareKey _
  | .dateMidnight => mapCell FlameCore.dateMidnight _
  | .truncTs unit | .truncUtc unit => mapCell (truncateTime unit) _
  | .shiftTs delta | .shiftUtc delta => mapCell (shiftTime delta) _
  | .collateC => id
  | .lowerC => mapCell (fun (x : String) => x.map Char.toLower) _
  | .trimSpace => mapCell (fun (x : String) =>
    String.mk (((x.toList.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse)) _
  | .toNumeric (n := false) => fun x => .finite x 0 (Or.inl rfl)
  | .toNumeric (n := true) => Option.map (fun x => .finite x 0 (Or.inl rfl))
  | .dateKey (n := false) => fun x => Int.ofNat x.val
  | .dateKey (n := true) => Option.map (fun x => Int.ofNat x.val)
  | .timestampKey (n := false) => fun x => Int.ofNat x.val
  | .timestampKey (n := true) => Option.map (fun x => Int.ofNat x.val)
  | .timestamptzKey (n := false) => fun x => Int.ofNat x.val
  | .timestamptzKey (n := true) => Option.map (fun x => Int.ofNat x.val)
  | .nullable => some
  | .widen (n := true) => Option.map Int32.toInt
  | .widen (n := false) => Int32.toInt
  | .not (n := true) => Option.map Bool.not
  | .not (n := false) => Bool.not
  | .isNull => fun v => (Cell.toOption _ v).isNone

inductive ScalarExpr (input : RowSchema) : ColumnType → Type where
  | choose : ScalarExpr input ⟨.bool,n⟩ → ScalarExpr input t → ScalarExpr input t → ScalarExpr input t
  | col : ColumnRef input t → ScalarExpr input t
  | lit : Value t → ScalarExpr input t
  | unary : UnaryOp a t → ScalarExpr input a → ScalarExpr input t
  | binary : BinaryOp a b t → ScalarExpr input a → ScalarExpr input b → ScalarExpr input t

def ScalarExpr.eval (row : Row input) : ScalarExpr input t → Value t
  | .choose (n := n) cond yes no =>
    if (Cell.toOption (α := Bool) n (cond.eval row)).getD false then yes.eval row else no.eval row
  | .col c => row.get c
  | .lit v => v
  | .unary op x => op.eval (x.eval row)
  | .binary op x y => op.eval (x.eval row) (y.eval row)

def ScalarExpr.keeps (p : ScalarExpr input ⟨.bool,n⟩) (row : Row input) : Bool :=
  (Cell.toOption (α := Bool) n (p.eval row)).getD false

inductive Projection (input : RowSchema) : RowSchema → Type where
  | nil : Projection input []
  | cons : ScalarExpr input t → Projection input ts → Projection input (t :: ts)

def Projection.eval (row : Row input) : Projection input output → Row output
  | .nil => .nil
  | .cons e es => .cons (e.eval row) (es.eval row)

def Projection.lookup : Projection input output → ColumnRef output t → ScalarExpr input t
  | .cons e _, .here => e
  | .cons _ es, .there i => es.lookup i

def ScalarExpr.subst (p : Projection input output) : ScalarExpr output t → ScalarExpr input t
  | .choose c x y => .choose (c.subst p) (x.subst p) (y.subst p)
  | .col c => p.lookup c
  | .lit v => .lit v
  | .unary op x => .unary op (x.subst p)
  | .binary op x y => .binary op (x.subst p) (y.subst p)

inductive Direction where | asc | desc
inductive NullPlacement where | first | last

inductive SortKey (s : RowSchema) where
  | int4 (nullable : Bool) : ScalarExpr s ⟨.int4, nullable⟩ → Direction → NullPlacement → SortKey s
  | text (nullable : Bool) : ScalarExpr s ⟨.text, nullable⟩ → Direction → NullPlacement → SortKey s
  | int8 (nullable : Bool) : ScalarExpr s ⟨.int8, nullable⟩ → Direction → NullPlacement → SortKey s
  | numeric (nullable : Bool) : ScalarExpr s ⟨.numeric, nullable⟩ → Direction → NullPlacement → SortKey s

private def sortComponents (encode : α → List Int) (value : Option α)
    (dir : Direction) (nulls : NullPlacement) : List Int :=
  match value with
  | none => [match nulls with | .first => -1 | .last => 1]
  | some value =>
    let codes := encode value
    0 :: (match dir with | .asc => codes | .desc => codes.map Int.neg)

private def integerComponents (value : Option Int) (dir : Direction) (nulls : NullPlacement) : List Int :=
  match value with
  | none => [match nulls with | .first => -1 | .last => 1, 0]
  | some i => [0, match dir with | .asc => i | .desc => -i]

private def SortKey.components (key : SortKey s) (row : Row s) : List Int :=
  match key with
  | .int4 n e dir nulls =>
    integerComponents ((Cell.toOption (α := Int32) n (e.eval row)).map Int32.toInt) dir nulls
  | .text n e dir nulls =>
    -- Zero terminates this key before any following sort key. Reverse it with the bytes.
    sortComponents (fun value => value.toUTF8.data.toList.map (fun b => (b.toNat : Int) + 1) ++ [0])
      (Cell.toOption (α := String) n (e.eval row)) dir nulls
  | .int8 n e dir nulls =>
    integerComponents (Cell.toOption (α := Int) n (e.eval row)) dir nulls
  | .numeric n e dir nulls =>
    sortComponents PgNumeric.orderKey (Cell.toOption (α := PgNumeric) n (e.eval row)) dir nulls

def sortValues (keys : List (SortKey s)) (row : Row s) : List Int :=
  keys.flatMap fun key => key.components row

def precedes (keys : List (SortKey s)) (a b : Row s) : Bool :=
  decide (sortValues keys a ≤ sortValues keys b)

end FlameCore
