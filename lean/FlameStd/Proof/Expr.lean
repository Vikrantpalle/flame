import FlameCore.Model.Plans
import FlameCore.Proof.Expressions

namespace FlameStd.Proof

open FlameCore

/-! ### 3-valued SQL boolean logic (`sqlAnd`, `sqlOr`, `Cell.toOption`) -/

@[simp] theorem toOption_false (x : α) : Cell.toOption (α := α) false x = some x := rfl
@[simp] theorem toOption_true (x : Option α) : Cell.toOption (α := α) true x = x := rfl

@[simp] theorem sqlAnd_getD_false (a b : Option Bool) :
    (sqlAnd a b).getD false = (a.getD false && b.getD false) := by
  cases a <;> cases b <;> try rfl
  all_goals rename_i x; cases x <;> try rfl
  all_goals rename_i y; cases y <;> rfl

@[simp] theorem sqlOr_getD_false (a b : Option Bool) :
    (sqlOr a b).getD false = (a.getD false || b.getD false) := by
  cases a <;> cases b <;> try rfl
  all_goals rename_i x; cases x <;> try rfl
  all_goals rename_i y; cases y <;> rfl

theorem sqlOr_foldl_getD_false (xs : List α) (f : α → Option Bool) (init : Option Bool) :
    (xs.foldl (fun acc x => sqlOr acc (f x)) init).getD false =
      (init.getD false || xs.any fun x => (f x).getD false) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, sqlOr_getD_false, Bool.or_assoc]

@[simp] theorem subquery_member_getD_false
    (row : Row s) (rows : Bag (Row t)) (eq : ScalarExpr (s ++ t) ⟨.bool, n⟩) :
    (SubqueryTest.evalMember row rows eq).getD false =
      rows.any fun r => eq.keeps (row.append r) := by
  induction rows using Bag.inductionOn with
  | h xs =>
    simpa [SubqueryTest.evalMember, ScalarExpr.keeps] using
      sqlOr_foldl_getD_false xs (fun r => Cell.toOption n (eq.eval (row.append r))) (some false)

/-! ### `ScalarExpr.keeps` simplification rules -/

@[simp] theorem keeps_lit_false (b : Bool) (r : Row s) :
    (ScalarExpr.lit (t := ⟨.bool, false⟩) b).keeps r = b := rfl

@[simp] theorem keeps_lit_true (b : Option Bool) (r : Row s) :
    (ScalarExpr.lit (t := ⟨.bool, true⟩) b).keeps r = b.getD false := rfl

@[simp] theorem keeps_choose (c : ScalarExpr s ⟨.bool, n⟩)
    (yes no : ScalarExpr s ⟨.bool, m⟩) (r : Row s) :
    (ScalarExpr.choose c yes no).keeps r =
      if c.keeps r then yes.keeps r else no.keeps r := by
  simp only [ScalarExpr.keeps, ScalarExpr.eval]
  split <;> rfl

@[simp] theorem keeps_and (x : ScalarExpr s ⟨.bool, a⟩) (y : ScalarExpr s ⟨.bool, b⟩) (r : Row s) :
    (ScalarExpr.binary .and x y).keeps r = (x.keeps r && y.keeps r) := by
  cases a <;> cases b
  · rfl
  · exact sqlAnd_getD_false (some (x.eval r)) (y.eval r)
  · exact sqlAnd_getD_false (x.eval r) (some (y.eval r))
  · exact sqlAnd_getD_false (x.eval r) (y.eval r)

@[simp] theorem keeps_or (x : ScalarExpr s ⟨.bool, a⟩) (y : ScalarExpr s ⟨.bool, b⟩) (r : Row s) :
    (ScalarExpr.binary .or x y).keeps r = (x.keeps r || y.keeps r) := by
  cases a <;> cases b
  · rfl
  · exact sqlOr_getD_false (some (x.eval r)) (y.eval r)
  · exact sqlOr_getD_false (x.eval r) (some (y.eval r))
  · exact sqlOr_getD_false (x.eval r) (y.eval r)

@[simp] theorem keeps_not_nonnull (x : ScalarExpr s ⟨.bool, false⟩) (r : Row s) :
    (ScalarExpr.unary .not x).keeps r = !(x.keeps r) := rfl

@[simp] theorem keeps_not_nullable (x : ScalarExpr s ⟨.bool, true⟩) (r : Row s) :
    (ScalarExpr.unary .not x).keeps r =
      BEq.beq (α := Option Bool) (x.eval r) (some false) := by
  change (Option.map Bool.not (x.eval r : Option Bool)).getD false =
    BEq.beq (α := Option Bool) (x.eval r) (some false)
  cases (x.eval r : Option Bool) with
  | none => rfl
  | some b => cases b <;> rfl

@[simp] theorem keeps_isNull (x : ScalarExpr s t) (r : Row s) :
    (ScalarExpr.unary .isNull x).keeps r = (Cell.toOption t.nullable (x.eval r)).isNone := rfl

@[simp] theorem keeps_isNotNull (x : ScalarExpr s t) (r : Row s) :
    (ScalarExpr.unary .not (.unary .isNull x)).keeps r =
      (Cell.toOption t.nullable (x.eval r)).isSome := by
  simp only [keeps_not_nonnull, keeps_isNull]
  cases Cell.toOption t.nullable (x.eval r) <;> rfl

private theorem bind_map_opt_eq {α : Type} [BEq α] (x y : Option α) :
    (x.bind fun i => y.map (i == ·)).getD false = (x.isSome && x == y) := by
  cases x <;> cases y <;> simp

private theorem bind_map_some_right {α : Type} [BEq α] (x : Option α) (y : α) :
    (x.bind fun i => (some y).map (i == ·)).getD false = (x == some y) := by
  cases x <;> simp

private theorem bind_map_some_left {α : Type} [BEq α] (x : α) (y : Option α) :
    ((some x).bind fun i => y.map (i == ·)).getD false = (some x == y) := by
  cases y <;> simp

@[simp] theorem keeps_eqInt_ff (x y : ScalarExpr s ⟨.int4, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqInt x y).keeps r = BEq.beq (α := Int32) (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_eqInt_tf (x : ScalarExpr s ⟨.int4, true⟩) (y : ScalarExpr s ⟨.int4, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqInt x y).keeps r = BEq.beq (α := Option Int32) (x.eval r) (some (y.eval r)) :=
  bind_map_some_right (α := Int32) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqInt_ft (x : ScalarExpr s ⟨.int4, false⟩) (y : ScalarExpr s ⟨.int4, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqInt x y).keeps r = BEq.beq (α := Option Int32) (some (x.eval r)) (y.eval r) :=
  bind_map_some_left (α := Int32) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqBig_ff (x y : ScalarExpr s ⟨.int8, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqBig x y).keeps r = BEq.beq (α := Int) (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_eqBig_tf (x : ScalarExpr s ⟨.int8, true⟩) (y : ScalarExpr s ⟨.int8, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqBig x y).keeps r = BEq.beq (α := Option Int) (x.eval r) (some (y.eval r)) :=
  bind_map_some_right (α := Int) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqBig_ft (x : ScalarExpr s ⟨.int8, false⟩) (y : ScalarExpr s ⟨.int8, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqBig x y).keeps r = BEq.beq (α := Option Int) (some (x.eval r)) (y.eval r) :=
  bind_map_some_left (α := Int) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqText_ff (x y : ScalarExpr s ⟨.text, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqText x y).keeps r = BEq.beq (α := String) (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_eqText_tf (x : ScalarExpr s ⟨.text, true⟩) (y : ScalarExpr s ⟨.text, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqText x y).keeps r = BEq.beq (α := Option String) (x.eval r) (some (y.eval r)) :=
  bind_map_some_right (α := String) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqText_ft (x : ScalarExpr s ⟨.text, false⟩) (y : ScalarExpr s ⟨.text, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqText x y).keeps r = BEq.beq (α := Option String) (some (x.eval r)) (y.eval r) :=
  bind_map_some_left (α := String) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqBool_ff (x y : ScalarExpr s ⟨.bool, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqBool x y).keeps r = BEq.beq (α := Bool) (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_eqNumeric_ff (x y : ScalarExpr s ⟨.numeric, false⟩) (r : Row s) :
    (ScalarExpr.binary .eqNumeric x y).keeps r = BEq.beq (α := PgNumeric) (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_gtInt_ff (x y : ScalarExpr s ⟨.int4, false⟩) (r : Row s) :
    (ScalarExpr.binary .gtInt x y).keeps r = decide (LT.lt (α := Int32) (y.eval r) (x.eval r)) := rfl

@[simp] theorem keeps_gtBig_ff (x y : ScalarExpr s ⟨.int8, false⟩) (r : Row s) :
    (ScalarExpr.binary .gtBig x y).keeps r = decide (LT.lt (α := Int) (y.eval r) (x.eval r)) := rfl

@[simp] theorem keeps_gtNumeric_ff (x y : ScalarExpr s ⟨.numeric, false⟩) (r : Row s) :
    (ScalarExpr.binary .gtNumeric x y).keeps r = PgNumeric.greater (x.eval r) (y.eval r) := rfl

@[simp] theorem keeps_eqInt_tt (x y : ScalarExpr s ⟨.int4, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqInt x y).keeps r =
      ((x.eval r : Option Int32).isSome && BEq.beq (α := Option Int32) (x.eval r) (y.eval r)) :=
  bind_map_opt_eq (α := Int32) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqBig_tt (x y : ScalarExpr s ⟨.int8, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqBig x y).keeps r =
      ((x.eval r : Option Int).isSome && BEq.beq (α := Option Int) (x.eval r) (y.eval r)) :=
  bind_map_opt_eq (α := Int) (x.eval r) (y.eval r)

@[simp] theorem keeps_eqText_tt (x y : ScalarExpr s ⟨.text, true⟩) (r : Row s) :
    (ScalarExpr.binary .eqText x y).keeps r =
      ((x.eval r : Option String).isSome && BEq.beq (α := Option String) (x.eval r) (y.eval r)) :=
  bind_map_opt_eq (α := String) (x.eval r) (y.eval r)

end FlameStd.Proof
