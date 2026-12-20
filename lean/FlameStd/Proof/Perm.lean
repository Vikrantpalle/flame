import FlameStd.Spec.Agg

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### `PgNumeric` additive monoid laws (re-exported from `FlameCore`) -/

theorem ofScaled_mul_pow_ten (c : Int) (s d : Nat) :
    PgNumeric.ofScaled (c * (10 : Int) ^ d) (s + d) = PgNumeric.ofScaled c s :=
  PgNumeric.ofScaled_mul_pow_ten c s d

theorem pgNumeric_add_comm (a b : PgNumeric) : a.add b = b.add a :=
  PgNumeric.add_comm a b

theorem pgNumeric_add_zero (a : PgNumeric) : a.add PgNumeric.zero = a :=
  PgNumeric.add_zero a

theorem pgNumeric_zero_add (a : PgNumeric) : PgNumeric.zero.add a = a :=
  PgNumeric.zero_add a

theorem pgNumeric_add_assoc (a b c : PgNumeric) : (a.add b).add c = a.add (b.add c) :=
  PgNumeric.add_assoc a b c

/-! ### `List.Perm` combinators (re-exported from `FlameCore`) -/

theorem perm_flatMap {xs ys : List α} (h : xs.Perm ys) (f : α → List β) :
    (xs.flatMap f).Perm (ys.flatMap f) :=
  list_perm_flatMap h f

theorem perm_flatMap_right {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) :=
  list_perm_flatMap_right h

theorem perm_filterMap {xs ys : List α} (h : xs.Perm ys) (f : α → Option β) :
    (xs.filterMap f).Perm (ys.filterMap f) :=
  list_perm_filterMap h f

theorem perm_countP_eq {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.countP p = ys.countP p :=
  list_perm_countP_eq h p

theorem perm_foldl_eq {op : β → α → β}
    (hcomm : ∀ acc a b, op (op acc a) b = op (op acc b) a)
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldl op init = ys.foldl op init :=
  list_perm_foldl_eq hcomm h init

theorem perm_foldr_eq {op : α → β → β}
    (hcomm : ∀ a b acc, op a (op b acc) = op b (op a acc))
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldr op init = ys.foldr op init :=
  list_perm_foldr_eq hcomm h init

theorem perm_eraseDups [BEq α] [LawfulBEq α] {xs ys : List α} (h : xs.Perm ys) :
    xs.eraseDups.Perm ys.eraseDups :=
  list_perm_eraseDups h

end FlameStd.Proof
