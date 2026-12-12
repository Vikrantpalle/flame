import FlameCore.Model.Plans
import FlameCore.Proof.Expressions

namespace FlameCore

theorem Plan.filter_project (p : Projection s t) (above : ScalarExpr t ⟨.bool,n⟩)
    (below : ScalarExpr s ⟨.bool,m⟩) (child : Plan c s)
    (agrees : ∀ r, above.keeps (p.eval r) = below.keeps r) :
    BagEquivalent (.filter above (.project p child)) (.project p (.filter below child)) := by
  have commutes (rows : List (Row s)) :
      (rows.map p.eval).filter above.keeps = (rows.filter below.keeps).map p.eval := by
    induction rows with
    | nil => rfl
    | cons r rs ih => cases h : below.keeps r <;> simp [List.filter, agrees, h, ih]
  intro db output
  simp only [Allows]
  constructor
  · rintro ⟨middle, ⟨input, h, hm⟩, ho⟩
    refine ⟨input.filter below.keeps, ⟨input, h, List.Perm.refl _⟩, ?_⟩
    exact ho.trans ((hm.filter _).trans (List.Perm.of_eq (commutes input)))
  · rintro ⟨middle, ⟨input, h, hm⟩, ho⟩
    refine ⟨input.map p.eval, ⟨input, h, List.Perm.refl _⟩, ?_⟩
    exact ho.trans ((hm.map _).trans (List.Perm.of_eq (commutes input).symm))

theorem Plan.pushFilter (p : Projection s t) (e : ScalarExpr t ⟨.bool,n⟩) (child : Plan c s) :
    BagEquivalent (.filter e (.project p child)) (.project p (.filter (e.subst p) child)) :=
  filter_project p e (e.subst p) child (by simp [ScalarExpr.keeps])

theorem Plan.outerJoin_congr (kind : OuterJoinKind) (p : ScalarExpr (l ++ r) ⟨.bool,n⟩)
    {a a' : Plan c l} {b b' : Plan c r} (ha : a.BagEquivalent a')
    (hb : b.BagEquivalent b') :
    (outerJoin kind p a b).BagEquivalent (outerJoin kind p a' b') := by
  intro db output
  simp only [Allows]
  constructor
  · rintro ⟨ls, rs, hl, hr, hp⟩
    exact ⟨ls, rs, (ha db ls).mp hl, (hb db rs).mp hr, hp⟩
  · rintro ⟨ls, rs, hl, hr, hp⟩
    exact ⟨ls, rs, (ha db ls).mpr hl, (hb db rs).mpr hr, hp⟩

theorem mergeSums_assoc (a b c : Option Int) :
    mergeSums (mergeSums a b) c = mergeSums a (mergeSums b c) := by
  cases a <;> cases b <;> cases c <;> simp [mergeSums, Int.add_assoc]

theorem sumValues_append (xs ys : List Int32) :
    sumValues (xs ++ ys) = mergeSums (sumValues xs) (sumValues ys) := by
  induction xs with
  | nil =>
    change sumValues ys = mergeSums none (sumValues ys)
    cases sumValues ys <;> rfl
  | cons x xs ih =>
    change mergeSums _ (sumValues (xs ++ ys)) = mergeSums (mergeSums _ (sumValues xs)) _
    rw [ih, mergeSums_assoc]

theorem sumValues_partitions (parts : List (List Int32)) :
    sumValues parts.flatten = (parts.map sumValues).foldr mergeSums none := by
  induction parts with
  | nil => rfl
  | cons xs parts ih => simp [sumValues_append, ih]

end FlameCore
