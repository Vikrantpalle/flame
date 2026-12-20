import FlameCore.Model.Plans
import FlameCore.Proof.Expressions

namespace FlameCore

theorem Plan.filter_project (p : Projection s t) (above : ScalarExpr t ⟨.bool,n⟩)
    (below : ScalarExpr s ⟨.bool,m⟩) (child : Plan c s)
    (agrees : ∀ r, above.keeps (p.eval r) = below.keeps r) :
    BagEquivalent (.filter above (.project p child)) (.project p (.filter below child)) := by
  have commutes (rows : Bag (Row s)) :
      (rows.map p.eval).filter above.keeps = (rows.filter below.keeps).map p.eval := by
    rw [Bag.filter_map]
    have hfn : above.keeps ∘ p.eval = below.keeps := funext agrees
    rw [hfn]
  intro db output
  simp only [Allows]
  constructor
  · rintro ⟨middle, ⟨input, h, rfl⟩, rfl⟩
    exact ⟨input.filter below.keeps, ⟨input, h, rfl⟩, commutes input⟩
  · rintro ⟨middle, ⟨input, h, rfl⟩, rfl⟩
    exact ⟨input.map p.eval, ⟨input, h, rfl⟩, (commutes input).symm⟩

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

theorem mergeSums_comm (a b : Option Int) :
    mergeSums a b = mergeSums b a := by
  cases a <;> cases b <;> simp [mergeSums, Int.add_comm]

theorem sumValues_add (xs ys : Bag Int32) :
    sumValues (xs + ys) = mergeSums (sumValues xs) (sumValues ys) := by
  induction xs using Bag.induction with
  | empty =>
    rw [Bag.empty_add]
    change sumValues ys = mergeSums none (sumValues ys)
    cases sumValues ys <;> rfl
  | cons x xs ih =>
    induction xs using Bag.inductionOn with
    | h lxs =>
      induction ys using Bag.inductionOn with
      | h lys =>
        change mergeSums (some x.toInt) (sumValues (Bag.ofList lxs + Bag.ofList lys)) =
          mergeSums (mergeSums (some x.toInt) (sumValues (Bag.ofList lxs))) (sumValues (Bag.ofList lys))
        rw [ih, mergeSums_assoc]

theorem sumValues_partitions (parts : Bag (Bag Int32)) :
    sumValues (parts.flatMap id) =
      (parts.map sumValues).foldr mergeSums
        (fun a b acc => by rw [← mergeSums_assoc, mergeSums_comm a b, mergeSums_assoc]) none := by
  induction parts using Bag.induction with
  | empty => rfl
  | cons xs parts ih =>
    simp only [Bag.flatMap_cons, id, Bag.map_cons]
    rw [sumValues_add, ih]
    induction parts using Bag.inductionOn with
    | h ps => rfl

end FlameCore
