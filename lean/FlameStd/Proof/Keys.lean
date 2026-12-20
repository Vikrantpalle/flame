import FlameStd.Spec.Relation
import FlameStd.Proof.Perm

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### `UniqueKey` and `PrimaryKey` lemmas -/

theorem primaryKey_not_null {rows : Bag α} {key : α → Option β}
    (h : PrimaryKey rows key) {row : α} (hmem : row ∈ rows) :
    ∃ k, key row = some k :=
  Option.isSome_iff_exists.mp (h.1 row hmem)

theorem uniqueKey_filter [BEq β] [LawfulBEq β]
    {rows : Bag α} {key : α → Option β} (h : UniqueKey rows key) (k : β) :
    (rows.filter fun r => key r == some k).length ≤ 1 := by
  unfold UniqueKey at h
  induction rows using Bag.induction with
  | empty => simp
  | cons r rs ih =>
    cases hk : key r with
    | none =>
      simp only [Bag.filterMap_cons, hk] at h
      simp [Bag.filter_cons, hk, ih h]
    | some v =>
      simp only [Bag.filterMap_cons, hk, Bag.nodup_cons] at h
      obtain ⟨hnotmem, hnodup⟩ := h
      by_cases hvk : v = k
      · subst hvk
        have hzero : (rs.filter fun x => key x == some v).length = 0 := by
          rw [Bag.length_eq_zero_iff, Bag.filter_eq_empty_iff]
          intro x hx
          cases hmatch : (key x == some v) with
          | false => rfl
          | true =>
            have hkx : key x = some v := beq_iff_eq.mp hmatch
            exact False.elim (hnotmem ((Bag.mem_filterMap ..).mpr ⟨x, hx, hkx⟩))
        simp [Bag.filter_cons, hk, hzero]
      · have hne : (some v == some k) = false := by simp [hvk]
        simp [Bag.filter_cons, hk, hne, ih hnodup]

theorem uniqueKey_filter_eq_empty_or_singleton [BEq β] [LawfulBEq β]
    {rows : Bag α} {key : α → Option β} (h : UniqueKey rows key) (k : β) :
    (rows.filter fun r => key r == some k) = ∅ ∨
      ∃ r, (rows.filter fun r => key r == some k) = Bag.singleton r := by
  have hle := uniqueKey_filter h k
  obtain ⟨xs, hxs⟩ := Bag.exists_rep (rows.filter fun r => key r == some k)
  rw [hxs, Bag.length_ofList] at hle
  cases xs with
  | nil => exact Or.inl hxs
  | cons r rest =>
    cases rest with
    | nil => exact Or.inr ⟨r, hxs⟩
    | cons _ _ => simp at hle

private theorem filterMap_ite_length (xs : Bag α) (p : α → Bool) (f : α → β) :
    (xs.filterMap fun x => if p x then some (f x) else none).length =
      (xs.filter p).length := by
  induction xs using Bag.induction with
  | empty => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [Bag.filterMap_cons, Bag.filter_cons, hp, ih]

theorem uniqueKey_innerJoin_length_le [BEq κ] [LawfulBEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (huniq : UniqueKey right (fun r => some (rk r))) :
    (FlameStd.innerJoin left right lk rk).length ≤ left.length := by
  induction left using Bag.induction with
  | empty => simp [FlameStd.innerJoin]
  | cons l ls ih =>
    have hstep : (right.filterMap fun r => if rk r == lk l then some (l.append r) else none).length ≤ 1 := by
      rw [filterMap_ite_length]
      have hfilt := uniqueKey_filter huniq (lk l)
      have heq : Bag.filter (fun r => rk r == lk l) right =
          Bag.filter (fun r => some (rk r) == some (lk l)) right := by
        congr 1
      rw [heq]
      exact hfilt
    simp only [FlameStd.innerJoin, Bag.flatMap_cons, Bag.length_add, Bag.length_cons] at ih ⊢
    omega

theorem uniqueKey_leftJoin_length [BEq κ] [LawfulBEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (huniq : UniqueKey right (fun r => some (rk r))) :
    (FlameStd.leftJoin left right lk rk).length = left.length := by
  induction left using Bag.induction with
  | empty => simp [FlameStd.leftJoin]
  | cons l ls ih =>
    have hfilt : (Bag.filter (fun r => rk r == lk l) right).length ≤ 1 := by
      have h1 := uniqueKey_filter huniq (lk l)
      have heq : Bag.filter (fun r => rk r == lk l) right =
          Bag.filter (fun r => some (rk r) == some (lk l)) right := by
        congr 1
      rw [heq]
      exact h1
    have hstep :
        (let hits := right.filter (fun r => rk r == lk l)
         if hits.isEmpty then Bag.singleton (l.append (NamedRow.nulls s₂ n₂))
         else hits.map fun r => l.append r.asNullable).length = 1 := by
      dsimp only [NamedTable.filter]
      obtain ⟨xs, hxs⟩ := Bag.exists_rep (Bag.filter (fun r => rk r == lk l) right)
      rw [hxs] at hfilt ⊢
      cases xs with
      | nil => simp
      | cons r rest =>
        cases rest with
        | nil => simp
        | cons _ _ => simp at hfilt
    simp only [FlameStd.leftJoin, Bag.flatMap_cons, Bag.length_add, Bag.length_cons] at ih ⊢
    rw [hstep, ih]
    omega

end FlameStd.Proof
