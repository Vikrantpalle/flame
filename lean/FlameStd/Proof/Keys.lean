import FlameCore
import FlameStd.Proof.Perm

namespace FlameStd.Proof

open FlameCore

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

end FlameStd.Proof
