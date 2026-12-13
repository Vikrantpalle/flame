import FlameStd.Spec.Relation
import FlameStd.Proof.Perm

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### `UniqueKey` and `PrimaryKey` lemmas -/

theorem uniqueKey_perm {xs ys : List α} (h : xs.Perm ys) (key : α → Option β) :
    UniqueKey xs key ↔ UniqueKey ys key := by
  unfold UniqueKey
  exact (perm_filterMap h key).nodup_iff

theorem primaryKey_perm {xs ys : List α} (h : xs.Perm ys) (key : α → Option β) :
    PrimaryKey xs key ↔ PrimaryKey ys key := by
  unfold PrimaryKey
  constructor
  · rintro ⟨hnn, hu⟩
    exact ⟨fun r hr => hnn r (h.mem_iff.mpr hr), (uniqueKey_perm h key).mp hu⟩
  · rintro ⟨hnn, hu⟩
    exact ⟨fun r hr => hnn r (h.mem_iff.mp hr), (uniqueKey_perm h key).mpr hu⟩

theorem primaryKey_not_null {rows : List α} {key : α → Option β}
    (h : PrimaryKey rows key) {row : α} (hmem : row ∈ rows) :
    ∃ k, key row = some k :=
  Option.isSome_iff_exists.mp (h.1 row hmem)

theorem uniqueKey_filter [BEq β] [LawfulBEq β]
    {rows : List α} {key : α → Option β} (h : UniqueKey rows key) (k : β) :
    (rows.filter fun r => key r == some k).length ≤ 1 := by
  unfold UniqueKey at h
  induction rows with
  | nil => simp
  | cons r rs ih =>
    cases hk : key r with
    | none =>
      simp only [List.filterMap_cons, hk] at h
      simp [List.filter_cons, hk, ih h]
    | some v =>
      simp only [List.filterMap_cons, hk, List.nodup_cons] at h
      obtain ⟨hnotmem, hnodup⟩ := h
      by_cases hvk : v = k
      · subst hvk
        have hzero : (rs.filter fun x => key x == some v).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx hmatch
          have hkx : key x = some v := beq_iff_eq.mp hmatch
          exact hnotmem (List.mem_filterMap.mpr ⟨x, hx, hkx⟩)
        simp [List.filter_cons, hk, hzero]
      · have hne : (some v == some k) = false := by simp [hvk]
        simp [List.filter_cons, hk, hne, ih hnodup]

theorem uniqueKey_filter_eq_nil_or_singleton [BEq β] [LawfulBEq β]
    {rows : List α} {key : α → Option β} (h : UniqueKey rows key) (k : β) :
    (rows.filter fun r => key r == some k) = [] ∨
      ∃ r, (rows.filter fun r => key r == some k) = [r] := by
  have hle := uniqueKey_filter h k
  cases hfilt : rows.filter fun r => key r == some k with
  | nil => exact Or.inl rfl
  | cons r rest =>
    rw [hfilt] at hle
    cases rest with
    | nil => exact Or.inr ⟨r, rfl⟩
    | cons _ _ => simp at hle

private theorem filterMap_ite_length (xs : List α) (p : α → Bool) (f : α → β) :
    (xs.filterMap fun x => if p x then some (f x) else none).length =
      (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [List.filterMap_cons, List.filter_cons, hp, ih]

theorem uniqueKey_innerJoin_length_le [BEq κ] [LawfulBEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (huniq : UniqueKey right (fun r => some (rk r))) :
    (FlameStd.innerJoin left right lk rk).length ≤ left.length := by
  induction left with
  | nil => simp [FlameStd.innerJoin]
  | cons l ls ih =>
    have hstep : (right.filterMap fun r => if rk r == lk l then some (l.append r) else none).length ≤ 1 := by
      rw [filterMap_ite_length]
      have hfilt := uniqueKey_filter huniq (lk l)
      have heq : List.filter (fun r => rk r == lk l) right =
          List.filter (fun r => some (rk r) == some (lk l)) right := by
        congr 1
      rw [heq]
      exact hfilt
    simp only [FlameStd.innerJoin, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem uniqueKey_leftJoin_length [BEq κ] [LawfulBEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (huniq : UniqueKey right (fun r => some (rk r))) :
    (FlameStd.leftJoin left right lk rk).length = left.length := by
  induction left with
  | nil => simp [FlameStd.leftJoin]
  | cons l ls ih =>
    have hfilt : (List.filter (fun r => rk r == lk l) right).length ≤ 1 := by
      have h1 := uniqueKey_filter huniq (lk l)
      have heq : List.filter (fun r => rk r == lk l) right =
          List.filter (fun r => some (rk r) == some (lk l)) right := by
        congr 1
      rw [heq]
      exact h1
    have hstep :
        (let hits := List.filter (fun r => rk r == lk l) right
         if hits.isEmpty then [l.append (NamedRow.nulls s₂ n₂)]
         else hits.map fun r => l.append r.asNullable).length = 1 := by
      cases hh : List.filter (fun r => rk r == lk l) right with
      | nil => simp
      | cons r rest =>
        rw [hh] at hfilt
        cases rest with
        | nil => simp
        | cons _ _ => simp at hfilt
    simp only [FlameStd.leftJoin, NamedTable.filter, List.flatMap_cons,
      List.length_append, List.length_cons] at ih ⊢
    rw [hstep, ih]
    omega

end FlameStd.Proof
