import FlameStd.Spec.Agg

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### `PgNumeric` additive monoid laws -/

private theorem ofScaled_mul_ten (c : Int) (s : Nat) :
    PgNumeric.ofScaled (c * 10) (s + 1) = PgNumeric.ofScaled c s := by
  have hmod : (c * 10) % 10 = 0 := Int.mul_emod_left c 10
  have hdiv : (c * 10) / 10 = c := Int.mul_ediv_cancel c (by decide)
  simp [PgNumeric.ofScaled, hmod, hdiv]

theorem ofScaled_mul_pow_ten (c : Int) (s d : Nat) :
    PgNumeric.ofScaled (c * (10 : Int) ^ d) (s + d) = PgNumeric.ofScaled c s := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Int.pow_succ, ← Int.mul_assoc, ← Nat.add_assoc, ofScaled_mul_ten, ih]

private theorem ofScaled_canonical (a : Int) (s : Nat) (h : s = 0 ∨ a % 10 ≠ 0) :
    PgNumeric.ofScaled a s = .finite a s h := by
  cases s with
  | zero => rfl
  | succ s =>
    have hne : a % 10 ≠ 0 := h.resolve_left (Nat.succ_ne_zero s)
    simp [PgNumeric.ofScaled, hne]

private theorem ofScaled_spec (c : Int) (s : Nat) :
    ∃ a s' h, PgNumeric.ofScaled c s = .finite a s' h ∧ s' ≤ s ∧
      c = a * (10 : Int) ^ (s - s') := by
  induction s generalizing c with
  | zero =>
    exact ⟨c, 0, Or.inl rfl, rfl, Nat.le_refl 0, by simp⟩
  | succ s ih =>
    by_cases hmod : c % 10 = 0
    · obtain ⟨a, s', hcan, heq, hle, hval⟩ := ih (c / 10)
      refine ⟨a, s', hcan, ?_, Nat.le_succ_of_le hle, ?_⟩
      · simp [PgNumeric.ofScaled, hmod, heq]
      · have hdiv : c / 10 * 10 = c := by omega
        have hsub : s + 1 - s' = (s - s') + 1 := by omega
        rw [hsub, Int.pow_succ, ← Int.mul_assoc, ← hval, hdiv]
    · refine ⟨c, s + 1, Or.inr hmod, ?_, Nat.le_refl _, by simp⟩
      simp [PgNumeric.ofScaled, hmod]

theorem pgNumeric_add_comm (a b : PgNumeric) : a.add b = b.add a := by
  cases a <;> cases b <;> try rfl
  simp only [PgNumeric.add, Nat.max_comm, Int.add_comm]

theorem pgNumeric_add_zero (a : PgNumeric) : a.add PgNumeric.zero = a := by
  cases a with
  | negInf | posInf | nan => rfl
  | finite c s h =>
    have hmax : max s 0 = s := by omega
    simp only [PgNumeric.zero, PgNumeric.ofScaled, PgNumeric.add, hmax,
      Nat.sub_self, Int.pow_zero, Int.mul_one, Int.zero_mul, Int.add_zero]
    exact ofScaled_canonical c s h

theorem pgNumeric_zero_add (a : PgNumeric) : PgNumeric.zero.add a = a := by
  rw [pgNumeric_add_comm, pgNumeric_add_zero]

private theorem pow_ten_add (m n : Nat) :
    (10 : Int) ^ (m + n) = (10 : Int) ^ m * (10 : Int) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Int.pow_succ, ih, Int.pow_succ, Int.mul_assoc]

theorem pgNumeric_add_assoc (a b c : PgNumeric) :
    (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  case negInf.finite.finite | posInf.finite.finite =>
    simp only [PgNumeric.add]
    obtain ⟨_, _, _, heq, _, _⟩ := ofScaled_spec _ _
    rw [heq]
  case nan.finite.finite =>
    simp [PgNumeric.add]
  case finite.finite.negInf | finite.finite.posInf | finite.finite.nan =>
    simp only [PgNumeric.add]
    obtain ⟨_, _, _, heq, _, _⟩ := ofScaled_spec _ _
    rw [heq]
  case finite.finite.finite a s ha b t hb c u hc =>
    simp only [PgNumeric.add]
    let k1 := max s t
    let k2 := max t u
    obtain ⟨ab, s1, h1, hab, hs1, hval1⟩ :=
      ofScaled_spec (a * (10 : Int) ^ (k1 - s) + b * (10 : Int) ^ (k1 - t)) k1
    obtain ⟨bc, s2, h2, hbc, hs2, hval2⟩ :=
      ofScaled_spec (b * (10 : Int) ^ (k2 - t) + c * (10 : Int) ^ (k2 - u)) k2
    rw [hab, hbc]
    simp only [PgNumeric.add]
    let M := max (max s t) u
    have hM1 : max s1 u ≤ M := by omega
    have hM2 : max s s2 ≤ M := by omega
    have hlhs :
        PgNumeric.ofScaled
          (ab * (10 : Int) ^ (max s1 u - s1) + c * (10 : Int) ^ (max s1 u - u)) (max s1 u) =
        PgNumeric.ofScaled
          (a * (10 : Int) ^ (M - s) + b * (10 : Int) ^ (M - t) + c * (10 : Int) ^ (M - u)) M := by
      have hd := ofScaled_mul_pow_ten
        (ab * (10 : Int) ^ (max s1 u - s1) + c * (10 : Int) ^ (max s1 u - u))
        (max s1 u) (M - max s1 u)
      rw [Nat.add_sub_of_le hM1] at hd
      rw [← hd]
      congr 1
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, ← pow_ten_add, ← pow_ten_add]
      have e1 : max s1 u - s1 + (M - max s1 u) = (k1 - s1) + (M - k1) := by omega
      have e2 : max s1 u - u + (M - max s1 u) = M - u := by omega
      rw [e1, e2, pow_ten_add, ← Int.mul_assoc, ← hval1, Int.add_mul,
          Int.mul_assoc, Int.mul_assoc, ← pow_ten_add, ← pow_ten_add]
      have es : k1 - s + (M - k1) = M - s := by omega
      have et : k1 - t + (M - k1) = M - t := by omega
      rw [es, et]
    have hrhs :
        PgNumeric.ofScaled
          (a * (10 : Int) ^ (max s s2 - s) + bc * (10 : Int) ^ (max s s2 - s2)) (max s s2) =
        PgNumeric.ofScaled
          (a * (10 : Int) ^ (M - s) + b * (10 : Int) ^ (M - t) + c * (10 : Int) ^ (M - u)) M := by
      have hd := ofScaled_mul_pow_ten
        (a * (10 : Int) ^ (max s s2 - s) + bc * (10 : Int) ^ (max s s2 - s2))
        (max s s2) (M - max s s2)
      rw [Nat.add_sub_of_le hM2] at hd
      rw [← hd]
      congr 1
      rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc, ← pow_ten_add, ← pow_ten_add]
      have e1 : max s s2 - s + (M - max s s2) = M - s := by omega
      have e2 : max s s2 - s2 + (M - max s s2) = (k2 - s2) + (M - k2) := by omega
      rw [e1, e2, pow_ten_add, ← Int.mul_assoc, ← hval2, Int.add_mul,
          Int.mul_assoc, Int.mul_assoc, ← pow_ten_add, ← pow_ten_add]
      have et : k2 - t + (M - k2) = M - t := by omega
      have eu : k2 - u + (M - k2) = M - u := by omega
      rw [et, eu, Int.add_assoc]
    rw [hlhs, hrhs]

/-! ### `List.Perm` combinators -/

theorem perm_flatMap {xs ys : List α} (h : xs.Perm ys) (f : α → List β) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_flatMap_right {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem perm_filterMap {xs ys : List α} (h : xs.Perm ys) (f : α → Option β) :
    (xs.filterMap f).Perm (ys.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    cases hf : f x with
    | none => simpa [List.filterMap_cons, hf] using ih
    | some b => simpa [List.filterMap_cons, hf] using ih.cons b
  | swap x y l =>
    cases hx : f x <;> cases hy : f y <;> simp [List.filterMap_cons, hx, hy]
    exact List.Perm.swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_countP_eq {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.countP p = ys.countP p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y l =>
    simp only [List.countP_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem perm_foldl_eq {op : β → α → β}
    (hcomm : ∀ acc a b, op (op acc a) b = op (op acc b) a)
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldl op init = ys.foldl op init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih => exact ih (op init x)
  | swap x y l =>
    simp only [List.foldl_cons, hcomm]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

theorem perm_foldr_eq {op : α → β → β}
    (hcomm : ∀ a b acc, op a (op b acc) = op b (op a acc))
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldr op init = ys.foldr op init := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.foldr_cons, ih]
  | swap x y l => simp [List.foldr_cons, hcomm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem eraseDups_mem [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    a ∈ xs.eraseDups ↔ a ∈ xs := by
  unfold List.eraseDups
  suffices ∀ (l acc : List α), a ∈ List.eraseDups.loop l acc ↔ a ∈ l ∨ a ∈ acc by
    simpa using this xs []
  intro l
  induction l with
  | nil => intro acc; simp [List.eraseDups.loop]
  | cons x xs ih =>
    intro acc
    simp only [List.eraseDups.loop]
    split
    · rename_i hmem
      have hx : x ∈ acc := by
        simpa [List.any_eq_true, beq_iff_eq] using hmem
      rw [ih acc]
      constructor
      · rintro (h | h)
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr hx
          · exact Or.inl h'
        · exact Or.inr h
    · rw [ih (x :: acc)]
      simp [or_assoc, or_left_comm, or_comm]

private theorem eraseDups_nodup [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  unfold List.eraseDups
  suffices ∀ (l acc : List α), acc.Nodup → (List.eraseDups.loop l acc).Nodup by
    exact this xs [] List.nodup_nil
  intro l
  induction l with
  | nil =>
    intro acc hacc
    simpa [List.eraseDups.loop] using (List.reverse_perm acc).nodup_iff.mpr hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.eraseDups.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      apply ih (x :: acc)
      refine List.nodup_cons.mpr ⟨?_, hacc⟩
      intro hx
      have htrue : List.elem x acc = true := List.elem_eq_true_of_mem hx
      rw [htrue] at hnot
      cases hnot

theorem perm_eraseDups [BEq α] [LawfulBEq α] {xs ys : List α} (h : xs.Perm ys) :
    xs.eraseDups.Perm ys.eraseDups := by
  have nodup_perm_of_mem : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁.Perm l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hmem
      cases l₂ with
      | nil => exact .nil
      | cons b _ => exact False.elim ((hmem b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons a l₁ ih =>
      intro l₂ hn1 hn2 hmem
      have ha2 : a ∈ l₂ := (hmem a).mp (List.mem_cons_self ..)
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ha2
      have hl₂' : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
      have hna1 : a ∉ l₁ := (List.nodup_cons.mp hn1).1
      have hnl1 : l₁.Nodup := (List.nodup_cons.mp hn1).2
      have hn2' : (a :: (p ++ q)).Nodup := hl₂'.nodup_iff.mp hn2
      have hna2 : a ∉ p ++ q := (List.nodup_cons.mp hn2').1
      have hnl2' : (p ++ q).Nodup := (List.nodup_cons.mp hn2').2
      have hsub : l₁.Perm (p ++ q) := ih hnl1 hnl2' fun x => by
        constructor
        · intro hx
          have hx2 : x ∈ a :: (p ++ q) := hl₂'.mem_iff.mp ((hmem x).mp (List.mem_cons_of_mem _ hx))
          rcases List.mem_cons.mp hx2 with rfl | hx'
          · exact False.elim (hna1 hx)
          · exact hx'
        · intro hx
          have hx1 : x ∈ a :: l₁ := (hmem x).mpr (hl₂'.mem_iff.mpr (List.mem_cons_of_mem _ hx))
          rcases List.mem_cons.mp hx1 with rfl | hx'
          · exact False.elim (hna2 hx)
          · exact hx'
      exact (hsub.cons a).trans hl₂'.symm
  exact nodup_perm_of_mem (eraseDups_nodup xs) (eraseDups_nodup ys) fun a => by
    simp only [eraseDups_mem]
    exact h.mem_iff

/-! ### `FlameStd` aggregate invariance under `List.Perm` -/

theorem perm_count {xs ys : List α} (h : xs.Perm ys) :
    count xs = count ys := by
  simp [count, h.length_eq]

theorem perm_countIf {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    countIf xs p = countIf ys p := by
  simp [countIf, perm_countP_eq h p]

theorem perm_sumInt {xs ys : List Int} (h : xs.Perm ys) :
    sumInt xs = sumInt ys :=
  perm_foldl_eq (fun acc a b => by omega) h 0

theorem perm_sumNumeric {xs ys : List (Option PgNumeric)} (h : xs.Perm ys) :
    sumNumeric xs = sumNumeric ys := by
  have hf : (xs.filterMap id).Perm (ys.filterMap id) := perm_filterMap h id
  unfold sumNumeric
  cases hxs : xs.filterMap id with
  | nil =>
    have hys : ys.filterMap id = [] := ((hxs ▸ hf).nil_eq).symm
    rw [hys]
  | cons a as =>
    cases hys : ys.filterMap id with
    | nil =>
      rw [hxs, hys] at hf
      have := hf.length_eq
      simp at this
    | cons b bs =>
      rw [hxs, hys] at hf
      have hsum : (a :: as).foldl PgNumeric.add PgNumeric.zero =
          (b :: bs).foldl PgNumeric.add PgNumeric.zero :=
        perm_foldl_eq
          (fun acc u v => by rw [pgNumeric_add_assoc, pgNumeric_add_comm u v, ← pgNumeric_add_assoc])
          hf PgNumeric.zero
      simp only [List.foldl_cons, pgNumeric_zero_add] at hsum
      simp [hsum]

theorem perm_sumNumericAll {xs ys : List (Option PgNumeric)} (h : xs.Perm ys) :
    sumNumericAll xs = sumNumericAll ys := by
  unfold sumNumericAll
  refine perm_foldr_eq ?_ h (some PgNumeric.zero)
  intro a b acc
  cases a <;> cases b <;> cases acc <;> simp [Bind.bind, Option.bind, Pure.pure]
  rename_i x y z
  rw [← pgNumeric_add_assoc, pgNumeric_add_comm x y, pgNumeric_add_assoc]

end FlameStd.Proof
