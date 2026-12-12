import FlameCore.Incremental

namespace FlameCore

namespace ChangeContract

theorem watermarkMonotonic_implies_appendOnly {key : α → Option Int} {before after : List α}
    (h : watermarkMonotonic key before after) : appendOnly before after :=
  let ⟨added, hperm, _⟩ := h
  ⟨added, hperm⟩

theorem appendOnly_perm_left {b₁ b₂ after : List α} (hp : b₁.Perm b₂)
    (h : appendOnly b₁ after) : appendOnly b₂ after := by
  obtain ⟨added, hperm⟩ := h
  exact ⟨added, hperm.trans (hp.append_right added)⟩

theorem appendOnly_perm_right {before a₁ a₂ : List α} (hp : a₁.Perm a₂)
    (h : appendOnly before a₁) : appendOnly before a₂ := by
  obtain ⟨added, hperm⟩ := h
  exact ⟨added, hp.symm.trans hperm⟩

theorem scopedBy_perm {key : α → Option β} {changed : β → Bool}
    {b₁ b₂ a₁ a₂ : List α} (hb : b₁.Perm b₂) (ha : a₁.Perm a₂)
    (h : scopedBy key changed b₁ a₁) :
    scopedBy key changed b₂ a₂ :=
  (hb.symm.filter _).trans (h.trans (ha.filter _))

end ChangeContract

/-- The `append` strategy unconditionally satisfies `ChangeContract.appendOnly`. -/
theorem IncrementalStrategy.append_produces_appendOnly
    (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (validAfter : DatabaseInstance c → Prop := validBefore) :
    (IncrementalStrategy.append (α := Row s)).ProducesChange
      fullQuery validBefore validChange incrementalQuery ChangeContract.appendOnly validAfter := by
  intro _ _ _ _ _ previous _ incrementalRows _ result happly
  simp [IncrementalStrategy.apply] at happly
  exact ⟨incrementalRows, happly ▸ List.Perm.refl _⟩

/-- Every incremental strategy trivially satisfies `ChangeContract.arbitrary`. -/
theorem IncrementalStrategy.produces_arbitrary
    (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (validAfter : DatabaseInstance c → Prop := validBefore) :
    strategy.ProducesChange
      fullQuery validBefore validChange incrementalQuery ChangeContract.arbitrary validAfter := by
  intro _ _ _ _ _ _ _ _ _ _ _
  trivial

/-- A `deleteInsert` batch that only touches rows in `changed` keys/partitions preserves all others. -/
theorem IncrementalStrategy.deleteInsert_apply_scopedBy
    {key : α → Option β} {changed : β → Bool} {same : α → α → Bool}
    {previous batch result : List α}
    (happly : (IncrementalStrategy.deleteInsert same).apply previous batch = some result)
    (hbatch : ∀ r ∈ batch, ∃ k, key r = some k ∧ changed k = true)
    (hmatch : ∀ p ∈ previous, ∀ b ∈ batch, same p b = true →
      ∃ k, key p = some k ∧ changed k = true) :
    ChangeContract.scopedBy key changed previous result := by
  simp only [IncrementalStrategy.apply, Option.some.injEq] at happly
  subst happly
  dsimp only [ChangeContract.scopedBy]
  rw [List.filter_append]
  have hbatchEmpty : batch.filter (fun r => (key r).elim true (fun k => !changed k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    obtain ⟨k, hk, hc⟩ := hbatch r hr
    simp [hk, hc]
  rw [hbatchEmpty, List.append_nil]
  suffices h :
      previous.filter (fun r => (key r).elim true (fun k => !changed k)) =
      (previous.filter (fun r => !(batch.any (same r)))).filter
        (fun r => (key r).elim true (fun k => !changed k)) by
    exact h ▸ List.Perm.refl _
  induction previous with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun q hq b hb hs => hmatch q (List.mem_cons_of_mem p hq) b hb hs)
    cases hk : key p with
    | none =>
      have hnone : batch.any (same p) = false := by
        rw [List.any_eq_false]
        intro b hb hsame
        obtain ⟨k, hkp, _⟩ := hmatch p (List.mem_cons_self ..) b hb hsame
        rw [hk] at hkp
        contradiction
      simp [hk, hnone, ih']
    | some k =>
      cases hc : changed k with
      | true =>
        cases ha : batch.any (same p) <;> simp [hk, hc, ha, ih']
      | false =>
        have hnone : batch.any (same p) = false := by
          rw [List.any_eq_false]
          intro b hb hsame
          obtain ⟨k', hkp, hc'⟩ := hmatch p (List.mem_cons_self ..) b hb hsame
          rw [hk] at hkp
          injection hkp with heq
          subst heq
          rw [hc] at hc'
          contradiction
        simp [hk, hc, hnone, ih']

/-- A `merge` batch that only touches rows in `changed` keys/partitions preserves all others. -/
theorem IncrementalStrategy.merge_apply_scopedBy
    {key : α → Option β} {changed : β → Bool} {same : α → α → Bool}
    {previous batch result : List α}
    (happly : (IncrementalStrategy.merge same).apply previous batch = some result)
    (hbatch : ∀ r ∈ batch, ∃ k, key r = some k ∧ changed k = true)
    (hmatch : ∀ p ∈ previous, ∀ b ∈ batch, same p b = true →
      ∃ k, key p = some k ∧ changed k = true) :
    ChangeContract.scopedBy key changed previous result := by
  simp only [IncrementalStrategy.apply, bind, Option.bind_eq_some, pure] at happly
  obtain ⟨updated, hmap, hres⟩ := happly
  injection hres with hres
  subst hres
  dsimp only [ChangeContract.scopedBy]
  rw [List.filter_append]
  have hnewEmpty :
      (batch.filter fun newRow => !(previous.any fun row => same row newRow)).filter
        (fun r => (key r).elim true (fun k => !changed k)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    obtain ⟨k, hk, hc⟩ := hbatch r (List.mem_filter.mp hr).1
    simp [hk, hc]
  rw [hnewEmpty, List.append_nil]
  suffices h :
      previous.filter (fun r => (key r).elim true (fun k => !changed k)) =
      updated.filter (fun r => (key r).elim true (fun k => !changed k)) by
    exact h ▸ List.Perm.refl _
  clear hnewEmpty
  induction previous generalizing updated with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hmap
    subst hmap
    rfl
  | cons p ps ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some, pure] at hmap
    obtain ⟨u, hstep, us, hrest, hcons⟩ := hmap
    injection hcons with hcons
    subst hcons
    have ih' := ih (fun q hq b hb hs => hmatch q (List.mem_cons_of_mem p hq) b hb hs) us hrest
    cases hfilt : batch.filter (same p) with
    | nil =>
      rw [hfilt] at hstep
      injection hstep with hstep
      subst hstep
      simp only [List.filter_cons, ih']
    | cons r rs =>
      rw [hfilt] at hstep
      cases rs with
      | nil =>
        injection hstep with hstep
        subst hstep
        have hmem : r ∈ batch.filter (same p) := by rw [hfilt]; exact List.mem_cons_self ..
        obtain ⟨hrb, hsame⟩ := List.mem_filter.mp hmem
        obtain ⟨kr, hkr, hcr⟩ := hbatch r hrb
        obtain ⟨kp, hkp, hcp⟩ := hmatch p (List.mem_cons_self ..) r hrb hsame
        simp [hkr, hcr, hkp, hcp, ih']
      | cons _ _ =>
        contradiction

/-- Helper for proving `QueryResult.Preserves` with the `append` strategy. -/
theorem QueryResult.Preserves.of_append
    {fullQuery : QueryResult c s}
    {validBefore : DatabaseInstance c → Prop}
    {validChange : DatabaseInstance c → DatabaseInstance c → Prop}
    {incrementalQuery : List (Row s) → QueryResult c s}
    {validAfter : DatabaseInstance c → Prop}
    (step : ∀ before after, validBefore before → validAfter after →
      validChange before after →
      ∀ prevOut, fullQuery.Allows before prevOut →
      ∀ batch, (incrementalQuery prevOut).Allows after batch →
      ∃ afterOut, fullQuery.Allows after afterOut ∧ (prevOut ++ batch).Perm afterOut)
    (permInv : ∀ before after, validBefore before → validAfter after →
      validChange before after →
      ∀ prev₁ prev₂, prev₁.Perm prev₂ →
      ∀ batch, (incrementalQuery prev₁).Allows after batch →
        (incrementalQuery prev₂).Allows after batch) :
    fullQuery.Preserves validBefore validChange incrementalQuery .append validAfter := by
  intro before after hb ha hc previous ⟨prevOut, hprev, hperm⟩ batch hbatch
  have hbatch' := permInv before after hb ha hc previous prevOut hperm batch hbatch
  obtain ⟨afterOut, hafter, hcomb⟩ := step before after hb ha hc prevOut hprev batch hbatch'
  exact ⟨previous ++ batch, rfl, afterOut, hafter, (hperm.append_right batch).trans hcomb⟩

end FlameCore
