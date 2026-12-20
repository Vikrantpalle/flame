import FlameCore.Incremental

namespace FlameCore

namespace ChangeContract

theorem watermarkMonotonic_implies_appendOnly {key : α → Option Int} {before after : Bag α}
    (h : watermarkMonotonic key before after) : appendOnly before after :=
  let ⟨added, heq, _⟩ := h
  ⟨added, heq⟩

end ChangeContract

/-- The `append` strategy unconditionally satisfies `ChangeContract.appendOnly`. -/
theorem IncrementalStrategy.append_produces_appendOnly
    (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : Bag (Row s) → QueryResult c s)
    (validAfter : DatabaseInstance c → Prop := validBefore) :
    (IncrementalStrategy.append (α := Row s)).ProducesChange
      fullQuery validBefore validChange incrementalQuery ChangeContract.appendOnly validAfter := by
  intro _ _ _ _ _ previous _ incrementalRows _ result happly
  simp [IncrementalStrategy.apply] at happly
  exact ⟨incrementalRows, happly.symm⟩

/-- Every incremental strategy trivially satisfies `ChangeContract.arbitrary`. -/
theorem IncrementalStrategy.produces_arbitrary
    (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : Bag (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (validAfter : DatabaseInstance c → Prop := validBefore) :
    strategy.ProducesChange
      fullQuery validBefore validChange incrementalQuery ChangeContract.arbitrary validAfter := by
  intro _ _ _ _ _ _ _ _ _ _ _
  trivial

/-- A `deleteInsert` batch that only touches rows in `changed` keys/partitions preserves all others. -/
theorem IncrementalStrategy.deleteInsert_apply_scopedBy
    {key : α → Option β} {changed : β → Bool} {same : α → α → Bool}
    {previous batch result : Bag α}
    (happly : (IncrementalStrategy.deleteInsert same).apply previous batch = some result)
    (hbatch : ∀ r ∈ batch, ∃ k, key r = some k ∧ changed k = true)
    (hmatch : ∀ p ∈ previous, ∀ b ∈ batch, same p b = true →
      ∃ k, key p = some k ∧ changed k = true) :
    ChangeContract.scopedBy key changed previous result := by
  simp only [IncrementalStrategy.apply, Option.some.injEq] at happly
  subst happly
  dsimp only [ChangeContract.scopedBy]
  rw [Bag.filter_add]
  have hbatchEmpty : batch.filter (fun r => (key r).elim true (fun k => !changed k)) = ∅ := by
    rw [Bag.filter_eq_empty_iff]
    intro r hr
    obtain ⟨k, hk, hc⟩ := hbatch r hr
    simp [hk, hc]
  rw [hbatchEmpty, Bag.add_empty]
  induction previous using Bag.induction with
  | empty => rfl
  | cons p ps ih =>
    have ih' := ih (fun q hq b hb hs => hmatch q (Bag.mem_cons .. |>.mpr (Or.inr hq)) b hb hs)
    cases hk : key p with
    | none =>
      have hnone : batch.any (same p) = false := by
        rw [Bag.any_eq_false]
        intro b hb
        cases hsame : same p b with
        | false => rfl
        | true =>
          obtain ⟨k, hkp, _⟩ := hmatch p (Bag.mem_cons .. |>.mpr (Or.inl rfl)) b hb hsame
          rw [hk] at hkp
          contradiction
      simp [hk, hnone, ih']
    | some k =>
      cases hc : changed k with
      | true =>
        cases ha : batch.any (same p) <;> simp [hk, hc, ha, ih']
      | false =>
        have hnone : batch.any (same p) = false := by
          rw [Bag.any_eq_false]
          intro b hb
          cases hsame : same p b with
          | false => rfl
          | true =>
            obtain ⟨k', hkp, hc'⟩ := hmatch p (Bag.mem_cons .. |>.mpr (Or.inl rfl)) b hb hsame
            rw [hk] at hkp
            injection hkp with heq
            subst heq
            rw [hc] at hc'
            contradiction
        simp [hk, hc, hnone, ih']

/-- A `merge` batch that only touches rows in `changed` keys/partitions preserves all others. -/
theorem IncrementalStrategy.merge_apply_scopedBy
    {key : α → Option β} {changed : β → Bool} {same : α → α → Bool}
    {previous batch result : Bag α}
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
  rw [Bag.filter_add]
  have hnewEmpty :
      (batch.filter fun newRow => !(previous.any fun row => same row newRow)).filter
        (fun r => (key r).elim true (fun k => !changed k)) = ∅ := by
    rw [Bag.filter_eq_empty_iff]
    intro r hr
    obtain ⟨k, hk, hc⟩ := hbatch r (Bag.mem_filter .. |>.mp hr).1
    simp [hk, hc]
  rw [hnewEmpty, Bag.add_empty]
  clear hnewEmpty
  induction previous using Bag.induction generalizing updated with
  | empty =>
    simp only [Bag.mapOption_empty, Option.some.injEq] at hmap
    subst hmap
    rfl
  | cons p ps ih =>
    simp only [Bag.mapOption_cons, bind, Option.bind_eq_some, pure] at hmap
    obtain ⟨u, hstep, us, hrest, hcons⟩ := hmap
    injection hcons with hcons
    subst hcons
    have ih' := ih (fun q hq b hb hs => hmatch q (Bag.mem_cons .. |>.mpr (Or.inr hq)) b hb hs) us hrest
    cases hcard : (batch.filter (same p)).card with
    | empty =>
      rw [hcard] at hstep
      injection hstep with hstep
      subst hstep
      simp only [Bag.filter_cons, ih']
    | single r =>
      rw [hcard] at hstep
      injection hstep with hstep
      subst hstep
      have hmem : r ∈ batch.filter (same p) := by
        obtain ⟨xs, hxs⟩ := Bag.exists_rep (batch.filter (same p))
        rw [hxs, Bag.card_ofList] at hcard
        cases xs with
        | nil => cases hcard
        | cons x xs =>
          cases xs with
          | nil =>
            injection hcard with hrx
            subst hrx
            rw [hxs]
            exact List.mem_cons_self ..
          | cons _ _ => cases hcard
      obtain ⟨hrb, hsame⟩ := (Bag.mem_filter ..).mp hmem
      obtain ⟨kr, hkr, hcr⟩ := hbatch r hrb
      obtain ⟨kp, hkp, hcp⟩ := hmatch p (Bag.mem_cons .. |>.mpr (Or.inl rfl)) r hrb hsame
      simp [hkr, hcr, hkp, hcp, ih']
    | multiple =>
      rw [hcard] at hstep
      contradiction

/-- Helper for proving `QueryResult.Preserves` with the `append` strategy. -/
theorem QueryResult.Preserves.of_append
    {fullQuery : QueryResult c s}
    {validBefore : DatabaseInstance c → Prop}
    {validChange : DatabaseInstance c → DatabaseInstance c → Prop}
    {incrementalQuery : Bag (Row s) → QueryResult c s}
    {validAfter : DatabaseInstance c → Prop}
    (step : ∀ before after, validBefore before → validAfter after →
      validChange before after →
      ∀ previous, fullQuery.asRelation before previous →
      ∀ batch, (incrementalQuery previous).asRelation after batch →
      fullQuery.asRelation after (previous + batch)) :
    fullQuery.Preserves validBefore validChange incrementalQuery .append validAfter := by
  intro before after hb ha hc previous hprev batch hbatch
  exact ⟨previous + batch, rfl, step before after hb ha hc previous hprev batch hbatch⟩

end FlameCore
