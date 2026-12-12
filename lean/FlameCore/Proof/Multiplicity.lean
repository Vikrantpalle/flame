import FlameCore.Proof.Results

namespace FlameCore.Plan

/-- A whole multiplicity function must describe one permitted bag. -/
def AllowsCounts (q : Plan c s) (db : DatabaseInstance c) (counts : Row s → Nat) : Prop :=
  ∃ rows, q.Allows db rows ∧ ∀ row, rows.count row = counts row

theorem bagEquivalent_iff_allowedCounts (a b : Plan c s) :
    a.BagEquivalent b ↔ ∀ db counts, a.AllowsCounts db counts ↔ b.AllowsCounts db counts := by
  constructor
  · intro equivalent db counts
    constructor
    · rintro ⟨rows, ha, hc⟩
      exact ⟨rows, (equivalent db rows).mp ha, hc⟩
    · rintro ⟨rows, hb, hc⟩
      exact ⟨rows, (equivalent db rows).mpr hb, hc⟩
  · intro equivalent db rows
    have sameCounts := equivalent db (fun row => rows.count row)
    constructor
    · intro ha
      obtain ⟨other, hb, hc⟩ := sameCounts.mp ⟨rows, ha, fun _ => rfl⟩
      exact b.allows_perm db (List.perm_iff_count.mpr fun row => (hc row).symm) hb
    · intro hb
      obtain ⟨other, ha, hc⟩ := sameCounts.mpr ⟨rows, hb, fun _ => rfl⟩
      exact a.allows_perm db (List.perm_iff_count.mpr fun row => (hc row).symm) ha

theorem count_scan (id : c.TableId) (db : DatabaseInstance c) (rows : List (Row (c.table id).schema))
    (h : (scan id).Allows db rows) (r : Row (c.table id).schema) :
    rows.count r = (db id).count r :=
  List.perm_iff_count.mp h r

theorem count_filter (p : ScalarExpr s ⟨.bool,n⟩) (q : Plan c s) (db : DatabaseInstance c)
    (input : List (Row s)) (h : q.Allows db input) (r : Row s) :
    ∃ output, (filter p q).Allows db output ∧
      output.count r = if p.keeps r then input.count r else 0 := by
  refine ⟨input.filter p.keeps, ⟨input, h, List.Perm.refl _⟩, ?_⟩
  cases hp : p.keeps r <;> simp [hp, List.count_filter]
  apply List.count_eq_zero.mpr
  simp [hp]

theorem count_project (fields : Projection s t) (q : Plan c s) (db : DatabaseInstance c)
    (input : List (Row s)) (h : q.Allows db input) (r : Row t) :
    ∃ output, (project fields q).Allows db output ∧
      output.count r = input.countP (fun row => fields.eval row == r) := by
  refine ⟨input.map fields.eval, ⟨input, h, List.Perm.refl _⟩, ?_⟩
  simp [List.count_eq_countP, Function.comp_def]

theorem count_innerJoin (p : ScalarExpr (l ++ r) ⟨.bool,n⟩) (a : Plan c l) (b : Plan c r)
    (db : DatabaseInstance c) (ls : List (Row l)) (rs : List (Row r))
    (hl : a.Allows db ls) (hr : b.Allows db rs) (out : Row (l ++ r)) :
    ∃ output, (innerJoin p a b).Allows db output ∧
      output.count out = (ls.map fun x => rs.countP fun y =>
        p.keeps (x.append y) && (x.append y == out)).sum := by
  refine ⟨ls.flatMap (fun l => (rs.map l.append).filter p.keeps),
    ⟨ls, rs, hl, hr, List.Perm.refl _⟩, ?_⟩
  simp [List.count_eq_countP, List.countP_flatMap, List.countP_filter,
    Function.comp_def, Bool.and_comm]

end FlameCore.Plan
