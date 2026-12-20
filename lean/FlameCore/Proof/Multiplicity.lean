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
      have heq : other = rows := Bag.ext_count hc
      exact heq ▸ hb
    · intro hb
      obtain ⟨other, ha, hc⟩ := sameCounts.mpr ⟨rows, hb, fun _ => rfl⟩
      have heq : other = rows := Bag.ext_count hc
      exact heq ▸ ha

theorem count_scan (id : c.TableId) (db : DatabaseInstance c) (rows : Bag (Row (c.table id).schema))
    (h : (scan id).Allows db rows) (r : Row (c.table id).schema) :
    rows.count r = (db id).count r :=
  h ▸ rfl

theorem count_filter (p : ScalarExpr s ⟨.bool,n⟩) (q : Plan c s) (db : DatabaseInstance c)
    (input : Bag (Row s)) (h : q.Allows db input) (r : Row s) :
    ∃ output, (filter p q).Allows db output ∧
      output.count r = if p.keeps r then input.count r else 0 :=
  ⟨input.filter p.keeps, ⟨input, h, rfl⟩, Bag.count_filter r p.keeps input⟩

theorem count_project (fields : Projection s t) (q : Plan c s) (db : DatabaseInstance c)
    (input : Bag (Row s)) (h : q.Allows db input) (r : Row t) :
    ∃ output, (project fields q).Allows db output ∧
      output.count r = input.countP (fun row => fields.eval row == r) :=
  ⟨input.map fields.eval, ⟨input, h, rfl⟩, Bag.count_map r fields.eval input⟩

theorem count_innerJoin (p : ScalarExpr (l ++ r) ⟨.bool,n⟩) (a : Plan c l) (b : Plan c r)
    (db : DatabaseInstance c) (ls : Bag (Row l)) (rs : Bag (Row r))
    (hl : a.Allows db ls) (hr : b.Allows db rs) (out : Row (l ++ r)) :
    ∃ output, (innerJoin p a b).Allows db output ∧
      output.count out = (ls.map fun x => rs.countP fun y =>
        p.keeps (x.append y) && (x.append y == out)).sumNat := by
  refine ⟨ls.flatMap (fun l => (rs.map l.append).filter p.keeps), ⟨ls, rs, hl, hr, rfl⟩, ?_⟩
  induction ls using Bag.inductionOn with
  | h xs =>
    induction rs using Bag.inductionOn with
    | h ys =>
      have hfm : (Bag.ofList xs).flatMap (fun l => ((Bag.ofList ys).map l.append).filter p.keeps) =
          Bag.ofList (xs.flatMap fun l => (ys.map l.append).filter p.keeps) := by
        simpa [Bag.map_ofList, Bag.filter_ofList] using
          Bag.flatMap_ofList_ofList (fun l => (ys.map l.append).filter p.keeps) xs
      rw [hfm]
      change (xs.flatMap fun l => (ys.map l.append).filter p.keeps).count out =
        (xs.map fun x => ys.countP fun y => p.keeps (x.append y) && (x.append y == out)).foldl
          (fun acc v => acc + v) 0
      have hfold : ∀ (ns : List Nat) (acc : Nat),
          ns.foldl (fun a v => a + v) acc = acc + ns.sum := by
        intro ns
        induction ns with
        | nil => intro acc; simp
        | cons n ns ih => intro acc; simp [ih]; omega
      rw [hfold, Nat.zero_add]
      simp [List.count_eq_countP, List.countP_flatMap, List.countP_filter,
        Function.comp_def, Bool.and_comm]

end FlameCore.Plan
