import FlameCore.Proof.Results
import FlameStd.Proof.Bridge

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### Compositional bag-determinism (`PlanHasBag`) -/

/-- A plan `p` has bag semantics `expected` on `db` when every allowed output
of `p` equals `expected`. -/
def PlanHasBag (db : DatabaseInstance c) (p : Plan c s) (expected : Bag (Row s)) : Prop :=
  ∀ output, p.Allows db output → output = expected

theorem planHasBag_eq {db : DatabaseInstance c} {p : Plan c s}
    {expected expected' : Bag (Row s)}
    (h : PlanHasBag db p expected) (heq : expected = expected') :
    PlanHasBag db p expected' :=
  heq ▸ h

theorem planHasBag_scan (db : DatabaseInstance c) (id : c.TableId) :
    PlanHasBag db (.scan id) (db id) :=
  fun _ ho => ho

theorem planHasBag_scan_named (db : DatabaseInstance c) (id : c.TableId) :
    PlanHasBag db (.scan id) (fromTable db id).toRows := by
  simpa [toRows_fromTable] using planHasBag_scan db id

theorem planHasBag_rows (db : DatabaseInstance c) (values : Bag (Row s)) :
    PlanHasBag db (.rows values) values :=
  fun _ ho => ho

theorem planHasBag_filter {db : DatabaseInstance c} {child : Plan c s}
    {expected : Bag (Row s)} (hchild : PlanHasBag db child expected)
    (p : ScalarExpr s ⟨.bool, n⟩) (q : Row s → Bool)
    (hpred : ∀ r, p.keeps r = q r) :
    PlanHasBag db (.filter p child) (expected.filter q) := by
  intro output ⟨input, hi, ho⟩
  rw [ho, hchild input hi, funext hpred]

theorem planHasBag_project {db : DatabaseInstance c} {child : Plan c s}
    {expected : Bag (Row s)} (hchild : PlanHasBag db child expected)
    (fields : Projection s t) (f : Row s → Row t)
    (hmap : ∀ r, fields.eval r = f r) :
    PlanHasBag db (.project fields child) (expected.map f) := by
  intro output ⟨input, hi, ho⟩
  rw [ho, hchild input hi, funext hmap]

theorem planHasBag_distinctRows {db : DatabaseInstance c} {child : Plan c s}
    {expected : Bag (Row s)} (hchild : PlanHasBag db child expected) :
    PlanHasBag db (.distinctRows child) expected.eraseDups := by
  intro output ⟨input, hi, ho⟩
  rw [ho, hchild input hi]

theorem planHasBag_innerJoin [BEq κ]
    {db : DatabaseInstance c} {leftPlan : Plan c s₁} {rightPlan : Plan c s₂}
    {left : NamedTable s₁ n₁} {right : NamedTable s₂ n₂}
    (hl : PlanHasBag db leftPlan left.toRows)
    (hr : PlanHasBag db rightPlan right.toRows)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    PlanHasBag db (.innerJoin p leftPlan rightPlan)
      (FlameStd.innerJoin left right lk rk).toRows := by
  intro output ⟨ls, rs, hls, hrs, ho⟩
  rw [ho, hl ls hls, hr rs hrs]
  exact innerJoin_eq_toRows left right lk rk p hpred

theorem planHasBag_leftJoin [BEq κ]
    {db : DatabaseInstance c} {leftPlan : Plan c s₁} {rightPlan : Plan c s₂}
    {left : NamedTable s₁ n₁} {right : NamedTable s₂ n₂}
    (hl : PlanHasBag db leftPlan left.toRows)
    (hr : PlanHasBag db rightPlan right.toRows)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    PlanHasBag db (.outerJoin .left p leftPlan rightPlan)
      (FlameStd.leftJoin left right lk rk).toRows := by
  intro output ⟨ls, rs, hls, hrs, ho⟩
  rw [ho, hl ls hls, hr rs hrs]
  exact leftJoin_eq_toRows left right lk rk p hpred

theorem planHasBag_group {db : DatabaseInstance c} {child : Plan c s}
    {expected : Bag (Row s)} (hchild : PlanHasBag db child expected)
    (key : ScalarExpr s a) (rest : Projection s ks) (counts : Aggregates s t) :
    PlanHasBag db (.group (.cons key rest) counts child)
      ((groupBy expected (Projection.cons key rest).eval).map fun (k, g) =>
        k.append (counts.eval g)) := by
  intro output ⟨input, hi, ho⟩
  rw [ho, hchild input hi, groupRows_eq_groupBy_map]

theorem planHasBag_letRows {db : DatabaseInstance c} {child : Plan c s}
    {body : Bag (Row s) → Plan c t} {mid : Bag (Row s)} {expected : Bag (Row t)}
    (hchild : PlanHasBag db child mid)
    (hbody : PlanHasBag db (body mid) expected) :
    PlanHasBag db (.letRows child body) expected := by
  intro output ⟨selected, hs, hb⟩
  rw [hchild selected hs] at hb
  exact hbody output hb

/-- Discharge a `QueryResult.Satisfies` goal for an unordered query and `Spec.unordered`. -/
theorem satisfies_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {q : Plan c s}
    {colNames : List String}
    {names : Vector String s.length}
    {expected : DatabaseInstance c → Bag (Row s)}
    (hnames : colNames = names.toList)
    (h : ∀ db, PlanHasBag db q (expected db)) :
    (QueryResult.unordered q).Satisfies colNames (Spec.unordered names expected) :=
  ⟨hnames, fun db output ho => h db (Bag.ofList output) ho⟩

/-- Discharge a `QueryResult.SatisfiesUnder` goal for an unordered query and `Spec.unordered`. -/
theorem satisfiesUnder_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {q : Plan c s}
    {colNames : List String}
    {names : Vector String s.length}
    {expected : DatabaseInstance c → Bag (Row s)}
    {valid : DatabaseInstance c → Prop}
    (hnames : colNames = names.toList)
    (h : ∀ db, valid db → PlanHasBag db q (expected db)) :
    (QueryResult.unordered q).SatisfiesUnder colNames (Spec.unordered names expected) valid :=
  ⟨hnames, fun db hvalid output ho => h db hvalid (Bag.ofList output) ho⟩

/-! ### Common SQL-to-Spec aggregate equivalences -/

theorem countIf_eq_sumInt_ite (xs : Bag α) (p : α → Bool) :
    countIf xs p = sumInt (xs.map fun x => if p x then 1 else 0) := by
  induction xs using Bag.inductionOn with
  | h l =>
    have hfold : ∀ (ls : List α) (acc : Int),
        (ls.map fun x => if p x then (1 : Int) else 0).foldl (fun a b => a + b) acc =
          acc + Int.ofNat (ls.countP p) := by
      intro ls
      induction ls with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        cases hp : p x <;> simp [List.countP_cons, hp, ih] <;> omega
    simpa [countIf, sumInt, Bag.sumInt, Bag.fold] using (hfold l 0).symm

theorem count_filterMap_id_eq_countIf_isSome (xs : Bag (Option α)) :
    count (xs.filterMap id) = countIf xs Option.isSome := by
  unfold count countIf
  congr 1
  induction xs using Bag.induction with
  | empty => rfl
  | cons x xs ih =>
    cases x <;> simp [Bag.filterMap_cons, Bag.countP_cons, ih]

end FlameStd.Proof
