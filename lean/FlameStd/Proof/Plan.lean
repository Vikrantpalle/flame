import FlameCore.Proof.Results
import FlameStd.Proof.Bridge

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### Compositional bag-determinism (`PlanHasBag`) -/

/-- A plan `p` has bag semantics `expected` on `db` when every allowed output
of `p` is a permutation of `expected`. -/
def PlanHasBag (db : DatabaseInstance c) (p : Plan c s) (expected : List (Row s)) : Prop :=
  ∀ output, p.Allows db output → output.Perm expected

theorem planHasBag_perm {db : DatabaseInstance c} {p : Plan c s}
    {expected expected' : List (Row s)}
    (h : PlanHasBag db p expected) (hperm : expected.Perm expected') :
    PlanHasBag db p expected' :=
  fun output ho => (h output ho).trans hperm

theorem planHasBag_scan (db : DatabaseInstance c) (id : c.TableId) :
    PlanHasBag db (.scan id) (db id) :=
  fun _ ho => ho

theorem planHasBag_scan_named (db : DatabaseInstance c) (id : c.TableId) :
    PlanHasBag db (.scan id) (fromTable db id).toRows := by
  simpa [toRows_fromTable] using planHasBag_scan db id

theorem planHasBag_rows (db : DatabaseInstance c) (values : List (Row s)) :
    PlanHasBag db (.rows values) values :=
  fun _ ho => ho

theorem planHasBag_filter {db : DatabaseInstance c} {child : Plan c s}
    {expected : List (Row s)} (hchild : PlanHasBag db child expected)
    (p : ScalarExpr s ⟨.bool, n⟩) (q : Row s → Bool)
    (hpred : ∀ r, p.keeps r = q r) :
    PlanHasBag db (.filter p child) (expected.filter q) := by
  intro output ⟨input, hi, ho⟩
  have hq : p.keeps = q := funext hpred
  rw [hq] at ho
  exact ho.trans ((hchild input hi).filter q)

theorem planHasBag_project {db : DatabaseInstance c} {child : Plan c s}
    {expected : List (Row s)} (hchild : PlanHasBag db child expected)
    (fields : Projection s t) (f : Row s → Row t)
    (hmap : ∀ r, fields.eval r = f r) :
    PlanHasBag db (.project fields child) (expected.map f) := by
  intro output ⟨input, hi, ho⟩
  have hf : fields.eval = f := funext hmap
  rw [hf] at ho
  exact ho.trans ((hchild input hi).map f)

theorem planHasBag_distinctRows {db : DatabaseInstance c} {child : Plan c s}
    {expected : List (Row s)} (hchild : PlanHasBag db child expected) :
    PlanHasBag db (.distinctRows child) expected.eraseDups := by
  intro output ⟨input, hi, ho⟩
  exact ho.trans (perm_eraseDups (hchild input hi))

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
  exact ho.trans (innerJoin_perm_toRows left right lk rk p ls rs
    (hl ls hls) (hr rs hrs) hpred)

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
  exact ho.trans (leftJoin_perm_toRows left right lk rk p ls rs
    (hl ls hls) (hr rs hrs) hpred)

theorem planHasBag_group {db : DatabaseInstance c} {child : Plan c s}
    {expected : List (Row s)} (hchild : PlanHasBag db child expected)
    (key : ScalarExpr s a) (rest : Projection s ks) (counts : Aggregates s t)
    (hinv : ∀ g₁ g₂, g₁.Perm g₂ → counts.eval g₁ = counts.eval g₂) :
    PlanHasBag db (.group (.cons key rest) counts child)
      ((groupBy expected (Projection.cons key rest).eval).map fun (k, g) =>
        k.append (counts.eval g)) := by
  intro output ⟨input, hi, ho⟩
  rw [groupRows_eq_groupBy_map] at ho
  exact ho.trans (groupBy_perm_map (hchild input hi) (Projection.cons key rest).eval
    (fun k g => k.append (counts.eval g))
    (fun k g₁ g₂ hg => by dsimp only; rw [hinv g₁ g₂ hg]))

theorem planHasBag_letRows {db : DatabaseInstance c} {child : Plan c s}
    {body : List (Row s) → Plan c t} {mid : List (Row s)} {expected : List (Row t)}
    (hchild : PlanHasBag db child mid)
    (hbody : ∀ rows, rows.Perm mid → PlanHasBag db (body rows) expected) :
    PlanHasBag db (.letRows child body) expected := by
  intro output ⟨selected, hs, hb⟩
  exact hbody selected (hchild selected hs) output hb

/-- Discharge a `QueryResult.Satisfies` goal for an unordered query and `Spec.unordered`. -/
theorem satisfies_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {q : Plan c s}
    {colNames : List String}
    {names : Vector String s.length}
    {expected : DatabaseInstance c → List (Row s)}
    (hnames : colNames = names.toList)
    (h : ∀ db, PlanHasBag db q (expected db)) :
    (QueryResult.unordered q).Satisfies colNames (Spec.unordered names expected) :=
  ⟨hnames, fun db output ho => h db output ho⟩

/-- Discharge a `QueryResult.SatisfiesUnder` goal for an unordered query and `Spec.unordered`. -/
theorem satisfiesUnder_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {q : Plan c s}
    {colNames : List String}
    {names : Vector String s.length}
    {expected : DatabaseInstance c → List (Row s)}
    {valid : DatabaseInstance c → Prop}
    (hnames : colNames = names.toList)
    (h : ∀ db, valid db → PlanHasBag db q (expected db)) :
    (QueryResult.unordered q).SatisfiesUnder colNames (Spec.unordered names expected) valid :=
  ⟨hnames, fun db hvalid output ho => h db hvalid output ho⟩

/-! ### Common SQL-to-Spec aggregate equivalences -/

theorem countIf_eq_sumInt_ite (xs : List α) (p : α → Bool) :
    countIf xs p = sumInt (xs.map fun x => if p x then 1 else 0) := by
  have hfold : ∀ (l : List α) (acc : Int),
      (l.map fun x => if p x then (1 : Int) else 0).foldl (· + ·) acc =
        acc + Int.ofNat (l.countP p) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      cases hp : p x <;> simp [List.countP_cons, hp, ih] <;> omega
  simpa [countIf, sumInt] using (hfold xs 0).symm

theorem count_filterMap_id_eq_countIf_isSome (xs : List (Option α)) :
    count (xs.filterMap id) = countIf xs Option.isSome := by
  unfold count countIf
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [List.filterMap_cons, List.countP_cons, ih]

end FlameStd.Proof
