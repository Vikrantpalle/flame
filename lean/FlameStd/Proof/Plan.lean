import FlameCore.Proof.Results

namespace FlameStd.Proof

open FlameCore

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

theorem planHasBag_letRows {db : DatabaseInstance c} {child : Plan c s}
    {body : Bag (Row s) → Plan c t} {mid : Bag (Row s)} {expected : Bag (Row t)}
    (hchild : PlanHasBag db child mid)
    (hbody : PlanHasBag db (body mid) expected) :
    PlanHasBag db (.letRows child body) expected := by
  intro output ⟨selected, hs, hb⟩
  rw [hchild selected hs] at hb
  exact hbody output hb

/-- Discharge a `QueryResult.Refines` goal when both unordered plans have the same bag semantics. -/
theorem refines_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {impl spec : Plan c s}
    {implNames specNames : List String}
    {expected : DatabaseInstance c → Bag (Row s)}
    (hnames : implNames = specNames)
    (himpl : ∀ db, PlanHasBag db impl (expected db))
    (hspec : ∀ db, spec.Allows db (expected db)) :
    (QueryResult.unordered impl).Refines implNames (QueryResult.unordered spec) specNames :=
  ⟨hnames, fun db output ho => by
    have heq := himpl db (Bag.ofList output) ho
    simpa [QueryResult.Allows, heq] using hspec db⟩

/-- Discharge a `QueryResult.RefinesUnder` goal when both unordered plans have the same bag semantics. -/
theorem refinesUnder_unordered_of_planHasBag
    {c : Catalog} {s : RowSchema}
    {impl spec : Plan c s}
    {implNames specNames : List String}
    {expected : DatabaseInstance c → Bag (Row s)}
    {valid : DatabaseInstance c → Prop}
    (hnames : implNames = specNames)
    (himpl : ∀ db, valid db → PlanHasBag db impl (expected db))
    (hspec : ∀ db, valid db → spec.Allows db (expected db)) :
    (QueryResult.unordered impl).RefinesUnder implNames (QueryResult.unordered spec) specNames valid :=
  ⟨hnames, fun db hvalid output ho => by
    have heq := himpl db hvalid (Bag.ofList output) ho
    simpa [QueryResult.Allows, heq] using hspec db hvalid⟩

end FlameStd.Proof
