-- model: analytics.mart
import Goals.Analytics.Mart
namespace Proofs.Analytics.Mart
open FlameCore Catalog Catalog.Models.Analytics.Mart
private theorem projectRow (row : Row OutputSchema) :
    Row.cons (row.get (ColumnRef.at 0)) .nil = row := by
  cases row with | cons _ tail => cases tail; rfl

private theorem scan (q : Plan catalog OutputSchema) (db : DatabaseInstance catalog)
    (input output : Bag (Row OutputSchema))
    (h : ∀ rows, q.Allows db rows ↔ rows = input) :
    (Plan.project (.cons (.col (ColumnRef.at 0)) .nil) q).Allows db output ↔
      output = input := by
  change (∃ rows : Bag (Row OutputSchema), q.Allows db rows ∧
    output = rows.map (fun row => .cons (row.get (ColumnRef.at 0)) .nil)) ↔ _
  have mapProject (rows : Bag (Row OutputSchema)) :
      rows.map (fun row => Row.cons (row.get (ColumnRef.at 0)) .nil) = rows := by
    have hfn : (fun (row : Row OutputSchema) => Row.cons (row.get (ColumnRef.at 0)) .nil) = id :=
      funext projectRow
    rw [hfn, Bag.map_id]
  simp only [mapProject]
  exact ⟨fun ⟨rows, hrows, ho⟩ => ho.trans ((h rows).mp hrows),
    fun ho => ⟨input, (h input).mpr rfl, ho⟩⟩

theorem correct : Goals.Analytics.Mart.Goal := by
  intro extracted intermediate
  refine ⟨rfl, ?_⟩
  intro db ⟨_, hextracted, hintermediate⟩ rows
  simp only [Queries.Analytics.Extracted.query, Queries.Analytics.Intermediate.query,
    QueryResult.asRelation_unordered] at hextracted hintermediate
  have hx : extracted = db .raw_events :=
    (scan (.scan (c := catalog) TableId.raw_events) db _ extracted (fun _ => Iff.rfl)).mp hextracted
  have hi : intermediate = extracted :=
    (scan (.rows extracted) db _ intermediate (fun _ => Iff.rfl)).mp hintermediate
  intro h
  have hr : Bag.ofList rows = db .raw_events :=
    ((scan (.rows intermediate) db intermediate (Bag.ofList rows) (fun _ => Iff.rfl)).mp h).trans
      (hi.trans hx)
  exact (scan (.scan (c := catalog) TableId.raw_events) db _ (Bag.ofList rows) (fun _ => Iff.rfl)).mpr hr
end Proofs.Analytics.Mart
