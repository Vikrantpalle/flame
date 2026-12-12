-- model: analytics.mart
import Goals.Analytics.Mart
namespace Proofs.Analytics.Mart
open FlameCore Catalog Catalog.Models.Analytics.Mart
private theorem projectRow (row : Row OutputSchema) :
    Row.cons (row.get (ColumnRef.at 0)) .nil = row := by
  cases row with | cons _ tail => cases tail; rfl

private theorem scan (q : Plan catalog OutputSchema) (db : DatabaseInstance catalog)
    (input output : List (Row OutputSchema))
    (h : ∀ rows, q.Allows db rows ↔ rows.Perm input) :
    (Plan.project (.cons (.col (ColumnRef.at 0)) .nil) q).Allows db output ↔
      output.Perm input := by
  change (∃ rows : List (Row OutputSchema), q.Allows db rows ∧
    output.Perm (rows.map (fun row => .cons (row.get (ColumnRef.at 0)) .nil))) ↔ _
  have mapProject (rows : List (Row OutputSchema)) :
      rows.map (fun row => Row.cons (row.get (ColumnRef.at 0)) .nil) = rows := by
    induction rows with
    | nil => rfl
    | cons row rows ih => simp [projectRow, ih]
  simp only [mapProject]
  exact ⟨fun ⟨rows, hrows, ho⟩ => ho.trans ((h rows).mp hrows),
    fun ho => ⟨input, (h input).mpr (.refl _), ho⟩⟩

theorem correct : Goals.Analytics.Mart.Goal := by
  intro extracted intermediate
  refine ⟨rfl, ?_⟩
  intro db ⟨_, hextracted, hintermediate⟩ rows
  obtain ⟨ex, hex, he⟩ := hextracted
  obtain ⟨mid, hmid, hm⟩ := hintermediate
  have hx : extracted.Perm (db .raw_events) :=
    he.trans ((scan (.scan (c := catalog) TableId.raw_events) db _ ex (fun _ => Iff.rfl)).mp hex)
  have hi : intermediate.Perm extracted :=
    hm.trans ((scan (.rows extracted) db _ mid (fun _ => Iff.rfl)).mp hmid)
  change (Queries.Analytics.Mart.query intermediate).Allows db rows → rows.Perm (db .raw_events)
  intro h
  exact ((scan (.rows intermediate) db intermediate rows (fun _ => Iff.rfl)).mp h).trans (hi.trans hx)
end Proofs.Analytics.Mart
