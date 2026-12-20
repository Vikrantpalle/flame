import Goals.Reporting.Events
namespace Proofs.Reporting.Events
open FlameCore Catalog Catalog.Models.Reporting.Events
private theorem full_exact (db : DatabaseInstance catalog) (rows : Bag (Row OutputSchema)) :
    Queries.Reporting.Events.query.asRelation db rows ↔ rows = bag[.cons none .nil] := by
  simp only [Queries.Reporting.Events.query, Queries.Reporting.Events.plan,
    QueryResult.asRelation_unordered, Plan.Allows]
  constructor
  · rintro ⟨input, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨_, rfl, rfl⟩

private theorem preserves : Goals.Reporting.Events.IncrementalGoal := by
  intro before after _ _ _ old hold batch hbatch
  have hbatchEmpty : batch = ∅ := by
    simp only [Incremental.Reporting.Events.query, Incremental.Reporting.Events.plan,
      QueryResult.asRelation_unordered, Plan.Allows] at hbatch
    obtain ⟨filtered, ⟨input, rfl, rfl⟩, rfl⟩ := hbatch
    rfl
  subst batch
  refine ⟨old, by simp [Incremental.Reporting.Events.strategy, IncrementalStrategy.apply], ?_⟩
  exact (full_exact after old).mpr ((full_exact before old).mp hold)

private theorem produces : Goals.Reporting.Events.ProducesChangeGoal :=
  IncrementalStrategy.append_produces_appendOnly _ _ _ _

theorem correct : Goals.Reporting.Events.Goal := by
  refine ⟨⟨rfl, ?_⟩, preserves, produces⟩
  intro db _ rows hrows
  exact (full_exact db (Bag.ofList rows)).mp ⟨rows, hrows, rfl⟩
end Proofs.Reporting.Events
