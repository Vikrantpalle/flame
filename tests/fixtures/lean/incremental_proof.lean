import Goals.Reporting.Events
namespace Proofs.Reporting.Events
open FlameCore Catalog Catalog.Models.Reporting.Events
private theorem full_exact (db : DatabaseInstance catalog) (rows : List (Row OutputSchema)) :
    Queries.Reporting.Events.query.Allows db rows ↔ rows.Perm [.cons none .nil] := by
  simp only [Queries.Reporting.Events.query, Queries.Reporting.Events.plan,
    QueryResult.Allows, Plan.Allows]
  constructor
  · rintro ⟨input, hinput, hout⟩
    cases List.perm_singleton.mp hinput
    exact hout
  · intro h
    exact ⟨_, List.Perm.refl _, h⟩

private theorem preserves : Goals.Reporting.Events.IncrementalGoal := by
  intro before after _ _ _ old hold batch hbatch
  have hbatchNil : batch = [] := by
    simp only [Incremental.Reporting.Events.query, Incremental.Reporting.Events.plan,
      QueryResult.Allows, Plan.Allows] at hbatch
    obtain ⟨filtered, ⟨input, hinput, hfiltered⟩, hbatch⟩ := hbatch
    cases List.perm_singleton.mp hinput
    have : filtered = [] := List.perm_nil.mp hfiltered
    subst filtered
    exact List.perm_nil.mp hbatch
  subst batch
  obtain ⟨rows, hrows, hperm⟩ := hold
  refine ⟨old, by simp [Incremental.Reporting.Events.strategy, IncrementalStrategy.apply], rows, ?_, hperm⟩
  exact (full_exact after rows).mpr ((full_exact before rows).mp hrows)

private theorem produces : Goals.Reporting.Events.ProducesChangeGoal :=
  IncrementalStrategy.append_produces_appendOnly _ _ _ _

theorem correct : Goals.Reporting.Events.Goal := by
  refine ⟨⟨rfl, ?_⟩, preserves, produces⟩
  intro db _ rows
  exact (full_exact db rows).mp
end Proofs.Reporting.Events
