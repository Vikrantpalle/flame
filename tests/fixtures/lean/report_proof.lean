-- model: analytics.report
import Goals.Analytics.Report

namespace Proofs.Analytics.Report
open FlameCore Catalog Catalog.Models.Analytics.Report

theorem correct : Goals.Analytics.Report.Goal := by
  intro upstream
  refine ⟨rfl, ?_⟩
  intro db ⟨_, hup⟩ rows hrows
  simp only [Queries.Analytics.Upstream.query, Queries.Analytics.Upstream.plan,
    QueryResult.asRelation_unordered, Plan.Allows] at hup
  obtain ⟨_, rfl, rfl⟩ := hup
  simp only [Queries.Analytics.Report.query, Queries.Analytics.Report.plan,
    Specs.Analytics.Report.query, Specs.Analytics.Report.plan,
    QueryResult.Allows, Plan.Allows] at hrows ⊢
  obtain ⟨_, rfl, houtput⟩ := hrows
  exact ⟨_, rfl, houtput⟩

end Proofs.Analytics.Report
