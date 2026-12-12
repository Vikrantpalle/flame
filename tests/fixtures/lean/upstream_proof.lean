-- model: analytics.upstream
import Goals.Analytics.Upstream

namespace Proofs.Analytics.Upstream
open FlameCore Catalog Catalog.Models.Analytics.Upstream

theorem correct : Goals.Analytics.Upstream.Goal := by
  refine ⟨rfl, ?_⟩
  intro db _ rows
  rintro ⟨input, hinput, houtput⟩
  cases List.perm_singleton.mp hinput
  exact houtput

end Proofs.Analytics.Upstream
