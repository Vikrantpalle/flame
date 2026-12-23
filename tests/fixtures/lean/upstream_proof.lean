-- model: analytics.upstream
import Goals.Analytics.Upstream

namespace Proofs.Analytics.Upstream
open FlameCore

theorem correct : Goals.Analytics.Upstream.Goal :=
  QueryResult.refinesUnder_refl _ _ _

end Proofs.Analytics.Upstream
