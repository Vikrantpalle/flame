-- model: analytics.upstream
import Catalog

namespace Specs.Analytics.Upstream
open FlameCore Catalog Catalog.Models.Analytics.Upstream

def spec : ResultSpec catalog OutputSchema :=
  { columnNames, allows := fun _ rows => Bag.ofList rows = bag[.cons (1 : Int32) .nil] }

end Specs.Analytics.Upstream
