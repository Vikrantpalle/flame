-- model: analytics.mart
import Catalog
namespace Specs.Analytics.Mart
open FlameCore Catalog Catalog.Models.Analytics.Mart
def spec : ResultSpec catalog OutputSchema :=
  { columnNames, allows := fun db rows => Bag.ofList rows = db .raw_events }
end Specs.Analytics.Mart
