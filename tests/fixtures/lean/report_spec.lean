-- model: analytics.report
import Catalog

namespace Specs.Analytics.Report
open FlameCore Catalog Catalog.Models.Analytics.Report

def spec : ResultSpec catalog OutputSchema :=
  { columnNames, allows := fun _ _ => True }

end Specs.Analytics.Report
