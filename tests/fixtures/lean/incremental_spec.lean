import Catalog
namespace Specs.Reporting.Events
open FlameCore Catalog Catalog.Models.Reporting.Events
def spec : ResultSpec catalog OutputSchema :=
  { columnNames
    allows := fun _ rows => Bag.ofList rows = bag[.cons none .nil] }
end Specs.Reporting.Events
