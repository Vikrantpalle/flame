import FlameCore.Model.Rows

namespace FlameCore

structure TableDef where
  name : String
  schema : RowSchema
  columnNames : Vector String schema.length

structure Catalog where
  TableId : Type
  table : TableId → TableDef

abbrev DatabaseInstance (c : Catalog) := (id : c.TableId) → List (Row (c.table id).schema)

/-- A missing key represents a tuple containing at least one SQL NULL. -/
def UniqueKey (rows : List α) (key : α → Option β) : Prop :=
  (rows.filterMap key).Nodup

def PrimaryKey (rows : List α) (key : α → Option β) : Prop :=
  (∀ row ∈ rows, (key row).isSome = true) ∧ UniqueKey rows key

end FlameCore
