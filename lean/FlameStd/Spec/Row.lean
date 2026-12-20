import Lean
import FlameCore.Model.Catalog

namespace FlameStd

open FlameCore

/-- A `Row` tagged at the type level with its column names.
`inner` is the underlying `FlameCore.Row`; column-name metadata has no runtime cost
and strips cleanly when passing rows to a `ResultSpec`. -/
structure NamedRow (s : RowSchema) (names : List String) where
  inner : Row s
  deriving DecidableEq

/-- A bag of `NamedRow`s carrying their schema and column names in the type. -/
abbrev NamedTable (s : RowSchema) (names : List String) := Bag (NamedRow s names)

/-- Load a catalog table as a `NamedTable` tagged with its declared column names. -/
def fromTable (db : DatabaseInstance c) (id : c.TableId) :
    NamedTable (c.table id).schema (c.table id).columnNames.toList :=
  (db id).map NamedRow.mk

/-- Prefix every column name with `<alias>.` (for disambiguating joins). -/
def NamedRow.as (row : NamedRow s names) (alias : String) :
    NamedRow s (names.map fun c => alias ++ "." ++ c) :=
  ⟨row.inner⟩

/-- Prefix every column name in a `NamedTable` with `<alias>.`. -/
def NamedTable.as (rows : NamedTable s names) (alias : String) :
    NamedTable s (names.map fun c => alias ++ "." ++ c) :=
  rows.map (·.as alias)

/-- Filter a `NamedTable` while preserving the `NamedTable` type for dot notation (`.as`, `.toRows`). -/
def NamedTable.filter (rows : NamedTable s names) (p : NamedRow s names → Bool) :
    NamedTable s names :=
  Bag.filter p rows

/-- Deduplicate a `NamedTable` while preserving the `NamedTable` type for dot notation. -/
def NamedTable.eraseDups (rows : NamedTable s names) : NamedTable s names :=
  Bag.eraseDups rows

/-- Project each row of a bag into a `NamedTable` (like a SQL `SELECT` / CTE),
preserving `NamedTable` so `.as` and `.toRows` work directly via dot notation. -/
def project (rows : Bag α) (f : α → NamedRow s names) : NamedTable s names :=
  rows.map f

/-- Strip column-name tags and return the underlying `Bag (Row s)`. -/
def NamedTable.toRows (rows : NamedTable s names) : Bag (Row s) :=
  rows.map NamedRow.inner

/-- Concatenate two `NamedRow`s, appending both schemas and column names. -/
def NamedRow.append (left : NamedRow s₁ n₁) (right : NamedRow s₂ n₂) :
    NamedRow (s₁ ++ s₂) (n₁ ++ n₂) :=
  ⟨left.inner.append right.inner⟩

/-- Make every column of a `NamedRow` nullable while keeping its column names. -/
def NamedRow.asNullable (row : NamedRow s names) : NamedRow s.asNullable names :=
  ⟨row.inner.asNullable⟩

/-- All-NULL `NamedRow` for a schema and its column names (used by `leftJoin`). -/
def NamedRow.nulls (s : RowSchema) (names : List String) : NamedRow s.asNullable names :=
  ⟨Row.nulls s⟩

@[simp] theorem NamedRow.inner_mk (r : Row s) : (NamedRow.mk (names := names) r).inner = r := rfl
@[simp] theorem NamedRow.inner_as (r : NamedRow s names) (alias : String) :
    (r.as alias).inner = r.inner := rfl
@[simp] theorem NamedRow.inner_append (a : NamedRow s₁ n₁) (b : NamedRow s₂ n₂) :
    (a.append b).inner = a.inner.append b.inner := rfl
@[simp] theorem NamedRow.inner_asNullable (r : NamedRow s names) :
    r.asNullable.inner = r.inner.asNullable := rfl
@[simp] theorem NamedRow.inner_nulls (s : RowSchema) (names : List String) :
    (NamedRow.nulls s names).inner = Row.nulls s := rfl
@[simp] theorem NamedTable.toRows_fromTable (db : DatabaseInstance c) (id : c.TableId) :
    (fromTable db id).toRows = db id := by
  simp [fromTable, NamedTable.toRows, Function.comp_def]
@[simp] theorem NamedTable.toRows_as (rows : NamedTable s names) (alias : String) :
    (rows.as alias).toRows = rows.toRows := by
  simp [NamedTable.as, NamedTable.toRows, Function.comp_def]

/-- Positional `Row` literal syntax:
- `row[]` → `Row.nil`
- `row[a, b, c]` → `Row.cons a (Row.cons b (Row.cons c Row.nil))`
- `row[a, b; tail]` → `Row.cons a (Row.cons b tail)` -/
syntax "row[" term,* "]" : term
syntax "row[" term,+ "; " term "]" : term

macro_rules
  | `(row[]) => `(FlameCore.Row.nil)
  | `(row[$x]) => `(FlameCore.Row.cons $x FlameCore.Row.nil)
  | `(row[$x, $xs,*]) => `(FlameCore.Row.cons $x row[$xs,*])
  | `(row[$x; $tail]) => `(FlameCore.Row.cons $x $tail)
  | `(row[$x, $xs,*; $tail]) => `(FlameCore.Row.cons $x row[$xs,*; $tail])

section Macros

open Lean Elab Term Meta

private partial def extractString (e : Expr) : MetaM (Option String) := do
  let e := e.headBeta
  match e with
  | .lit (.strVal s) => return some s
  | _ =>
    match e.getAppFnArgs with
    | (``HAppend.hAppend, #[_, _, _, _, a, b])
    | (``String.append, #[a, b]) =>
      let some sa ← extractString a | return none
      let some sb ← extractString b | return none
      return some (sa ++ sb)
    | _ =>
      let e' ← whnf e
      if e' == e then return none
      extractString e'

private partial def extractStringList (e : Expr) : MetaM (Option (List String)) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, head, tail]) =>
    let some s ← extractString head | return none
    let some rest ← extractStringList tail | return none
    return some (s :: rest)
  | (``List.append, #[_, a, b])
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
    let some la ← extractStringList a | return none
    let some lb ← extractStringList b | return none
    return some (la ++ lb)
  | (``List.map, #[_, _, f, xs]) =>
    let some strs ← extractStringList xs | return none
    let mut out := []
    for s in strs do
      let some mapped ← extractString (mkApp f (mkStrLit s)) | return none
      out := out ++ [mapped]
    return some out
  | _ =>
    let e' ← whnf e
    if e' == e then return none
    extractStringList e'

private def extractColumnNames (namesExpr : Expr) : MetaM (Option (List String)) := do
  let ty ← whnf (← inferType namesExpr)
  let listExpr ←
    match ty.getAppFnArgs with
    | (``Vector, _) => mkAppM ``Array.toList #[← mkAppM ``Vector.toArray #[namesExpr]]
    | (``List, _) => pure namesExpr
    | _ => return none
  extractStringList listExpr

private def resolveUniqueColumn (names : List String) (target : String)
    (hint : String) : MetaM Nat := do
  let hits := names.zipIdx.filter (fun (n, _) => n == target)
  match hits with
  | [] => throwError "column {repr target} not found; available columns: {repr names}"
  | [(_, idx)] => return idx
  | _ => throwError "ambiguous column {repr target} (appears {hits.length} times); {hint}"

/-- Read a named column from a `NamedRow`, resolving its column index at compile time
directly to `r.inner.get (ColumnRef.at i)` with its reduced scalar/option type. -/
elab "col! " row:term:arg name:str : term => do
  let rowExpr ← elabTerm row none
  let rowTy ← whnf (← inferType rowExpr)
  tryPostponeIfMVar rowTy
  let (``NamedRow, #[_, namesExpr]) := rowTy.getAppFnArgs
    | throwError "col! expects a NamedRow, got {rowTy}"
  let some names ← extractColumnNames namesExpr
    | throwError "col! could not statically evaluate column names {namesExpr}"
  let idx ← resolveUniqueColumn names name.getString "use `.as` to alias joined tables"
  let numLit := Syntax.mkNumLit (toString idx)
  let valExpr ← elabTerm (← `(FlameCore.Row.get ($row).inner (FlameCore.ColumnRef.at $numLit))) none
  let valTy ← whnf (← inferType valExpr)
  let valTy ←
    match valTy.getAppFnArgs with
    | (``Option, #[innerTy]) => mkAppM ``Option #[← whnf innerTy]
    | _ => pure valTy
  return ← mkExpectedTypeHint valExpr valTy

/-- Resolve a column name against a `TableDef` to a literal `ColumnRef.at i`. -/
elab "colRef! " tbl:term:arg name:str : term => do
  let tblExpr ← elabTerm tbl (some (mkConst ``TableDef))
  let namesExpr ← mkProjection tblExpr `columnNames
  let some names ← extractColumnNames namesExpr
    | throwError "colRef! could not statically evaluate column names for {tbl}"
  let idx ← resolveUniqueColumn names name.getString "column name appears multiple times in table"
  let numLit := Syntax.mkNumLit (toString idx)
  elabTerm (← `(FlameCore.ColumnRef.at (s := ($tbl).schema) $numLit)) none

declare_syntax_cat flameRowField
syntax ident " := " term : flameRowField
syntax str " := " term : flameRowField

private def inferScalarSqlType (ty : Expr) : MetaM (Option (TSyntax `term)) := do
  match ty.getAppFnArgs with
  | (``FlameCore.PgDate, _) => return some (← `(FlameCore.SqlType.date))
  | (``FlameCore.PgTimestamp, _) => return some (← `(FlameCore.SqlType.timestamp))
  | _ =>
    let ty ← whnf ty
    match ty.getAppFnArgs with
    | (``Int32, _) => return some (← `(FlameCore.SqlType.int4))
    | (``Int, _) => return some (← `(FlameCore.SqlType.int8))
    | (``Bool, _) => return some (← `(FlameCore.SqlType.bool))
    | (``String, _) => return some (← `(FlameCore.SqlType.text))
    | (``FlameCore.PgNumeric, _) => return some (← `(FlameCore.SqlType.numeric))
    | _ => return none

private def inferColumnType (ty : Expr) : MetaM (Option (TSyntax `term)) := do
  let ty' ← whnf ty
  let (nullable, inner) ←
    match ty'.getAppFnArgs with
    | (``Option, #[a]) => pure (true, a)
    | _ => pure (false, ty)
  let some dtype ← inferScalarSqlType inner | return none
  if nullable then
    return some (← `(FlameCore.ColumnType.mk $dtype true))
  else
    return some (← `(FlameCore.ColumnType.mk $dtype false))

/-- Project expressions into a new `NamedRow` with clean column names (like a SQL CTE / `SELECT`).
Infers the `RowSchema` from the field types and rejects duplicate column names at compile time. -/
elab "select! " "{" fields:flameRowField,*,? "}" : term => do
  let mut seen : Std.HashSet String := {}
  let mut cols : Array (String × TSyntax `term × TSyntax `term) := #[]
  for field in fields.getElems do
    let (fname, valStx) ←
      match field with
      | `(flameRowField| $id:ident := $v:term) => pure (id.getId.toString, v)
      | `(flameRowField| $s:str := $v:term) => pure (s.getString, v)
      | _ => throwUnsupportedSyntax
    if seen.contains fname then
      throwErrorAt field "duplicate column {repr fname} in select!"
    seen := seen.insert fname
    let valExpr ← elabTerm valStx none
    let valTy ← whnf (← inferType valExpr)
    tryPostponeIfMVar valTy
    let some colTyStx ← inferColumnType valTy
      | throwErrorAt field "select! cannot infer SQL column type for {repr fname} of type {valTy}"
    cols := cols.push (fname, colTyStx, valStx)
  let mut schemaStx : TSyntax `term ← `([])
  let mut namesStx : TSyntax `term ← `([])
  let mut rowStx : TSyntax `term ← `(FlameCore.Row.nil)
  for (fname, colTyStx, valStx) in cols.reverse do
    schemaStx ← `($colTyStx :: $schemaStx)
    let nameLit := Syntax.mkStrLit fname
    namesStx ← `($nameLit :: $namesStx)
    rowStx ← `(FlameCore.Row.cons $valStx $rowStx)
  elabTerm
    (← `(FlameStd.NamedRow.mk (s := $schemaStx) (names := $namesStx)
          ($rowStx : FlameCore.Row $schemaStx)))
    none

/-- Construct a `Row` by column name against a `Vector String n` or `List String`
of expected column names. Checks for missing, unknown, or duplicate columns at
compile time and emits a plain `Row.cons ... .nil` in column order. -/
elab "row! " namesTerm:term:arg "{" fields:flameRowField,*,? "}" : term <= expectedType? => do
  let namesExpr ← elabTerm namesTerm none
  let some expected ← extractColumnNames namesExpr
    | throwError "row! could not statically evaluate column names {namesTerm}"
  let mut provided : Std.HashMap String (TSyntax `term) := {}
  for field in fields.getElems do
    let (fname, val) ←
      match field with
      | `(flameRowField| $id:ident := $v:term) => pure (id.getId.toString, v)
      | `(flameRowField| $s:str := $v:term) => pure (s.getString, v)
      | _ => throwUnsupportedSyntax
    if provided.contains fname then
      throwErrorAt field "duplicate column {repr fname} in row!"
    if !expected.contains fname then
      throwErrorAt field "unknown column {repr fname}; expected one of {repr expected}"
    provided := provided.insert fname val
  let missing := expected.filter (fun c => !provided.contains c)
  if !missing.isEmpty then
    throwError "missing columns in row!: {repr missing}"
  let mut stx : TSyntax `term ← `(FlameCore.Row.nil)
  for col in expected.reverse do
    let val := provided[col]!
    stx ← `(FlameCore.Row.cons $val $stx)
  elabTerm stx expectedType?

end Macros

end FlameStd
