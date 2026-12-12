"""Generate shared Lean catalogs and their stable identities."""

import hashlib
import json
import re
from collections.abc import Sequence
from textwrap import indent

from flame.utils.lean import lean_bool, lean_schema, lean_string, lean_type

from .catalog import Catalog, CatalogEntry, CatalogError, ChangeContract, Column, SqlType


def _table(table: CatalogEntry):
    label = lean_string(f"{table.schema}.{table.name}")
    names = ", ".join(lean_string(column.name) for column in table.columns)
    return f"⟨{label}, {lean_schema(table.columns)}, #v[{names}]⟩"


def table_ids(tables: Sequence[CatalogEntry]):
    ids = {}
    for table in tables:
        base = re.sub(r"[^A-Za-z0-9_]", "_", "_".join(table.logical_name))
        if base[0].isdigit():
            base = "t_" + base
        candidate = base
        suffix = 2
        while candidate in ids:
            candidate = f"{base}_{suffix}"
            suffix += 1
        ids[candidate] = None
    return tuple(ids)


def fingerprint(tables: Sequence[CatalogEntry], ids: Sequence[str]):
    identity = [
        (table.schema, table.name, name, [
            (column.name, column.type.dtype.value, column.type.nullable) for column in table.columns
        ])
        for table, name in zip(tables, ids)
    ]
    for i, table in enumerate(tables):
        if table.primary_key or table.unique:
            identity[i] += (table.primary_key, table.unique)
        contract = table.change_contract
        if contract is not None and contract.kind != "arbitrary":
            identity[i] += ((contract.kind, contract.columns),)
    return hashlib.sha256(json.dumps(identity, separators=(",", ":")).encode()).hexdigest()


def key_extractor(columns: Sequence[Column], key: tuple[str, ...]) -> str:
    slots = {column.name: i for i, column in enumerate(columns)}
    lines = []
    values = []
    for i, name in enumerate(key):
        slot = slots[name]
        value = f"k{i}"
        bind = "←" if columns[slot].type.nullable else ":="
        lines.append(f"  let {value} {bind} row.get (ColumnRef.at {slot})")
        values.append(value)
    lines.append("  pure (" + ", ".join(values) + "))")
    return "(fun row => do\n" + "\n".join(lines)


def _valid_instance(tables: Sequence[CatalogEntry], ids: Sequence[str]):
    fields = []
    for table, name in zip(tables, ids):
        keys = [("primary", "PrimaryKey", table.primary_key)] if table.primary_key else []
        keys.extend((f"unique{i}", "UniqueKey", key) for i, key in enumerate(table.unique))
        for label, predicate, key in keys:
            extractor = key_extractor(table.columns, key)
            fields.append(indent(f"{name}_{label} : {predicate} (db .{name}) {extractor}", "  "))
    if fields:
        return "structure ValidInstance (db : DatabaseInstance catalog) : Prop where\n" + "\n".join(fields)
    return "def ValidInstance (_ : DatabaseInstance catalog) : Prop := True"


_SCALAR_TYPES = {
    SqlType.INT4: "Int32",
    SqlType.INT8: "Int",
    SqlType.NUMERIC: "PgNumeric",
    SqlType.DATE: "PgDate",
    SqlType.TIMESTAMP: "PgTimestamp",
    SqlType.TIMESTAMPTZ: "PgTimestamp",
    SqlType.TEXT: "String",
    SqlType.BOOL: "Bool",
}

_WATERMARK_SCALARS = {
    SqlType.INT4: ("Int32", "Int32.toInt"),
    SqlType.INT8: ("Int", None),
    SqlType.DATE: ("PgDate", "dateCompareKey"),
    SqlType.TIMESTAMP: ("PgTimestamp", "timestampCompareKey"),
    SqlType.TIMESTAMPTZ: ("PgTimestamp", "timestampCompareKey"),
}


def key_type(columns: Sequence[Column], key: tuple[str, ...]) -> str:
    by_name = {column.name: column for column in columns}
    types = [_SCALAR_TYPES[by_name[name].type.dtype] for name in key]
    return types[0] if len(types) == 1 else "(" + " × ".join(types) + ")"


def scoped_source_parameters(
    tables: Sequence[CatalogEntry], ids: Sequence[str] | None = None
):
    if ids is None:
        tables = sorted(tables, key=lambda entry: entry.key)
        ids = table_ids(tables)
    for table, name in zip(tables, ids):
        contract = table.change_contract
        if contract is not None and contract.kind == "scoped":
            yield f"changed_{name}", key_type(table.columns, contract.columns)


def _change_predicate(
    contract: ChangeContract,
    columns: Sequence[Column],
    before: str,
    after: str,
    *,
    changed: str = "changed",
) -> str:
    if contract.kind == "append_only":
        return f"ChangeContract.appendOnly {before} {after}"
    if contract.kind == "scoped":
        key = key_extractor(columns, contract.columns)
        return f"ChangeContract.scopedBy {key} {changed} {before} {after}"
    if contract.kind == "watermark":
        name, = contract.columns
        slot, column = next((i, col) for i, col in enumerate(columns) if col.name == name)
        scalar, compare_key = _WATERMARK_SCALARS[column.type.dtype]
        nullable = lean_bool(column.type.nullable)
        value = f"Cell.toOption (α := {scalar}) {nullable} (row.get (ColumnRef.at {slot}))"
        if compare_key is not None:
            value = f"({value}).map {compare_key}"
        return f"ChangeContract.watermarkMonotonic\n  (fun row => {value}) {before} {after}"
    return f"ChangeContract.arbitrary {before} {after}"


def _valid_change(tables: Sequence[CatalogEntry], ids: Sequence[str]):
    params = [f"({name} : {dtype} → Bool)" for name, dtype in scoped_source_parameters(tables, ids)]
    fields = []
    for table, name in zip(tables, ids):
        contract = table.change_contract
        if contract is not None and contract.kind != "arbitrary":
            changed = f"changed_{name}"
            predicate = _change_predicate(
                contract, table.columns, f"(before .{name})", f"(after .{name})", changed=changed
            )
            fields.append(indent(f"{name}_change : {predicate}", "  "))
    if fields:
        binders = (" ".join(params) + " ") if params else ""
        return (
            f"structure ValidChange {binders}(before after : DatabaseInstance catalog) : Prop where\n"
            + "\n".join(fields)
        )
    return "def ValidChange (_ _ : DatabaseInstance catalog) : Prop := True"


def catalog_definitions(tables: Sequence[CatalogEntry], ids: Sequence[str]):
    constructors = "\n".join(f"  | «{name}»" for name in ids)
    cases = "\n".join(f"  | TableId.{name} => {_table(table)}"
                      for name, table in zip(ids, tables))
    return [
        f"inductive TableId where\n{constructors}",
        f"def table : TableId → TableDef\n{cases}",
        "def catalog : Catalog := ⟨TableId, table⟩",
        _valid_instance(tables, ids),
        _valid_change(tables, ids),
        f'def fingerprint : String := "{fingerprint(tables, ids)}"',
    ]


def _model_interface(namespace: str, model: CatalogEntry):
    names = ", ".join(lean_string(column.name) for column in model.columns)
    declarations = [
        f"namespace {namespace}",
        f"abbrev OutputSchema : RowSchema := {lean_schema(model.columns)}",
        f"def columnNames : Vector String OutputSchema.length := #v[{names}]",
    ]
    contract = model.change_contract
    if contract is not None and contract.kind != "arbitrary":
        predicate = _change_predicate(contract, model.columns, "before", "after")
        changed = (
            f"(changed : {key_type(model.columns, contract.columns)} → Bool) "
            if contract.kind == "scoped" else ""
        )
        declarations.append(
            f"def producesChange {changed}(before after : List (Row OutputSchema)) : Prop :=\n"
            + indent(predicate, "  ")
        )
        step = "ChangeStep.ofScoped producesChange" if contract.kind == "scoped" else "ChangeStep.ofPred producesChange"
    else:
        step = "ChangeStep.none"
    declarations.append(f"abbrev changeStep : ChangeStep catalog OutputSchema := {step}")
    if model.parameters:
        declarations.append(f"abbrev Params := Row {lean_schema(model.parameters)}")
        for slot, parameter in enumerate(model.parameters):
            name = parameter.name
            # Preserve simple field names and encode unusual SQL identifiers injectively.
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) or name.startswith("encoded_"):
                name = "encoded_" + name.encode().hex()
            declarations.append(
                f"def Params.«{name}» (params : Params) : Value {lean_type(parameter.type)} :=\n"
                f"  Row.get params (ColumnRef.at {slot})"
            )
    declarations.append(f"end {namespace}")
    return "\n\n".join(declarations)


def emit_catalog_lean(catalog: Catalog, *, module: str = "Catalog") -> str:
    if not catalog.sources:
        raise CatalogError("shared Lean catalog requires at least one physical source")
    tables = sorted(catalog.sources, key=lambda entry: entry.key)
    definitions = ["import FlameCore", f"namespace {module}\n\nopen FlameCore"]
    definitions.extend(catalog_definitions(tables, table_ids(tables)))
    definitions.extend(
        _model_interface(entry.model_namespace, entry)
        for entry in sorted(catalog.models, key=lambda entry: entry.key)
    )
    definitions.append(f"end {module}")
    return "\n\n".join(definitions) + "\n"
