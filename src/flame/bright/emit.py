"""Assemble generated Lean query modules from lowered Flame plans."""

from collections.abc import Sequence

from flame.catalog import Catalog
from flame.catalog_emit import catalog_definitions, fingerprint, table_ids
from flame.utils.lean import lean_schema, lean_string

from .plan import LoweredQuery, Ordered, ResultSlice
from .render_plan import RenderNames, indent, render_limit, render_ordered, render_plan


def emit_lean(
    tree: LoweredQuery,
    catalog: Catalog,
    *,
    namespace: str = "GeneratedSQL",
    catalog_module: str | None = "Catalog",
    model_inputs: dict[tuple[str, str], tuple[str, str]] | None = None,
    params_type_name: str | None = None,
    previous_schema: str | None = None,
) -> str:
    """Emit one lowered SELECT as a Lean module."""
    return emit_queries(
        (tree,),
        catalog,
        namespace=namespace,
        catalog_module=catalog_module,
        model_inputs=model_inputs,
        params_type_name=params_type_name,
        previous_schema=previous_schema,
        numbered=False,
    )


def emit_queries(
    trees: Sequence[LoweredQuery],
    catalog: Catalog,
    *,
    namespace: str = "GeneratedSQL",
    catalog_module: str | None = None,
    model_inputs: dict[tuple[str, str], tuple[str, str]] | None = None,
    params_type_name: str | None = None,
    previous_schema: str | None = None,
    numbered: bool = True,
) -> str:
    tables = tuple(sorted(catalog.sources, key=lambda entry: entry.key))
    ids = table_ids(tables)
    table_names = {(table.schema, table.name): name for table, name in zip(tables, ids)}
    definitions = [
        f"import {catalog_module or 'FlameCore'}",
        f"namespace {namespace}\n\nopen FlameCore"
        + (f" {catalog_module}" if catalog_module else ""),
    ]
    if catalog_module:
        definitions.append(
            f'example : {catalog_module}.fingerprint = "{fingerprint(tables, ids)}" := rfl'
        )
    elif tables:
        definitions.extend(catalog_definitions(tables, ids))
    else:
        definitions.append("def catalog : Catalog := ⟨Empty, nofun⟩")

    next_definition = 0
    for index, tree in enumerate(trees):
        inputs = model_inputs
        if inputs is None:
            inputs = {
                (entry.schema, entry.name): (f"input{i}", lean_schema(entry.columns))
                for i, entry in enumerate(tree.inputs)
            }
        suffix = str(index) if numbered else ""
        definitions.extend(
            query_definitions(
                tree,
                suffix,
                table_names,
                inputs,
                params_type_name,
                previous_schema,
                next_definition,
            )
        )
        next_definition += len(tree.definitions)
    definitions.append(f"end {namespace}")
    return "\n\n".join(definitions) + "\n"


def query_definitions(
    tree: LoweredQuery,
    suffix: str,
    table_names: dict[tuple[str, str], str],
    model_inputs: dict[tuple[str, str], tuple[str, str]],
    params_type_name: str | None,
    previous_schema: str | None,
    next_definition: int,
) -> list[str]:
    binders = []
    arguments = []
    params_type = None
    if tree.parameters:
        params_type = params_type_name or f"Row {lean_schema(tree.parameters)}"
        binders.append(f" (params : {params_type})")
        arguments.append(" params")
    for name, schema in model_inputs.values():
        binders.append(f" ({name} : List (Row {schema}))")
        arguments.append(f" {name}")
    if previous_schema is not None:
        binders.append(f" (previous : List (Row {previous_schema}))")
        arguments.append(" previous")

    binder_text = "".join(binders)
    argument_text = "".join(arguments)
    schema = lean_schema(tree.columns)
    names = ", ".join(lean_string(column.name) for column in tree.columns)
    definitions = [f"def columnNames{suffix} : List String := [{names}]"]

    cte_names = {}
    context = RenderNames(
        table_names, {key: name for key, (name, _) in model_inputs.items()}, cte_names
    )
    for index, definition in enumerate(tree.definitions, next_definition):
        body = render_plan(definition.plan, context)
        label = "".join(
            c if c.isascii() and c.isalnum() else "_" for c in definition.name
        )
        name = f"relation{index}_{label}"
        cte_names[definition.cte_id] = f"({name}{argument_text})" if arguments else name
        definitions.append(
            f"private def {name}{binder_text} : Plan catalog {lean_schema(definition.plan.columns)} :=\n"
            + indent(body)
        )

    query = tree.result.input if isinstance(tree.result, ResultSlice) else tree.result
    if isinstance(query, Ordered):
        result = render_ordered(query, context)
    else:
        plan_name = f"plan{suffix}"
        body = render_plan(query.input, context)
        definitions.append(
            f"def {plan_name}{binder_text} : Plan catalog {schema} :=\n" + indent(body)
        )
        call = f"({plan_name}{argument_text})" if arguments else plan_name
        result = f".unordered {call}"
    if isinstance(tree.result, ResultSlice):
        result = (
            f".slice {tree.result.offset} {render_limit(tree.result.limit)} ({result})"
        )
    definitions.append(
        f"def query{suffix}{binder_text} : QueryResult catalog {schema} :=\n"
        + indent(result)
    )
    return definitions
