"""Render Flame plan constructors in Lean."""

from dataclasses import dataclass

from flame.utils.lean import lean_bool, lean_schema

from . import plan
from .plan import Filter, Group, Join, Plan, Project, SetOperation, Window
from .render_expr import (
    render_aggregates,
    render_expr,
    render_projection,
    render_sort_keys,
)


@dataclass(frozen=True)
class RenderNames:
    tables: dict[tuple[str, str], str]
    models: dict[tuple[str, str], str]
    ctes: dict[int, str]


def render_plan(source: Plan, names: RenderNames) -> str:
    def child(value: Plan) -> str:
        return render_plan(value, names)

    node = source.node
    if isinstance(node, plan.Unit):
        return "(.rows (Bag.singleton Row.nil))"
    if isinstance(node, plan.Scan):
        return f"(.scan (c := catalog) TableId.{names.tables[node.key]})"
    if isinstance(node, plan.ModelRows):
        return f"(.rows {names.models[node.key]})"
    if isinstance(node, plan.PreviousRows):
        return "(.rows previous)"
    if isinstance(node, plan.RowsRef):
        return f"(.rows {_rows_name(node)})"
    if isinstance(node, plan.PlanRef):
        return names.ctes[node.cte_id]
    if isinstance(node, plan.LetRows):
        return _apply(
            f".letRows (input := {source_schema(node.value)})",
            child(node.value),
            f"(fun {_rows_name(node.binding)} => {child(node.body)})",
        )
    if isinstance(node, plan.Distinct):
        return _apply(".distinctRows", child(node.child))
    if isinstance(node, plan.PlanSlice):
        return _apply(
            f".slice (s := {source_schema(node.child)}) {node.offset} {render_limit(node.limit)}",
            render_sort_keys(node.keys),
            child(node.child),
        )
    if isinstance(node, Join):
        left_schema = source_schema(node.left)
        right_schema = source_schema(node.right)
        join = ".innerJoin" if node.kind == "inner" else f".outerJoin .{node.kind}"
        return _apply(
            f"{join} (l := {left_schema}) (r := {right_schema})",
            render_expr(node.predicate),
            child(node.left),
            child(node.right),
        )
    if isinstance(node, Filter):
        schema = source_schema(node.child)
        return _apply(
            f".filter (s := {schema})", render_expr(node.predicate), child(node.child)
        )
    if isinstance(node, Group):
        schema = source_schema(node.child)
        return _apply(
            f".group (s := {schema})",
            render_projection(node.keys),
            render_aggregates(node.aggregates),
            child(node.child),
        )
    if isinstance(node, Project):
        schema = source_schema(node.child)
        return _apply(
            f".project (s := {schema})",
            render_projection(node.fields),
            child(node.child),
        )
    if isinstance(node, SetOperation):
        return _apply(
            f".setOp .{node.op} {lean_bool(node.all)}",
            child(node.left),
            child(node.right),
        )
    if isinstance(node, Window):
        schema = source_schema(node.child)
        keys = render_sort_keys(node.order)
        function = (
            f"(.aggregate {render_aggregates((node.aggregate,))})"
            if node.aggregate is not None
            else f".{node.function}"
        )
        return _apply(
            f".window (s := {schema})",
            render_projection(node.partition),
            keys,
            function,
            child(node.child),
        )
    if isinstance(node, plan.Subquery):
        outer, inner = source_schema(node.child), source_schema(node.body)
        if node.scalar:
            test = "(.firstValue .here)"
        elif node.comparison is not None:
            test = f"(.member {render_expr(node.comparison)})"
        else:
            test = ".existsRows"
        body = node.body.node
        inner_term = (
            f".rows {_rows_name(body)}"
            if isinstance(body, plan.RowsRef) and body.depth is None
            else child(node.body)
        )
        return _apply(
            f".subquery (s := {outer}) (t := {inner})",
            test,
            child(node.child),
            f"(fun _ => {inner_term})",
        )
    raise TypeError(node)


def _rows_name(ref: plan.RowsRef) -> str:
    return "subqueryRows" if ref.depth is None else f"sharedRows{ref.depth}"


def source_schema(source: Plan) -> str:
    return lean_schema(source.columns)


def render_ordered(result: plan.Ordered, names: RenderNames) -> str:
    return _apply(
        f".ordered (s := {source_schema(result.input)})",
        render_plan(result.input, names),
        render_sort_keys(result.keys),
        render_projection(result.projection),
    )


def render_limit(limit: int | None) -> str:
    return "none" if limit is None else f"(some {limit})"


def indent(text: str):
    return "\n".join("  " + line for line in text.splitlines())


def _apply(function: str, *arguments: str):
    return "(" + function + "\n" + "\n".join(indent(arg) for arg in arguments) + ")"
