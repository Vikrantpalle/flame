"""Render typed Flame expressions and expression lists in Lean."""

from collections.abc import Sequence

from flame.utils.lean import lean_bool, lean_string, lean_type

from .expressions import Aggregate, Binary, Choice, Literal, Parameter, SortKey, Unary
from .plan import PlanExpr, Slot


def render_expr(expr: PlanExpr):
    if isinstance(expr, Parameter):
        return f"(.lit (t := {lean_type(expr.type)}) (Row.get params (ColumnRef.at {expr.slot})))"
    if isinstance(expr, Slot):
        return f"(.col (ColumnRef.at {expr.index}))"
    if isinstance(expr, Literal):
        if expr.value is None:
            return f"(.lit (t := {lean_type(expr.type)}) none)"
        value = (
            lean_bool(expr.value)
            if type(expr.value) is bool
            else f"({expr.value} : Int32)"
        )
        if expr.type.dtype.value == "int8":
            value = f"({expr.value} : Int)"
        if expr.type.dtype.value in ("date", "timestamp", "timestamptz"):
            value = f"⟨{expr.value}, by decide⟩"
        if expr.type.dtype.value == "numeric":
            value = (
                f"(.finite ({expr.value[0]}) {expr.value[1]} (by decide))"
                if isinstance(expr.value, tuple)
                else f".{expr.value}"
            )
        elif isinstance(expr.value, str):
            value = lean_string(expr.value)
        return f"(.lit (t := {lean_type(expr.type)}) {value})"
    if isinstance(expr, Unary):
        operator = f".{expr.op.value}"
        if expr.parameter is not None:
            argument = (
                f".{expr.parameter}"
                if isinstance(expr.parameter, str)
                else f"({expr.parameter})"
            )
            operator = f"({operator} {argument})"
        return f"(.unary {operator} {render_expr(expr.operand)})"
    if isinstance(expr, Choice):
        return f"(.choose {render_expr(expr.condition)} {render_expr(expr.yes)} {render_expr(expr.no)})"
    if isinstance(expr, Binary):
        op = (
            f".{expr.op.value}"
            if expr.parameter is None
            else f"(.{expr.op.value} {expr.parameter})"
        )
        return f"(.binary {op} {render_expr(expr.left)} {render_expr(expr.right)})"
    raise TypeError(expr)


def render_aggregates(aggregates: Sequence[Aggregate[Slot]]):
    counts = ".nil"
    for agg in reversed(aggregates):
        op = agg.op if agg.scale is None else f"{agg.op} {agg.scale}"
        term = f".{op} {render_expr(agg.argument)}"
        if agg.distinct_arg is not None:
            term = f".distinctArg {render_expr(agg.distinct_arg)} ({term} .nil)"
        if agg.predicate is not None:
            term = f".filtered {render_expr(agg.predicate)} ({term} .nil)"
        counts = f"({term} {counts})"
    return counts


def render_sort_keys(keys: Sequence[SortKey[Slot]]) -> str:
    return "[" + ", ".join(render_sort_key(key) for key in keys) + "]"


def render_sort_key(key: SortKey[Slot]) -> str:
    # Lowered key types name their Lean constructors, including numeric.
    dtype = key.expr.type.dtype.value
    direction = "desc" if key.descending else "asc"
    nulls = "first" if key.nulls_first else "last"
    return f".{dtype} {lean_bool(key.expr.type.nullable)} {render_expr(key.expr)} .{direction} .{nulls}"


def render_projection(fields: Sequence[PlanExpr]):
    result = ".nil"
    for field in reversed(fields):
        result = f"(.cons {render_expr(field)} {result})"
    return result
