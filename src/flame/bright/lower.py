"""Lower fixed-shape SelectBlock / SetOpBlock queries into Flame plans."""

from __future__ import annotations

from dataclasses import dataclass, field, replace

from flame.catalog import Column, ColumnType, SqlType

from . import block, plan
from .expressions import (
    TEMPORAL_KEYS,
    Aggregate,
    Binary,
    Choice,
    Expr,
    Literal,
    Operator,
    SortKey,
    Unary,
    temporal_key,
)
from .plan import Plan, PlanExpr, Slot


@dataclass(frozen=True)
class SlotEnv:
    """Maps block.Ref values to positional Slots for the current operator row."""

    from_offsets: dict[int, int] = field(default_factory=dict)
    where_subq_offset: int = 0
    row_subq_offset: int = 0
    window_offset: int = 0
    key_offset: int | None = None
    agg_offset: int | None = None
    output_offset: int | None = None
    inner_offset: int | None = None

    def resolve(self, ref: block.Ref | block.InnerCol) -> Slot:
        if isinstance(ref, block.Col):
            return Slot(ref.type, self.from_offsets[ref.source_id] + ref.index)
        if isinstance(ref, block.SubqueryRef):
            base = (
                self.where_subq_offset
                if ref.stage == "where"
                else self.row_subq_offset
            )
            return Slot(ref.type, base + ref.index)
        if isinstance(ref, block.WindowRef):
            return Slot(ref.type, self.window_offset + ref.index)
        if isinstance(ref, block.KeyRef):
            assert self.key_offset is not None
            return Slot(ref.type, self.key_offset + ref.index)
        if isinstance(ref, block.AggRef):
            assert self.agg_offset is not None
            return Slot(ref.type, self.agg_offset + ref.index)
        if isinstance(ref, block.OutputRef):
            assert self.output_offset is not None
            return Slot(ref.type, self.output_offset + ref.index)
        if isinstance(ref, block.DistinctValue):
            return Slot(ref.type, 0)
        if isinstance(ref, block.InnerCol):
            assert self.inner_offset is not None
            return Slot(ref.type, self.inner_offset + ref.index)
        raise TypeError(ref)


def lower_expr(
    expr: Expr[block.Ref] | Expr[block.Ref | block.InnerCol], env: SlotEnv
) -> PlanExpr:
    if isinstance(
        expr,
        (
            block.Col,
            block.SubqueryRef,
            block.WindowRef,
            block.KeyRef,
            block.AggRef,
            block.OutputRef,
            block.DistinctValue,
            block.InnerCol,
        ),
    ):
        return env.resolve(expr)
    if isinstance(expr, Unary):
        return replace(expr, operand=lower_expr(expr.operand, env))
    if isinstance(expr, Binary):
        return replace(
            expr,
            left=lower_expr(expr.left, env),
            right=lower_expr(expr.right, env),
        )
    if isinstance(expr, Choice):
        return replace(
            expr,
            condition=lower_expr(expr.condition, env),
            yes=lower_expr(expr.yes, env),
            no=lower_expr(expr.no, env),
        )
    return expr


def lower_aggregate(
    agg: Aggregate[block.Ref], env: SlotEnv
) -> Aggregate[Slot]:
    return replace(
        agg,
        argument=lower_expr(agg.argument, env),
        predicate=(
            lower_expr(agg.predicate, env) if agg.predicate is not None else None
        ),
        distinct_arg=(
            lower_expr(agg.distinct_arg, env)
            if agg.distinct_arg is not None
            else None
        ),
    )


def lower_sort(
    keys: tuple[SortKey[block.Ref], ...], env: SlotEnv
) -> tuple[SortKey[Slot], ...]:
    def lower_key(key: SortKey[block.Ref]) -> SortKey[Slot]:
        value = lower_expr(key.expr, env)
        if value.type.dtype in TEMPORAL_KEYS:
            value = temporal_key(value)
        return SortKey(value, key.descending, key.nulls_first)

    return tuple(lower_key(key) for key in keys)


def coerce_slot(expr: PlanExpr, target: ColumnType) -> PlanExpr:
    if target.dtype == SqlType.NUMERIC and expr.type.dtype != SqlType.NUMERIC:
        if expr.type.dtype == SqlType.INT4:
            expr = Unary(
                ColumnType(SqlType.INT8, expr.type.nullable), Operator.WIDEN, expr
            )
        expr = Unary(
            ColumnType(SqlType.NUMERIC, expr.type.nullable), Operator.TO_NUMERIC, expr
        )
    if expr.type.dtype != target.dtype:
        expr = Unary(ColumnType(target.dtype, expr.type.nullable), Operator.WIDEN, expr)
    if target.nullable and not expr.type.nullable:
        expr = Unary(target, Operator.NULLABLE, expr)
    return expr


@dataclass(frozen=True)
class Lowering:
    factor_ctes: bool
    cte_defs: dict[int, block.CteDef] = field(default_factory=dict)
    definitions: dict[int, plan.NamedPlan] = field(default_factory=dict)
    shared_ctes: dict[int, plan.RowsRef] = field(default_factory=dict)
    choice_cache: dict[int, bool] = field(default_factory=dict)
    depth: int = 0

    def with_ctes(self, ctes: tuple[block.CteDef, ...]) -> Lowering:
        if not ctes:
            return self
        merged = dict(self.cte_defs)
        for cte in ctes:
            merged[cte.cte_id] = cte
        return replace(self, cte_defs=merged)

    def query_contains_choice(self, query: block.Query) -> bool:
        key = id(query)
        if key not in self.choice_cache:
            ctx = self.with_ctes(query.ctes)
            self.choice_cache[key] = query.sliced or ctx.body_contains_choice(
                query.body
            )
        return self.choice_cache[key]

    def body_contains_choice(self, body: block.QueryBody) -> bool:
        if isinstance(body, block.SetOpBlock):
            return self.query_contains_choice(
                body.left
            ) or self.query_contains_choice(body.right)
        return self.select_input_contains_choice(body) or any(
            isinstance(w, block.RankWindow) and w.kind == "row_number"
            for w in body.windows
        )

    def select_input_contains_choice(self, sel: block.SelectBlock) -> bool:
        if sel.source is not None and self.from_contains_choice(sel.source):
            return True
        if any(self.query_contains_choice(c.query) for c in sel.where_subqueries):
            return True
        return any(self.query_contains_choice(c.query) for c in sel.row_subqueries)

    def from_contains_choice(self, item: block.FromItem) -> bool:
        if isinstance(item, block.Join):
            return self.from_contains_choice(item.left) or self.from_contains_choice(
                item.right
            )
        if isinstance(item, block.FromProject):
            return self.from_contains_choice(item.child)
        if isinstance(item, block.Derived):
            return self.query_contains_choice(item.query)
        if isinstance(item, block.CteRef):
            cte = self.cte_defs[item.cte_id]
            return self.query_contains_choice(cte.query)
        return False


def referenced_ctes(
    body: block.QueryBody, cte_defs: dict[int, block.CteDef]
) -> set[int]:
    found: set[int] = set()
    visited_queries: set[int] = set()

    def visit_query(query: block.Query, defs: dict[int, block.CteDef]) -> None:
        if id(query) in visited_queries:
            return
        visited_queries.add(id(query))
        local_defs = dict(defs)
        for cte in query.ctes:
            local_defs[cte.cte_id] = cte
        visit_body(query.body, local_defs)

    def visit_body(b: block.QueryBody, defs: dict[int, block.CteDef]) -> None:
        if isinstance(b, block.SetOpBlock):
            visit_query(b.left, defs)
            visit_query(b.right, defs)
            return
        if b.source is not None:
            visit_from(b.source, defs)
        for call in b.where_subqueries:
            visit_query(call.query, defs)
        for call in b.row_subqueries:
            visit_query(call.query, defs)

    def visit_from(item: block.FromItem, defs: dict[int, block.CteDef]) -> None:
        if isinstance(item, block.Join):
            visit_from(item.left, defs)
            visit_from(item.right, defs)
        elif isinstance(item, block.FromProject):
            visit_from(item.child, defs)
        elif isinstance(item, block.Derived):
            visit_query(item.query, defs)
        elif isinstance(item, block.CteRef):
            found.add(item.cte_id)
            if item.cte_id in defs:
                visit_query(defs[item.cte_id].query, defs)

    visit_body(body, cte_defs)
    return found


def lower_query(
    query: block.Query, *, factor_ctes: bool = True
) -> plan.LoweredQuery:
    """Lower a fixed-shape Query into a Lean-facing LoweredQuery."""
    inputs = block.relation_inputs(query)
    context = Lowering(factor_ctes)
    source, env, ctx = lower_query_input(query, context)
    body = query.body
    result: plan.Ordered | plan.Unordered | plan.ResultSlice
    if isinstance(body, block.SetOpBlock):
        fields = tuple(Slot(col.type, i) for i, col in enumerate(body.columns))
        if body.order:
            out_env = SlotEnv(output_offset=0)
            result = plan.Ordered(source, lower_sort(body.order, out_env), fields)
        else:
            projected = Plan(body.columns, plan.Project(fields, source))
            result = plan.Unordered(projected)
    else:
        if body.order and not body.distinct:
            fields = tuple(lower_expr(expr, env) for expr in body.select)
            result = plan.Ordered(source, lower_sort(body.order, env), fields)
        else:
            projected = project_select(body, source, env)
            if body.order:
                out_env = SlotEnv(output_offset=0)
                fields = tuple(
                    Slot(col.type, i) for i, col in enumerate(body.columns)
                )
                result = plan.Ordered(
                    projected, lower_sort(body.order, out_env), fields
                )
            else:
                result = plan.Unordered(projected)
    if body.sliced:
        result = plan.ResultSlice(result, body.offset, body.limit)
    return plan.LoweredQuery(
        query.columns,
        query.parameters,
        inputs,
        result,
        tuple(ctx.definitions.values()),
    )


def lower_query_input(
    query: block.Query, context: Lowering
) -> tuple[Plan, SlotEnv, Lowering]:
    context = context.with_ctes(query.ctes)
    bindings: list[tuple[plan.RowsRef, Plan]] = []
    if query.ctes:
        referenced = referenced_ctes(query.body, context.cte_defs)
        for cte in query.ctes:
            if not cte.materialized or cte.cte_id not in referenced:
                continue
            if context.query_contains_choice(cte.query):
                value = lower_nested_query(cte.query, context)
                ref = plan.RowsRef(context.depth)
                bindings.append((ref, value))
                context = replace(
                    context,
                    depth=context.depth + 1,
                    shared_ctes={**context.shared_ctes, cte.cte_id: ref},
                )
    source, env = lower_body(query.body, context)
    for ref, value in reversed(bindings):
        source = Plan(source.columns, plan.LetRows(ref, value, source))
    return source, env, context


def lower_nested_query(query: block.Query, context: Lowering) -> Plan:
    source, env, _ = lower_query_input(query, context)
    body = query.body
    if isinstance(body, block.SetOpBlock):
        if body.sliced:
            out_env = SlotEnv(output_offset=0)
            keys = lower_sort(body.order, out_env)
            source = Plan(
                source.columns, plan.PlanSlice(source, keys, body.offset, body.limit)
            )
        fields = tuple(Slot(col.type, i) for i, col in enumerate(body.columns))
        return Plan(body.columns, plan.Project(fields, source))
    if body.sliced and not body.distinct:
        keys = lower_sort(body.order, env)
        source = Plan(
            source.columns, plan.PlanSlice(source, keys, body.offset, body.limit)
        )
    projected = project_select(body, source, env)
    if body.sliced and body.distinct:
        out_env = SlotEnv(output_offset=0)
        keys = lower_sort(body.order, out_env)
        return Plan(
            projected.columns, plan.PlanSlice(projected, keys, body.offset, body.limit)
        )
    return projected


def project_select(
    body: block.SelectBlock, source: Plan, env: SlotEnv
) -> Plan:
    fields = tuple(lower_expr(expr, env) for expr in body.select)
    projected = Plan(body.columns, plan.Project(fields, source))
    return Plan(body.columns, plan.Distinct(projected)) if body.distinct else projected


def lower_body(
    body: block.QueryBody, context: Lowering
) -> tuple[Plan, SlotEnv]:
    if isinstance(body, block.SetOpBlock):
        return lower_set_op(body, context), SlotEnv(output_offset=0)
    return lower_select_block(body, context)


def lower_set_op(body: block.SetOpBlock, context: Lowering) -> Plan:
    left = align_set_branch(lower_nested_query(body.left, context), body.columns)
    right = align_set_branch(lower_nested_query(body.right, context), body.columns)
    op = "exceptRows" if body.op == "except" else body.op
    return Plan(body.columns, plan.SetOperation(op, body.all, left, right))


def align_set_branch(branch: Plan, target_columns: tuple[Column, ...]) -> Plan:
    target_types = tuple(col.type for col in target_columns)
    if tuple(col.type for col in branch.columns) == target_types:
        return branch
    fields = tuple(
        coerce_slot(Slot(col.type, i), target)
        for i, (col, target) in enumerate(zip(branch.columns, target_types))
    )
    aligned_cols = tuple(
        Column(col.name, target)
        for col, target in zip(branch.columns, target_types)
    )
    return Plan(aligned_cols, plan.Project(fields, branch))


def lower_select_block(
    sel: block.SelectBlock, context: Lowering
) -> tuple[Plan, SlotEnv]:
    # 1. FROM
    if sel.source is None:
        p = Plan((), plan.Unit())
        offsets: dict[int, int] = {}
    else:
        p, offsets = lower_from(sel.source, context)

    where_offset = len(p.columns)
    env = SlotEnv(from_offsets=offsets, where_subq_offset=where_offset)

    # 2. WHERE subqueries
    p = attach_subqueries(sel.where_subqueries, p, env, context)

    # 3. WHERE filter
    if sel.where is not None:
        p = Plan(p.columns, plan.Filter(lower_expr(sel.where, env), p))

    # 4. SELECT subqueries
    row_offset = len(p.columns)
    env = replace(env, row_subq_offset=row_offset)
    p = attach_subqueries(sel.row_subqueries, p, env, context)

    # 5. Windows OR Grouping
    if sel.grouping is None:
        window_offset = len(p.columns)
        env = replace(env, window_offset=window_offset)
        for win in sel.windows:
            p = attach_window(win, p, env)
        return p, env

    p = lower_grouping(sel.grouping, p, env, sel, context)
    group_env = SlotEnv(
        key_offset=0,
        agg_offset=len(sel.grouping.keys),
    )
    if sel.grouping.having is not None:
        p = Plan(
            p.columns,
            plan.Filter(lower_expr(sel.grouping.having, group_env), p),
        )
    return p, group_env


def lower_from(
    item: block.FromItem, context: Lowering
) -> tuple[Plan, dict[int, int]]:
    if isinstance(item, block.RelationRef):
        leaf = (
            plan.Scan(item.relation.key)
            if item.relation.is_source
            else plan.ModelRows(item.relation.key)
        )
        return Plan(item.columns, leaf), {item.source_id: 0}
    if isinstance(item, block.PreviousRef):
        return Plan(item.columns, plan.PreviousRows()), {item.source_id: 0}
    if isinstance(item, block.Derived):
        return lower_nested_query(item.query, context), {item.source_id: 0}
    if isinstance(item, block.CteRef):
        return lower_cte_ref(item, context), {item.source_id: 0}
    if isinstance(item, block.Join):
        left_plan, left_offsets = lower_from(item.left, context)
        right_plan, right_offsets = lower_from(item.right, context)
        shift = len(left_plan.columns)
        offsets = dict(left_offsets)
        for sid, off in right_offsets.items():
            offsets[sid] = off + shift
        pred = lower_expr(item.on, SlotEnv(from_offsets=offsets))
        left_cols = (
            nullable_columns(left_plan.columns)
            if item.kind in ("right", "full")
            else left_plan.columns
        )
        right_cols = (
            nullable_columns(right_plan.columns)
            if item.kind in ("left", "full")
            else right_plan.columns
        )
        return (
            Plan(
                left_cols + right_cols,
                plan.Join(item.kind, left_plan, right_plan, pred),
            ),
            offsets,
        )
    if isinstance(item, block.FromProject):
        child_plan, child_offsets = lower_from(item.child, context)
        fields = tuple(
            lower_expr(expr, SlotEnv(from_offsets=child_offsets))
            for expr in item.fields
        )
        return (
            Plan(item.columns, plan.Project(fields, child_plan)),
            dict(item.source_offsets),
        )
    raise TypeError(item)


def nullable_columns(columns: tuple[Column, ...]) -> tuple[Column, ...]:
    return tuple(
        Column(col.name, ColumnType(col.type.dtype, True)) for col in columns
    )


def lower_cte_ref(ref: block.CteRef, context: Lowering) -> Plan:
    if ref.cte_id in context.shared_ctes:
        return Plan(ref.columns, context.shared_ctes[ref.cte_id])
    cte = context.cte_defs[ref.cte_id]
    if (
        context.factor_ctes
        and not context.query_contains_choice(cte.query)
    ):
        if cte.cte_id not in context.definitions:
            body = lower_nested_query(cte.query, context)
            context.definitions[cte.cte_id] = plan.NamedPlan(
                cte.cte_id, cte.name, body
            )
        return Plan(ref.columns, plan.PlanRef(cte.cte_id))
    return lower_nested_query(cte.query, context)


def attach_subqueries(
    calls: tuple[block.SubqueryCall, ...],
    child: Plan,
    env: SlotEnv,
    context: Lowering,
) -> Plan:
    for call in calls:
        body = lower_nested_query(call.query, replace(context, factor_ctes=False))
        scalar = isinstance(call, block.ScalarSubquery)
        comparison = None
        if isinstance(call, block.InSubquery):
            cmp_env = replace(env, inner_offset=len(child.columns))
            comparison = lower_expr(call.comparison, cmp_env)
        columns = child.columns + (call.column,)
        if context.query_contains_choice(call.query):
            ref = plan.RowsRef()
            subquery = Plan(
                columns,
                plan.Subquery(child, Plan(body.columns, ref), scalar, comparison),
            )
            child = Plan(columns, plan.LetRows(ref, body, subquery))
        else:
            child = Plan(columns, plan.Subquery(child, body, scalar, comparison))
    return child


def attach_window(
    call: block.WindowCall, child: Plan, env: SlotEnv
) -> Plan:
    partition = tuple(lower_expr(expr, env) for expr in call.partition)
    order = lower_sort(call.order, env)
    if isinstance(call, block.RankWindow):
        function = {"row_number": "rowNumber", "dense_rank": "denseRank"}.get(
            call.kind, call.kind
        )
        agg = None
    else:
        function = "aggregate"
        agg = lower_aggregate(call.aggregate, env)
    columns = child.columns + (Column("?window?", call.type),)
    return Plan(columns, plan.Window(child, partition, order, function, agg))


def lower_grouping(
    grouping: block.Grouping,
    child: Plan,
    env: SlotEnv,
    sel: block.SelectBlock,
    context: Lowering,
) -> Plan:
    columns = grouping.output_columns
    aggregates = tuple(lower_aggregate(agg, env) for agg in grouping.aggregates)
    share = len(grouping.sets) > 1 and context.select_input_contains_choice(sel)
    ref = plan.RowsRef(context.depth)
    branch_input = Plan(child.columns, ref) if share else child
    agg_columns = columns[len(grouping.keys) :]

    def lower_branch(key_indices: tuple[int, ...]) -> Plan:
        keys = tuple(grouping.keys[i] for i in key_indices)
        local = tuple(Column("?group?", key.type) for key in keys) + agg_columns
        grouping_keys = tuple(lower_expr(key, env) for key in keys)
        grouped = Plan(local, plan.Group(grouping_keys, aggregates, branch_input))
        if key_indices == tuple(range(len(grouping.keys))) and local == columns:
            return grouped
        return align_grouping(grouped, key_indices, grouping, columns)

    branches = (lower_branch(indices) for indices in grouping.sets)
    result = next(branches)
    for branch in branches:
        result = Plan(columns, plan.SetOperation("union", True, result, branch))
    return Plan(columns, plan.LetRows(ref, child, result)) if share else result


def align_grouping(
    grouped: Plan,
    key_indices: tuple[int, ...],
    grouping: block.Grouping,
    columns: tuple[Column, ...],
) -> Plan:
    fields: list[PlanExpr] = []
    for i, (key, column) in enumerate(zip(grouping.keys, columns)):
        if i not in key_indices:
            fields.append(Literal(column.type, None))
        else:
            field = Slot(key.type, key_indices.index(i))
            fields.append(
                field
                if field.type == column.type
                else Unary(column.type, Operator.NULLABLE, field)
            )
    fields.extend(
        Slot(column.type, i)
        for i, column in enumerate(grouped.columns)
        if i >= len(key_indices)
    )
    return Plan(columns, plan.Project(tuple(fields), grouped))
