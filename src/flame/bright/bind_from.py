"""Resolve SQL FROM sources and bind JOIN predicates, null padding, and USING columns."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import replace

from pglast import ast, enums

from flame.catalog import BOOL, CatalogError, Column, ColumnType, SqlType

from . import block
from .bind_expr import (
    PLAIN,
    bind_expression,
    bool_binary,
    coerce,
    common_dtype,
    equal_values,
    expect,
)
from .collect import strip_inline
from .errors import reject
from .expressions import Binary, Literal, Operator
from .resolve import (
    BindingContext,
    ColumnScope,
    ColumnSource,
    CteEnv,
    resolve_column,
)


def bind_from(
    node: ast.Node,
    context: BindingContext,
    cte_env: CteEnv,
    bind_select: Callable[[ast.Node], block.Query],
) -> tuple[block.FromItem, tuple[ColumnSource, ...]]:
    if isinstance(node, ast.RangeVar):
        if node.catalogname:
            reject("unsupported table qualification", node)
        qualifier = (node.relname,)
        source_id = context.next_id()
        item: block.FromItem
        if node.schemaname:
            qualifier = (node.schemaname, node.relname)
            target = context.previous
            if target is not None and qualifier == (target.schema, target.name):
                columns = target.columns
                item = block.PreviousRef(columns, source_id)
            else:
                try:
                    relation = context.catalog.resolve_relation(*qualifier)
                except CatalogError as error:
                    reject(str(error), node)
                columns = relation.columns
                item = block.RelationRef(relation, source_id)
                if context.sql_bindings is not None and relation.role != "source":
                    context.sql_bindings.relations.append((node, relation))
        else:
            cte = cte_env.lookup(node.relname)
            if cte is None:
                reject(
                    f"unknown CTE {node.relname!r}. Qualify catalog relations by schema.",
                    node,
                )
            columns = cte.query.columns
            item = block.CteRef(cte.cte_id, columns, source_id)
        if node.alias:
            if node.alias.colnames:
                reject("FROM column alias lists are unsupported", node)
            qualifier = (node.alias.aliasname,)
        source = ColumnSource(source_id, qualifier, columns)
        if context.sql_bindings is not None:
            context.range_vars[source_id] = node
        return item, (source,)

    if isinstance(node, ast.RangeSubselect):
        if node.lateral:
            reject("LATERAL is unsupported", node)
        if not node.alias or node.alias.colnames:
            reject(
                "FROM subquery requires a relation alias without a column list", node
            )
        body = bind_select(node.subquery)
        source_id = context.next_id()
        source = ColumnSource(source_id, (node.alias.aliasname,), body.columns)
        return block.Derived(body, source_id), (source,)

    if isinstance(node, ast.JoinExpr):
        return bind_join(node, context, cte_env, bind_select)
    reject(f"unsupported FROM item ({type(node).__name__})", node)


def bind_join(
    node: ast.JoinExpr,
    context: BindingContext,
    cte_env: CteEnv,
    bind_select: Callable[[ast.Node], block.Query],
) -> tuple[block.FromItem, tuple[ColumnSource, ...]]:
    kinds = {
        enums.JoinType.JOIN_INNER: "inner",
        enums.JoinType.JOIN_LEFT: "left",
        enums.JoinType.JOIN_RIGHT: "right",
        enums.JoinType.JOIN_FULL: "full",
    }
    kind = kinds.get(node.jointype)
    if kind is None or node.isNatural or node.join_using_alias or node.alias:
        reject("unsupported JOIN form. Use JOIN with ON or USING, or CROSS JOIN.", node)

    left_item, left_sources = bind_from(node.larg, context, cte_env, bind_select)
    right_item, right_sources = bind_from(node.rarg, context, cte_env, bind_select)
    sources = left_sources + right_sources

    seen: dict[str, set[str | None]] = {}
    for source in sources:
        if not source.qualifier:
            continue
        name = source.qualifier[-1]
        schema = source.qualifier[0] if len(source.qualifier) == 2 else None
        schemas = seen.setdefault(name, set())
        if schema in schemas or (schemas and (schema is None or None in schemas)):
            reject(f"duplicate relation qualifier {name!r}", node.quals or node)
        schemas.add(schema)

    join_scope = ColumnScope(sources, context, cte_env, bind_select)
    predicate = (
        strip_inline(
            expect(
                bind_expression(node.quals, join_scope, PLAIN),
                SqlType.BOOL,
                node.quals,
            )
        )
        if node.quals is not None
        else Literal(BOOL, True)
    )
    using = tuple(field.sval for field in node.usingClause or ())
    if len(set(using)) != len(using):
        reject("duplicate column in USING", node)

    pairs: list[tuple[block.Col, block.Col]] = []
    left_scope = ColumnScope(left_sources, context, cte_env, bind_select)
    right_scope = ColumnScope(right_sources, context, cte_env, bind_select)
    for name in using:
        reference = ast.ColumnRef(fields=(ast.String(sval=name),))
        a = resolve_column(reference, left_scope, record=False).col
        b = resolve_column(reference, right_scope, record=False).col
        condition = equal_values(a, b, node)
        predicate = (
            bool_binary(Operator.AND, predicate, condition) if pairs else condition
        )
        pairs.append((a, b))

    # The predicate sees original types. The output pads unmatched rows with NULLs.
    left_output = (
        nullable_sources(left_sources) if kind in ("right", "full") else left_sources
    )
    right_output = (
        nullable_sources(right_sources) if kind in ("left", "full") else right_sources
    )
    joined_sources = left_output + right_output
    joined_item = block.Join(kind, left_item, right_item, predicate)  # type: ignore[arg-type]
    if pairs:
        return project_using(joined_item, joined_sources, node, kind, using, pairs, context)
    return joined_item, joined_sources


def project_using(
    joined_item: block.FromItem,
    joined_sources: tuple[ColumnSource, ...],
    node: ast.JoinExpr,
    kind: str,
    using: tuple[str, ...],
    pairs: list[tuple[block.Col, block.Col]],
    context: BindingContext,
) -> tuple[block.FromItem, tuple[ColumnSource, ...]]:
    cols = {
        (col.source_id, col.index): col
        for source in joined_sources
        for col in source.cols
    }
    visible: list[tuple[Column, block.BlockExpr]] = []
    for name, (left, right) in zip(using, pairs):
        a = cols[left.source_id, left.index]
        b = cols[right.source_id, right.index]
        dtype = common_dtype((a.type.dtype, b.type.dtype), node)
        a_expr = coerce(a, ColumnType(dtype, a.type.nullable))
        b_expr = coerce(b, ColumnType(dtype, b.type.nullable))
        value = (
            Binary(b_expr.type, Operator.COALESCE, a_expr, b_expr)
            if kind == "full"
            else (b_expr if kind == "right" else a_expr)
        )
        visible.append((Column(name, value.type), value))

    merged = {(col.source_id, col.index) for pair in pairs for col in pair}
    qualified: list[ColumnSource] = []
    qualified_fields: list[block.BlockExpr] = []
    for source in joined_sources:
        source_cols = source.cols
        if source.visible:
            visible.extend(
                (col, ref)
                for col, ref in zip(source.columns, source_cols)
                if (ref.source_id, ref.index) not in merged
            )
        if source.qualifier:
            qualified.append(replace(source, visible=False))
            qualified_fields.extend(source_cols)

    merged_source = ColumnSource(
        context.next_id(), (), tuple(col for col, _ in visible)
    )
    out_sources = (merged_source, *qualified)
    fields = (*(expr for _, expr in visible), *qualified_fields)
    columns = tuple(col for source in out_sources for col in source.columns)

    offsets: list[tuple[int, int]] = []
    pos = 0
    for source in out_sources:
        offsets.append((source.source_id, pos))
        pos += len(source.columns)

    return block.FromProject(fields, columns, joined_item, tuple(offsets)), out_sources


def nullable_sources(
    sources: tuple[ColumnSource, ...],
) -> tuple[ColumnSource, ...]:
    return tuple(
        replace(
            source,
            columns=tuple(
                Column(column.name, replace(column.type, nullable=True))
                for column in source.columns
            ),
        )
        for source in sources
    )
