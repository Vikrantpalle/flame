"""Parse PostgreSQL, bind SQL semantics, lower to Flame, and emit Lean."""

from flame.catalog import Catalog

from .bind import bind_query
from .block import Query, Relation, relation_inputs, source_inputs
from .emit import emit_lean as _emit_lean
from .errors import TranslationError
from .lower import lower_query
from .parse import ParsedQuery, parse_sql_file, parse_sql_text
from .plan import LoweredQuery


def relations_from_catalog(catalog: Catalog) -> dict[tuple[str, str], Relation]:
    """Build Bright's relation map from all SQL-readable entries in a Catalog."""
    return {
        entry.key: Relation(
            entry.schema,
            entry.name,
            entry.columns,
            is_source=entry.role == "source",
        )
        for entry in catalog.entries
        if not entry.is_query
    }


def emit_lean(
    tree: Query | LoweredQuery,
    catalog: Catalog,
    *,
    namespace: str = "GeneratedSQL",
    catalog_module: str | None = "Catalog",
    model_inputs: dict[tuple[str, str], tuple[str, str]] | None = None,
    params_type_name: str | None = None,
    previous_schema: str | None = None,
) -> str:
    """Emit Lean, accepting an already-lowered plan or a bound query."""
    if isinstance(tree, Query):
        tree = lower_query(tree)
    return _emit_lean(
        tree,
        catalog,
        namespace=namespace,
        catalog_module=catalog_module,
        model_inputs=model_inputs,
        params_type_name=params_type_name,
        previous_schema=previous_schema,
    )


__all__ = [
    "LoweredQuery",
    "ParsedQuery",
    "Query",
    "Relation",
    "TranslationError",
    "bind_query",
    "emit_lean",
    "lower_query",
    "parse_sql_file",
    "parse_sql_text",
    "relation_inputs",
    "relations_from_catalog",
    "source_inputs",
]
