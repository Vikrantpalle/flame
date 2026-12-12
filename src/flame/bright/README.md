# Bright

Bright turns PostgreSQL `SELECT` queries into Lean code for the
[FlameCore](../../../lean/README.md) framework. The generated Lean can then be
checked against a specification written independently of the SQL.

## Pipeline

```mermaid
flowchart LR
    SQL["PostgreSQL SELECT"] --> Parse["Parse"]
    Parse --> Bind["Bind"]
    Bind --> Lower["Lower"]
    Lower --> Emit["Emit Lean"]
```

### Parse

Parses the SQL into an AST using `pglast`.

### Bind

Resolves the tables, columns, CTEs, and types in the AST against the catalog and
converts it into Bright's own typed AST.

### Lower

Converts Bright's AST into a tree format more closely aligned with how
FlameCore defines queries.

### Emit Lean

Renders the plan as Lean source code.

## Layout

- `parse.py` — SQL parsing and tracking of referenced tables.
- `block.py` — the fixed-shape query tree produced by binding.
- `resolve.py`, `bind.py`, `bind_*.py`, `collect.py` — name and type lookup for each part of a query.
- `expressions.py` — typed expressions, aggregates, and sort keys.
- `plan.py`, `lower.py` — the FlameCore plan and the step that builds it.
- `render_expr.py`, `render_plan.py`, `emit.py` — Lean code generation.
- `errors.py`, `__init__.py` — error reporting and the package's public API.
