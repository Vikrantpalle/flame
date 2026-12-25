# PostgreSQL quick reference

Flame currently supports PostgreSQL only. Bright accepts one supported `SELECT` statement per SQL file. The PostgreSQL parser recognizes more syntax than Bright can translate. This guide lists common cases, not every supported combination.

| Area | Supported examples | Common limits |
| --- | --- | --- |
| Inputs | Schema-qualified tables and models, aliases, derived tables, nonrecursive CTEs | Unqualified relation names refer to CTEs. No `WITH RECURSIVE`, `LATERAL` or correlated outer-column references. |
| Joins | `INNER`, `LEFT`, `RIGHT`, `FULL` with `ON` or `USING`, and `CROSS JOIN` | Use explicit joins. Comma joins and `NATURAL JOIN` are rejected. |
| Expressions | `CASE`, `COALESCE`, `NULLIF`, `IS NULL`, `IN` lists and subqueries, declared query parameters such as `$1` | Types and expression context matter. Wall-clock expressions such as `NOW()` and `CURRENT_DATE` are rejected. |
| Aggregation | `GROUP BY`, `HAVING`, `COUNT`, `SUM`, `AVG`, `MIN`, `MAX`, aggregate `FILTER` | Argument types vary by aggregate. Multiple arguments to `COUNT(DISTINCT ...)` are unsupported. |
| Windows | `ROW_NUMBER`, `RANK`, `DENSE_RANK` and supported aggregates with inline `OVER (...)` | Use the default `RANGE` frame. Named windows, explicit `ROWS` frames and distinct window aggregates are rejected. |
| Sets and ordering | `DISTINCT`, `UNION`, `INTERSECT`, `EXCEPT`, `ORDER BY`, nonnegative literal `LIMIT` and `OFFSET` | No `DISTINCT ON` or `FETCH WITH TIES`. Sort key types and collations are restricted. |
| Statements | Full and incremental computations each use a separate `SELECT` | No direct DDL, DML, `SELECT INTO` or row locking in input queries. |

See the [catalog](catalog.md#declaration-rules) for column types and the [project guide](project-structure.md#sql-headers) for YAML SQL headers.

## Check a specific query

With a catalog declaring `sales.orders(id int4, paid bool)`, Bright accepts this query.

```sql
SELECT id FROM sales.orders WHERE paid ORDER BY id LIMIT 5
```

PostgreSQL also accepts the following syntax, but Bright rejects `DISTINCT ON`.

```sql
SELECT DISTINCT ON (id) id FROM sales.orders
```

Run `flame bright path/to/query.sql` with the project's catalog to inspect a standalone translation. Use `flame check` for project integration, including linked models, specs and incremental SQL. Translation alone establishes neither correctness nor successful execution.

When a feature is rejected, preserve the intended semantics. For example, omitting an explicit `ROWS` frame can change a running total when sort keys tie. Check the effect before suggesting a rewrite.
