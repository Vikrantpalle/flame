---
name: write-sql
description: Write, revise or optimize SQL for Flame models and queries using the project catalog, SQL specifications and user-provided context.
---

# Write SQL for Flame

Implement the behavior defined by the spec using the project's catalog. Follow the user's scope, priorities, SQL style and project conventions.

**Treat specifications and the catalog as read-only unless the user explicitly authorizes changes to them.** This includes intermediate spec files and catalog fragments. A request to implement, optimize or fix SQL does not grant that permission. Apply any explicit exception only within the scope the user gives.

If you find a suspected error, conflict or material ambiguity, raise it with the user. Point to the affected definition or declaration, explain the impact with a concrete example and ask for a decision. Never silently change an input or work around it by changing the intended result. Pause only the affected work until the user resolves the issue.

See the [Flame overview](../references/flame-overview.md) for how SQL fits into the pipeline. A model supplies reusable data to downstream computations. A query serves a caller and may take parameters.

## Establish what to implement

Before writing or changing SQL, identify the target by its schema-qualified name and read the following inputs together.

- **Project catalog.** Always use the [merged catalog](../references/catalog.md). Trace the target and its inputs through the relevant declarations. Check physical names, keys, types, nullability, parameter order, output columns and source change contracts. Use `flame catalog` to inspect the merged interface.
- **Specifications.** Read the target's [SQL spec](../references/spec.md) in `specs/` and any upstream spec files it references. If the target has no spec, flag that gap and confirm the intended behavior with the user unless they have already directed you to proceed without one.
- **User context.** Use any requirements, examples, constraints or performance goals the user provides or points to, in whatever form they choose. Apply those priorities when choosing between valid implementations.

Identify what one output row represents, which inputs qualify, how often a row can occur and what order callers can rely on.

## Meet Flame's requirements

- Follow the project's [discovery and header rules](../references/project-structure.md#sql-headers). Flame uses the YAML `model:` header to connect the file to its target.
- Match parameter order and output names, positions, types and nullability for pinned `models` and `queries` in `catalog.yaml`. Intermediate models do not need `catalog.yaml` entries — set `materialized` in their SQL header and Bright infers their schemas.

Flame currently supports only PostgreSQL, and Bright translates a [subset of PostgreSQL](../references/postgresql.md). Check that reference for dialect-specific syntax and constraints.

## Declare full and incremental SQL

Every `.sql` file in `queries/` starts with a YAML block comment (`/* --- ... --- */`). For example, a materialized model's full query:

```sql
/* ---
model: analytics.player_match_totals
materialized: incremental
--- */
SELECT match_id, player_id, SUM(amount) AS total
FROM raw.events
GROUP BY match_id, player_id
```

- Omit `materialized` for a `query` endpoint (which must have a `catalog.yaml` `queries` entry).
- Set `materialized: table`, `view`, or `incremental` for models.
- A model with `materialized: incremental` requires both a full SQL file and a separate incremental refresh SQL file with the same `model:`. Views and queries allow only the full file.
- Optionally declare `indexes:` on the full SQL file of a `table` or `incremental` model as a list of unnamed PostgreSQL `CREATE INDEX ON schema.model ...` statements (non-unique, non-concurrent, no `TABLESPACE` or `ON ONLY`). Flame assigns managed `flame_idx_*` names automatically, creates missing indexes on both full and incremental runs, and drops removed/edited `flame_idx_*` indexes on full runs.

The incremental refresh file returns the rows to add or replace and sets `incremental:` (and optionally `produces_change:`) in its YAML header:

```sql
/* ---
model: analytics.player_match_totals
incremental:
  strategy: merge
  keys: [match_id, player_id]
produces_change: {scoped: [match_id]}
--- */
```

Choose a strategy based on how the result can change under the declared [change contracts](../references/catalog.md#change-contracts).

| Strategy | How the table changes | Example |
| --- | --- | --- |
| `append` | Adds new rows and keeps all existing rows. Omit `keys`. | Record new events. |
| `merge` | Updates matching rows and inserts new ones. Fails if multiple incoming rows match the same existing row. | Update one player's total for a match. |
| `delete+insert` | Removes matching rows and inserts the complete replacement set. | Recompute all player totals for an affected match. |

## Structure the computation

Keep simple transformations direct. Name intermediate steps where they clarify a business rule, change what a row represents or isolate repeated work. Choose names that tell the reader what the rows mean. Explain surprising decisions near the relevant step. Consider a shared intermediate model when several consumers need the same result and the reuse justifies its maintenance cost.

- **Population.** Separate who qualifies from what contributes to a measure. If every available match needs a first-period event count, a match with no such events still needs a row.
- **Multiplicity.** Check how many records can match on each side using the declared keys. Combining three purchases and two visits by customer produces six pairs. For independent totals, aggregating each input by customer first can preserve both measures and reduce work.
- **Missing values.** Distinguish an empty group, a known zero and an unknown measurement. Check how each should affect totals and downstream calculations.
- **Ordering.** Treat calculation order and presentation order separately. A running total may accumulate within each team while the caller expects one chronological sequence across all teams. Check what happens at ties and cutoffs.
- **Incremental updates.** Trace a correction, a moved key or a disappearing group when allowed. If the last event moves to another match, both matches' counts may need to change. Compare the updated state with a full computation on the same resulting inputs.

## Optimize for the workload

Keep the agreed result and assumptions fixed. Use the user's metric and benchmark when supplied. Otherwise choose representative inputs and establish a baseline. For a query, consider common parameter values and unusually large selections. For a maintained model, account for the number of rows changed, update frequency and work shifted to other parts of the pipeline.

Use available execution plans or profiles to locate the expensive step. Look for repeated reads, expanding intermediate results, unnecessary data movement, missing table indexes (`indexes:` on `table` or `incremental` models) and sorting. Test a change that addresses the observed cost. For example, reducing data before combining inputs can help, but removing earlier events may change a running total. When adding or editing indexes, account for both read speedup and write overhead on `DELETE+INSERT`/`MERGE` runs, and validate them against PostgreSQL at runtime.

Compare candidates on the same data, parameters and settings. Repeat measurements under comparable conditions. Report the baseline, measured change and relevant tradeoffs. If execution is unavailable, describe the expected effect as a hypothesis.

## Check the implementation

- Use the [Flame CLI](../references/cli.md) (`flame bright`, `flame check`, `flame build`) to check translation, schema alignment and project integration.
- If translation fails, [inspect the installed Flame version](../references/flame-overview.md#resolve-framework-questions) and look for a supported equivalent. Flag unresolved semantic differences.
- Where execution is in scope, compare results with the spec SQL or a trusted baseline. For unordered results, check how often each row occurs. For ordered results, also check the required sequence and permitted ties.

Report translation, execution, measured performance and verification status separately as relevant. A successful `flame check` can still report missing proofs.
