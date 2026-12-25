# Writing SQL specifications for Flame

A spec defines which results a model or query may return for a given database and, when applicable, parameter values. In Flame, specs are SQL queries written over physical `sources` (and optionally intermediate spec files). Bright translates each spec into a typed Lean `QueryResult` under `.flame/Specs/`, and Flame generates a proof goal requiring the implementation query to refine the spec (`QueryResult.RefinesUnder`).

## What Flame requires

Consider the [catalog example](catalog.md#example). The query `analytics.match_events` takes one `match_id` (`$1`) and returns one `event_id` for each matching event.

### Map the file to its target

Put the spec in a `.sql` file matched by `[paths].specs` (default `specs/`). Start the file with a YAML block comment identifying the target:

```sql
/* ---
model: analytics.match_events
--- */
SELECT event_id
FROM raw.events
WHERE match_id = $1
```

Flame uses `model:` to associate the spec with its catalog declaration and implementation SQL independently of the filename. Each target can have at most one spec file.

### Rules for spec SQL

- **Required for catalog entries.** Every `models` and `queries` entry in `catalog.yaml` must have a matching spec in `specs/`. Undeclared intermediate models do not require specs.
- **Read only physical `sources` or upstream spec files.** Specs cannot read implementation models from `queries/`. This keeps the specification independent of how the warehouse is materialized or structured.
- **Intermediate spec models.** You can break complex specs into reusable `.sql` files in `specs/` by declaring `materialized: view` (or `table`) in their YAML header. Intermediate specs do not need `catalog.yaml` entries; Bright infers their schemas in topological order and links them via `asRelation`.
- **Match the pinned contract.** When a target is declared in `catalog.yaml` (`models` or `queries`), the spec's output column names, order, types and nullability must match the catalog declaration. Parameterized query specs use the same `$1`, `$2`, ... placeholders declared in `catalog.yaml`.
- **No incremental headers.** Specs define the full intended result, so they do not use `incremental:` or `produces_change:` headers.

## How Flame generates Lean from a spec

Running `flame check` binds both `queries/` and `specs/` through Bright and emits:

| Generated module | Role |
| --- | --- |
| `.flame/Catalog.lean` | Source tables, key/change assumptions and pinned model/query schemas and `Params`. |
| `.flame/Specs/<Schema>/<Name>.lean` | Translated spec `plan`, `query` (`QueryResult`), and `columnNames`. |
| `.flame/Queries/<Schema>/<Name>.lean` | Translated implementation `plan`, `query`, and `columnNames`. |
| `.flame/Goals/<Schema>/<Name>.lean` | Proof goal (`FullGoal` using `QueryResult.RefinesUnder`, plus `IncrementalGoal` / `ProducesChangeGoal` when applicable). |

## Ordering, ties and multiplicity

Because specs are translated by Bright into `FlameCore` `QueryResult` semantics:

- **Unordered specs** (no outer `ORDER BY`) constrain the exact multiset (bag) of rows and leave row order unconstrained.
- **Ordered specs** (outer `ORDER BY`) constrain order where sort keys differ and leave tie order unconstrained. Any deterministic tie-breaking order in the implementation refines the spec.
- **Intermediate spec reads** (`asRelation`) preserve duplicate counts and forget presentation order.

## Validate a spec

- Run `flame bright specs/match_events.sql` to inspect the standalone Lean translation of a single spec file (when it reads only `sources` or catalog-declared relations).
- Run `flame check` (or `flame check analytics.match_events`) once implementation SQL exists to verify discovery, schema alignment, source-only reads and Lean compilation of generated `Specs` and `Goals`.
- Where a live database or test fixture database is available, execute the spec SQL on small distinguishing inputs to confirm the behavior matches the user's intent.
