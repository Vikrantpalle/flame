# Flame catalog

By default, Flame discovers and merges files named `catalog.yaml` under the project root. Set `[paths].catalogs` in `flame.toml` to select other files or patterns. Each fragment has one or more of `sources`, `models` and `queries`. The merged project needs at least one physical source. Keep discovery paths in `flame.toml`. See [project structure](project-structure.md) for validation and SQL headers.

## Example

Suppose the source holds uniquely identified events within each match. A caller wants the event IDs for one match, one row per event, in any order. The caller supplies a non-null match ID.

```yaml
sources:
  - name: raw
    tables:
      - name: events
        primary_key: [match_id, event_id]
        columns:
          - {name: match_id, data_type: int8, nullable: false}
          - {name: event_id, data_type: text, nullable: false}
queries:
  - schema: analytics
    name: match_events
    parameters:
      - {name: match_id, data_type: int8, nullable: false}
    columns:
      - {name: event_id, data_type: text, nullable: false}
```

## Declaration rules

Every source table, pinned model and query needs `name` and `columns`. Every column and parameter needs a distinct `name` within its list, a `data_type` and explicit boolean `nullable`. The supported types are `int4`, `int8`, `numeric`, `text`, `bool`, `date`, `timestamp` and `timestamptz`. Preserve precision and time-zone semantics. If the source type lacks a faithful mapping, resolve the representation with the user. Do not infer non-nullability or uniqueness from a sample.

| Section | Fields and meaning |
| --- | --- |
| `sources` | Each source has a logical `name`, optional physical `schema` (defaults to its name) and a nonempty `tables` list. |
| Source table | Optional `identifier` overrides the physical table name. Optional `primary_key: [a, b]` specifies a composite key. `unique: [[a], [b, c]]` specifies two distinct constraints. `change` describes allowed updates. |
| `queries` | Query endpoints take optional `parameters` in SQL placeholder order, starting at `$1`. Omit them for a parameterless query. Every query SQL file requires a matching `queries` entry and a spec in `specs/`. |
| `models` | Pinned reusable, parameterless relations whose output schema is fixed in the catalog. Every `models` entry requires a spec in `specs/`. Intermediate models do not need `catalog.yaml` entries or specs — declare `materialized: table | view | incremental` in their SQL header and Bright infers their schemas. |

Both `queries` and `models` default to schema `public`. Output labels, order, types and nullability define the interface. Ensure physical names, logical source identifiers and generated Lean namespaces do not collide across fragments. Keys must reference distinct declared columns. Treat constraints as proof assumptions. Only declare those supported by the source contract.

`materialized` and `produces_change` are **not** declared in `catalog.yaml` — they belong exclusively in the model's SQL header.

## Change contracts

Use these forms for source `change` (in `catalog.yaml`) or model `produces_change` (in the SQL YAML header). A source constraint is assumed. A nontrivial model guarantee requires a proof (`ProducesChangeGoal`). Avoid choosing either based solely on the desired incremental strategy.

| YAML value | Meaning |
| --- | --- |
| `arbitrary` | No restriction on updates. Omitting a declaration supplies no extra guarantee. |
| `append_only` | Existing rows remain with their multiplicities. New rows may be added. |
| `{watermark: event_index}` | Append only. Each added value must be present and strictly above every previous non-null value. Allowed types are `int4`, `int8`, `date`, `timestamp` and `timestamptz`. |
| `{scoped: [match_id]}` | Only changed keys may differ. Rows outside the changed scope and rows with absent keys are preserved as a bag. |

For example, a reusable table updated incrementally by match declares its change guarantee on its incremental refresh SQL file (not `catalog.yaml`):

```sql
/* ---
model: analytics.event_counts
incremental:
  strategy: delete+insert
  keys: [match_id]
produces_change: {scoped: [match_id]}
--- */
SELECT match_id, COUNT(*) AS event_count
FROM raw.events
GROUP BY match_id
```

For version-specific behavior, inspect `src/flame/catalog.py`, `src/flame/catalog_emit.py` and `lean/FlameCore/Incremental.lean` in the [matching installation](flame-overview.md#resolve-framework-questions).
