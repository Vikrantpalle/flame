# How Flame finds and builds project files

## Project boundaries and discovery

Without an explicit project directory, Flame searches from the working directory up to the nearest `flame.toml`. With `--project-dir`, the supplied directory itself must contain that file. A nested Flame project has its own discovery scope. Check the invocation used by the project or CI when reproducing a missing file.

| Mechanism | What determines it |
| --- | --- |
| Catalog | By default, Flame merges `catalog.yaml` files recursively. Explicit `[paths].catalogs` selects fragments or patterns instead. A fragment's directory does not set its SQL schema. |
| SQL and proof entry points | `[paths].queries`, `specs` and `proofs` default to directories of those names. Directories recurse. File paths and globs select project-relative matches. Queries and specs use `.sql`; proofs use `.lean`. |
| Exclusions | `[paths].exclude` removes matching paths. Flame also skips nested projects, the artifact and target directories, `.git`, `.lake`, `.venv` and `__pycache__`. |
| SQL identity & metadata | Every `.sql` file starts with a YAML block comment (`/* --- ... --- */`) containing `model: schema.name` and optional `materialized`, `indexes`, `incremental` or `produces_change`. |
| Proof identity | Every discovered Lean proof file starts with `-- model: schema.name` as its first nonblank line. |
| Lean imports | Flame derives the proof module name from its project-relative Lean path. Lake needs to resolve that import. The generated declaration namespace follows the model identity. |
| Generated & built state | `artifact-path` defaults to `.flame` (generated `Catalog`, `Queries`, `Specs`, `Goals`). `target-dir` defaults to `target` (built `<project>.flm` package). |

A Lean helper can compile in Lake yet fail Flame discovery if it matches `[paths].proofs` without a `-- model:` header. Keep shared Lean helpers outside `[paths].proofs` (or exclude them via `[paths].exclude`).

## SQL headers

Every `.sql` file in `queries/` or `specs/` begins with a YAML block comment:

```sql
/* ---
model: analytics.match_events
--- */
SELECT event_id
FROM raw.events
WHERE match_id = $1
```

| Field | Applies to | Meaning |
| --- | --- | --- |
| `model` | All `.sql` files | Required `schema.name` target identifier. |
| `materialized` | Full SQL files | `table`, `view`, or `incremental`. Omit for a `query` endpoint (which requires a `catalog.yaml` `queries` entry). Intermediate models set `materialized` and need no `catalog.yaml` entry. |
| `indexes` | Full SQL files (`table` / `incremental`) | Optional list of unnamed PostgreSQL `CREATE INDEX ON schema.name ...` statements. Rejects `UNIQUE`, `CONCURRENTLY`, explicit index names, `TABLESPACE`, `ON ONLY`, and non-target tables. Flame assigns `flame_idx_<hash>` names and `IF NOT EXISTS`. |
| `incremental` | Incremental refresh SQL files | `{ strategy: append | merge | delete+insert, keys: [...] }`. Omit `keys` for `append`; list output key columns for `merge` and `delete+insert`. |
| `produces_change` | Incremental refresh SQL files | Optional output [change contract](catalog.md#change-contracts) (`arbitrary`, `append_only`, `{watermark: col}`, `{scoped: [col, ...]}`). |

Full SQL and incremental refresh SQL are separate `.sql` files with the same `model:`. For example, the incremental refresh file for `analytics.event_counts`:

```sql
/* ---
model: analytics.event_counts
incremental:
  strategy: delete+insert
  keys: [match_id]
produces_change: {scoped: [match_id]}
--- */
```

| Strategy | Keys | Effect |
| --- | --- | --- |
| `append` | Omit `keys` | Add the batch to existing rows. |
| `merge` | Nonempty list of distinct output columns | Replace matching rows and insert unmatched rows. Multiple updates to one target row are an error. |
| `delete+insert` | Same key rules as `merge` | Remove old rows matching batch keys, then insert the whole batch. |

A model with `materialized: incremental` requires both a full SQL file and an incremental SQL file. Views and queries allow only the full file. Spec files do not use `incremental` or `produces_change`.

## Layout example

A minimal project contains `flame.toml`, `catalog.yaml`, `lean-toolchain`, `lakefile.toml`, `queries/`, `specs/` and `proofs/`.

Example `flame.toml`:

```toml
name = "match_events"

[paths]
queries = ["queries"]
specs = ["specs"]
proofs = ["proofs"]
```

Example `lakefile.toml` for a sibling Flame checkout:

```toml
name = "match_events"

[[require]]
name = "flame"
path = "../flame"

[[lean_lib]]
name = "MatchEvents"
roots = ["proofs"]
globs = ["proofs.+"]

[[lean_lib]]
name = "Generated"
srcDir = ".flame"
roots = ["Catalog", "Queries", "Specs", "Goals"]
globs = ["Catalog", "Queries.+", "Specs.+", "Goals.+"]
```

## Validation by change

- **Catalog.** Run `flame catalog` to inspect the merged Lean interface without requiring SQL. Repair source declarations in `catalog.yaml` rather than editing generated Lean.
- **SQL & specs.** Run `flame bright path/to/file.sql` to check a single file's translation, or `flame check` to bind all queries and specs, validate schemas and source-only spec reads, generate `.flame/`, and audit existing proofs.
- **Build & status.** Run `flame build` to verify required proofs and write `target/<project>.flm`. Run `flame status` to compare the current workspace against the built `.flm` package.
