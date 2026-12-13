# Flame

Flame is a verification toolchain for PostgreSQL queries. It translates SQL
`SELECT` statements into typed Lean query plans and checks them, by proof,
against specifications written in Lean.

## What it does

```mermaid
flowchart LR
    SQL["SQL queries"] --> T["Translate<br/>(Bright)"]
    CAT["Catalog"] --> L["Lean catalog"]
    T --> G["Lean query plans<br/>and goals"]
    SPEC["Lean specs"] --> V
    PROOF["Lean proofs"] --> V
    G --> V{"Verify<br/>(Lake)"}
    L --> V
    V --> LOCK["flame.lock"]
    V --> X["Verified SQL<br/>export"]
```

- Translates PostgreSQL `SELECT` statements into typed Lean query plans.
- Generates a Lean module from your table catalog for specs and proofs to use.
- Checks that each spec compiles and each proof shows its query meets the spec.
- Records the results in `flame.lock`.
- Exports verified SQL as `view`, `table`, or `incremental` scripts.
- Snapshots the trusted inputs so later changes to them can be detected.

## Project structure

A project is a directory with a `flame.toml` that is also a Lean project
depending on Flame's Lean core (`FlameCore`).

```text
flame.toml        project settings
flame.lock        verification results (generated)
catalog.yaml      source tables and model outputs
queries/          SQL, one SELECT per file
specs/            Lean specs, one per model
proofs/           Lean proofs, one per model
.flame/           generated Lean modules (not committed)
```

Directory names are configurable. Every SQL, spec, and proof file starts with
the model it belongs to:

```text
-- model: analytics.paid_orders
```

The Lean project needs a library for specs and proofs, and one that exposes the
generated modules under `.flame/` (`Catalog`, `Queries`, `Goals`).

## How to use it

1. **Describe your tables** in `catalog.yaml`. `sources` are physical tables;
   `models` and `queries` declare the output columns of each query.

   ```yaml
   sources:
     - name: sales
       tables:
         - name: orders
           columns:
             - {name: id, data_type: int4, nullable: false}
             - {name: customer_id, data_type: int4, nullable: true}
   models:
     - name: paid_orders
       schema: analytics
       columns:
         - {name: id, data_type: int4, nullable: false}
   ```

2. **Write the query** in `queries/`, beginning with its `-- model:` line.
   Incremental models add a `-- incremental:` header.
3. **Run `flame check`.** This validates the project and generates the Lean
   catalog, query plans, and proof goals under `.flame/`.
4. **Write the spec** in Lean with `FlameCore.Spec`. Define
   `Specs.<Schema>.<Model>.spec`, a `ResultSpec` over the generated catalog and
   the model's output schema.
5. **Write the proof** in Lean against the generated goal, using
   `FlameCore.Proof` (and `FlameCore.Incremental` for incremental models).
6. **Run `flame build`** to compile specs, check proofs, and write `flame.lock`.
7. **Run `flame export`** and deploy the SQL it writes.

See the [Lean core](lean/README.md) for the semantic model and the spec and
proof libraries.

## Configuration

`flame.toml` needs only a name. Everything else has a default.

```toml
name = "warehouse"
artifact-path = ".flame"   # generated modules
export-path = "export"     # exported SQL

[paths]       # directories, files, or globs
queries = ["queries"]
specs = ["specs"]
proofs = ["proofs"]
exclude = []

[boundary]
sources = true             # verify source tables against --boundary flame.lock
models = []                # limit boundary check to these models (default: all specced)

[verify]
models = []                # limit verification to these models
lake = "lake"              # Lake executable
```

## Commands

Run commands anywhere inside a project, or pass `--project-dir`. Most accept
`SCHEMA.NAME` arguments to select models.

| Command | Description |
| --- | --- |
| `flame check` | Validate the project, generate Lean, and check specs and existing proofs. |
| `flame build` | Like `check`, but requires verified proofs. Writes `flame.lock`. |
| `flame status` | Report each model as `skipped`, `missing`, `verified`, or `invalid`. |
| `flame export` | Write verified SQL to the export directory. |
| `flame catalog` | Print the generated Lean catalog module. |
| `flame bright` | Translate SQL files to Lean directly. |

`check` and `build` accept `--boundary FILE` to confirm the project still
matches a baseline `flame.lock`.
