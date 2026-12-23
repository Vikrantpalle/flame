# Flame

Flame is a verification toolchain for SQL queries. It translates SQL
`SELECT` statements into typed Lean query plans and checks them, by proof,
against SQL specifications written over physical source tables.

## What it does

```mermaid
flowchart LR
    SQL["Implementation SQL"] --> T["Translate<br/>(Bright)"]
    SPEC["Spec SQL (over sources)"] --> T
    CAT["Catalog"] --> L["Lean catalog"]
    T --> G["Lean plans, specs,<br/>and goals"]
    PROOF["Lean proofs"] --> V
    G --> V{"Verify<br/>(Lake)"}
    L --> V
    V --> PKG["Verified .flm<br/>package"]
```

- Translates SQL queries (both implementations and specs)
  into typed Lean query plans.
- Generates a Lean module from your table catalog for queries, specs, and proofs.
- Checks that each proof shows its query refines its spec (`QueryResult.RefinesUnder`).
- Packages verified SQL (`view`, `table`, `incremental`, or `query`) into a
  self-contained `.flm` archive with provenance hashes.

## Project structure

A project is a directory with a `flame.toml` that is also a Lean project
depending on Flame's Lean core (`FlameCore`).

```text
flame.toml        project settings
catalog.yaml      source tables and pinned model/query contracts
queries/          implementation SQL, one SELECT per file
specs/            SQL specs over sources (mirror DAG)
proofs/           Lean proofs, one per verified model
.flame/           generated Lean modules (not committed)
target/           built .flm packages (not committed)
```

Directory names are configurable. Every `.sql` file starts with a YAML block
comment identifying its model (and optional `materialized`, `incremental`, or
`produces_change` settings):

```sql
/* ---
model: analytics.paid_orders
--- */
```

Lean proof files start with a single-line comment:

```lean
-- model: analytics.paid_orders
```

The Lean project needs a library for proofs, and one that exposes the generated
modules under `.flame/` (`Catalog`, `Queries`, `Specs`, `Goals`).

## How to use it

1. **Describe your boundary** in `catalog.yaml`. `sources` are physical tables;
   `models` and `queries` pin the output schemas (and parameters) of target
   artifacts. Intermediate models do not need `catalog.yaml` entries — declare
   `materialized: table | view | incremental` in their SQL header and Bright
   infers their schemas.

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

2. **Write the spec** in `specs/` as SQL over `sources`
   (and optionally intermediate spec files in `specs/`).
3. **Write the implementation** in `queries/`, starting with its `/* --- ... --- */`
   YAML header. Incremental refresh files add `incremental: { strategy, keys }`.
4. **Run `flame check`.** This validates the project and generates the Lean
   catalog, query plans, specs, and proof goals under `.flame/`.
5. **Write the proof** in `proofs/` against `Goals.<Schema>.<Model>.Goal`, using
   `FlameCore.Proof` / `FlameStd.Proof` (and `FlameCore.Incremental` for
   incremental models).
6. **Run `flame build`** to verify proofs and write `target/<name>.flm`.
7. **Run `flame run`** to execute packaged SQL against PostgreSQL.

See the [Lean core](lean/README.md) for the semantic model and proof libraries.

## Configuration

`flame.toml` needs only a name. Everything else has a default.

```toml
name = "warehouse"
artifact-path = ".flame"   # generated Lean modules
target-dir = "target"      # built .flm packages

[paths]       # directories, files, or globs
queries = ["queries"]
specs = ["specs"]
proofs = ["proofs"]
exclude = []

[verify]
models = []                # limit verification to these models
lake = "lake"              # Lake executable
```

## Commands

Run commands anywhere inside a project, or pass `--project-dir`. Most accept
`SCHEMA.NAME` arguments to select models.

| Command | Description |
| --- | --- |
| `flame check` | Validate the project, generate Lean, and check existing proofs. |
| `flame build` | Verify proofs and build a `.flm` package in `target/`. |
| `flame status` | Compare the workspace against a built `.flm` package. |
| `flame run` | Inspect or execute a built `.flm` package against PostgreSQL. |
| `flame catalog` | Print the generated Lean catalog module. |
| `flame bright` | Translate SQL files to Lean directly. |
