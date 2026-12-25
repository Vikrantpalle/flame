# Flame and agent-managed databases

Flame is a framework and toolchain for building formally verified, agent-managed databases. Agents can design, maintain and optimize ETL pipelines and queries end to end. Formal specifications let users define what must remain true as agents change how data is transformed, updated and queried.

For example, an agent might switch from rebuilding a table to updating it incrementally to reduce processing time. The user still expects the same results. Flame can check a proof that the incremental strategy preserves the table's contract for every source change allowed by the declared assumptions. The agent can then measure whether the change actually saves time.

## SQL support

PostgreSQL is the only database Flame currently supports. Bright translates a [subset of PostgreSQL](postgresql.md) into typed Lean query plans. A statement can run successfully in PostgreSQL and still use behavior Flame cannot model. Check translation with `flame bright` or `flame check`.

## Identify the components

Follow a model or query by its schema-qualified name across the components that exist. The same name can appear in several files with different roles. A shared Lean helper may be relevant through an import even when it has no model header.

| Component | What to look for | What it tells you |
| --- | --- | --- |
| Project configuration | `flame.toml`, Lake configuration, toolchain and project commands | Which files are discovered, which Lean modules can be built, and what verification scope applies |
| Catalog | Merged `catalog.yaml` fragments and any configured alternatives | Physical source tables, keys, source change assumptions, and pinned model/query schemas and parameters |
| Implementation SQL | Full `SELECT`, optional incremental `SELECT`, YAML headers (`materialized`, `incremental`, `produces_change`) | How a result is computed, which dependencies supply it, and how a materialized result is updated |
| Specification SQL | `.sql` files in `specs/` over physical `sources` (and optional intermediate specs) | The intended result independent of implementation materializations |
| Generated Lean | `Catalog`, `Queries`, `Specs` and `Goals` under `.flame/` (or `artifact-path`) | The typed interface, Bright's translations and the obligations a proof must discharge |
| Implementation proofs | Lean proof modules in `proofs/` and shared lemmas | Evidence for refinement (`FullGoal`) and, where applicable, incremental preservation or output change guarantees |
| Build package | `<target-dir>/<project>.flm` | Packaged SQL, catalog metadata, provenance hashes and proof verification status |

For example, an API query may read an intermediate table. Check the query's parameter order and output contract, then trace the table's inputs and any upstream proof obligations. A missing upstream proof can explain why the query is invalid even if its own Lean module compiles. If the user only needs to understand a parameter, the catalog and consuming code may answer the question.

## How the pieces work together

A project can begin with an existing SQL implementation, a catalog or a requirement for a new model or query. The [catalog](catalog.md) defines physical `sources` and pins the output schemas (and parameters) of target `models` and `queries`. Intermediate models do not need `catalog.yaml` entries — declare `materialized` in their SQL header and Bright infers their schemas in topological order.

Once implementation SQL and spec SQL are available, Flame generates a Lean goal connecting them. An agent can change the implementation SQL and prove the new implementation against the same spec. Flame verifies the proofs and writes a `.flm` package that `flame run` can execute. See the [CLI guide](cli.md) for commands and their effects.

## Where a spec fits in Flame

A specification is a SQL query over physical `sources` (and optionally intermediate spec files) describing the intended result of a model or query. Sources and models are relations that SQL can read. A query is an endpoint with optional parameters.

Bright translates both implementation SQL and spec SQL into typed Lean `QueryResult` values. Lean checks the supplied proof against the generated `QueryResult.RefinesUnder` goal: for matching output labels and each admissible database and parameter choice, every result allowed by the implementation must be allowed by the spec. The converse is unnecessary — a deterministic implementation can refine a spec that permits several tie orders.

A downstream table read via `asRelation` preserves multiplicity (bag semantics) and forgets presentation order.

A passing sample query demonstrates one concrete case. A verified proof covers all admissible inputs in Flame's model. Catalog constraints restrict where a guarantee applies; they do not check the live database. Proofs concern the modeled results of successful execution — runtime errors and live database behavior need separate checks.

## Resolve framework questions

Use the sources backing the user's project to settle questions about Flame. Ask the human about business intent.

- Start with the project's existing environment and dependency declarations. For the CLI and Python generator, run `python -c "import flame, importlib.metadata as m; print(flame.__file__, m.version('flame'))"` with the project's Python. Inspect the package there. In an editable checkout this typically points into `src/flame/`. Check `cli.py` for commands, `catalog.py`/`catalog_emit.py` for interfaces, `translate.py` for binding/generation and `verify.py` for verification.
- For Lean, find the `flame` dependency in the project's Lake configuration and `lake-manifest.json`. Resolve a path dependency's `dir` relative to the Lake project, or inspect the resolved package under `.lake/packages/flame`. In a Flame checkout look under `lean/`. Python and Lean can come from different installations. Check pins and paths before relying on another checkout.
- Inspect the smallest relevant declaration and its callers. Compare with generated modules under `.flame/` for the actual project. If needed, use Lean's `#check` or `#print` in a scratch module importing the installed library. Keep the library and generated modules unchanged.
- If the necessary source is unavailable, ask for its location or permission to install the project's matching dependency. State which component is missing and what you need to confirm. Follow the project's setup and pin once authorized. Avoid guessing a package from its name or silently updating a dependency. Continue independent work and flag anything left unverified.

When the distinction matters, cite the declaration or source location that settled the question.
