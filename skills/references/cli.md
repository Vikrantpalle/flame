# Using the Flame CLI

Use the [component map](flame-overview.md#identify-the-components) to locate the inputs and outputs involved in the user's goal.

For SQL compatibility questions, see the [PostgreSQL quick reference](postgresql.md).

## Choose a CLI operation

Use the project's existing environment or wrapper. Confirm available options with `flame --help` and `flame COMMAND --help`. The examples assume the project root. From elsewhere, pass `--project-dir PATH` after the command and resolve input and output arguments from the invocation directory.

| Goal | Example | Interpretation |
| --- | --- | --- |
| Inspect the merged interface | `flame catalog` | Prints generated Lean without requiring SQL. Use `-o .flame/Catalog.lean` to write it when needed. |
| Understand a single `SELECT` | `flame bright queries/events.sql` | Translates the specified files using the catalog. A matching YAML `model:` header supplies declared parameters. Does not check proofs. |
| Check project integration | `flame check analytics.match_events` | Binds SQL and specs, generates `.flame/` Lean modules, compiles them and audits existing proofs. Missing proofs are reported without failing build packaging. |
| Verify and build package | `flame build analytics.match_events` | Verifies required proofs in the selected dependency closure and writes `target/<project>.flm`. Confirm the target itself is `verified`. |
| Compare workspace vs package | `flame status` | Compares current workspace files and schemas against the built `.flm` package without rebuilding. |
| Execute packaged SQL | `flame run` | Inspects or executes a built `.flm` package against PostgreSQL (requires `flame[runtime]`). |

**With SQL present**, Flame resolves references in topological order, infers intermediate schemas and checks pinned catalog contracts. Bright translates bound queries and specs, then Flame emits Lean modules under `.flame/` (`Catalog`, `Queries`, `Specs`, `Goals`). Lake builds relevant modules and Flame audits proofs. A standalone `lake build` is useful for iterating on proof modules, but does not perform the Flame proof audit.

**Scope and side effects.** For `check` and `build`, explicit `SCHEMA.NAME` arguments take precedence over `[verify].models`, otherwise Flame uses all targets. Selection narrows proof work, while discovery and SQL binding cover the project. `flame check` and `flame build` regenerate artifacts under `.flame/` (`artifact-path`), and `flame build` writes `<target-dir>/<project>.flm`.

## Interpret the evidence

- `verified` means the proof audit succeeded and upstream statuses were accepted for this run.
- `skipped` means no proof goal was generated (for example, a model without a spec and without incremental/change goals).
- `missing` on a required target means a proof file is absent.
- `invalid` can indicate a compilation or audit error, or an unverified dependency. Inspect the diagnostic and follow the upstream chain before editing.

When investigating a mismatch, compare the requested behavior, spec SQL, translated plan and implementation SQL at the relevant boundary. Preserve the distinction between an inaccurate spec, an incorrect implementation and an incomplete proof. See the [verification boundary](flame-overview.md) for what the formal claim covers.
