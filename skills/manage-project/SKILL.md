---
name: manage-project
description: Guide work in a Flame project, including catalog.yaml declarations, project configuration, CLI use, specification work and verification diagnostics.
---

# Work with a Flame project

Start with the user's goal and the decisions they have delegated. Follow their requested setup, otherwise extend the project's conventions. Where the layout is open, choose the simplest arrangement that fits the project's tools.

Use the [Flame overview and component map](../references/flame-overview.md) to identify the relevant inputs, dependencies and outputs. Inspect the project's configuration and commands before choosing paths. For unfamiliar behavior, [check the installed version](../references/flame-overview.md#resolve-framework-questions).

Flame currently supports only PostgreSQL, and Bright translates a [subset of its SQL dialect](../references/postgresql.md). When compatibility matters, check the actual SQL against the project's Flame version. Distinguish a translation limitation from an error in the user's SQL or spec.

## Maintain catalog.yaml

Locate the existing fragments before adding declarations. Flame merges `catalog.yaml` files recursively by default. Check `[paths].catalogs` and `[paths].exclude` in `flame.toml` for overrides. Follow the existing split across files.

Each fragment contains one or more of these top-level lists. The merged catalog needs at least one physical source.

| List | Required fields per entry | Options |
| --- | --- | --- |
| `sources` | Logical `name` and nonempty `tables` list. Each table has `name` and `columns`. | Source `schema` defaults to the source name. Tables can set `identifier`, `primary_key`, `unique` and `change`. |
| `models` | `name`, `columns` | `schema` defaults to `public`. Pins the output schema of a target model. Intermediate models do not need `catalog.yaml` entries. |
| `queries` | `name`, `columns` | `schema` defaults to `public`. Optional `parameters` follow SQL placeholder order starting at `$1`. Required for every query endpoint. |

`materialized` and `produces_change` belong in SQL YAML headers (`/* --- ... --- */`), not in `catalog.yaml`.

Each column and parameter requires `name`, `data_type` and boolean `nullable`, for example `{name: id, data_type: int8, nullable: false}`. Preserve output order. See the [YAML examples and supported types](../references/catalog.md) and [change contracts](../references/catalog.md#change-contracts) for `arbitrary`, `append_only`, `watermark` and `scoped`.

Use `flame catalog` to inspect the merged Lean interface. Check names, types, nullability, keys and parameter order against the intended consumers. Ask about unresolved assumptions that affect guarantees. Trace affected imports and downstream contracts before changing a shared interface.

## Coordinate the requested work

- **Layout and discovery.** Check [project paths and headers](../references/project-structure.md). Compare discovered targets before and after a move. Keep shared Lean helpers outside `[paths].proofs` and ensure Lake can still build them.
- **Specification work.** Apply [write-spec](../write-spec/SKILL.md) or [review-spec](../review-spec/SKILL.md) as needed. Carry the user's decisions and constraints across tasks without asking them to repeat context.
- **SQL implementation.** Use [write-sql](../write-sql/SKILL.md) to implement or optimize a model, incremental update or query. Carry forward the user's contract, workload and performance goals.
- **Implementation proofs.** Use [write-proof](../write-proof/SKILL.md) to prove a generated goal or repair a Lean proof. Preserve the agreed implementation and contract while diagnosing failures.
- **Verification and diagnostics.** Choose the [CLI operation](../references/cli.md) that answers the user's question (`flame check`, `flame build`, `flame status`). Trace failures through upstream dependencies.
- **Packaging and execution.** `flame build` produces `<target-dir>/<project>.flm`. Treat `flame run` database execution and deployment as separate actions.

Explain what changed or what you found, which checks ran and what remains uncertain.
