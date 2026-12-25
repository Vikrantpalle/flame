---
name: review-spec
description: Review the SQL specification of a Flame model or query against the user's intent, looking for semantic gaps, unjustified assumptions, and readability problems.
---

# Review a Flame specification

The spec determines which SQL results Flame can certify. Look for differences between what the user wants and what the spec SQL allows.

Use the user's sources, review focus, level of detail and reporting format. Select relevant checks below. Respect alternative styles and layouts. For a readability-only review, focus on whether the reader can follow the rules. A review alone doesn't authorize rewriting the spec.

See the [Flame overview](../references/flame-overview.md) for what a proof establishes, the [SQL specification guide](../references/spec.md) for spec rules, and the [PostgreSQL quick reference](../references/postgresql.md) for Bright's supported subset. For setup or interface changes, see the [catalog fields](../references/catalog.md) and [project structure](../references/project-structure.md).

If framework behavior is unclear, [inspect the project's Flame sources](../references/flame-overview.md#resolve-framework-questions).

## Establish an independent expectation

When reviewing fidelity, work out a distinguishing example from the user's evidence before relying on the author's explanation. Identify who appears, how often, with which values and in what permitted orders. Follow the user's designation of any reference implementation. If only the spec is available, distinguish internal inconsistencies from claims about business intent.

Trace the example through the spec SQL (including any intermediate spec files it reads) and the declared catalog interface. Look in both directions: can a wrong result pass, or can a legitimate result fail? A proof for one implementation can leave either problem undiscovered.

## Probe likely mistakes

Pick cases that distinguish plausible interpretations of this contract.

| Concern | Probe |
| --- | --- |
| Population | Remove the last event for an eligible entity. Try no rows, a missing row or an extra row. An `INNER JOIN` or `WHERE` filter on a nullable joined column can silently drop eligible rows. |
| Attribution | Reuse a local identifier in two valid scopes. Vary one parameter at a time. Check composite keys and accidental many-to-many joins. |
| Multiplicity | Duplicate one contribution where permitted. Check whether `DISTINCT`, `UNION` (vs `UNION ALL`) or an ungrouped join changes row counts. |
| Missing data | Compare no inputs, all `NULL`, a mix of known and `NULL`, and a real zero. Check `COALESCE`, `SUM`/`AVG`, and nullable join/group keys against the intended rule. |
| Order and ties | Swap tied outputs, then swap unequal values. Check whether an unnecessary `ORDER BY` over-constrains tie order, or whether a `LIMIT` without deterministic keys permits unintended cutoffs. |
| Interface | Check output column names, positions, types, nullability and parameter positions (`$1`, `$2`, ...) against `catalog.yaml`. |
| Source boundary | Confirm the spec reads only physical `sources` (or upstream spec files), not implementation models from `queries/`. |
| Assumptions | Check source `primary_key`, `unique` and `change` declarations in `catalog.yaml` — verify they are justified by the source contract. |

For readability, follow one rule from source tables to final `SELECT`. Identify names, hidden filters or tangled joins that make the rule hard to verify. Explain the cost to the reader before suggesting a change.

## Run the checks

- Verify YAML headers (`/* --- model: schema.name --- */`) and discovery paths in `flame.toml`.
- Run `flame bright` on standalone spec files or `flame check` when implementation SQL is present to confirm Bright translation, schema alignment, source-only reads and Lean compilation of generated `Specs` and `Goals`.
- Where a test database is available, evaluate the spec SQL on distinguishing fixtures to confirm expected outputs and edge cases.
- Report spec translation, sample-query checks and SQL proof status separately, including anything you couldn't run.

## Communicate the evidence

For a defect, point to the SQL clause or catalog declaration, explain expected and actual behavior, and give the smallest valid witness you found. Distinguish executed checks from reasoning. Where intent is unclear, ask the human a concrete question and leave the affected verdict open. Continue reviewing independent issues. Don't report a preference as a defect.

If no issues emerge, summarize what you checked and any material gaps in coverage.
