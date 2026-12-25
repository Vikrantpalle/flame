---
name: write-spec
description: Write or revise a SQL specification for a Flame model or query over physical source tables, including readable structure and catalog alignment.
---

# Write a Flame specification

Flame proves that implementation SQL stays within the behavior allowed by its SQL spec (`QueryResult.RefinesUnder`). Make the spec express the user's intent clearly over physical `sources` so a human can inspect it directly.

Follow the user's choice of sources, scope, layout, SQL style and deliverables. Use the suggestions below where helpful. A request for one spec or a discussion can stand on its own. No separate requirements document, review round or project reorganization is implied.

See the [Flame overview](../references/flame-overview.md) for the verification boundary, the [SQL specification guide](../references/spec.md) for rules and generation, and the [PostgreSQL quick reference](../references/postgresql.md) for supported syntax. For setup or interface changes, see the [catalog fields](../references/catalog.md) and [project structure](../references/project-structure.md).

If framework behavior is unclear, [inspect the project's Flame sources](../references/flame-overview.md#resolve-framework-questions).

## Find decisions that affect results

Use the conversation, documents, code or other evidence the user identifies. If given implementation SQL, distinguish a request to capture its existing behavior from one to express a rule that the implementation might violate.

Describe one output row. Who qualifies, what identifies that row, which inputs contribute to each value, and how many copies can appear? Check what changes with each parameter and what happens without matching data.

If evidence leaves a material choice open, ask the human using an example where answers differ. For example, "A squad member never plays. Should they have a zero row or be absent?" Wait for the answer before encoding that choice. Continue independent work. Respect any discretion or provisional assumptions the user gives you.

## Give the SQL the shape of the rule

Write specs over physical `sources` only (never over implementation models in `queries/`). Start each spec file with its YAML block header:

```sql
/* ---
model: analytics.match_events
--- */
SELECT event_id
FROM raw.events
WHERE match_id = $1
```

For a result with one row per squad member, start with the squad (`LEFT JOIN` to events/shots rather than `INNER JOIN` from events). Starting with shooters silently drops players with no shots.

- **Clarity over cleverness.** Prefer direct, readable SQL over implementation tricks. Use CTEs to name business concepts, or split reusable definitions into intermediate spec files in `specs/` with `materialized: view` in their YAML header.
- **Preserve scope.** If event identity is local to a match, join on both `match_id` and `event_id`.
- **Separate population from measurement.** Missing data can change a value without removing a row. Check `COALESCE` / `COUNT` / `SUM` behavior on empty groups and `NULL`s.
- **Ordering and ties.** Omit `ORDER BY` when callers do not require a specific order. Include `ORDER BY` only on the keys callers rely on — Flame leaves tie order unconstrained so implementations can break ties freely.
- **Match the catalog contract.** For pinned `models` and `queries` in `catalog.yaml`, match output column names, order, types, nullability and parameter positions (`$1`, `$2`, ...).

## Validate the spec

- Check standalone translation with `flame bright specs/<file>.sql` when the spec reads only `sources` or catalog-declared relations.
- Run `flame check` (or `flame check schema.name`) once implementation SQL exists to validate discovery, source-only reads, schema alignment and Lean compilation of generated `Specs` and `Goals`.
- Where a test database or sample data is available, run the spec SQL on small distinguishing cases (empty groups, `NULL`s, duplicates, ties, boundary parameters) and report what was checked.
