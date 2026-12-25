---
name: write-proof
description: Write, repair or extend Lean implementation proofs for Flame models and queries, including full results, incremental updates, output change guarantees and proof audit failures.
---

# Write a Flame implementation proof

Prove that the current implementation satisfies the [generated Flame goal](../references/flame-overview.md#where-a-spec-fits-in-flame). Prioritize getting a verified proof quickly. When approaches are comparable, prefer the one that keeps future edits local. Follow the user's scope and the project's Lean conventions. A request to explain a failed tactic or prove one lemma can stand on its own.

**Keep the SQL, specifications and catalog fixed unless the user explicitly authorizes a change.** Work in proof modules and their helpers. Never patch generated Lean, weaken a claim or add assumptions to make a proof pass. If a goal appears false, isolate the conflict and raise it with the user. Continue independent work.

## Read the actual obligation

- Use the user's context and identify the target by its schema-qualified name. Read its [catalog declarations](../references/catalog.md), implementation SQL, [spec SQL](../references/spec.md) and upstream dependencies.
- Check the project's [paths and Lake configuration](../references/project-structure.md). Use the [CLI guide](../references/cli.md) to regenerate current artifacts with `flame check schema.name` when needed. A missing proof is expected when starting a new one.
- Read the target's generated `Goals` module first (under `.flame/Goals/`). Follow its imports into `Queries`, `Specs` and `Catalog`. Inspect the actual translated plans, parameter binders, upstream hypotheses and validity conditions. A visible SQL expression can translate to several Lean operations.
- Read the definition of `Goal`. Prove each component present, then combine them in the generated order. A target without a generated goal has nothing for Flame to audit. Investigate the configuration if a goal was expected.

| Goal | What it checks |
| --- | --- |
| `FullGoal` | `QueryResult.RefinesUnder`: for every valid database (and linked upstream relations), the implementation returns the same column names and only outputs allowed by `Specs.<Schema>.<Name>.query`. |
| `IncrementalGoal` | After every allowed input change, the incremental update must succeed and match a valid full rebuild result for the updated inputs. |
| `ProducesChangeGoal` | The update keeps the model's `produces_change` promise about how its output can change. For example, an append-only model keeps every existing row. |

## Expose the theorem Flame audits

The first nonblank line of a discovered proof file must be `-- model: schema.name`, including for queries. Import the generated goal module and expose `Proofs.<Schema>.<Name>.correct` with type `Goals.<Schema>.<Name>.Goal`. Copy the namespace components from the generated module. The file path determines its Lean import, while the header identifies the target.

Make the module buildable by Lake. Keep shared helper files outside `[paths].proofs`. A concrete test can help diagnose a failure, but the theorem must cover every admissible input.

## Build the argument

Before expanding plan semantics by hand, [look for existing lemmas](#find-and-check-reusable-lemmas) in `FlameStd.Proof` and `FlameCore.Proof`. Prefer a matching lemma when it shortens the argument. For example, given a proof for the input rows, `planHasBag_filter` reduces the remaining work to showing the SQL predicate keeps the expected rows. Use a direct proof when adapting a lemma would take more work.

Check small steps in Lean as you go. When repairing a proof, start at the first failing step and preserve the parts that still work. Keep details likely to change, such as column positions or the shape of a translated predicate, in the step that handles them. This lets a local SQL change leave the rest of the argument intact.

Extract repeated arguments into lemmas when useful. Move a lemma to a shared module if several proofs use it, then recheck the affected targets.

- **Rows and expressions.** Isolate the equality between translated predicates or projections. Resolve column positions against the generated schema. Split nullable cases where they affect the result, including whether a predicate keeps a row.
- **Multiplicity.** For unordered plans with a fixed multiset, `FlameStd.Proof.PlanHasBag` and `refinesUnder_unordered_of_planHasBag` relate both the implementation plan and spec plan to an expected `Bag` by equality (`=`). Compose scan, filter, projection, distinct or `letRows` lemmas as applicable. Use declared keys to justify cardinality claims.
- **Order and choices.** When order matters, establish the required ordering as well as row contents. For ties or slices that can select different rows, reason about every allowed choice. Preserve the shared choice when a plan binds a result once (`letRows`) and reuses it.
- **Dependencies.** Use the upstream rows and `asRelation` hypotheses supplied by the goal (both for upstream implementation models and upstream spec models). A relation preserves multiplicities and forgets presentation order. Do not assume a particular upstream row order.
- **Incremental changes.** Separate what stays unchanged from what must be recomputed. Account for rows that disappear or move between groups. For a `merge`, show that no existing row receives multiple replacements. Check the precise transition and strategy definitions in `FlameCore/Incremental.lean`.

## Find and check reusable lemmas

From the project's Lake root, locate the installed proof library:

```sh
printf 'import FlameStd.Proof\n' | lake env lean --src-deps --stdin
```

Follow imports from `FlameStd/Proof.lean`: `Plan` for `PlanHasBag` and `refinesUnder_unordered_of_planHasBag`, `Expr` for expression lemmas, `Keys` for key/cardinality lemmas and `Perm` for permutation invariants. Look in `FlameCore/Model/Bag.lean` for bag algebra lemmas and `FlameCore/Proof/` for lower-level results (`QueryResult.refinesUnder_refl`, `asRelation_unordered`, incremental lemmas). [Inspect the project's installation](../references/flame-overview.md#resolve-framework-questions) if names or behavior differ.

Use `#check` on candidate lemmas and `#print` on unfamiliar definitions in a scratch module importing the goal and relevant library. Compare premises with the current Lean goal. Unfold just enough to expose the next operation. For slow proofs, isolate expensive reductions and use targeted rewrites before increasing resource limits.

## Worked example

Suppose `analytics.mart` reads an upstream model `analytics.upstream` (`SELECT id FROM analytics.upstream`), while its spec reads `raw.events` directly (`SELECT id FROM raw.events`), and `analytics.upstream` itself is `SELECT id FROM raw.events`.

```lean
-- model: analytics.mart
import Goals.Analytics.Mart

namespace Proofs.Analytics.Mart
open FlameCore

theorem correct : Goals.Analytics.Mart.Goal := by
  intro upstream
  refine ⟨rfl, ?_⟩
  intro db ⟨_, hup⟩ rows hrows
  simp only [Queries.Analytics.Upstream.query, Queries.Analytics.Upstream.plan,
    QueryResult.asRelation_unordered, Plan.Allows] at hup
  obtain ⟨_, rfl, rfl⟩ := hup
  simp only [Queries.Analytics.Mart.query, Queries.Analytics.Mart.plan,
    Specs.Analytics.Mart.query, Specs.Analytics.Mart.plan,
    QueryResult.Allows, Plan.Allows] at hrows ⊢
  obtain ⟨_, rfl, houtput⟩ := hrows
  exact ⟨_, rfl, houtput⟩

end Proofs.Analytics.Mart
```

For more complex unordered plans, use `FlameStd.Proof.refinesUnder_unordered_of_planHasBag` to show both `Queries.<Schema>.<Name>.plan` and `Specs.<Schema>.<Name>.plan` evaluate to the same `Bag`.

## Validate and diagnose

Build the affected module while iterating, for example `lake build +proofs.Mart` for `proofs/Mart.lean` after goal generation. For a complete implementation proof, run `flame build analytics.mart` and confirm the target is `verified` and inspect dependency diagnostics. A successful Lake build alone does not perform Flame's audit.

Flame checks the type of `correct` and its transitive axiom dependencies. The current allowlist is `propext`, `Classical.choice` and `Quot.sound`. Use `#print axioms Proofs.Analytics.Mart.correct` to investigate failures. Do not leave `sorry`, `admit` or unapproved axioms in delivered proofs.

Distinguish a Lean elaboration failure, an unfinished argument, a blocked dependency and a genuine counterexample. Before reporting a counterexample, check the catalog constraints and any transition premises. Show the smallest witness available, what the query allows and why the spec rejects it. If work remains, identify the exact open obligation and what has been checked.
