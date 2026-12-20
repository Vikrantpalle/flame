# FlameCore

FlameCore is a Lean framework for expressing and verifying SQL queries.

## Features

### Table-level composition

Queries are represented as trees of table operations (`Plan`) — scans, filters,
projections, joins, aggregations, window functions, and set operations — over
arbitrary tables in a `DatabaseInstance`. Because the algebraic structure of a
query is preserved, proofs reason directly about composed operations over all
possible databases rather than working row by row.

### Typed schemas

Tables, rows, expressions, and queries carry their column types and nullability
in their Lean types via `RowSchema`. Type or nullability mismatches fail at
compile time before any proof is written. Columns are referenced by position in
the schema (`ColumnRef`), while output column names are checked separately.

### Nondeterministic, multiset semantics

Instead of evaluating a query to a single fixed list, FlameCore defines the set
of outputs a query is allowed to produce on a given database (`Plan.Allows` and
`QueryResult.Allows`). This naturally captures:

- **Multiset (bag) semantics**: source tables (`DatabaseInstance`), intermediate
  plans (`Plan.Allows`), upstream relation inputs, and incremental snapshots use
  `Bag` (`Quotient List.Perm`), so duplicate counts are preserved while order is
  unobservable by construction.
- **Ordering and ties**: sorted `QueryResult` values produce `List (Row s)` that
  constrain order where sort keys differ, leave tie order unconstrained, and
  allow sorting by columns omitted from the final output.
- **Shared intermediate results**: a materialized subquery or CTE picks one
  allowed result bag and reuses that same choice everywhere it is referenced.

### Independent specifications

A `ResultSpec` states which outputs are valid directly from business
requirements and the database schema, without referencing the SQL query.
Correctness is refinement (`Satisfies`): the output column names must match,
and every output the query can produce must be accepted by the specification.
When one query depends on another, the upstream query links in as a table
(`asRelation`).

### Database assumptions

Proofs don't have to hold for every possible table state. Assumptions about the
input database — like primary or unique keys (`PrimaryKey`, `UniqueKey`) or
custom business rules — can be encoded through the specification
(`ResultSpec.assumptions`) or passed into verification (`SatisfiesUnder`,
`Transition`), and are enforced when proving.

### Incremental refresh verification

Incremental models are checked against a full refresh across a before-and-after
database `Transition`. A `ChangeContract` describes how source tables can change
(append-only, monotonic watermarks, key-scoped updates, or arbitrary changes),
and `Preserves` checks that applying an `IncrementalStrategy` (`append`,
`deleteInsert`, or `merge`) to a previous result matches the full refresh on the
updated database. Models can also prove how their own output changes
(`ProducesChange`), so these guarantees pass down to dependent models.

## Layout

- `FlameCore/Model/` — typed schemas, rows, bags, expressions, relational plans, and query result semantics.
- `FlameCore/Spec.lean` — independent query specifications (`ResultSpec`) and refinement (`Satisfies`, `SatisfiesUnder`).
- `FlameCore/Incremental.lean` — refresh strategies, change contracts, transitions, and incremental preservation.
- `FlameCore/Proof/` — reusable lemmas for proofs over expressions, plans, results, and incremental updates.
