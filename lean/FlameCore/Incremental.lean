import FlameCore.Spec

namespace FlameCore

def ColumnRef.keyMatches (col : ColumnRef s t) (left right : Row s) : Bool :=
  (Cell.toOption (α := t.dtype.scalar) t.nullable (left.get col)).isSome &&
    decide (left.get col = right.get col)

/-- A keyed strategy receives SQL key equality (a NULL component never matches). -/
inductive IncrementalStrategy (α : Type) where
  | append
  | deleteInsert (sameKey : α → α → Bool)
  | merge (sameKey : α → α → Bool)

/-- Apply the incremental rows to the original target bag. A multiply-updated MERGE row is an error. -/
def IncrementalStrategy.apply : IncrementalStrategy α → List α → List α → Option (List α)
  | .append, old, incrementalRows => some (old ++ incrementalRows)
  | .deleteInsert same, old, incrementalRows =>
    some (old.filter (fun row => !(incrementalRows.any (same row))) ++ incrementalRows)
  | .merge same, old, incrementalRows => do
    let updated ← old.mapM fun row =>
      match incrementalRows.filter (same row) with
      | [] => some row
      | [replacement] => some replacement
      | _ => none
    return updated ++ incrementalRows.filter fun newRow => !(old.any fun row => same row newRow)

namespace ChangeContract

/-- New rows may only be appended; existing rows are never modified or deleted. -/
def appendOnly (before after : List α) : Prop :=
  ∃ added, after.Perm (before ++ added)

/-- Append-only where every added row has a non-NULL watermark strictly above all prior keys. -/
def watermarkMonotonic (key : α → Option Int) (before after : List α) : Prop :=
  ∃ added, after.Perm (before ++ added) ∧
    ∀ a ∈ added, ∃ ka, key a = some ka ∧ ∀ b ∈ before, ∀ kb, key b = some kb → kb < ka

/-- Rows whose key/partition is absent (SQL NULL) or outside `changed` are preserved up to permutation. -/
def scopedBy (key : α → Option β) (changed : β → Bool) (before after : List α) : Prop :=
  let keep (r : α) : Bool := (key r).elim true (fun k => !changed k)
  (before.filter keep).Perm (after.filter keep)

/-- Unconstrained mutation contract (forces downstream consumers to full-refresh). -/
def arbitrary (_ _ : List α) : Prop := True

end ChangeContract

/-- An incremental query preserves a full-refresh query across valid database changes.
    When it reads linked models, `fullAfter` closes over the after-snapshot inputs. -/
def QueryResult.Preserves (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (validAfter : DatabaseInstance c → Prop := validBefore)
    (fullAfter : QueryResult c s := fullQuery) : Prop :=
  ∀ before after, validBefore before → validAfter after →
    validChange before after →
    ∀ previous, fullQuery.asRelation before previous →
    ∀ incrementalRows, (incrementalQuery previous).Allows after incrementalRows →
    ∃ result, strategy.apply previous incrementalRows = some result ∧
      fullAfter.asRelation after result

/-- An incremental update satisfies an output change contract that can inspect the batch. -/
def IncrementalStrategy.ProducesChangeWithBatch (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (outputChange : List (Row s) → List (Row s) → List (Row s) → Prop)
    (validAfter : DatabaseInstance c → Prop := validBefore) : Prop :=
  ∀ before after, validBefore before → validAfter after →
    validChange before after →
    ∀ previous, fullQuery.asRelation before previous →
    ∀ incrementalRows, (incrementalQuery previous).Allows after incrementalRows →
    ∀ result, strategy.apply previous incrementalRows = some result →
      outputChange incrementalRows previous result

/-- An incremental update satisfies the model's declared output change contract. -/
def IncrementalStrategy.ProducesChange (fullQuery : QueryResult c s)
    (validBefore : DatabaseInstance c → Prop)
    (validChange : DatabaseInstance c → DatabaseInstance c → Prop)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (outputChange : List (Row s) → List (Row s) → Prop)
    (validAfter : DatabaseInstance c → Prop := validBefore) : Prop :=
  strategy.ProducesChangeWithBatch fullQuery validBefore validChange incrementalQuery
    (fun _ => outputChange) validAfter

/-- A model's transition-enrichment step: given its before/after rows and the accumulated
    transition predicate `vc`, invokes `k` with the enriched predicate (quantifying a scope
    predicate only when the model is `scoped`). -/
abbrev ChangeStep (c : Catalog) (s : RowSchema) :=
  List (Row s) → List (Row s) →
  (DatabaseInstance c → DatabaseInstance c → Prop) →
  ((DatabaseInstance c → DatabaseInstance c → Prop) → Prop) →
  Prop

namespace ChangeStep

/-- No change guarantee (non-incremental or `arbitrary`): adds nothing. -/
abbrev none : ChangeStep c s :=
  fun _ _ vc k => k vc

/-- Fixed change predicate (`append_only` or `watermark`): no extra binder. -/
abbrev ofPred (P : List (Row s) → List (Row s) → Prop) : ChangeStep c s :=
  fun before after vc k => k (fun b a => vc b a ∧ P before after)

/-- Scoped change predicate: introduces `∀ changed` only when needed. -/
abbrev ofScoped (P : (β → Bool) → List (Row s) → List (Row s) → Prop) : ChangeStep c s :=
  fun before after vc k =>
    ∀ (changed : β → Bool), k (fun b a => vc b a ∧ P changed before after)

end ChangeStep

/-- Snapshot and transition assumptions threaded down an incremental DAG. -/
structure Transition (c : Catalog) where
  validBefore : DatabaseInstance c → Prop
  validAfter : DatabaseInstance c → Prop
  validChange : DatabaseInstance c → DatabaseInstance c → Prop

/-- Derive an upstream model's before/after rows and change contract into a downstream transition. -/
abbrev Transition.derive (t : Transition c)
    (upBefore upAfter : QueryResult c s)
    (upChange : ChangeStep c s)
    (body : List (Row s) → List (Row s) → Transition c → Prop) : Prop :=
  ∀ uBefore uAfter,
    upChange uBefore uAfter t.validChange fun vc' =>
      body uBefore uAfter
        ⟨fun db => t.validBefore db ∧ upBefore.asRelation db uBefore,
         fun db => t.validAfter db ∧ upAfter.asRelation db uAfter,
         vc'⟩

/-- Check `QueryResult.Preserves` under a `Transition`. -/
abbrev Transition.preserves (t : Transition c)
    (fullQuery : QueryResult c s)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (fullAfter : QueryResult c s := fullQuery) : Prop :=
  fullQuery.Preserves t.validBefore t.validChange incrementalQuery strategy t.validAfter fullAfter

/-- Check `IncrementalStrategy.ProducesChange` under a `Transition`. -/
abbrev Transition.producesChange (t : Transition c)
    (fullQuery : QueryResult c s)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (outputChange : List (Row s) → List (Row s) → Prop) : Prop :=
  strategy.ProducesChange fullQuery t.validBefore t.validChange incrementalQuery outputChange t.validAfter

/-- Check `IncrementalStrategy.ProducesChangeWithBatch` under a `Transition`. -/
abbrev Transition.producesChangeWithBatch (t : Transition c)
    (fullQuery : QueryResult c s)
    (incrementalQuery : List (Row s) → QueryResult c s)
    (strategy : IncrementalStrategy (Row s))
    (outputChange : List (Row s) → List (Row s) → List (Row s) → Prop) : Prop :=
  strategy.ProducesChangeWithBatch fullQuery t.validBefore t.validChange incrementalQuery outputChange t.validAfter

end FlameCore
