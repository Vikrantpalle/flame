import FlameStd.Spec
import FlameStd.Proof.Perm

namespace FlameStd.Proof

open FlameCore FlameStd

/-! ### `NamedTable` / `NamedRow` erasure (`@[simp]`) -/

@[simp] theorem toRows_fromTable (db : DatabaseInstance c) (id : c.TableId) :
    (fromTable db id).toRows = db id := by
  simp [fromTable, NamedTable.toRows, Function.comp_def]

@[simp] theorem toRows_as (tbl : NamedTable s names) (alias : String) :
    (tbl.as alias).toRows = tbl.toRows := by
  simp [NamedTable.as, NamedTable.toRows, Function.comp_def]

@[simp] theorem toRows_filter (tbl : NamedTable s names) (p : NamedRow s names → Bool) :
    (tbl.filter p).toRows = tbl.toRows.filter (fun r => p ⟨r⟩) := by
  induction tbl using Bag.induction with
  | empty => rfl
  | cons r rs ih =>
    simp only [NamedTable.filter, NamedTable.toRows] at ih ⊢
    cases hp : p r <;> simp [hp, ih]

@[simp] theorem toRows_project (xs : Bag α) (f : α → NamedRow s names) :
    (project xs f).toRows = xs.map (fun x => (f x).inner) := by
  simp [project, NamedTable.toRows, Function.comp_def]

/-! ### `innerJoin` bridge (`FlameCore.Plan.innerJoin` ↔ `FlameStd.innerJoin`) -/

private theorem filterMap_append_toRows [BEq κ]
    (l : NamedRow s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : Row (s₁ ++ s₂) → Bool)
    (hpred : ∀ r : Row s₂, p (l.inner.append r) = (rk ⟨r⟩ == lk l)) :
    ((right.toRows.map l.inner.append).filter p) =
      (right.filterMap fun r => if rk r == lk l then some (l.append r) else none).map NamedRow.inner := by
  induction right using Bag.induction with
  | empty => rfl
  | cons r rs ih =>
    simp only [NamedTable.toRows, Bag.map_cons, Bag.filter_cons, Bag.filterMap_cons] at ih ⊢
    rw [hpred r.inner]
    cases hm : (rk r == lk l)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [hm, ↓reduceIte, Bag.map_cons, NamedRow.inner_append]
      exact congrArg (Bag.cons (l.inner.append r.inner)) ih

theorem innerJoin_eq_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    (left.toRows.flatMap fun l => (right.toRows.map l.append).filter p.keeps) =
      (FlameStd.innerJoin left right lk rk).toRows := by
  induction left using Bag.induction with
  | empty => rfl
  | cons l ls ih =>
    have hstep := filterMap_append_toRows l right lk rk p.keeps (fun r => hpred l.inner r)
    simp only [FlameStd.innerJoin, NamedTable.toRows, Bag.map_cons, Bag.flatMap_cons,
      Bag.map_add] at ih hstep ⊢
    rw [hstep, ih]

/-! ### `leftJoin` bridge (`FlameCore.OuterJoinKind.left` ↔ `FlameStd.leftJoin`) -/

private theorem flatMap_const_empty (xs : Bag α) :
    xs.flatMap (fun _ => (∅ : Bag β)) = ∅ := by
  induction xs using Bag.induction with
  | empty => rfl
  | cons _ xs ih => simp [ih]

private theorem leftJoin_row_toRows [BEq κ]
    (l : NamedRow s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (isMatch : Row s₁ → Row s₂ → Bool)
    (hpred : ∀ r : Row s₂, isMatch l.inner r = (rk ⟨r⟩ == lk l)) :
    (let hits := right.toRows.filter (isMatch l.inner)
     if hits.isEmpty then Bag.singleton (l.inner.append (Row.nulls s₂))
     else hits.map fun y => l.inner.append y.asNullable) =
    (let hits := right.filter fun r => rk r == lk l
     if hits.isEmpty then Bag.singleton (l.append (NamedRow.nulls s₂ n₂))
     else hits.map fun r => l.append r.asNullable).map NamedRow.inner := by
  have hhits : right.toRows.filter (isMatch l.inner) =
      (right.filter fun r => rk r == lk l).toRows := by
    rw [toRows_filter]
    congr 1
    funext r
    exact hpred r
  dsimp only
  rw [hhits]
  simp only [NamedTable.toRows, Bag.isEmpty_map]
  split
  · rfl
  · simp [Function.comp_def, NamedRow.append, NamedRow.asNullable]

theorem leftJoin_eq_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    OuterJoinKind.left.rows (fun l r => p.keeps (l.append r)) left.toRows right.toRows =
      (FlameStd.leftJoin left right lk rk).toRows := by
  simp only [OuterJoinKind.rows, outerRows, flatMap_const_empty, Bag.add_empty]
  induction left using Bag.induction with
  | empty => rfl
  | cons l ls ih =>
    have hstep := leftJoin_row_toRows l right lk rk (fun l r => p.keeps (l.append r)) (fun r => hpred l.inner r)
    simp only [FlameStd.leftJoin, NamedTable.toRows, Bag.map_cons, Bag.flatMap_cons,
      Bag.map_add] at ih hstep ⊢
    rw [hstep, ih]

/-! ### `whereIn` and `whereNotIn` bridges -/

theorem whereIn_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ) :
    NamedTable.toRows (whereIn left right lk rk) =
      left.toRows.filter (fun l => right.toRows.any fun r => rk ⟨r⟩ == lk ⟨l⟩) := by
  unfold whereIn
  have h : Bag.filter (fun l => right.any fun r => rk r == lk l) left =
      left.filter (fun l => right.any fun r => rk r == lk l) := rfl
  rw [h, toRows_filter]
  congr 1
  funext l
  induction right using Bag.inductionOn with
  | h rs => simp [NamedTable.toRows, Function.comp_def]

theorem whereNotIn_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ) :
    NamedTable.toRows (whereNotIn left right lk rk) =
      left.toRows.filter (fun l => !(right.toRows.any fun r => rk ⟨r⟩ == lk ⟨l⟩)) := by
  unfold whereNotIn
  have h : Bag.filter (fun l => !right.any fun r => rk r == lk l) left =
      left.filter (fun l => !right.any fun r => rk r == lk l) := rfl
  rw [h, toRows_filter]
  congr 1
  funext l
  induction right using Bag.inductionOn with
  | h rs => simp [NamedTable.toRows, Function.comp_def]

/-! ### `groupBy` bridge (`FlameCore.groupRows` ↔ `FlameStd.groupBy`) -/

theorem groupRows_eq_groupBy_map (key : ScalarExpr s a) (rest : Projection s ks)
    (counts : Aggregates s t) (rows : Bag (Row s)) :
    groupRows (.cons key rest) counts rows =
      (groupBy rows (Projection.cons key rest).eval).map fun (k, g) =>
        k.append (counts.eval g) := by
  simp [groupRows, groupBy, Function.comp_def]

end FlameStd.Proof
