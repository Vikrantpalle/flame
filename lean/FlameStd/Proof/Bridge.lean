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
  induction tbl with
  | nil => rfl
  | cons r rs ih => simp [NamedTable.as, NamedTable.toRows, NamedRow.as]

@[simp] theorem toRows_filter (tbl : NamedTable s names) (p : NamedRow s names → Bool) :
    (tbl.filter p).toRows = tbl.toRows.filter (fun r => p ⟨r⟩) := by
  induction tbl with
  | nil => rfl
  | cons r rs ih =>
    cases hp : p r <;> simp [NamedTable.filter, NamedTable.toRows, hp] at ih ⊢ <;> exact ih

@[simp] theorem toRows_project (xs : List α) (f : α → NamedRow s names) :
    (project xs f).toRows = xs.map (fun x => (f x).inner) := by
  simp [project, NamedTable.toRows]

/-! ### `whenExists` bridges -/

@[simp] theorem whenExists_nil (rows : List β) :
    whenExists ([] : List α) rows = [] := rfl

@[simp] theorem whenExists_cons (x : α) (xs : List α) (rows : List β) :
    whenExists (x :: xs) rows = rows := rfl

theorem whenExists_perm {xs ys : List α} (h : xs.Perm ys) {a b : List β} (hab : a.Perm b) :
    (whenExists xs a).Perm (whenExists ys b) := by
  cases xs with
  | nil =>
    have hys : ys = [] := h.nil_eq.symm
    subst hys
    exact .nil
  | cons x xs =>
    cases ys with
    | nil =>
      have := h.length_eq
      simp at this
    | cons y ys =>
      simpa [whenExists] using hab

/-! ### `innerJoin` bridge (`FlameCore.Plan.innerJoin` ↔ `FlameStd.innerJoin`) -/

private theorem filterMap_append_toRows [BEq κ]
    (l : NamedRow s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : Row (s₁ ++ s₂) → Bool)
    (hpred : ∀ r : Row s₂, p (l.inner.append r) = (rk ⟨r⟩ == lk l)) :
    ((right.toRows.map l.inner.append).filter p) =
      (right.filterMap fun r => if rk r == lk l then some (l.append r) else none).map NamedRow.inner := by
  induction right with
  | nil => rfl
  | cons r rs ih =>
    simp only [NamedTable.toRows, List.map_cons, List.filter_cons, List.filterMap_cons] at ih ⊢
    rw [hpred r.inner]
    cases hm : (rk r == lk l)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih
    · simp only [hm, ↓reduceIte, List.map_cons, NamedRow.inner_append]
      exact congrArg (l.inner.append r.inner :: ·) ih

private theorem toRows_innerJoin_eq [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : Row (s₁ ++ s₂) → Bool)
    (hpred : ∀ l r, p (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    (left.toRows.flatMap fun l => (right.toRows.map l.append).filter p) =
      (FlameStd.innerJoin left right lk rk).toRows := by
  induction left with
  | nil => rfl
  | cons l ls ih =>
    have hstep := filterMap_append_toRows l right lk rk p (fun r => hpred l.inner r)
    simp only [FlameStd.innerJoin, NamedTable.toRows, List.map_cons, List.flatMap_cons,
      List.map_append] at ih hstep ⊢
    rw [hstep, ih]

theorem innerJoin_perm_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (ls : List (Row s₁)) (rs : List (Row s₂))
    (hls : ls.Perm left.toRows) (hrs : rs.Perm right.toRows)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    (ls.flatMap fun l => (rs.map l.append).filter p.keeps).Perm
      (FlameStd.innerJoin left right lk rk).toRows := by
  have h1 : (ls.flatMap fun l => (rs.map l.append).filter p.keeps).Perm
      (left.toRows.flatMap fun l => (right.toRows.map l.append).filter p.keeps) := by
    refine (perm_flatMap hls _).trans ?_
    exact perm_flatMap_right fun l _ => (hrs.map l.append).filter p.keeps
  exact h1.trans (List.Perm.of_eq (toRows_innerJoin_eq left right lk rk p.keeps hpred))

/-! ### `leftJoin` bridge (`FlameCore.OuterJoinKind.left` ↔ `FlameStd.leftJoin`) -/

private theorem flatMap_const_nil (xs : List α) :
    xs.flatMap (fun _ => ([] : List β)) = [] := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [ih]

private theorem leftJoin_row_toRows [BEq κ]
    (l : NamedRow s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (isMatch : Row s₁ → Row s₂ → Bool)
    (hpred : ∀ r : Row s₂, isMatch l.inner r = (rk ⟨r⟩ == lk l)) :
    (let hits := right.toRows.filter (isMatch l.inner)
     if hits.isEmpty then [l.inner.append (Row.nulls s₂)]
     else hits.map fun y => l.inner.append y.asNullable) =
    (let hits := right.filter fun r => rk r == lk l
     if hits.isEmpty then [l.append (NamedRow.nulls s₂ n₂)]
     else hits.map fun r => l.append r.asNullable).map NamedRow.inner := by
  have hhits : right.toRows.filter (isMatch l.inner) =
      (right.filter fun r => rk r == lk l).toRows := by
    rw [toRows_filter]
    congr 1
    funext r
    exact hpred r
  dsimp only
  rw [hhits]
  cases h : right.filter fun r => rk r == lk l with
  | nil => rfl
  | cons r rs =>
    simp [NamedTable.toRows, NamedRow.append, NamedRow.asNullable]

private theorem toRows_leftJoin_eq [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (isMatch : Row s₁ → Row s₂ → Bool)
    (hpred : ∀ l r, isMatch l r = (rk ⟨r⟩ == lk ⟨l⟩)) :
    (left.toRows.flatMap fun l =>
      let hits := right.toRows.filter (isMatch l)
      if hits.isEmpty then [l.append (Row.nulls s₂)]
      else hits.map fun y => l.append y.asNullable) =
    (FlameStd.leftJoin left right lk rk).toRows := by
  induction left with
  | nil => rfl
  | cons l ls ih =>
    have hstep := leftJoin_row_toRows l right lk rk isMatch (fun r => hpred l.inner r)
    simp only [FlameStd.leftJoin, NamedTable.toRows, List.map_cons, List.flatMap_cons,
      List.map_append] at ih hstep ⊢
    rw [hstep, ih]

theorem leftJoin_perm_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ)
    (p : ScalarExpr (s₁ ++ s₂) ⟨.bool, n⟩)
    (ls : List (Row s₁)) (rs : List (Row s₂))
    (hls : ls.Perm left.toRows) (hrs : rs.Perm right.toRows)
    (hpred : ∀ l r, p.keeps (l.append r) = (rk ⟨r⟩ == lk ⟨l⟩)) :
    (OuterJoinKind.left.rows (fun l r => p.keeps (l.append r)) ls rs).Perm
      (FlameStd.leftJoin left right lk rk).toRows := by
  simp only [OuterJoinKind.rows, outerRows, flatMap_const_nil, List.append_nil]
  have h1 :
      (ls.flatMap fun l =>
        let hits := rs.filter (fun r => p.keeps (l.append r))
        if hits.isEmpty then [l.append (Row.nulls s₂)]
        else hits.map fun y => l.append y.asNullable).Perm
      (left.toRows.flatMap fun l =>
        let hits := right.toRows.filter (fun r => p.keeps (l.append r))
        if hits.isEmpty then [l.append (Row.nulls s₂)]
        else hits.map fun y => l.append y.asNullable) := by
    refine (perm_flatMap hls _).trans ?_
    refine perm_flatMap_right fun l _ => ?_
    have hfilt : (rs.filter fun r => p.keeps (l.append r)).Perm
        (right.toRows.filter fun r => p.keeps (l.append r)) := hrs.filter _
    dsimp only
    cases h1 : rs.filter fun r => p.keeps (l.append r) with
    | nil =>
      have h2 : right.toRows.filter (fun r => p.keeps (l.append r)) = [] :=
        (h1 ▸ hfilt).nil_eq.symm
      rw [h2]
    | cons a as =>
      cases h2 : right.toRows.filter fun r => p.keeps (l.append r) with
      | nil =>
        rw [h1, h2] at hfilt
        have := hfilt.length_eq
        simp at this
      | cons b bs =>
        rw [h1, h2] at hfilt
        simpa using hfilt.map (fun y => l.append y.asNullable)
  exact h1.trans (List.Perm.of_eq (toRows_leftJoin_eq left right lk rk (fun l r => p.keeps (l.append r)) hpred))

/-! ### `whereIn` and `whereNotIn` bridges -/

theorem whereIn_perm [BEq κ] {ls ls' : List α} {rs rs' : List β}
    (hl : ls.Perm ls') (hr : rs.Perm rs') (lk : α → κ) (rk : β → κ) :
    (whereIn ls rs lk rk).Perm (whereIn ls' rs' lk rk) := by
  unfold whereIn
  have hpred : (fun l => rs.any fun r => rk r == lk l) =
      (fun l => rs'.any fun r => rk r == lk l) := by
    funext l
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨r, hmem, heq⟩; exact ⟨r, hr.mem_iff.mp hmem, heq⟩
    · rintro ⟨r, hmem, heq⟩; exact ⟨r, hr.mem_iff.mpr hmem, heq⟩
  rw [hpred]
  exact hl.filter _

theorem whereNotIn_perm [BEq κ] {ls ls' : List α} {rs rs' : List β}
    (hl : ls.Perm ls') (hr : rs.Perm rs') (lk : α → κ) (rk : β → κ) :
    (whereNotIn ls rs lk rk).Perm (whereNotIn ls' rs' lk rk) := by
  unfold whereNotIn
  have hpred : (fun l => !rs.any fun r => rk r == lk l) =
      (fun l => !rs'.any fun r => rk r == lk l) := by
    funext l
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨r, hmem, heq⟩; exact ⟨r, hr.mem_iff.mp hmem, heq⟩
    · rintro ⟨r, hmem, heq⟩; exact ⟨r, hr.mem_iff.mpr hmem, heq⟩
  rw [hpred]
  exact hl.filter _

theorem whereIn_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ) :
    NamedTable.toRows (whereIn left right lk rk) =
      left.toRows.filter (fun l => right.toRows.any fun r => rk ⟨r⟩ == lk ⟨l⟩) := by
  unfold whereIn
  have h : List.filter (fun l => right.any fun r => rk r == lk l) left =
      left.filter (fun l => right.any fun r => rk r == lk l) := rfl
  rw [h, toRows_filter]
  congr 1
  funext l
  simp [NamedTable.toRows, Function.comp_def]

theorem whereNotIn_toRows [BEq κ]
    (left : NamedTable s₁ n₁) (right : NamedTable s₂ n₂)
    (lk : NamedRow s₁ n₁ → κ) (rk : NamedRow s₂ n₂ → κ) :
    NamedTable.toRows (whereNotIn left right lk rk) =
      left.toRows.filter (fun l => !(right.toRows.any fun r => rk ⟨r⟩ == lk ⟨l⟩)) := by
  unfold whereNotIn
  have h : List.filter (fun l => !right.any fun r => rk r == lk l) left =
      left.filter (fun l => !right.any fun r => rk r == lk l) := rfl
  rw [h, toRows_filter]
  congr 1
  funext l
  simp [NamedTable.toRows, Function.comp_def]

/-! ### `groupBy` bridges (`FlameCore.groupRows` ↔ `FlameStd.groupBy`) -/

theorem groupBy_perm_map [BEq κ] [LawfulBEq κ]
    {xs ys : List α} (h : xs.Perm ys) (key : α → κ) (f : κ → List α → β)
    (hinv : ∀ k g₁ g₂, g₁.Perm g₂ → f k g₁ = f k g₂) :
    ((groupBy xs key).map fun (k, g) => f k g).Perm
      ((groupBy ys key).map fun (k, g) => f k g) := by
  unfold groupBy
  simp only [List.map_map]
  have hkeys : (xs.map key).eraseDups.Perm (ys.map key).eraseDups :=
    perm_eraseDups (h.map key)
  have hfn : (fun k => f k (xs.filter fun r => key r == k)) =
      (fun k => f k (ys.filter fun r => key r == k)) := by
    funext k
    exact hinv k _ _ (h.filter _)
  have hcomp : ((fun x : κ × List α => f x.1 x.2) ∘ fun k => (k, xs.filter fun r => key r == k)) =
      ((fun x : κ × List α => f x.1 x.2) ∘ fun k => (k, ys.filter fun r => key r == k)) := by
    funext k
    exact congrFun hfn k
  rw [hcomp]
  exact hkeys.map _

theorem groupRows_eq_groupBy_map (key : ScalarExpr s a) (rest : Projection s ks)
    (counts : Aggregates s t) (rows : List (Row s)) :
    groupRows (.cons key rest) counts rows =
      (groupBy rows (Projection.cons key rest).eval).map fun (k, g) =>
        k.append (counts.eval g) := by
  simp [groupRows, groupBy, List.map_map, Function.comp_def]

/-! ### `runningWindow` permutation invariance -/

theorem runningWindow_bind_perm [BEq κ] [LE τ] [DecidableRel ((· : τ) ≤ ·)]
    {xs ys : List α} (h : xs.Perm ys)
    (part : α → Option κ) (ord : α → τ) (cur : α)
    (f : List α → Option β) (hinv : ∀ a b, a.Perm b → f a = f b) :
    (runningWindow xs part ord cur).bind f = (runningWindow ys part ord cur).bind f := by
  unfold runningWindow
  cases part cur with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    exact hinv _ _ (h.filter _)

end FlameStd.Proof
