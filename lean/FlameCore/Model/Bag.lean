import Std

namespace FlameCore

/-! ### List permutation helpers -/

def List.permSetoid (α : Type u) : Setoid (List α) where
  r := List.Perm
  iseqv := ⟨List.Perm.refl, List.Perm.symm, List.Perm.trans⟩

theorem list_perm_flatMap {xs ys : List α} (h : xs.Perm ys) (f : α → List β) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm.append_right _)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_perm_flatMap_right {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem list_perm_filterMap {xs ys : List α} (h : xs.Perm ys) (f : α → Option β) :
    (xs.filterMap f).Perm (ys.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    cases hf : f x with
    | none => simpa [List.filterMap_cons, hf] using ih
    | some b => simpa [List.filterMap_cons, hf] using ih.cons b
  | swap x y l =>
    cases hx : f x <;> cases hy : f y <;> simp [List.filterMap_cons, hx, hy]
    exact List.Perm.swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_perm_countP_eq {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.countP p = ys.countP p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y l =>
    simp only [List.countP_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_perm_foldl_eq {op : β → α → β}
    (hcomm : ∀ acc a b, op (op acc a) b = op (op acc b) a)
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldl op init = ys.foldl op init := by
  induction h generalizing init with
  | nil => rfl
  | cons x _ ih => exact ih (op init x)
  | swap x y l => simp only [List.foldl_cons, hcomm]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

theorem list_perm_foldr_eq {op : α → β → β}
    (hcomm : ∀ a b acc, op a (op b acc) = op b (op a acc))
    {xs ys : List α} (h : xs.Perm ys) (init : β) :
    xs.foldr op init = ys.foldr op init := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.foldr_cons, ih]
  | swap x y l => simp [List.foldr_cons, hcomm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem list_perm_any_eq {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.any p = ys.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨a, hm, hp⟩ => ⟨a, h.mem_iff.mp hm, hp⟩,
         fun ⟨a, hm, hp⟩ => ⟨a, h.mem_iff.mpr hm, hp⟩⟩

theorem list_perm_all_eq {xs ys : List α} (h : xs.Perm ys) (p : α → Bool) :
    xs.all p = ys.all p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hx a hm => hx a (h.mem_iff.mpr hm),
         fun hy a hm => hy a (h.mem_iff.mp hm)⟩

private theorem list_eraseDups_mem [BEq α] [LawfulBEq α] (xs : List α) (a : α) :
    a ∈ xs.eraseDups ↔ a ∈ xs := by
  unfold List.eraseDups
  suffices ∀ (l acc : List α), a ∈ List.eraseDups.loop l acc ↔ a ∈ l ∨ a ∈ acc by
    simpa using this xs []
  intro l
  induction l with
  | nil => intro acc; simp [List.eraseDups.loop]
  | cons x xs ih =>
    intro acc
    simp only [List.eraseDups.loop]
    split
    · rename_i hmem
      have hx : x ∈ acc := by
        simpa [List.any_eq_true, beq_iff_eq] using hmem
      rw [ih acc]
      constructor
      · rintro (h | h)
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h
      · rintro (h | h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr hx
          · exact Or.inl h'
        · exact Or.inr h
    · rw [ih (x :: acc)]
      simp [or_assoc, or_left_comm, or_comm]

private theorem list_eraseDups_nodup [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  unfold List.eraseDups
  suffices ∀ (l acc : List α), acc.Nodup → (List.eraseDups.loop l acc).Nodup by
    exact this xs [] List.nodup_nil
  intro l
  induction l with
  | nil =>
    intro acc hacc
    simpa [List.eraseDups.loop] using (List.reverse_perm acc).nodup_iff.mpr hacc
  | cons x xs ih =>
    intro acc hacc
    simp only [List.eraseDups.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      apply ih (x :: acc)
      refine List.nodup_cons.mpr ⟨?_, hacc⟩
      intro hx
      have htrue : List.elem x acc = true := List.elem_eq_true_of_mem hx
      rw [htrue] at hnot
      cases hnot

theorem list_perm_eraseDups [BEq α] [LawfulBEq α] {xs ys : List α} (h : xs.Perm ys) :
    xs.eraseDups.Perm ys.eraseDups := by
  have nodup_perm_of_mem : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
      (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁.Perm l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ hmem
      cases l₂ with
      | nil => exact .nil
      | cons b _ => exact False.elim ((hmem b).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons a l₁ ih =>
      intro l₂ hn1 hn2 hmem
      have ha2 : a ∈ l₂ := (hmem a).mp (List.mem_cons_self ..)
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ha2
      have hl₂' : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
      have hna1 : a ∉ l₁ := (List.nodup_cons.mp hn1).1
      have hnl1 : l₁.Nodup := (List.nodup_cons.mp hn1).2
      have hn2' : (a :: (p ++ q)).Nodup := hl₂'.nodup_iff.mp hn2
      have hna2 : a ∉ p ++ q := (List.nodup_cons.mp hn2').1
      have hnl2' : (p ++ q).Nodup := (List.nodup_cons.mp hn2').2
      have hsub : l₁.Perm (p ++ q) := ih hnl1 hnl2' fun x => by
        constructor
        · intro hx
          have hx2 : x ∈ a :: (p ++ q) := hl₂'.mem_iff.mp ((hmem x).mp (List.mem_cons_of_mem _ hx))
          rcases List.mem_cons.mp hx2 with rfl | hx'
          · exact False.elim (hna1 hx)
          · exact hx'
        · intro hx
          have hx1 : x ∈ a :: l₁ := (hmem x).mpr (hl₂'.mem_iff.mpr (List.mem_cons_of_mem _ hx))
          rcases List.mem_cons.mp hx1 with rfl | hx'
          · exact False.elim (hna2 hx)
          · exact hx'
      exact (hsub.cons a).trans hl₂'.symm
  exact nodup_perm_of_mem (list_eraseDups_nodup xs) (list_eraseDups_nodup ys) fun a => by
    simp only [list_eraseDups_mem]
    exact h.mem_iff

/-! ### `Bag`: unordered finite multiset (`Quotient List.Perm`) -/

/-- An unordered finite multiset (bag) of elements, represented as lists modulo permutation.
Order-dependent operations cannot be defined on a `Bag`, and two bags with the same
element multiplicities are propositionally equal (`=`). -/
def Bag (α : Type u) : Type u := Quotient (List.permSetoid α)

namespace Bag

/-- Construct a `Bag` from a list, forgetting its element order. -/
def ofList (xs : List α) : Bag α :=
  Quotient.mk (List.permSetoid α) xs

/-- The empty bag. -/
def empty : Bag α := ofList []

instance : EmptyCollection (Bag α) := ⟨Bag.empty⟩

/-- A single-element bag. -/
def singleton (x : α) : Bag α := ofList [x]

/-- Add one occurrence of `x` to a bag. -/
def cons (x : α) (b : Bag α) : Bag α :=
  Quotient.liftOn b (fun xs => ofList (x :: xs)) fun _ _ h => Quotient.sound (h.cons x)

/-- Disjoint (additive) union of two bags, summing multiplicities. -/
def add (a b : Bag α) : Bag α :=
  Quotient.liftOn₂ a b (fun xs ys => ofList (xs ++ ys))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (h₁.append h₂)

instance : Add (Bag α) := ⟨Bag.add⟩

/-- A bag containing `n` copies of `x`. -/
def replicate (n : Nat) (x : α) : Bag α :=
  ofList (List.replicate n x)

/-- Two bags constructed from lists are equal iff the lists are permutations. -/
theorem sound {xs ys : List α} (h : xs.Perm ys) : ofList xs = ofList ys :=
  Quotient.sound h

theorem exact {xs ys : List α} (h : ofList xs = ofList ys) : xs.Perm ys :=
  Quotient.exact h

@[simp] theorem ofList_eq_iff {xs ys : List α} : ofList xs = ofList ys ↔ xs.Perm ys :=
  ⟨exact, sound⟩

theorem exists_rep (b : Bag α) : ∃ xs : List α, b = ofList xs :=
  let ⟨xs, h⟩ := Quotient.exists_rep b
  ⟨xs, h.symm⟩

@[elab_as_elim]
theorem inductionOn {motive : Bag α → Prop} (b : Bag α)
    (h : ∀ xs : List α, motive (ofList xs)) : motive b :=
  Quotient.ind h b

@[elab_as_elim]
theorem induction {motive : Bag α → Prop} (b : Bag α)
    (empty : motive ∅)
    (cons : ∀ x (bs : Bag α), motive bs → motive (Bag.cons x bs)) : motive b := by
  induction b using Bag.inductionOn with
  | h xs =>
    induction xs with
    | nil => exact empty
    | cons x xs ih => exact cons x (ofList xs) ih

theorem empty_def : (∅ : Bag α) = ofList [] := rfl
theorem singleton_def (x : α) : singleton x = ofList [x] := rfl
@[simp] theorem empty_eq : (Bag.empty : Bag α) = ∅ := rfl
@[simp] theorem cons_ofList (x : α) (xs : List α) : cons x (ofList xs) = ofList (x :: xs) := rfl
@[simp] theorem add_ofList (xs ys : List α) : ofList xs + ofList ys = ofList (xs ++ ys) := rfl

@[simp] theorem ofList_eq_empty_iff {xs : List α} : ofList xs = ∅ ↔ xs = [] :=
  ⟨fun h => List.perm_nil.mp (exact h), fun h => h ▸ rfl⟩

@[simp] theorem empty_eq_ofList_iff {xs : List α} : (∅ : Bag α) = ofList xs ↔ xs = [] :=
  ⟨fun h => List.perm_nil.mp (exact h.symm), fun h => h ▸ rfl⟩

@[simp] theorem ofList_eq_singleton_iff {xs : List α} {x : α} :
    ofList xs = singleton x ↔ xs = [x] :=
  ⟨fun h => List.perm_singleton.mp (exact h), fun h => h ▸ rfl⟩

@[simp] theorem singleton_eq_ofList_iff {xs : List α} {x : α} :
    singleton x = ofList xs ↔ xs = [x] :=
  ⟨fun h => List.perm_singleton.mp (exact h.symm), fun h => h ▸ rfl⟩

@[simp] theorem add_empty (b : Bag α) : b + ∅ = b := by
  induction b using Bag.inductionOn with
  | h xs =>
    change ofList (xs ++ []) = ofList xs
    rw [List.append_nil]

@[simp] theorem empty_add (b : Bag α) : ∅ + b = b := by
  induction b using Bag.inductionOn with
  | h xs => rfl

theorem add_comm (a b : Bag α) : a + b = b + a := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => exact sound List.perm_append_comm

theorem add_assoc (a b c : Bag α) : (a + b) + c = a + (b + c) := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys =>
      induction c using Bag.inductionOn with
      | h zs =>
        change ofList ((xs ++ ys) ++ zs) = ofList (xs ++ (ys ++ zs))
        rw [List.append_assoc]

theorem add_left_comm (a b c : Bag α) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem cons_eq_singleton_add (x : α) (b : Bag α) : cons x b = singleton x + b := by
  induction b using Bag.inductionOn with
  | h xs => rfl

@[simp] theorem cons_add (x : α) (a b : Bag α) : cons x a + b = cons x (a + b) := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => rfl

/-! ### Core bag operations -/

def map (f : α → β) (b : Bag α) : Bag β :=
  Quotient.liftOn b (fun xs => ofList (xs.map f)) fun _ _ h => Quotient.sound (h.map f)

def filter (p : α → Bool) (b : Bag α) : Bag α :=
  Quotient.liftOn b (fun xs => ofList (xs.filter p)) fun _ _ h => Quotient.sound (h.filter p)

def filterMap (f : α → Option β) (b : Bag α) : Bag β :=
  Quotient.liftOn b (fun xs => ofList (xs.filterMap f))
    fun _ _ h => Quotient.sound (list_perm_filterMap h f)

def flatMap (f : α → Bag β) (b : Bag α) : Bag β :=
  Quotient.liftOn b (fun xs => xs.foldr (fun x acc => f x + acc) ∅) fun _ _ h =>
    list_perm_foldr_eq (fun a b acc => add_left_comm (f a) (f b) acc) h ∅

def length (b : Bag α) : Nat :=
  Quotient.liftOn b List.length fun _ _ h => h.length_eq

abbrev size (b : Bag α) : Nat := b.length

def isEmpty (b : Bag α) : Bool :=
  Quotient.liftOn b List.isEmpty fun xs ys h => by
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => exact False.elim (by have := h.length_eq; simp at this)
    | cons _ _ =>
      cases ys with
      | nil => exact False.elim (by have := h.length_eq; simp at this)
      | cons _ _ => rfl

def countP (p : α → Bool) (b : Bag α) : Nat :=
  Quotient.liftOn b (List.countP p) fun _ _ h => list_perm_countP_eq h p

def count [BEq α] (a : α) (b : Bag α) : Nat :=
  Quotient.liftOn b (List.count a) fun xs ys h => by
    simp only [List.count_eq_countP]
    exact list_perm_countP_eq h (· == a)

def any (b : Bag α) (p : α → Bool) : Bool :=
  Quotient.liftOn b (fun xs => xs.any p) fun _ _ h => list_perm_any_eq h p

def all (b : Bag α) (p : α → Bool) : Bool :=
  Quotient.liftOn b (fun xs => xs.all p) fun _ _ h => list_perm_all_eq h p

def eraseDups [BEq α] [LawfulBEq α] (b : Bag α) : Bag α :=
  Quotient.liftOn b (fun xs => ofList xs.eraseDups)
    fun _ _ h => Quotient.sound (list_perm_eraseDups h)

/-- Fold over a bag with a left-commutative step function. -/
def fold (op : β → α → β) (hcomm : ∀ acc a b, op (op acc a) b = op (op acc b) a)
    (init : β) (b : Bag α) : β :=
  Quotient.liftOn b (fun xs => xs.foldl op init)
    fun _ _ h => list_perm_foldl_eq hcomm h init

/-- Right fold over a bag with a right-commutative step function. -/
def foldr (op : α → β → β) (hcomm : ∀ a b acc, op a (op b acc) = op b (op a acc))
    (init : β) (b : Bag α) : β :=
  Quotient.liftOn b (fun xs => xs.foldr op init)
    fun _ _ h => list_perm_foldr_eq hcomm h init

private def fold1List (op : α → α → α) : List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl op x)

private theorem perm_fold1List (op : α → α → α)
    (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    {xs ys : List α} (h : xs.Perm ys) :
    fold1List op xs = fold1List op ys := by
  have hstep : ∀ acc a b, op (op acc a) b = op (op acc b) a := fun acc a b => by
    rw [hassoc, hcomm a b, ← hassoc]
  induction h with
  | nil => rfl
  | cons x hsub _ =>
    simp only [fold1List, Option.some.injEq]
    exact list_perm_foldl_eq hstep hsub x
  | swap x y l =>
    simp only [fold1List, List.foldl_cons, Option.some.injEq, hcomm y x]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Fold a non-empty bag using a commutative, associative binary operation; `none` on empty. -/
def fold1 (op : α → α → α) (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c)) (b : Bag α) : Option α :=
  Quotient.liftOn b (fold1List op) fun _ _ h => perm_fold1List op hcomm hassoc h

/-- Sum of a bag of natural numbers. -/
def sumNat (b : Bag Nat) : Nat :=
  b.fold (fun acc x => acc + x) (fun acc a b => by dsimp only; omega) 0

/-- Sum of a bag of integers. -/
def sumInt (b : Bag Int) : Int :=
  b.fold (fun acc x => acc + x) (fun acc a b => by dsimp only; omega) 0

/-- Cardinality classification of a bag, allowing safe extraction of a unique element. -/
inductive Card (α : Type u) where
  | empty
  | single (x : α)
  | multiple
  deriving DecidableEq, Repr

private def cardList : List α → Card α
  | [] => .empty
  | [x] => .single x
  | _ :: _ :: _ => .multiple

private theorem perm_cardList {xs ys : List α} (h : xs.Perm ys) :
    cardList xs = cardList ys := by
  cases xs with
  | nil =>
    have := List.perm_nil.mp h.symm
    subst this; rfl
  | cons x xs =>
    cases xs with
    | nil =>
      have := List.perm_singleton.mp h.symm
      subst this; rfl
    | cons x₂ xs =>
      cases ys with
      | nil => have := h.length_eq; simp at this
      | cons y ys =>
        cases ys with
        | nil => have := h.length_eq; simp at this
        | cons y₂ ys => rfl

/-- Inspect whether a bag has 0, 1 (yielding that unique element), or ≥ 2 elements. -/
def card (b : Bag α) : Card α :=
  Quotient.liftOn b cardList fun _ _ h => perm_cardList h

private theorem perm_mapM_option (f : α → Option β) {xs ys : List α} (h : xs.Perm ys) :
    (xs.mapM f).map ofList = (ys.mapM f).map ofList := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.mapM_cons, bind, Option.bind, pure]
    cases hx : f x with
    | none => rfl
    | some v =>
      cases hxs : List.mapM f _ <;> cases hys : List.mapM f _ <;> simp_all
  | swap x y l =>
    simp only [List.mapM_cons, bind, Option.bind, pure]
    cases hx : f x <;> cases hy : f y <;> cases hl : List.mapM f l <;> simp
    exact List.Perm.swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Apply a fallible transformation to every element of a bag; returns `none` if any fails. -/
def mapOption (f : α → Option β) (b : Bag α) : Option (Bag β) :=
  Quotient.liftOn b (fun xs => (xs.mapM f).map ofList) fun _ _ h => perm_mapM_option f h

/-! ### Membership, `Nodup`, and Decidability -/

def mem (a : α) (b : Bag α) : Prop :=
  Quotient.liftOn b (fun xs => a ∈ xs) fun _ _ h => propext h.mem_iff

instance : Membership α (Bag α) := ⟨fun b a => Bag.mem a b⟩

def Nodup (b : Bag α) : Prop :=
  Quotient.liftOn b List.Nodup fun _ _ h => propext h.nodup_iff

/-- Boolean equality on bags, lifted from `List.Perm` decidability for kernel/VM computation. -/
def beq [DecidableEq α] (a b : Bag α) : Bool :=
  Quotient.liftOn₂ a b (fun xs ys => decide (xs.Perm ys)) fun xs₁ xs₂ ys₁ ys₂ h₁ h₂ => by
    simp only [decide_eq_decide]
    exact ⟨fun h => h₁.symm.trans (h.trans h₂), fun h => h₁.trans (h.trans h₂.symm)⟩

theorem beq_iff_eq [DecidableEq α] (a b : Bag α) : a.beq b = true ↔ a = b := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys =>
      change decide (xs.Perm ys) = true ↔ ofList xs = ofList ys
      simp [ofList_eq_iff]

instance [DecidableEq α] : DecidableEq (Bag α) :=
  fun a b => decidable_of_iff (a.beq b = true) (beq_iff_eq a b)

theorem mem_iff_any [DecidableEq α] (x : α) (b : Bag α) :
    x ∈ b ↔ b.any (fun y => decide (y = x)) = true := by
  induction b using Bag.inductionOn with
  | h xs =>
    change x ∈ xs ↔ xs.any (fun y => decide (y = x)) = true
    simp only [List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨_, hm, heq⟩ => heq ▸ hm⟩

instance [DecidableEq α] (x : α) (b : Bag α) : Decidable (x ∈ b) :=
  decidable_of_iff (b.any (fun y => decide (y = x)) = true) (mem_iff_any x b).symm

private def isNodupList [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (y = x))) && isNodupList xs

private theorem isNodupList_iff [DecidableEq α] (xs : List α) :
    isNodupList xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [isNodupList]
  | cons x xs ih =>
    simp only [isNodupList, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq, ih, List.nodup_cons]
    exact ⟨fun ⟨h, hn⟩ => ⟨fun hx => h x hx rfl, hn⟩,
           fun ⟨h, hn⟩ => ⟨fun y hy heq => h (heq ▸ hy), hn⟩⟩

private def isNodup [DecidableEq α] (b : Bag α) : Bool :=
  Quotient.liftOn b isNodupList fun xs ys h => by
    apply Bool.eq_iff_iff.mpr
    rw [isNodupList_iff, isNodupList_iff]
    exact h.nodup_iff

private theorem isNodup_iff [DecidableEq α] (b : Bag α) :
    b.isNodup = true ↔ b.Nodup := by
  induction b using Bag.inductionOn with
  | h xs => exact isNodupList_iff xs

instance [DecidableEq α] (b : Bag α) : Decidable b.Nodup :=
  decidable_of_iff (b.isNodup = true) (isNodup_iff b)

theorem ball_iff_all (b : Bag α) (p : α → Prop) [DecidablePred p] :
    (∀ x ∈ b, p x) ↔ b.all (fun x => decide (p x)) = true := by
  induction b using Bag.inductionOn with
  | h xs =>
    change (∀ x ∈ xs, p x) ↔ xs.all (fun x => decide (p x)) = true
    simp [List.all_eq_true]

instance (b : Bag α) (p : α → Prop) [DecidablePred p] : Decidable (∀ x ∈ b, p x) :=
  decidable_of_iff (b.all (fun x => decide (p x)) = true) (ball_iff_all b p).symm

theorem bex_iff_any (b : Bag α) (p : α → Prop) [DecidablePred p] :
    (∃ x ∈ b, p x) ↔ b.any (fun x => decide (p x)) = true := by
  induction b using Bag.inductionOn with
  | h xs =>
    change (∃ x ∈ xs, p x) ↔ xs.any (fun x => decide (p x)) = true
    simp [List.any_eq_true]

instance (b : Bag α) (p : α → Prop) [DecidablePred p] : Decidable (∃ x ∈ b, p x) :=
  decidable_of_iff (b.any (fun x => decide (p x)) = true) (bex_iff_any b p).symm

/-! ### Relational map over occurrences (`MapRel`) -/

/-- Relate one result to each row in an input list. -/
def listMapRel (f : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => f a b ∧ listMapRel f as bs
  | _, _ => False

/-- Relate one result to each occurrence in an input bag. -/
def MapRel (f : α → β → Prop) (input : Bag α) (output : Bag β) : Prop :=
  ∃ xs ys, input = ofList xs ∧ output = ofList ys ∧ listMapRel f xs ys

theorem listMapRel_exists {f : α → β → Prop} (total : ∀ a, ∃ b, f a b)
    (xs : List α) : ∃ ys, listMapRel f xs ys := by
  induction xs with
  | nil => exact ⟨[], trivial⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := total x
    obtain ⟨ys, hys⟩ := ih
    exact ⟨y :: ys, hy, hys⟩

theorem mapRel_exists {f : α → β → Prop} (total : ∀ a, ∃ b, f a b)
    (input : Bag α) : ∃ output, MapRel f input output := by
  obtain ⟨xs, rfl⟩ := exists_rep input
  obtain ⟨ys, hys⟩ := listMapRel_exists total xs
  exact ⟨ofList ys, xs, ys, rfl, rfl, hys⟩

theorem listMapRel_of_fn {f : α → β → Prop} {g : α → β}
    (h : ∀ a b, f a b ↔ b = g a) (xs : List α) (ys : List β) :
    listMapRel f xs ys ↔ ys = xs.map g := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [listMapRel]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listMapRel]
    | cons y ys =>
      simp only [listMapRel, List.map_cons, List.cons.injEq, h, ih]

theorem mapRel_of_fn {f : α → β → Prop} {g : α → β}
    (h : ∀ a b, f a b ↔ b = g a) (input : Bag α) (output : Bag β) :
    MapRel f input output ↔ output = input.map g := by
  constructor
  · rintro ⟨xs, ys, rfl, rfl, hrel⟩
    rw [(listMapRel_of_fn h xs ys).mp hrel]
    rfl
  · rintro rfl
    obtain ⟨xs, rfl⟩ := exists_rep input
    exact ⟨xs, xs.map g, rfl, rfl, (listMapRel_of_fn h xs (xs.map g)).mpr rfl⟩

/-! ### `@[simp]` reduction & algebraic laws -/

@[simp] theorem map_ofList (f : α → β) (xs : List α) :
    (ofList xs).map f = ofList (xs.map f) := rfl

@[simp] theorem filter_ofList (p : α → Bool) (xs : List α) :
    (ofList xs).filter p = ofList (xs.filter p) := rfl

@[simp] theorem filterMap_ofList (f : α → Option β) (xs : List α) :
    (ofList xs).filterMap f = ofList (xs.filterMap f) := rfl

@[simp] theorem flatMap_ofList (f : α → Bag β) (xs : List α) :
    (ofList xs).flatMap f = xs.foldr (fun x acc => f x + acc) ∅ := rfl

theorem flatMap_ofList_ofList (f : α → List β) (xs : List α) :
    (ofList xs).flatMap (fun x => ofList (f x)) = ofList (xs.flatMap f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flatMap_ofList, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [ih, add_ofList]

@[simp] theorem length_ofList (xs : List α) : (ofList xs).length = xs.length := rfl
@[simp] theorem isEmpty_ofList (xs : List α) : (ofList xs).isEmpty = xs.isEmpty := rfl
@[simp] theorem countP_ofList (p : α → Bool) (xs : List α) : (ofList xs).countP p = xs.countP p := rfl
@[simp] theorem count_ofList [BEq α] (a : α) (xs : List α) :
    (ofList xs).count a = xs.count a := rfl
@[simp] theorem any_ofList (p : α → Bool) (xs : List α) : (ofList xs).any p = xs.any p := rfl
@[simp] theorem all_ofList (p : α → Bool) (xs : List α) : (ofList xs).all p = xs.all p := rfl
@[simp] theorem eraseDups_ofList [BEq α] [LawfulBEq α] (xs : List α) :
    (ofList xs).eraseDups = ofList xs.eraseDups := rfl
@[simp] theorem mem_ofList (x : α) (xs : List α) : (x ∈ ofList xs) ↔ x ∈ xs := Iff.rfl
@[simp] theorem nodup_ofList (xs : List α) : (ofList xs).Nodup ↔ xs.Nodup := Iff.rfl
@[simp] theorem card_ofList (xs : List α) : (ofList xs).card = cardList xs := rfl
@[simp] theorem mapOption_ofList (f : α → Option β) (xs : List α) :
    (ofList xs).mapOption f = (xs.mapM f).map ofList := rfl

@[simp] theorem map_empty (f : α → β) : (∅ : Bag α).map f = ∅ := rfl
@[simp] theorem map_singleton (f : α → β) (x : α) : (singleton x).map f = singleton (f x) := rfl
@[simp] theorem map_cons (f : α → β) (x : α) (b : Bag α) :
    (cons x b).map f = cons (f x) (b.map f) := by
  induction b using Bag.inductionOn with | h xs => rfl

@[simp] theorem map_add (f : α → β) (a b : Bag α) :
    (a + b).map f = a.map f + b.map f := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList, List.map_append]

@[simp] theorem map_id (b : Bag α) : b.map id = b := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem map_id' (b : Bag α) : b.map (fun x => x) = b := map_id b

@[simp] theorem map_map (g : β → γ) (f : α → β) (b : Bag α) :
    (b.map f).map g = b.map (g ∘ f) := by
  induction b using Bag.inductionOn with | h xs => simp [List.map_map]

@[simp] theorem filter_empty (p : α → Bool) : (∅ : Bag α).filter p = ∅ := rfl
@[simp] theorem filter_cons (p : α → Bool) (x : α) (b : Bag α) :
    (cons x b).filter p = if p x then cons x (b.filter p) else b.filter p := by
  induction b using Bag.inductionOn with
  | h xs => cases h : p x <;> simp [h]

@[simp] theorem filter_add (p : α → Bool) (a b : Bag α) :
    (a + b).filter p = a.filter p + b.filter p := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList, List.filter_append]

theorem filter_map (p : β → Bool) (f : α → β) (b : Bag α) :
    (b.map f).filter p = (b.filter (p ∘ f)).map f := by
  induction b using Bag.inductionOn with | h xs => simp [List.filter_map]

@[simp] theorem filter_eq_empty_iff (p : α → Bool) (b : Bag α) :
    b.filter p = ∅ ↔ ∀ x ∈ b, p x = false := by
  induction b using Bag.inductionOn with
  | h xs => simp [List.filter_eq_nil_iff]

@[simp] theorem flatMap_empty (f : α → Bag β) : (∅ : Bag α).flatMap f = ∅ := rfl
@[simp] theorem flatMap_cons (f : α → Bag β) (x : α) (b : Bag α) :
    (cons x b).flatMap f = f x + b.flatMap f := by
  induction b using Bag.inductionOn with | h xs => rfl

@[simp] theorem flatMap_add (f : α → Bag β) (a b : Bag α) :
    (a + b).flatMap f = a.flatMap f + b.flatMap f := by
  induction a using Bag.induction with
  | empty => simp
  | cons x a ih => simp [ih, add_assoc]

@[simp] theorem length_empty : (∅ : Bag α).length = 0 := rfl
@[simp] theorem length_singleton (x : α) : (singleton x).length = 1 := rfl
@[simp] theorem length_cons (x : α) (b : Bag α) : (cons x b).length = b.length + 1 := by
  induction b using Bag.inductionOn with | h xs => rfl
@[simp] theorem length_add (a b : Bag α) : (a + b).length = a.length + b.length := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList]
@[simp] theorem length_map (f : α → β) (b : Bag α) : (b.map f).length = b.length := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem length_eq_zero_iff (b : Bag α) : b.length = 0 ↔ b = ∅ := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem isEmpty_empty : (∅ : Bag α).isEmpty = true := rfl
@[simp] theorem isEmpty_cons (x : α) (b : Bag α) : (cons x b).isEmpty = false := by
  induction b using Bag.inductionOn with | h xs => rfl

@[simp] theorem isEmpty_iff (b : Bag α) : b.isEmpty = true ↔ b = ∅ := by
  induction b using Bag.inductionOn with
  | h xs => cases xs <;> simp

@[simp] theorem isEmpty_map (f : α → β) (b : Bag α) : (b.map f).isEmpty = b.isEmpty := by
  induction b using Bag.inductionOn with
  | h xs => cases xs <;> rfl

@[simp] theorem mem_empty (x : α) : ¬ (x ∈ (∅ : Bag α)) := by
  change ¬ (x ∈ ([] : List α))
  simp

@[simp] theorem mem_singleton (x y : α) : x ∈ singleton y ↔ x = y := by
  change x ∈ [y] ↔ x = y
  simp

@[simp] theorem mem_cons (x y : α) (b : Bag α) : x ∈ cons y b ↔ x = y ∨ x ∈ b := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem mem_add (x : α) (a b : Bag α) : x ∈ a + b ↔ x ∈ a ∨ x ∈ b := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList]

@[simp] theorem mem_map (y : β) (f : α → β) (b : Bag α) :
    y ∈ b.map f ↔ ∃ x ∈ b, f x = y := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem mem_filter (x : α) (p : α → Bool) (b : Bag α) :
    x ∈ b.filter p ↔ x ∈ b ∧ p x = true := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem mem_filterMap (y : β) (f : α → Option β) (b : Bag α) :
    y ∈ b.filterMap f ↔ ∃ x ∈ b, f x = some y := by
  induction b using Bag.inductionOn with | h xs => simp

@[simp] theorem any_eq_true (b : Bag α) (p : α → Bool) :
    b.any p = true ↔ ∃ x ∈ b, p x = true := by
  induction b using Bag.inductionOn with | h xs => simp [List.any_eq_true]

@[simp] theorem any_eq_false (b : Bag α) (p : α → Bool) :
    b.any p = false ↔ ∀ x ∈ b, p x = false := by
  induction b using Bag.inductionOn with | h xs => simp [List.any_eq_false]

@[simp] theorem all_eq_true (b : Bag α) (p : α → Bool) :
    b.all p = true ↔ ∀ x ∈ b, p x = true := by
  induction b using Bag.inductionOn with | h xs => simp [List.all_eq_true]

theorem ext_count [DecidableEq α] {a b : Bag α}
    (h : ∀ x, a.count x = b.count x) : a = b := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys =>
      exact sound (List.perm_iff_count.mpr fun x => h x)

@[simp] theorem count_empty [BEq α] (x : α) :
    (∅ : Bag α).count x = 0 := rfl

@[simp] theorem count_add [BEq α] (x : α) (a b : Bag α) :
    (a + b).count x = a.count x + b.count x := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList, List.count_append]

theorem count_filter [BEq α] [LawfulBEq α] (x : α) (p : α → Bool) (b : Bag α) :
    (b.filter p).count x = if p x then b.count x else 0 := by
  induction b using Bag.inductionOn with
  | h xs =>
    cases hp : p x <;> simp [hp, List.count_filter]
    apply List.count_eq_zero.mpr
    simp [hp]

theorem count_map [BEq β] [LawfulBEq β] (y : β) (f : α → β) (b : Bag α) :
    (b.map f).count y = b.countP (fun x => f x == y) := by
  induction b using Bag.inductionOn with
  | h xs => simp [List.count_eq_countP, Function.comp_def]

@[simp] theorem countP_empty (p : α → Bool) : (∅ : Bag α).countP p = 0 := rfl
@[simp] theorem countP_cons (p : α → Bool) (x : α) (b : Bag α) :
    (cons x b).countP p = b.countP p + if p x then 1 else 0 := by
  induction b using Bag.inductionOn with | h xs => simp [List.countP_cons]
@[simp] theorem countP_add (p : α → Bool) (a b : Bag α) :
    (a + b).countP p = a.countP p + b.countP p := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList, List.countP_append]

@[simp] theorem nodup_empty : (∅ : Bag α).Nodup := List.nodup_nil
@[simp] theorem nodup_cons (x : α) (b : Bag α) : (cons x b).Nodup ↔ x ∉ b ∧ b.Nodup := by
  induction b using Bag.inductionOn with | h xs => simp [List.nodup_cons]

@[simp] theorem filterMap_empty (f : α → Option β) : (∅ : Bag α).filterMap f = ∅ := rfl
@[simp] theorem filterMap_cons (f : α → Option β) (x : α) (b : Bag α) :
    (cons x b).filterMap f = match f x with | none => b.filterMap f | some y => cons y (b.filterMap f) := by
  induction b using Bag.inductionOn with
  | h xs => cases h : f x <;> simp [List.filterMap_cons, h]
@[simp] theorem filterMap_add (f : α → Option β) (a b : Bag α) :
    (a + b).filterMap f = a.filterMap f + b.filterMap f := by
  induction a using Bag.inductionOn with
  | h xs =>
    induction b using Bag.inductionOn with
    | h ys => simp [add_ofList, List.filterMap_append]

@[simp] theorem mapOption_empty (f : α → Option β) : (∅ : Bag α).mapOption f = some ∅ := rfl
@[simp] theorem mapOption_cons (f : α → Option β) (x : α) (b : Bag α) :
    (cons x b).mapOption f = (do let y ← f x; let ys ← b.mapOption f; pure (cons y ys)) := by
  induction b using Bag.inductionOn with
  | h xs =>
    simp only [cons_ofList, mapOption_ofList, List.mapM_cons, bind, Option.bind, pure]
    cases f x <;> cases List.mapM f xs <;> rfl

/-- Flatten a bag of bags (additive union of all inner bags), mirroring `Multiset.join`. -/
def join (bs : Bag (Bag α)) : Bag α :=
  bs.flatMap id

@[simp] theorem join_empty : join (∅ : Bag (Bag α)) = ∅ := rfl
@[simp] theorem join_cons (a : Bag α) (bs : Bag (Bag α)) :
    join (cons a bs) = a + join bs := flatMap_cons id a bs
@[simp] theorem join_add (a b : Bag (Bag α)) :
    join (a + b) = join a + join b := flatMap_add id a b

@[simp] theorem mem_flatMap (y : β) (f : α → Bag β) (b : Bag α) :
    y ∈ b.flatMap f ↔ ∃ x ∈ b, y ∈ f x := by
  induction b using Bag.induction with
  | empty => simp
  | cons x bs ih =>
    simp only [flatMap_cons, mem_add, mem_cons, ih]
    constructor
    · rintro (hy | ⟨a, ha, hya⟩)
      · exact ⟨x, Or.inl rfl, hy⟩
      · exact ⟨a, Or.inr ha, hya⟩
    · rintro ⟨a, rfl | ha, hya⟩
      · exact Or.inl hya
      · exact Or.inr ⟨a, ha, hya⟩

@[simp] theorem mem_eraseDups [BEq α] [LawfulBEq α] (x : α) (b : Bag α) :
    x ∈ b.eraseDups ↔ x ∈ b := by
  induction b using Bag.inductionOn with
  | h xs => exact list_eraseDups_mem xs x

theorem eraseDups_nodup [BEq α] [LawfulBEq α] (b : Bag α) : b.eraseDups.Nodup := by
  induction b using Bag.inductionOn with
  | h xs => exact list_eraseDups_nodup xs

theorem filter_filter (p q : α → Bool) (b : Bag α) :
    (b.filter p).filter q = b.filter (fun x => p x && q x) := by
  induction b using Bag.inductionOn with
  | h xs =>
    simp only [filter_ofList, List.filter_filter]
    have hpred : (fun a => q a && p a) = (fun x => p x && q x) := funext fun x => Bool.and_comm (q x) (p x)
    rw [hpred]

theorem map_congr {f g : α → β} {b : Bag α} (h : ∀ x ∈ b, f x = g x) :
    b.map f = b.map g := by
  induction b using Bag.induction with
  | empty => rfl
  | cons x bs ih =>
    simp only [map_cons]
    rw [h x (mem_cons .. |>.mpr (Or.inl rfl)),
        ih (fun y hy => h y (mem_cons .. |>.mpr (Or.inr hy)))]

theorem filter_congr {p q : α → Bool} {b : Bag α} (h : ∀ x ∈ b, p x = q x) :
    b.filter p = b.filter q := by
  induction b using Bag.induction with
  | empty => rfl
  | cons x bs ih =>
    simp only [filter_cons]
    rw [h x (mem_cons .. |>.mpr (Or.inl rfl)),
        ih (fun y hy => h y (mem_cons .. |>.mpr (Or.inr hy)))]

theorem flatMap_congr {f g : α → Bag β} {b : Bag α} (h : ∀ x ∈ b, f x = g x) :
    b.flatMap f = b.flatMap g := by
  induction b using Bag.induction with
  | empty => rfl
  | cons x bs ih =>
    simp only [flatMap_cons]
    rw [h x (mem_cons .. |>.mpr (Or.inl rfl)),
        ih (fun y hy => h y (mem_cons .. |>.mpr (Or.inr hy)))]

end Bag

/-- Bag literal syntax (parallel to `row[...]`):
- `bag[]` → `Bag.empty`
- `bag[a, b, c]` → `Bag.ofList [a, b, c]` -/
syntax "bag[" term,* "]" : term

macro_rules
  | `(bag[]) => `(FlameCore.Bag.empty)
  | `(bag[$xs,*]) => `(FlameCore.Bag.ofList [$xs,*])

end FlameCore
