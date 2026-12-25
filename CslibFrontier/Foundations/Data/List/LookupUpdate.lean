/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Nodup
public import Mathlib.Logic.Function.Basic
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Function.update bridges and order-preserving in-place updates for association lists

## Main definitions

* `Cslib.ForMathlib.List.upsertAssoc`: order-preserving in-place association-list update (replaces
  the first matching key in place or appends at the end if absent).

## Main results

* `Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.lookup_isSome_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.lookup_getD_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.lookup_pair_cons`,
  `Cslib.ForMathlib.List.lookup_pair_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.lookup_pair_cons_map_eq_functionUpdate`: extending an association
  list updates `List.lookup` (and its `isSome` / `getD` / curried pair and mapped projections)
  via `Function.update` or curried pair lookup.
* `Cslib.ForMathlib.List.contains_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.contains_pair_cons_eq_functionUpdate`,
  `Cslib.ForMathlib.List.contains_pair_cons_ite_eq_functionUpdate`: extending a list (or pair
  list) updates `List.contains` (and curried pair containment / `ite` projections) via
  `Function.update`.
* `Cslib.ForMathlib.List.comp_functionUpdate_pair`: post-composing a function with a
  two-coordinate curried `Function.update` distributes it into the updated value.
* `Cslib.ForMathlib.List.lookup_upsertAssoc`: lookup law for `upsertAssoc`.
* `Cslib.ForMathlib.List.lookup_map_pair`: key-dependent value projection commutes with
  `List.lookup`.
* `Cslib.ForMathlib.List.map_pair_upsertAssoc`, `Cslib.ForMathlib.List.map_upsertAssoc`:
  key-dependent and value-only projections commute with `upsertAssoc`.
* `Cslib.ForMathlib.List.mem_upsertAssoc_cases`: membership in `upsertAssoc k v xs` is either
  `(k, v)` or already in `xs`.
* `Cslib.ForMathlib.List.upsertAssoc_eq_idx`: non-recursive `zipIdx` characterization of
  `upsertAssoc`.
* `Cslib.ForMathlib.List.upsertAssoc_eq_append_of_notMem`,
  `Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem`,
  `Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem`,
  `Cslib.ForMathlib.List.nodup_map_fst_upsertAssoc`: fresh-key append, key-list evolution, and
  `Nodup` preservation for `upsertAssoc`.
-/

public section

/-- Looking up in an association list extended by an entry equals a `Function.update`. -/
theorem Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate {α β : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (b : β) (l : List (α × β)) :
    (fun x => ((k, b) :: l).lookup x) = Function.update (fun x => l.lookup x) k (some b) := by
  funext x
  simp [List.lookup_cons_eq_ite, Function.update]

/-- Containment in a list extended by an entry equals a `Function.update` to `true`. -/
theorem Cslib.ForMathlib.List.contains_cons_eq_functionUpdate {α : Type*} [BEq α] [LawfulBEq α]
    [DecidableEq α] (k : α) (l : List α) :
    (fun x => (k :: l).contains x) = Function.update (fun x => l.contains x) k true := by
  funext x
  by_cases h : x = k <;> simp [Function.update, h]

/-- Checking `isSome` on an association list extended by an entry equals a `Function.update`
to `true`. -/
theorem Cslib.ForMathlib.List.lookup_isSome_cons_eq_functionUpdate {α β : Type*} [BEq α]
    [LawfulBEq α] [DecidableEq α] (k : α) (b : β) (l : List (α × β)) :
    (fun x => (((k, b) :: l).lookup x).isSome) =
      Function.update (fun x => (l.lookup x).isSome) k true := by
  funext x
  by_cases h : x = k <;> simp [List.lookup_cons_eq_ite, Function.update, h]

/-- Projecting `getD d` on an association list extended by an entry equals a `Function.update`
to `b`. -/
theorem Cslib.ForMathlib.List.lookup_getD_cons_eq_functionUpdate {α β : Type*} [BEq α]
    [LawfulBEq α] [DecidableEq α] (k : α) (b d : β) (l : List (α × β)) :
    (fun x => (((k, b) :: l).lookup x).getD d) =
      Function.update (fun x => (l.lookup x).getD d) k b := by
  funext x
  by_cases h : x = k <;> simp [List.lookup_cons_eq_ite, Function.update, h]

/-- Curried lookup in a pair-keyed association list extended by `((a, b), v)`. -/
theorem Cslib.ForMathlib.List.lookup_pair_cons {α β γ : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (v : γ) (l : List ((α × β) × γ)) :
    (fun a' b' => (((a, b), v) :: l).lookup (a', b')) =
      fun a' b' => if a' = a ∧ b' = b then some v else l.lookup (a', b') := by
  funext a' b'
  simp [List.lookup_cons_eq_ite, Prod.ext_iff]

/-- Prepending `((a, b), v)` to a pair-keyed association list updates curried lookup via
`Function.update`. -/
theorem Cslib.ForMathlib.List.lookup_pair_cons_eq_functionUpdate {α β γ : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (v : γ) (l : List ((α × β) × γ)) :
    (fun a' b' => (((a, b), v) :: l).lookup (a', b')) =
      Function.update (fun a' b' => l.lookup (a', b')) a
        (Function.update (fun b' => l.lookup (a, b')) b (some v)) :=
  (congrArg Function.curry
    (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate (a, b) v l)).trans
    (Function.curry_update (fun x => l.lookup x) (a, b) (some v))

/-- Prepending `(a, b)` to a pair list updates curried containment via `Function.update`. -/
theorem Cslib.ForMathlib.List.contains_pair_cons_eq_functionUpdate {α β : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (l : List (α × β)) :
    (fun a' b' => ((a, b) :: l).contains (a', b')) =
      Function.update (fun a' b' => l.contains (a', b')) a
        (Function.update (fun b' => l.contains (a, b')) b true) :=
  (congrArg Function.curry
    (Cslib.ForMathlib.List.contains_cons_eq_functionUpdate (a, b) l)).trans
    (Function.curry_update (fun x => l.contains x) (a, b) true)

/-- Post-composing `f` onto a two-coordinate curried `Function.update` distributes `f` into the
updated value. -/
theorem Cslib.ForMathlib.List.comp_functionUpdate_pair {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] (f : γ → δ) (g : α → β → γ)
    (a : α) (b : β) (v : γ) :
    (fun a' b' => f (Function.update g a (Function.update (g a) b v) a' b')) =
      Function.update (fun a' b' => f (g a' b')) a
        (Function.update (fun b' => f (g a b')) b (f v)) :=
  (congrArg (fun k => Function.curry (f ∘ k)) (Function.uncurry_update_update g a b v)).trans
    ((congrArg Function.curry (Function.comp_update f (Function.uncurry g) (a, b) v)).trans
      (Function.curry_update (f ∘ Function.uncurry g) (a, b) (f v)))

/-- Prepending `((a, b), v)` to a pair-keyed association list and mapping `f` over curried lookup
updates via `Function.update`. -/
theorem Cslib.ForMathlib.List.lookup_pair_cons_map_eq_functionUpdate {α β γ δ : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] [DecidableEq α] [DecidableEq β]
    (f : γ → δ) (a : α) (b : β) (v : γ) (l : List ((α × β) × γ)) :
    (fun a' b' => ((((a, b), v) :: l).lookup (a', b')).map f) =
      Function.update (fun a' b' => (l.lookup (a', b')).map f) a
        (Function.update (fun b' => (l.lookup (a, b')).map f) b (some (f v))) :=
  (congrArg (fun g a' b' => (g a' b').map f)
    (Cslib.ForMathlib.List.lookup_pair_cons_eq_functionUpdate a b v l)).trans
    (Cslib.ForMathlib.List.comp_functionUpdate_pair (Option.map f)
      (fun a' b' => l.lookup (a', b')) a b (some v))

/-- Branching on curried containment in a pair list extended by `(a, b)` updates via
`Function.update`. -/
theorem Cslib.ForMathlib.List.contains_pair_cons_ite_eq_functionUpdate {α β γ : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (l : List (α × β)) (x y : γ) :
    (fun a' b' => if ((a, b) :: l).contains (a', b') then x else y) =
      Function.update (fun a' b' => if l.contains (a', b') then x else y) a
        (Function.update (fun b' => if l.contains (a, b') then x else y) b x) :=
  (congrArg (fun g a' b' => if g a' b' then x else y)
    (Cslib.ForMathlib.List.contains_pair_cons_eq_functionUpdate a b l)).trans
    (Cslib.ForMathlib.List.comp_functionUpdate_pair (fun c => if c then x else y)
      (fun a' b' => l.contains (a', b')) a b true)

/-- Upsert `(k, v)` into an association list in place: replaces the first entry with key `k`,
or appends `(k, v)` at the end when `k` is absent, preserving insertion order without growing
duplicates on updates. -/
@[expose] def Cslib.ForMathlib.List.upsertAssoc {α β : Type*} [DecidableEq α] (k : α) (v : β) :
    List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' = k then (k, v) :: rest else (k', v') :: upsertAssoc k v rest

/-- Looking up `k'` in `upsertAssoc k v xs` returns `some v` when `k' = k` and `xs.lookup k'`
otherwise. -/
@[simp, scoped grind =] theorem Cslib.ForMathlib.List.lookup_upsertAssoc {α β : Type*}
    [BEq α] [LawfulBEq α] [DecidableEq α] (k k' : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).lookup k' =
      if k' = k then some v else xs.lookup k' := by
  induction xs with
  | nil => simp [Cslib.ForMathlib.List.upsertAssoc, List.lookup_cons_eq_ite]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc]
    by_cases ha : a = k
    · subst ha
      by_cases hka : k' = a <;> simp [hka, List.lookup_cons_eq_ite]
    · simp only [ha, ↓reduceIte, List.lookup_cons_eq_ite, ih]
      by_cases hka : k' = a
      · subst hka
        simp only [ha, ↓reduceIte]
      · simp only [hka, ↓reduceIte]

/-- Key-dependent value projection commutes with `List.lookup` at every key `k`. -/
theorem Cslib.ForMathlib.List.lookup_map_pair {α β γ : Type*} [BEq α] [LawfulBEq α]
    (f : α → β → γ) (xs : List (α × β)) (k : α) :
    (xs.map fun e => (e.1, f e.1 e.2)).lookup k = (xs.lookup k).map (f k) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.lookup_cons]
    cases h : (k == a)
    · simp only [ih]
    · simp only [beq_iff_eq.mp h, Option.map_some]

/-- Key-dependent value projection commutes with `upsertAssoc`. -/
theorem Cslib.ForMathlib.List.map_pair_upsertAssoc {α β γ : Type*} [DecidableEq α]
    (f : α → β → γ) (k : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).map (fun e => (e.1, f e.1 e.2)) =
      Cslib.ForMathlib.List.upsertAssoc k (f k v) (xs.map fun e => (e.1, f e.1 e.2)) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc, List.map_cons]
    split_ifs <;> simp only [List.map_cons, ih]

/-- Value projection commutes with `upsertAssoc`. -/
@[simp] theorem Cslib.ForMathlib.List.map_upsertAssoc {α β γ : Type*} [DecidableEq α]
    (f : β → γ) (k : α) (v : β) (xs : List (α × β)) :
    (Cslib.ForMathlib.List.upsertAssoc k v xs).map (fun e => (e.1, f e.2)) =
      Cslib.ForMathlib.List.upsertAssoc k (f v) (xs.map (fun e => (e.1, f e.2))) :=
  Cslib.ForMathlib.List.map_pair_upsertAssoc (fun _ => f) k v xs

/-- Every entry of `upsertAssoc k v xs` is either the newly written `(k, v)` or an existing entry
of `xs`. -/
theorem Cslib.ForMathlib.List.mem_upsertAssoc_cases {α β : Type*} [DecidableEq α]
    {k : α} {v : β} {xs : List (α × β)} {e : α × β}
    (h : e ∈ Cslib.ForMathlib.List.upsertAssoc k v xs) :
    e = (k, v) ∨ e ∈ xs := by
  induction xs with
  | nil =>
    simp only [Cslib.ForMathlib.List.upsertAssoc, List.mem_singleton] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ ht)
    · rcases List.mem_cons.mp h with rfl | ht
      · exact Or.inr (List.mem_cons_self ..)
      · exact (ih ht).imp_right (List.mem_cons_of_mem _)

/-- Non-recursive `zipIdx` characterization of `upsertAssoc`: find the first index matching key `k`
and replace that entry in place, or append `(k, v)` if absent. -/
theorem Cslib.ForMathlib.List.upsertAssoc_eq_idx {α β : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (k : α) (v : β) (xs : List (α × β)) :
    Cslib.ForMathlib.List.upsertAssoc k v xs =
      match (xs.zipIdx.find? fun ((k', _), _) => k' == k).map Prod.snd with
      | none => xs ++ [(k, v)]
      | some j => xs.zipIdx.map fun (e, i) => if i == j then (k, v) else e := by
  have hgen : ∀ (n : ℕ) (ys : List (α × β)),
      Cslib.ForMathlib.List.upsertAssoc k v ys =
        match ((ys.zipIdx n).find? fun ((k', _), _) => k' == k).map Prod.snd with
        | none => ys ++ [(k, v)]
        | some j => (ys.zipIdx n).map fun (e, i) => if i == j then (k, v) else e := by
    intro n ys
    induction ys generalizing n with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [Cslib.ForMathlib.List.upsertAssoc, List.zipIdx_cons, List.find?_cons]
      by_cases h : k' = k
      · subst h
        have hnone : ∀ (m : ℕ) (zs : List (α × β)), m > n →
            ((zs.zipIdx m).map fun (e, i) => if i == n then (k', v) else e) = zs := by
          intro m zs hm
          induction zs generalizing m with
          | nil => rfl
          | cons z zs' ihz =>
            simp only [List.zipIdx_cons, List.map_cons,
              show (m == n) = false from beq_false_of_ne (by omega), Bool.false_eq_true, ↓reduceIte]
            exact congrArg (z :: ·) (ihz (m + 1) (by omega))
        simp only [beq_self_eq_true, Option.map_some, List.map_cons, ↓reduceIte,
          hnone (n + 1) tl (by omega)]
      · have hne : (k' == k) = false := beq_false_of_ne h
        simp only [h, ↓reduceIte, hne, ih (n + 1)]
        cases hfind : (tl.zipIdx (n + 1)).find? fun ((k', _), _) => k' == k with
        | none => rfl
        | some entry =>
          have hge : n + 1 ≤ entry.2 :=
            List.le_snd_of_mem_zipIdx (List.mem_of_find?_eq_some hfind)
          simp only [Option.map_some, List.map_cons,
            show (n == entry.2) = false from beq_false_of_ne (by omega), Bool.false_eq_true,
            ↓reduceIte]
  exact hgen 0 xs

/-- Updating an existing key via `upsertAssoc` leaves the key list `l.map Prod.fst` unchanged. -/
theorem Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : k ∈ l.map Prod.fst) :
    (Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [Cslib.ForMathlib.List.upsertAssoc]
    by_cases hk : k' = k
    · subst hk
      simp
    · simp only [hk, ↓reduceIte, List.map_cons]
      have htl : k ∈ tl.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left (Ne.symm hk)
      exact congrArg (k' :: ·) (ih htl)

/-- Inserting a fresh key via `upsertAssoc` appends `(k, v)` to the end of `l`. -/
theorem Cslib.ForMathlib.List.upsertAssoc_eq_append_of_notMem {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : k ∉ l.map Prod.fst) :
    Cslib.ForMathlib.List.upsertAssoc k v l = l ++ [(k, v)] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    have hne : k' ≠ k := fun heq => h (by simp [heq])
    have htl : k ∉ tl.map Prod.fst := fun hm => h (by simp [hm])
    simp only [Cslib.ForMathlib.List.upsertAssoc, hne, ↓reduceIte, List.cons_append]
    exact congrArg ((k', v') :: ·) (ih htl)

/-- Inserting a fresh key via `upsertAssoc` appends that key to `l.map Prod.fst`. -/
theorem Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : k ∉ l.map Prod.fst) :
    (Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst = l.map Prod.fst ++ [k] := by
  rw [Cslib.ForMathlib.List.upsertAssoc_eq_append_of_notMem k v l h, List.map_append]
  rfl

/-- `upsertAssoc` preserves uniqueness of keys `(l.map Prod.fst).Nodup`. -/
theorem Cslib.ForMathlib.List.nodup_map_fst_upsertAssoc {α β : Type*} [DecidableEq α]
    (k : α) (v : β) (l : List (α × β)) (h : (l.map Prod.fst).Nodup) :
    ((Cslib.ForMathlib.List.upsertAssoc k v l).map Prod.fst).Nodup := by
  by_cases hm : k ∈ l.map Prod.fst
  · rw [Cslib.ForMathlib.List.map_fst_upsertAssoc_of_mem k v l hm]
    exact h
  · rw [Cslib.ForMathlib.List.map_fst_upsertAssoc_of_notMem k v l hm, List.nodup_append]
    refine ⟨h, List.nodup_singleton k, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact fun heq => hm (heq ▸ ha)
