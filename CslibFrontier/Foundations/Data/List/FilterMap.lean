/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.Function.Basic

/-!
# `filterMap` and guarded `flatMap` as a filter followed by a map

`l.filterMap f` keeps the elements on which `f` is defined and maps them by `f`, read with any
default (`Cslib.ForMathlib.List.filterMap_eq_map_filter`). This is the form that list combinators
which filter and map separately compute. Likewise a `flatMap` whose block is guarded by
`if p a then f a else []` filters by `p` first (`Cslib.ForMathlib.List.flatMap_ite`).

## Main results

* `Cslib.ForMathlib.List.filterMap_eq_map_filter`: `l.filterMap f` is `l.filter (f · |>.isSome)`
  mapped by `(f · |>.getD d)`.
* `Cslib.ForMathlib.List.filterMap_eq_flatMap`: `l.filterMap f` is `l.flatMap` mapping `none` to
  `[]` and `some b` to `[b]`.
* `Cslib.ForMathlib.List.flatMap_ite`: a `flatMap` with blocks guarded by `p` is a `flatMap` over
  `l.filter p`.
* `Cslib.ForMathlib.List.getElem?_filterMap_of_forall_isSome`,
  `Cslib.ForMathlib.List.take_filterMap_of_forall_isSome`: when `f` is defined on every element,
  `filterMap f` preserves positions, so it commutes with indexing and with `take`.
* `Cslib.ForMathlib.List.sum_map_filterMap`: summing `f` over `l.filterMap g` equals summing
  `a ↦ (g a).elim 0 f` over `l`.
* `Cslib.ForMathlib.List.sum_map_filterMap_le`: a sum over the values of `filterMap f` is at most a
  sum over the list that bounds every value.
* `Cslib.ForMathlib.List.filterMap_lookup_eq_map_of_nodup`,
  `Cslib.ForMathlib.List.eq_of_filterMap_nodup`,
  `Cslib.ForMathlib.List.perm_cons_filterMap_filter_update_none`,
  `Cslib.ForMathlib.List.length_filterMap_add_filter_isNone`: `Nodup` lookup recovery,
  injectivity from `(l.filterMap f).Nodup`, permuting a distinguished key's `filterMap` value
  to the front, and length partitioning between `filterMap` and `isNone` entries.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

/-- `filterMap` is a filter by definedness followed by a map, read with any default. -/
theorem filterMap_eq_map_filter {α β : Type*} (l : List α) (f : α → Option β) (d : β) :
    l.filterMap f = (l.filter fun a => (f a).isSome).map fun a => (f a).getD d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a <;> simp [h, ih]

/-- `filterMap` as a `flatMap` mapping `none` to `[]` and `some b` to `[b]`. -/
theorem filterMap_eq_flatMap {α β : Type*} (l : List α) (f : α → Option β) :
    l.filterMap f = l.flatMap fun a => (f a).elim [] (fun b => [b]) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

/-- A `flatMap` whose blocks are guarded by `p` (empty where `p` fails) is a `flatMap` over the
elements satisfying `p`. With singleton blocks, rewrite further by `← List.map_eq_flatMap`. -/
theorem flatMap_ite {α β : Type*} (l : List α) (p : α → Prop) [DecidablePred p]
    (f : α → List β) : (l.flatMap fun a => if p a then f a else []) = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- When `f` is defined on every element, indexing `l.filterMap f` is indexing `l` and
applying `f`. -/
theorem getElem?_filterMap_of_forall_isSome {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ i : ℕ, (l.filterMap f)[i]? = l[i]?.bind f
  | [], _, _ => rfl
  | a :: l, h, i => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (mem_cons_self ..))
    rw [filterMap_cons_some hb]
    cases i with
    | zero => simp [hb]
    | succ i =>
      simpa using getElem?_filterMap_of_forall_isSome (fun v hv => h v (mem_cons_of_mem _ hv)) i

/-- When `f` is defined on every element, `filterMap f` commutes with `take`. -/
theorem take_filterMap_of_forall_isSome {α β : Type*} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, (f a).isSome) → ∀ r : ℕ,
      (l.filterMap f).take r = (l.take r).filterMap f
  | [], _, _ => by simp
  | a :: l, h, r => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h a (mem_cons_self ..))
    cases r with
    | zero => simp
    | succ r =>
      rw [filterMap_cons_some hb, take_succ_cons, take_succ_cons, filterMap_cons_some hb,
        take_filterMap_of_forall_isSome (fun v hv => h v (mem_cons_of_mem _ hv)) r]

/-- Summing `f` over `l.filterMap g` equals summing `a ↦ (g a).elim 0 f` over `l`. -/
theorem sum_map_filterMap {α β M : Type*} [AddZeroClass M] (l : List α)
    (g : α → Option β) (f : β → M) :
    ((l.filterMap g).map f).sum = (l.map fun a => (g a).elim 0 f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : g a <;> simp [h, ih]

/-- A sum over the values of `filterMap f` is at most a sum over the list when every value `b` of
`f a` has `C b ≤ D a`. -/
theorem sum_map_filterMap_le {α β : Type*} {f : α → Option β} {C : β → ℕ} {D : α → ℕ}
    (h : ∀ a b, f a = some b → C b ≤ D a) (l : List α) :
    ((l.filterMap f).map C).sum ≤ (l.map D).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hf : f a with
    | none => simpa [filterMap_cons, hf] using ih.trans (Nat.le_add_left _ _)
    | some b => simpa [filterMap_cons, hf] using Nat.add_le_add (h a b hf) ih

/-- Filtering a `Nodup` key list through `l.lookup` recovers `l.map`. -/
theorem filterMap_lookup_eq_map_of_nodup {α β γ : Type*} [DecidableEq α]
    (l : List (α × β)) (f : β → γ) (hnd : (l.map Prod.fst).Nodup) :
    (l.map Prod.fst).filterMap (fun k => (l.lookup k).map fun r => (k, f r)) =
      l.map (fun e => (e.1, f e.2)) := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hnm, hnd'⟩
    simp only [List.map_cons, List.filterMap_cons, List.lookup_cons_self, Option.map_some]
    congr 1
    rw [← ih hnd']
    exact List.filterMap_congr rfl fun k' hk' => by
      have hne : k' ≠ k := fun heq => hnm (heq ▸ hk')
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]

/-- Injectivity of `f` on elements of `l` whenever `(l.filterMap f).Nodup`. -/
theorem eq_of_filterMap_nodup {α β : Type*}
    {l : List α} {f : α → Option β} (hnd : (l.filterMap f).Nodup)
    {x₁ x₂ : α} {v : β} (h₁ : x₁ ∈ l) (h₂ : x₂ ∈ l)
    (hf₁ : f x₁ = some v) (hf₂ : f x₂ = some v) : x₁ = x₂ := by
  rw [filterMap_eq_map_filter l f v] at hnd
  exact List.inj_on_of_nodup_map hnd
    (List.mem_filter.mpr ⟨h₁, by simp [hf₁]⟩)
    (List.mem_filter.mpr ⟨h₂, by simp [hf₂]⟩)
    (by simp [hf₁, hf₂])

/-- Extracting a `some v` entry at a member `q ∈ l` of a `Nodup` list to the front permutes
`l.filterMap f`. -/
theorem perm_cons_filterMap_filter_update_none {α β : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → Option β) (q : α) (v : β)
    (hm : q ∈ l) (hf : f q = some v) :
    List.Perm (v :: (l.filter (· != q)).filterMap (Function.update f q none)) (l.filterMap f) := by
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    simp only [List.nodup_cons] at hnd
    by_cases hq : hd = q
    · subst hq
      have hfilt : tl.filter (· != hd) = tl :=
        List.filter_eq_self.mpr fun x hx => bne_iff_ne.mpr fun heq => hnd.1 (heq ▸ hx)
      have hfm : tl.filterMap (Function.update f hd none) = tl.filterMap f :=
        List.filterMap_congr rfl fun x hx => by
          have hne : x ≠ hd := fun heq => hnd.1 (heq ▸ hx)
          rw [Function.update_of_ne hne]
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, hf, hfilt, hfm]
      exact List.Perm.refl _
    · have htl : q ∈ tl := (List.mem_cons.mp hm).resolve_left (Ne.symm hq)
      have hbne : (hd != q) = true := bne_iff_ne.mpr hq
      simp only [List.filter_cons, hbne, ↓reduceIte, List.filterMap_cons, Function.update_of_ne hq]
      cases hfd : f hd with
      | none => exact ih hnd.2 htl
      | some w => exact (List.Perm.swap w v _).trans (List.Perm.cons w (ih hnd.2 htl))

/-- Partitioning a list by `f`: the length of `l.filterMap f` plus the number of elements where `f`
returns `none` equals `l.length`. -/
theorem length_filterMap_add_filter_isNone {α β : Type*} (l : List α) (f : α → Option β) :
    (l.filterMap f).length + (l.filter fun x => (f x).isNone).length = l.length := by
  rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
  simpa only [show ∀ x : α, decide (¬(f x).isSome = true) = (f x).isNone from
    fun x => by cases f x <;> rfl] using
    (List.length_eq_countP_add_countP (l := l) (fun x => (f x).isSome)).symm

end Cslib.ForMathlib.List
