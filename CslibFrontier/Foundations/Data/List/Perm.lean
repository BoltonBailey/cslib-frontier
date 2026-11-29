/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# List permutations and keys

If `l` is a permutation of `l'.map f`, some permutation of `l'` maps onto `l` exactly. This
reorders a list of objects to follow a given order of their images: for example, the trees of a
forest in the order in which a linked list visits their roots.

## Main results

* `List.Perm.exists_perm_map_eq`: the lifted permutation.
* `List.flatMap_filter_key_perm`: gathering a list into buckets indexed by distinct keys
  preserves all entries and their multiplicities.
-/

public section

namespace List

/-- If `l` is a permutation of `l'.map f`, some permutation of `l'` maps onto `l` exactly. -/
theorem Perm.exists_perm_map_eq {α β : Type*} {f : α → β} :
    ∀ {l : List β} {l' : List α}, l.Perm (l'.map f) → ∃ l'' : List α, l''.Perm l' ∧ l''.map f = l
  | [], l', h => ⟨[], by simpa using (List.perm_nil.mp h.symm).symm, rfl⟩
  | b :: l, l', h => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.subset List.mem_cons_self)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have hl : l.Perm ((l₁ ++ l₂).map f) := (List.perm_cons (f a)).mp (h.trans (by simp))
    obtain ⟨l'', hp, rfl⟩ := exists_perm_map_eq hl
    exact ⟨a :: l'', (hp.cons a).trans List.perm_middle.symm, rfl⟩

/-- Gathering the buckets of a list in a duplicate-free order that covers all its keys
permutes the original list. -/
theorem flatMap_filter_key_perm {α κ : Type*} [DecidableEq κ] {keys : List κ}
    {xs : List α} (key : α → κ) (hkeys : keys.Nodup) (hcover : ∀ a ∈ xs, key a ∈ keys) :
    (keys.flatMap fun k => xs.filter fun a => key a = k).Perm xs := by
  classical
  rw [perm_iff_count]
  intro a
  rw [count_flatMap, ← sum_toFinset _ hkeys]
  calc
    _ = ∑ k ∈ keys.toFinset, if key a = k then xs.count a else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : key a = k
      · simpa only [Function.comp_apply, hk, ite_true] using
          (count_filter (l := xs) (a := a) (p := fun x => decide (key x = k)) (by simp [hk]))
      · simp only [Function.comp_apply, hk, ite_false]
        exact count_eq_zero.mpr fun h => hk (by simpa using (mem_filter.mp h).2)
    _ = xs.count a := by
      rw [Finset.sum_ite_eq]
      by_cases ha : a ∈ xs
      · simp [hcover a ha]
      · simp [count_eq_zero.mpr ha]

end List
