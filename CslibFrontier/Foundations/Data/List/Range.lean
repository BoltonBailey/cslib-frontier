/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Nat

/-!
# First indices and cardinality bounds in natural-number ranges

Range index and duplicate-free natural-list length bounds shared across certificate modules.

## Main results

* `List.idxOf_range_of_lt`, `List.length_filter_lt_le`, `List.length_le_of_nodup_lt`,
  `List.length_le_of_nodup_Ioc`.
* `List.length_filter_range_eq_one_iff`: exactly one number below `n` passes a test.
* `Cslib.ForMathlib.List.perm_map_sub_mod_range`: cyclic reversal `i ↦ (n - i) % n` permutes
  `List.range n`.
* `Cslib.ForMathlib.List.find?_range_getD_eq_self_iff`: the first hit of a search over
  `range N`, or `N` when there is none, is `N` exactly when there is no hit.
* `Cslib.ForMathlib.List.find?_range_getD_le_of_le`: the first hit of a search over `range m`,
  or `N ≥ m` when there is none, is at most `N`.
-/

public section

namespace List

/-- An in-range natural number occurs at its own position in `range`. -/
theorem idxOf_range_of_lt {i n : ℕ} (hi : i < n) : (List.range n).idxOf i = i := by
  have h := List.nodup_range.idxOf_getElem i (by simpa only [List.length_range] using hi)
  rwa [List.getElem_range] at h


/-- In a duplicate-free list of naturals, at most `u` elements are strictly below `u`. -/
theorem length_filter_lt_le {S : List ℕ} (hS : S.Nodup) (u : ℕ) :
    (S.filter (· < u)).length ≤ u :=
  (List.toFinset_card_of_nodup (hS.filter _)).symm.trans_le <|
    (Finset.card_le_card fun _ hs => Finset.mem_range.mpr
      (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hs)).2)).trans_eq
      (Finset.card_range u)

/-- A duplicate-free list of naturals all strictly below `n` has length at most `n`. -/
theorem length_le_of_nodup_lt {n : ℕ} {S : List ℕ} (hS : S.Nodup) (hSn : ∀ s ∈ S, s < n) :
    S.length ≤ n := by
  have h := length_filter_lt_le hS n
  rwa [List.filter_eq_self.mpr fun s hs => decide_eq_true (hSn s hs)] at h

/-- A duplicate-free list of naturals in `(a, b]` has length at most `b - a`. -/
theorem length_le_of_nodup_Ioc {a b : ℕ} {S : List ℕ} (hS : S.Nodup)
    (hSn : ∀ s ∈ S, a < s ∧ s ≤ b) : S.length ≤ b - a :=
  (List.toFinset_card_of_nodup hS).symm.trans_le <|
    (Finset.card_le_card fun s hs => Finset.mem_Ioc.mpr (hSn s (List.mem_toFinset.mp hs))).trans_eq
      (Nat.card_Ioc a b)

/-- Filtering `range n` leaves one entry exactly when one number below `n` passes the test. -/
theorem length_filter_range_eq_one_iff {n : ℕ} {p : ℕ → Bool} :
    ((List.range n).filter p).length = 1 ↔ ∃! j, j < n ∧ p j = true := by
  have hmem : ∀ j, j ∈ (List.range n).filter p ↔ j < n ∧ p j = true := fun j => by
    simp only [List.mem_filter, List.mem_range]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h
    refine ⟨a, (hmem a).mp (by simp [ha]), fun j hj => ?_⟩
    simpa [ha] using (hmem j).mpr hj
  · rintro ⟨a, ha, huniq⟩
    exact ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_singleton a)).mpr
      fun j => (hmem j).trans ((Iff.intro (huniq j) (· ▸ ha)).trans
        List.mem_singleton.symm)).length_eq

end List

/-- Cyclic reversal `i ↦ (n - i) % n` is a permutation of `List.range n`. -/
theorem Cslib.ForMathlib.List.perm_map_sub_mod_range : ∀ n : ℕ,
    ((List.range n).map fun i => (n - i) % n).Perm (List.range n)
  | 0 => by simp
  | k + 1 => by
    have hrev : ((List.range k).map fun i => (k + 1 - i.succ) % (k + 1)) =
        ((List.range k).map Nat.succ).reverse := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse,
        List.length_map, List.length_range, Nat.mod_eq_of_lt (by omega : k + 1 - i.succ < k + 1)]
      omega
    rw [List.range_succ_eq_map, List.map_cons, Nat.sub_zero, Nat.mod_self, List.map_map]
    simpa only [Function.comp_def, hrev] using
      List.Perm.cons 0 (List.reverse_perm ((List.range k).map Nat.succ))

/-- A first hit below `N`, or `N` when there is none, is `N` exactly when there is no hit. -/
theorem Cslib.ForMathlib.List.find?_range_getD_eq_self_iff (p : ℕ → Bool) (N : ℕ) :
    ((List.range N).find? p).getD N = N ↔ ((List.range N).find? p).isSome = false := by
  cases h : (List.range N).find? p with
  | none => simp
  | some j =>
    have hj : j < N := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp [Nat.ne_of_lt hj]

/-- A first hit below `m ≤ N`, or `N` when there is none, is at most `N`. -/
theorem Cslib.ForMathlib.List.find?_range_getD_le_of_le (p : ℕ → Bool) {m N : ℕ} (hm : m ≤ N) :
    ((List.range m).find? p).getD N ≤ N := by
  cases h : (List.range m).find? p with
  | none => simp
  | some u => exact ((List.mem_range.1 (List.mem_of_find?_eq_some h)).trans_le hm).le
