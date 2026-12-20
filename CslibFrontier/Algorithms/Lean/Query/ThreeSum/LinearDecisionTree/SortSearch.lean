/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Model
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound

/-!
# Tie-Cycle Monotonicity, Ternary/Filtered Binary Search, and Linear-Form Sorting

This module provides the sorting and binary-search primitives used by the Grønlund–Pettie
block-difference search engine and the 4-linear 3SUM, Convolution-3SUM, and `k`-SUM decision trees.

## Main definitions

* `Cslib.Query.ThreeSum.pureMergeSort`: pure mergesort under an arbitrary Boolean comparator,
  used for zero-query sorting of block sumsets from precomputed difference ranks.
* `Cslib.Query.ThreeSum.ternarySearchSorted`: ternary binary search on a sorted list for an item
  satisfying `(key a).eval x + target.eval x = 0`.
* `Cslib.Query.ThreeSum.searchSortedFiltered`: filtered binary search finding the first qualifying
  item `a` (`good a = true`) at or after the lower bound for `-target.eval x`.
* `Cslib.Query.ThreeSum.sortIndicesByLinear`: merge sort of `Fin m` by linear forms `f` using
  `List.mergeSortM`.

## Main results

* `Cslib.Query.ThreeSum.pureMergeSort_perm`,
  `Cslib.Query.ThreeSum.pairwise_pureMergeSort_of_strict`: Tie-Cycle Monotonicity Lemma —
  `pureMergeSort cmp xs` is sorted non-decreasingly by `val` whenever `cmp` agrees with `val` on
  all strict inequalities, without requiring transitivity or antisymmetry on tied values.
* `Cslib.Query.ThreeSum.eval_ternarySearchSorted`,
  `Cslib.Query.ThreeSum.countQueries_ternarySearchSorted_le`: correctness and `⌊log₂ |xs|⌋ + 1`
  query bound for `ternarySearchSorted`.
* `Cslib.Query.ThreeSum.eval_searchSortedFiltered`,
  `Cslib.Query.ThreeSum.countQueries_searchSortedFiltered_le`: correctness and `⌊log₂ |xs|⌋ + 2`
  query bound for `searchSortedFiltered`.
* `Cslib.Query.ThreeSum.eval_sortIndicesByLinear`,
  `Cslib.Query.ThreeSum.countQueries_sortIndicesByLinear_le`: correctness and `m * ⌈log₂ m⌉`
  query bound for `sortIndicesByLinear`.

## Implementation notes

`pureMergeSort` is kept purely functional (no oracle queries) so block sumsets are sorted offline
from Fredman's rank ordering at zero query cost. `searchSortedFiltered` delegates lower-bound
discovery to `Cslib.Query.lowerBoundBy` and performs at most one equality verification query on
the first surviving `good` entry, which suffices for duplicate-free distinct-position 3SUM.
-/

public section

namespace Cslib.Query.ThreeSum

section PureMergeSort

/-- Pure merge of two lists under an arbitrary Boolean comparator `cmp`. -/
private def pureMerge {α : Type*} (cmp : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if cmp x y then x :: pureMerge cmp xs (y :: ys)
    else y :: pureMerge cmp (x :: xs) ys

/-- Pure mergesort under an arbitrary Boolean comparator `cmp` (used for zero-query sorting
of block sumsets from pre-computed difference ranks). -/
def pureMergeSort {α : Type*} (cmp : α → α → Bool) : List α → List α
  | [] => []
  | [a] => [a]
  | x :: y :: zs =>
    let half := (x :: y :: zs).length / 2
    let left := (x :: y :: zs).take half
    let right := (x :: y :: zs).drop half
    pureMerge cmp (pureMergeSort cmp left) (pureMergeSort cmp right)
termination_by l => l.length
decreasing_by
  · simp only [List.length_take, List.length_cons]
    omega
  · simp only [List.length_drop, List.length_cons]
    omega

private lemma pureMerge_perm {α : Type*} (cmp : α → α → Bool) (xs ys : List α) :
    (pureMerge cmp xs ys).Perm (xs ++ ys) := by
  fun_induction pureMerge cmp xs ys with
  | case1 | case2 => simp
  | case3 x _ _ _ _ ih => exact ih.cons x
  | case4 _ _ y _ _ ih => exact (ih.cons y).trans List.perm_middle.symm

/-- `pureMergeSort cmp xs` is always a permutation of `xs`. -/
theorem pureMergeSort_perm {α : Type*} (cmp : α → α → Bool) (xs : List α) :
    (pureMergeSort cmp xs).Perm xs := by
  fun_induction pureMergeSort cmp xs with
  | case1 | case2 => exact .refl _
  | case3 _ _ _ _ _ _ ih1 ih2 =>
    exact (pureMerge_perm cmp _ _).trans <| (ih1.append ih2).trans (by rw [List.take_append_drop])

private lemma pairwise_pureMerge_of_strict_on {α G : Type*} [Preorder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs ys : List α)
    (hPxs : ∀ a ∈ xs, P a) (hPys : ∀ a ∈ ys, P a)
    (hxs : xs.Pairwise fun a b => val a ≤ val b)
    (hys : ys.Pairwise fun a b => val a ≤ val b) :
    (pureMerge cmp xs ys).Pairwise fun a b => val a ≤ val b := by
  fun_induction pureMerge cmp xs ys with
  | case1 => exact hys
  | case2 => exact hxs
  | case3 x xs y ys h ih =>
    rw [List.pairwise_cons] at hxs ⊢
    have hxy := hcmp_true x y (hPxs x List.mem_cons_self) (hPys y List.mem_cons_self) h
    refine ⟨fun z hz => ?_, ih (fun a ha => hPxs a (List.mem_cons_of_mem _ ha)) hPys hxs.2 hys⟩
    rcases List.mem_append.mp ((pureMerge_perm cmp _ _).subset hz) with hzx | hzy
    · exact hxs.1 z hzx
    · exact (List.mem_cons.mp hzy).elim (fun h => h ▸ hxy)
        fun h => hxy.trans ((List.pairwise_cons.mp hys).1 z h)
  | case4 x xs y ys h ih =>
    rw [List.pairwise_cons] at hys ⊢
    have hyx := hcmp_false x y (hPxs x List.mem_cons_self) (hPys y List.mem_cons_self)
      (Bool.eq_false_iff.mpr h)
    refine ⟨fun z hz => ?_, ih hPxs (fun a ha => hPys a (List.mem_cons_of_mem _ ha)) hxs hys.2⟩
    rcases List.mem_append.mp ((pureMerge_perm cmp _ _).subset hz) with hzx | hzy
    · exact (List.mem_cons.mp hzx).elim (fun h => h ▸ hyx)
        fun h => hyx.trans ((List.pairwise_cons.mp hxs).1 z h)
    · exact hys.1 z hzy

/-- **Tie-Cycle Monotonicity Lemma:** `pureMergeSort cmp xs` produces a list monotonically
non-decreasing in `val` whenever `cmp` agrees with `val` on all strict inequalities on elements
satisfying `P`, without requiring transitivity or antisymmetry of `cmp` on tied values. -/
theorem pairwise_pureMergeSort_of_strict {α G : Type*} [Preorder G]
    (P : α → Prop) (val : α → G) (cmp : α → α → Bool)
    (hcmp_true : ∀ a b, P a → P b → cmp a b = true → val a ≤ val b)
    (hcmp_false : ∀ a b, P a → P b → cmp a b = false → val b ≤ val a)
    (xs : List α) (hP : ∀ a ∈ xs, P a) :
    (pureMergeSort cmp xs).Pairwise fun a b => val a ≤ val b := by
  fun_induction pureMergeSort cmp xs with
  | case1 => exact .nil
  | case2 => exact List.pairwise_singleton _ _
  | case3 _ _ _ _ left right ih1 ih2 =>
    have hPl : ∀ a ∈ left, P a := fun a ha => hP a (List.mem_of_mem_take ha)
    have hPr : ∀ a ∈ right, P a := fun a ha => hP a (List.mem_of_mem_drop ha)
    exact pairwise_pureMerge_of_strict_on P val cmp hcmp_true hcmp_false _ _
      (fun a ha => hPl a ((pureMergeSort_perm cmp _).subset ha))
      (fun a ha => hPr a ((pureMergeSort_perm cmp _).subset ha)) (ih1 hPl) (ih2 hPr)

/-- Index-wise monotonicity extracted from a `Pairwise` non-decreasing list. -/
lemma getElem_le_of_pairwise_le {α G : Type*} [Preorder G] {val : α → G} {xs : List α}
    (hxs : xs.Pairwise fun a b => val a ≤ val b) {i j : ℕ}
    (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    val xs[i] ≤ val xs[j] :=
  hij.eq_or_lt.elim (fun h => h ▸ le_rfl) (List.pairwise_iff_getElem.mp hxs i j hi hj)

end PureMergeSort

section BinarySearch

variable {α : Type} {n s₁ s₂ s : ℕ}

/-- Ternary binary search on a sorted list `xs` over interval `[lo, hi)`, testing whether any
item `a` in `xs[lo..hi)` satisfies `(key a).eval x + target.eval x = 0`. -/
private def ternarySearchRange (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (lo hi : ℕ) : FreeM (LinearSignQuery n s) Bool :=
  if hlt : lo < hi then
    let mid := (lo + hi) / 2
    if hmid : mid < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[mid]).add target).weaken hs)
      match ord with
      | .eq => pure true
      | .lt => ternarySearchRange hs key target xs (mid + 1) hi
      | .gt => ternarySearchRange hs key target xs lo mid
    else
      pure false
  else
    pure false
termination_by hi - lo
decreasing_by all_goals omega

/-- Ternary binary search over all of `xs`. -/
def ternarySearchSorted (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) : FreeM (LinearSignQuery n s) Bool :=
  ternarySearchRange hs key target xs 0 xs.length

private lemma log_halving_bound {q a b d : ℕ} (h2 : 2 * (b - a) ≤ d)
    (hq : q ≤ if a < b then Nat.log 2 (b - a) + 1 else 0) :
    1 + q ≤ Nat.log 2 d + 1 := by
  split_ifs at hq with hab
  · have hlog := Nat.log_mono_right (b := 2) h2
    rw [Nat.mul_comm 2, Nat.log_mul_base (by decide) (by omega)] at hlog
    omega
  · omega

private lemma eval_ternarySearchRange {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x)
    (lo hi : ℕ) (hhi : hi ≤ xs.length) :
    (ternarySearchRange hs key target xs lo hi).eval (honestLinearOracle x) = true ↔
      ∃ j : ℕ, ∃ (_hj : j < xs.length), lo ≤ j ∧ j < hi ∧
        (key xs[j]).eval x + target.eval x = 0 := by
  unfold ternarySearchRange
  by_cases hlt : lo < hi
  · set mid := (lo + hi) / 2
    have hmid : mid < xs.length := by omega
    simp only [hlt, hmid, ↓reduceDIte, FreeM.eval_bind, eval_askM,
      LinearQuery.eval_weaken, LinearQuery.eval_add]
    rcases lt_trichotomy ((key xs[mid]).eval x + target.eval x) 0 with hsm | hsm | hsm
    · rw [compare_lt_iff_lt.mpr hsm]
      dsimp only
      rw [eval_ternarySearchRange hs key target xs x hxs (mid + 1) hi hhi]
      exact ⟨fun ⟨j, hj, _, h2, heq⟩ => ⟨j, hj, by omega, h2, heq⟩,
        fun ⟨j, hj, _, h2, heq⟩ => ⟨j, hj, not_le.mp fun hle => ne_of_lt (lt_of_le_of_lt
          (add_le_add_left (getElem_le_of_pairwise_le hxs hj hmid hle) _) hsm) heq, h2, heq⟩⟩
    · rw [compare_eq_iff_eq.mpr hsm]
      exact ⟨fun _ => ⟨mid, hmid, by omega, by omega, hsm⟩, fun _ => rfl⟩
    · rw [compare_gt_iff_gt.mpr hsm]
      dsimp only
      rw [eval_ternarySearchRange hs key target xs x hxs lo mid (by omega)]
      exact ⟨fun ⟨j, hj, h1, _, heq⟩ => ⟨j, hj, h1, by omega, heq⟩,
        fun ⟨j, hj, h1, _, heq⟩ => ⟨j, hj, h1, not_le.mp fun hge => ne_of_gt (lt_of_lt_of_le hsm
          (add_le_add_left (getElem_le_of_pairwise_le hxs hmid hj hge) _)) heq, heq⟩⟩
  · simp only [hlt, ↓reduceDIte, FreeM.eval_pure, Bool.false_eq_true, false_iff, not_exists]
    grind
termination_by hi - lo

private lemma countQueries_ternarySearchRange_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂)
    (xs : List α) (x : Fin n → G) (lo hi : ℕ) (hhi : hi ≤ xs.length) :
    (ternarySearchRange hs key target xs lo hi).countQueries (honestLinearOracle x) ≤
      if lo < hi then Nat.log 2 (hi - lo) + 1 else 0 := by
  unfold ternarySearchRange
  by_cases hlt : lo < hi
  · set mid := (lo + hi) / 2
    have hmid : mid < xs.length := by omega
    simp only [hlt, hmid, ↓reduceDIte, ↓reduceIte, FreeM.countQueries_bind, eval_askM,
      countQueries_askM, LinearQuery.eval_weaken, LinearQuery.eval_add]
    cases compare ((key xs[mid]).eval x + target.eval x) 0 with
    | lt =>
      exact log_halving_bound (by omega)
        (countQueries_ternarySearchRange_le hs key target xs x (mid + 1) hi hhi)
    | eq => simp
    | gt =>
      exact log_halving_bound (by omega)
        (countQueries_ternarySearchRange_le hs key target xs x lo mid (by omega))
  · simp [hlt]
termination_by hi - lo

/-- Correctness of `ternarySearchSorted` on a list sorted non-decreasingly by `(key ·).eval x`. -/
theorem eval_ternarySearchSorted {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (xs : List α)
    (x : Fin n → G) (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (ternarySearchSorted hs key target xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, (key a).eval x + target.eval x = 0 := by
  rw [ternarySearchSorted, eval_ternarySearchRange hs key target xs x hxs 0 xs.length le_rfl]
  refine ⟨fun ⟨j, hj, _, _, hjeq⟩ => ⟨xs[j], List.getElem_mem hj, hjeq⟩, fun ⟨a, ha, haeq⟩ => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨j, hj, Nat.zero_le _, hj, haeq⟩

/-- Query bound for `ternarySearchSorted`: at most `Nat.log 2 xs.length + 1` queries for nonempty
`xs` and `0` queries for `xs = []`. -/
theorem countQueries_ternarySearchSorted_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (xs : List α) (x : Fin n → G) :
    (ternarySearchSorted hs key target xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 1 else 0 := by
  simpa only [ternarySearchSorted, Nat.sub_zero] using
    countQueries_ternarySearchRange_le hs key target xs x 0 xs.length le_rfl

/-- Filtered binary search on a sorted list `xs`: finds the lower bound `lo` via
`Cslib.Query.lowerBoundBy`, selects the first item `a` in `xs.drop lo` satisfying `good a`
(zero queries), and tests `(key a).eval x + target.eval x = 0` with one query. -/
def searchSortedFiltered (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (good : α → Bool) (xs : List α) :
    FreeM (LinearSignQuery n s) Bool := do
  let lo ← Cslib.Query.lowerBoundBy
    (fun idx =>
      if h : idx < xs.length then do
        let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
        return (ord == Ordering.lt)
      else
        pure false)
    0 xs.length
  match (xs.drop lo).find? good with
  | none => pure false
  | some a => do
    let ord ← LinearSignQuery.askM (((key a).add target).weaken hs)
    return (ord == Ordering.eq)

/-- Correctness of `searchSortedFiltered` on a list sorted non-decreasingly by `(key ·).eval x`. -/
theorem eval_searchSortedFiltered {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁)
    (target : LinearQuery n s₂) (good : α → Bool) (xs : List α) (x : Fin n → G)
    (hxs : xs.Pairwise fun a b => (key a).eval x ≤ (key b).eval x) :
    (searchSortedFiltered hs key target good xs).eval (honestLinearOracle x) = true ↔
      ∃ a ∈ xs, good a = true ∧ (key a).eval x + target.eval x = 0 := by
  unfold searchSortedFiltered
  rw [FreeM.eval_bind, Cslib.Query.eval_lowerBoundBy]
  set probe : ℕ → Bool := fun idx =>
    (if h : idx < xs.length then do
      let ord ← LinearSignQuery.askM (((key xs[idx]).add target).weaken hs)
      return (ord == Ordering.lt)
    else pure false).eval (honestLinearOracle x)
  have hprobe_eq {idx} (hidx : idx < xs.length) :
      probe idx = true ↔ (key xs[idx]).eval x + target.eval x < 0 := by
    simp [probe, hidx, compare_lt_iff_lt]
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < xs.length → probe m' = true → probe m = true :=
    fun m m' _ hmm' hm' hpm' => (hprobe_eq (by omega)).mpr <| lt_of_le_of_lt
      (add_le_add_left (getElem_le_of_pairwise_le hxs (by omega) hm' hmm') _)
      ((hprobe_eq hm').mp hpm')
  obtain ⟨_, _, hlo_lt, hlo_ge⟩ := Cslib.Algorithms.Lean.lowerBound_spec probe hanti
  set lo := Cslib.Algorithms.Lean.lowerBound probe 0 xs.length
  cases hfind : (xs.drop lo).find? good with
  | none =>
    simp only [FreeM.eval_pure, Bool.false_eq_true, false_iff, not_exists]
    rintro a ⟨ha, hga, ha0⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hjlo : j < lo
    · exact ne_of_lt ((hprobe_eq hj).mp (hlo_lt j (Nat.zero_le _) hjlo)) ha0
    · refine List.find?_eq_none.mp hfind xs[j] ?_ hga
      simpa [List.getElem_drop, Nat.add_sub_cancel' (not_lt.mp hjlo)] using
        List.getElem_mem (l := xs.drop lo) (n := j - lo)
          (List.length_drop ▸ Nat.sub_lt_sub_right (not_lt.mp hjlo) hj)
  | some a =>
    simp only [FreeM.eval_bind, eval_askM, FreeM.eval_pure, beq_iff_eq,
      LinearQuery.eval_weaken, LinearQuery.eval_add, compare_eq_iff_eq]
    refine ⟨fun heq => ⟨a, List.mem_of_mem_drop (List.mem_of_find?_eq_some hfind),
      List.find?_some hfind, heq⟩, fun ⟨b, hb, hgb, hb0⟩ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨_, t, ht_len, ht_get, ht_prev⟩ := List.find?_eq_some_iff_getElem.mp hfind
    rw [List.length_drop] at ht_len
    have hlo_le_j : lo ≤ j := not_lt.mp fun hlt =>
      ne_of_lt ((hprobe_eq hj).mp (hlo_lt j (Nat.zero_le _) hlt)) hb0
    have ha_eq : xs[lo + t] = a := by simpa only [List.getElem_drop] using ht_get
    have hge0 : 0 ≤ (key a).eval x + target.eval x := not_lt.mp fun hneg => by
      have := hlo_ge (lo + t) (by omega) (by omega)
      have := (hprobe_eq (by omega)).mpr (ha_eq.symm ▸ hneg)
      grind
    have ht_le_j : lo + t ≤ j := not_lt.mp fun hgt => by
      simpa [List.getElem_drop, Nat.add_sub_cancel' hlo_le_j, hgb] using ht_prev (j - lo) (by omega)
    exact le_antisymm (ha_eq ▸ hb0 ▸ add_le_add_left
      (getElem_le_of_pairwise_le hxs (by omega) hj ht_le_j) _) hge0

/-- Query bound for `searchSortedFiltered`: at most `Nat.log 2 xs.length + 2` queries for nonempty
`xs` and `0` queries for `xs = []`. -/
theorem countQueries_searchSortedFiltered_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (hs : s₁ + s₂ ≤ s) (key : α → LinearQuery n s₁) (target : LinearQuery n s₂) (good : α → Bool)
    (xs : List α) (x : Fin n → G) :
    (searchSortedFiltered hs key target good xs).countQueries (honestLinearOracle x) ≤
      if 0 < xs.length then Nat.log 2 xs.length + 2 else 0 := by
  unfold searchSortedFiltered
  rw [FreeM.countQueries_bind]
  split_ifs with hlen
  · refine (Nat.add_le_add
      (Cslib.Query.countQueries_lowerBoundBy_le (honestLinearOracle x) _ (c := 1)
        (lo := 0) (hi := xs.length) fun m _ hm => by simp [hm])
      (by cases (xs.drop _).find? good <;> simp : _ ≤ 1)).trans ?_
    simp only [Nat.sub_zero, one_mul]
    omega
  · obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Cslib.Query.countQueries_lowerBoundBy_of_le _ _ le_rfl]

end BinarySearch

section SortByLinear

variable {n r m : ℕ}

/-- One-query `≤` comparator for linear forms `f`: compares `(f i).eval x - (f j).eval x`
against `0`, returning `true` on `.lt` or `.eq`. -/
private def compareLeQ (f : Fin m → LinearQuery n r) (i j : Fin m) :
    FreeM (LinearSignQuery n (r + r)) Bool := do
  let ord ← LinearSignQuery.askM ((f i).sub (f j))
  match ord with
  | .gt => return false
  | _ => return true

private theorem eval_compareLeQ {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).eval (honestLinearOracle x) = true ↔ (f i).eval x ≤ (f j).eval x := by
  unfold compareLeQ
  simp only [FreeM.eval_bind, eval_askM, LinearQuery.eval_sub]
  cases h : compare ((f i).eval x - (f j).eval x) 0
  · simp [le_of_lt (sub_lt_zero.mp (compare_lt_iff_lt.mp h))]
  · simp [le_of_eq (sub_eq_zero.mp (compare_eq_iff_eq.mp h))]
  · simp [not_le.mpr (sub_pos.mp (compare_gt_iff_gt.mp h))]

private theorem countQueries_compareLeQ {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) (i j : Fin m) :
    (compareLeQ f i j).countQueries (honestLinearOracle x) = 1 := by
  unfold compareLeQ
  rw [FreeM.countQueries_bind, countQueries_askM, eval_askM]
  cases compare (((f i).sub (f j)).eval x) 0 <;> rfl

/-- Sort `Fin m` by linear forms `f` using `List.mergeSortM` and `compareLeQ`. -/
def sortIndicesByLinear (f : Fin m → LinearQuery n r) :
    FreeM (LinearSignQuery n (r + r)) (List (Fin m)) :=
  List.mergeSortM (List.finRange m) (compareLeQ f)

/-- Correctness of `sortIndicesByLinear`: returns a permutation of `List.finRange m` sorted
non-decreasingly by `(f ·).eval x`. -/
theorem eval_sortIndicesByLinear {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    ((sortIndicesByLinear f).eval (honestLinearOracle x)).Pairwise
        (fun a b => (f a).eval x ≤ (f b).eval x) ∧
    ((sortIndicesByLinear f).eval (honestLinearOracle x)).Perm (List.finRange m) := by
  rw [sortIndicesByLinear, Cslib.Query.eval_mergeSortM]
  refine ⟨(List.pairwise_mergeSort ?_ ?_ _).imp fun h => (eval_compareLeQ f x _ _).mp h,
    List.mergeSort_perm _ _⟩
  · simp only [eval_compareLeQ]
    exact fun _ _ _ => le_trans
  · simp only [Bool.or_eq_true, eval_compareLeQ]
    exact fun _ _ => le_total _ _

/-- Query bound for `sortIndicesByLinear`: at most `m * Nat.clog 2 m` queries. -/
theorem countQueries_sortIndicesByLinear_le {G : Type*} [AddCommGroup G] [LinearOrder G]
    (f : Fin m → LinearQuery n r) (x : Fin n → G) :
    (sortIndicesByLinear f).countQueries (honestLinearOracle x) ≤ m * Nat.clog 2 m := by
  simpa only [sortIndicesByLinear, List.length_finRange] using
    Cslib.Query.mergeSortM_countQueries_le (honestLinearOracle x) (List.finRange m) (compareLeQ f)
      fun a b => (countQueries_compareLeQ f x a b).le

end SortByLinear

end Cslib.Query.ThreeSum
