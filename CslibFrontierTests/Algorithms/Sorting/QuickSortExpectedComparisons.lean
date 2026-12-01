/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Sorting.QuickSortExpectedComparisons
import Mathlib.Tactic.NormNum

/-!
# Client tests for `CslibFrontier.Algorithms.Sorting.QuickSortExpectedComparisons`

Exercises the distinct-key comparison-query QuickSort model (`quickSortByPriority`,
`randQuickSort`), the partition-trace characterization (`mem_queriedPairs_quickSortByPriority_iff`,
`countQueries_quickSortByPriority`), the global-priority vs. recursive-pivot equivalence
(`randQuickSort_eq_map_priority`), and the exact expected comparison formulas
(`quicksort_expected_comparisons`, `randQuickSort_expected_comparisons`) across:

* all six priority permutations of `Fin 3` (2 comparisons for the 2 middle-pivot orders where rank
  `1` separates `0` and `2` without comparing them; 3 comparisons for the 4 endpoint-pivot orders),
* the exact `n = 3` expectation `2 * (3 + 1) * H_3 - 4 * 3 = 8 / 3`,
* boundary cases `n = 0`, `n = 1`, and `n = 2`,
* pathwise correctness of both `quickSortByPriority` and `randQuickSort`.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Sorting.QuickSortExpectedComparisons

open Cslib.Algorithms.Sorting Cslib.Query

/-! ## 1. Exhaustive 3-rank example (all 6 priority permutations of `Fin 3`) -/

private abbrev r0 : Fin 3 := ⟨0, by decide⟩
private abbrev r1 : Fin 3 := ⟨1, by decide⟩
private abbrev r2 : Fin 3 := ⟨2, by decide⟩

-- Two middle-pivot-first priority orders (`π 1 = 0`):
private def π_mid_02 : Equiv.Perm (Fin 3) := Equiv.swap r0 r1
private def π_mid_20 : Equiv.Perm (Fin 3) := Equiv.swap r1 r2 * Equiv.swap r0 r1

-- Four endpoint-pivot-first priority orders (`π 0 = 0` or `π 2 = 0`):
private def π_012 : Equiv.Perm (Fin 3) := 1
private def π_021 : Equiv.Perm (Fin 3) := Equiv.swap r1 r2
private def π_210 : Equiv.Perm (Fin 3) := Equiv.swap r0 r2
private def π_201 : Equiv.Perm (Fin 3) := Equiv.swap r1 r2 * Equiv.swap r0 r2

private theorem unsorted3_perm : ([r2, r0, r1] : List (Fin 3)).Perm (List.finRange 3) := by
  decide

/-- The six named permutations exhaust `Equiv.Perm (Fin 3)` and have cardinality `6`. -/
example :
    ({π_mid_02, π_mid_20, π_012, π_021, π_210, π_201} : Finset (Equiv.Perm (Fin 3))) =
      Finset.univ ∧
    ({π_mid_02, π_mid_20, π_012, π_021, π_210, π_201} : Finset (Equiv.Perm (Fin 3))).card = 6 := by
  decide

/-- Distribution of comparison counts across all 6 priority orders of `Fin 3`:
2 middle-pivot orders make 2 comparisons, 4 endpoint-pivot orders make 3 comparisons,
and the total across all 6 orders is 16. -/
example :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => quicksortComparisons π = 2).card = 2 ∧
    (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => quicksortComparisons π = 3).card = 4 ∧
    (∑ π : Equiv.Perm (Fin 3), quicksortComparisons π) = 16 := by
  decide

private theorem check_middle_pivot (π : Equiv.Perm (Fin 3))
    (hnot : ¬ quicksortCompared π r0 r2) (hcnt : quicksortComparisons π = 2) :
    (r0, r2) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]) ∧
    (r2, r0) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]) ∧
    (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]).countQueries
        (LEQuery.keyOracle id) = 2 := by
  have hiff := mem_queriedPairs_quickSortByPriority_iff π unsorted3_perm (by decide : r0 < r2)
  exact ⟨fun h => hnot (hiff.mp (Or.inl h)), fun h => hnot (hiff.mp (Or.inr h)),
    (countQueries_quickSortByPriority π unsorted3_perm).trans hcnt⟩

private theorem check_endpoint_pivot (π : Equiv.Perm (Fin 3))
    (hcmp : quicksortCompared π r0 r2) (hcnt : quicksortComparisons π = 3) :
    ((r0, r2) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]) ∨
     (r2, r0) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
        (quickSortByPriority (fun x => (π x).val) [r2, r0, r1])) ∧
    (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]).countQueries
        (LEQuery.keyOracle id) = 3 := by
  have hiff := mem_queriedPairs_quickSortByPriority_iff π unsorted3_perm (by decide : r0 < r2)
  exact ⟨hiff.mpr hcmp, (countQueries_quickSortByPriority π unsorted3_perm).trans hcnt⟩

/-- Middle-pivot orders (`π_mid_02`, `π_mid_20`): rank `1` is chosen first, separating `0` and `2`
without comparing them, for a total of `2` comparisons each on `[2, 0, 1]`. -/
example :
    (π_mid_02 r1 = 0 ∧
      (r0, r2) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_mid_02 x).val) [r2, r0, r1]) ∧
      (r2, r0) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_mid_02 x).val) [r2, r0, r1]) ∧
      (quickSortByPriority (fun x => (π_mid_02 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 2) ∧
    (π_mid_20 r1 = 0 ∧
      (r0, r2) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_mid_20 x).val) [r2, r0, r1]) ∧
      (r2, r0) ∉ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_mid_20 x).val) [r2, r0, r1]) ∧
      (quickSortByPriority (fun x => (π_mid_20 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 2) :=
  ⟨⟨by decide, check_middle_pivot π_mid_02 (by decide) (by decide)⟩,
   ⟨by decide, check_middle_pivot π_mid_20 (by decide) (by decide)⟩⟩

/-- Endpoint-pivot orders (`π_012`, `π_021`, `π_210`, `π_201`): an endpoint (`0` or `2`) is chosen
first, comparing `0` and `2`, for a total of `3` comparisons each on `[2, 0, 1]`. -/
example :
    (π_012 r0 = 0 ∧
      ((r0, r2) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_012 x).val) [r2, r0, r1]) ∨
       (r2, r0) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_012 x).val) [r2, r0, r1])) ∧
      (quickSortByPriority (fun x => (π_012 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 3) ∧
    (π_021 r0 = 0 ∧
      ((r0, r2) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_021 x).val) [r2, r0, r1]) ∨
       (r2, r0) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_021 x).val) [r2, r0, r1])) ∧
      (quickSortByPriority (fun x => (π_021 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 3) ∧
    (π_210 r2 = 0 ∧
      ((r0, r2) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_210 x).val) [r2, r0, r1]) ∨
       (r2, r0) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_210 x).val) [r2, r0, r1])) ∧
      (quickSortByPriority (fun x => (π_210 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 3) ∧
    (π_201 r2 = 0 ∧
      ((r0, r2) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_201 x).val) [r2, r0, r1]) ∨
       (r2, r0) ∈ LEQuery.queriedPairs (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π_201 x).val) [r2, r0, r1])) ∧
      (quickSortByPriority (fun x => (π_201 x).val) [r2, r0, r1]).countQueries
          (LEQuery.keyOracle id) = 3) :=
  ⟨⟨by decide, check_endpoint_pivot π_012 (by decide) (by decide)⟩,
   ⟨by decide, check_endpoint_pivot π_021 (by decide) (by decide)⟩,
   ⟨by decide, check_endpoint_pivot π_210 (by decide) (by decide)⟩,
   ⟨by decide, check_endpoint_pivot π_201 (by decide) (by decide)⟩⟩

/-- Exact expected-value identity for `n = 3`: `2 * (3 + 1) * H_3 - 4 * 3 = 8 / 3`, matching both
`quicksort_expected_comparisons 3` and `randQuickSort_expected_comparisons` on `[30, 10, 20]`. -/
example :
    (∑ π : Equiv.Perm (Fin 3), (quicksortComparisons π : ℝ)) / ((3 : ℕ).factorial : ℝ) = 8 / 3 ∧
    (∑' r, (randQuickSort (LEQuery.keyOracle id) ([30, 10, 20] : List ℕ) r).toReal *
        (r.comparisons.length : ℝ)) = 8 / 3 := by
  have hH3 : (harmonic 3 : ℝ) = 11 / 6 := by
    have hq : harmonic 3 = 11 / 6 := by
      simp [harmonic, Finset.sum_range_succ]
      norm_num
    rw [hq]
    norm_num
  have hformula : 2 * ((3 : ℝ) + 1) * (harmonic 3 : ℝ) - 4 * (3 : ℝ) = 8 / 3 := by
    rw [hH3]
    norm_num
  refine ⟨(quicksort_expected_comparisons 3).trans hformula, ?_⟩
  have hrand := randQuickSort_expected_comparisons (id : ℕ → ℕ) [30, 10, 20] (by decide)
  simpa using hrand.trans hformula

/-! ## 2. Boundary cases (`n = 0`, `n = 1`, `n = 2`) -/

example :
    (∀ π : Equiv.Perm (Fin 0), quicksortComparisons π = 0) ∧
    (∀ π : Equiv.Perm (Fin 1), quicksortComparisons π = 0) ∧
    (∀ π : Equiv.Perm (Fin 2), quicksortComparisons π = 1) := by
  decide

example :
    (∑' r, (randQuickSort (LEQuery.keyOracle id) ([] : List ℕ) r).toReal *
        (r.comparisons.length : ℝ)) = 0 ∧
    (∑' r, (randQuickSort (LEQuery.keyOracle id) ([42] : List ℕ) r).toReal *
        (r.comparisons.length : ℝ)) = 0 ∧
    (∑' r, (randQuickSort (LEQuery.keyOracle id) ([20, 10] : List ℕ) r).toReal *
        (r.comparisons.length : ℝ)) = 1 := by
  have h0 := randQuickSort_expected_comparisons (id : ℕ → ℕ) [] (by decide)
  have h1 := randQuickSort_expected_comparisons (id : ℕ → ℕ) [42] (by decide)
  have h2 := randQuickSort_expected_comparisons (id : ℕ → ℕ) [20, 10] (by decide)
  have hH1 : (harmonic 1 : ℝ) = 1 := by
    have hq : harmonic 1 = 1 := by simp [harmonic]
    rw [hq]
    norm_num
  have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
    have hq : harmonic 2 = 3 / 2 := by simp [harmonic, Finset.sum_range_succ]; norm_num
    rw [hq]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa using h0
  · simp only [List.length_singleton, Nat.cast_one, hH1] at h1
    rw [h1]
    norm_num
  · simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, hH2] at h2
    rw [h2]
    norm_num

/-! ## 3. Correctness and distributional equivalence checks -/

/-- `quickSortByPriority` sorts `[2, 0, 1]` to `[0, 1, 2]` under any priority permutation. -/
example (π : Equiv.Perm (Fin 3)) :
    (quickSortByPriority (fun x => (π x).val) [r2, r0, r1]).eval (LEQuery.keyOracle id) =
      [r0, r1, r2] := by
  have hsort := isSort_quickSortByPriority (α := Fin 3) (fun x => (π x).val)
  have hperm : ((quickSortByPriority (fun x => (π x).val) [r2, r0, r1]).eval
      (LEQuery.keyOracle id)).Perm [r0, r1, r2] :=
    (hsort.perm [r2, r0, r1] (LEQuery.keyOracle id)).trans (by decide)
  have hpw := hsort.sorted [r2, r0, r1] (LEQuery.keyOracle id) (· ≤ ·) (fun _ _ => rfl)
  exact hperm.eq_of_pairwise' hpw (by decide)

/-- Every run in the support of `randQuickSort` on `[30, 10, 20]` outputs `[10, 20, 30]`. -/
example {run : QuickSortRun ℕ}
    (hrun : run ∈ (randQuickSort (LEQuery.keyOracle id) ([30, 10, 20] : List ℕ)).support) :
    run.output = [10, 20, 30] := by
  obtain ⟨hperm, hsorted⟩ := randQuickSort_correct (LEQuery.keyOracle id) [30, 10, 20] hrun
  exact (hperm.trans (by decide)).eq_of_pairwise'
    (hsorted (· ≤ ·) fun _ _ => rfl) (by decide)

/-- On `[2, 0, 1] : List (Fin 3)`, `randQuickSort` equals the uniform-priority pushforward. -/
example :
    randQuickSort (LEQuery.keyOracle id) [r2, r0, r1] =
      (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin 3))).map
        (fun π => QuickSortRun.ofProgram (LEQuery.keyOracle id)
          (quickSortByPriority (fun x => (π x).val) [r2, r0, r1])) :=
  randQuickSort_eq_map_priority (LEQuery.keyOracle id) unsorted3_perm

end CslibFrontierTests.Algorithms.Sorting.QuickSortExpectedComparisons
