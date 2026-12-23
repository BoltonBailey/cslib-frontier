/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound

/-!
# Witness Tests for Sylvester / Brown–Liang / van Vliet Bin Packing Lower Bounds

Strict `module`-mode, zero-export companion test suite for
`CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound` verifying:
1. Concrete evaluations of `sylvester`, `sylvesterPred`, `sylvesterCap`, `sylvesterSize`,
   `sylvesterCapSize`, `sylvesterNum`, and `sylvesterDen` at `k = 2..6`.
2. Concrete optimal offline packings `sylvesterOptPacking` at `k = 2, 3, 4, 5` (including
   Yao's `C = 41`, `[21, 14, 6]` instance at `k = 3`).
3. Concrete non-vacuous online packer runs (`firstFitPacker`, `newBinPacker`, and custom
   `splitPacker5`), including concrete capacity `C = 3` witnesses (`[1, 1, 1, 2, 2, 2]`).
4. Arbitrary large-capacity witnesses (`sylvesterCapSize` at `C = 126, 200, 7224, 10000,
   16317210, 20000000`) and direct instantiations of `*_of_ge` / `*_of_ge_cap` headlines.
5. Canonical `Cslib.DataStructure.Online.Problem` bridge witnesses (`binPackingProblem C`,
   concrete `ValidSchedule` and `scheduleCost`, `findInsertedBin`, round-trip fidelity of
   `OnlinePacker.toDetStrategy` and `DetStrategy.toOnlinePacker`,
   `firstFitPacker_toDetStrategy_isCompetitive_two`, and `DetStrategy` lower bounds).
6. Concrete non-vacuous `RandStrategy` (countably supported mixed) and `BehavioralStrategy`
   (fresh-coin-per-step behavioural) witnesses: `ffSplitMixture5` achieving tight expected ratio
   `4 / 3` on `binPackingProblem 5`, `ffNewBinMixture` instantiating every
   `RandStrategy.not_isCompetitive_*` bound, `coinFlipBehavioralPacker` instantiating every
   `BehavioralStrategy.not_isCompetitive_*` bound, and `BehavioralStrategy.ofDetStrategy` of
   `firstFitPacker` witnessing satisfiability of `BehavioralStrategy.IsCompetitive 2 0`.
7. Direct instantiations of every canonical-capacity `OnlinePacker` headline theorem.
-/

set_option linter.privateModule false
set_option autoImplicit false

open Cslib.Algorithms.Lean.BinPacking
open Cslib.DataStructure.Online

namespace CslibFrontierTests.Algorithms.Lean.BinPacking.VanVlietLowerBound

/-! ### 1. Concrete Sylvester Sequence, Capacity, Size, and Exact Ratio Witnesses -/

private theorem witness_sylvester_values :
    sylvester 0 = 2 ∧ sylvester 1 = 3 ∧ sylvester 2 = 7 ∧
      sylvester 3 = 43 ∧ sylvester 4 = 1807 ∧ sylvester 5 = 3263443 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterPred_values :
    sylvesterPred 0 = 1 ∧ sylvesterPred 1 = 2 ∧ sylvesterPred 2 = 6 ∧
      sylvesterPred 3 = 42 ∧ sylvesterPred 4 = 1806 ∧ sylvesterPred 5 = 3263442 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterCap_values :
    sylvesterCap 2 = 5 ∧ sylvesterCap 3 = 41 ∧ sylvesterCap 4 = 1805 ∧
      sylvesterCap 5 = 3263441 ∧ sylvesterCap 6 = 10650056950805 :=
  ⟨sylvesterCap_two, sylvesterCap_three, sylvesterCap_four, sylvesterCap_five, sylvesterCap_six⟩

private theorem witness_sylvesterSize_two :
    sylvesterSize 2 0 = 3 ∧ sylvesterSize 2 1 = 2 :=
  ⟨rfl, rfl⟩

private theorem witness_sylvesterSize_three :
    sylvesterSize 3 0 = 21 ∧ sylvesterSize 3 1 = 14 ∧ sylvesterSize 3 2 = 6 :=
  ⟨rfl, rfl, rfl⟩

private theorem witness_sylvesterSize_four :
    sylvesterSize 4 0 = 903 ∧ sylvesterSize 4 1 = 602 ∧
      sylvesterSize 4 2 = 258 ∧ sylvesterSize 4 3 = 42 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterSize_five :
    sylvesterSize 5 0 = 1631721 ∧ sylvesterSize 5 1 = 1087814 ∧
      sylvesterSize 5 2 = 466206 ∧ sylvesterSize 5 3 = 75894 ∧
      sylvesterSize 5 4 = 1806 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterNum_Den_values :
    sylvesterNum 2 = 4 ∧ sylvesterDen 2 = 3 ∧
      sylvesterNum 3 = 30 ∧ sylvesterDen 3 = 20 ∧
      sylvesterNum 4 = 1302 ∧ sylvesterDen 4 = 846 ∧
      sylvesterNum 5 = 2353218 ∧ sylvesterDen 5 = 1527918 ∧
      sylvesterNum 6 = 7679593719798 ∧ sylvesterDen 6 = 4986271775562 :=
  ⟨sylvesterNum_two, sylvesterDen_two, sylvesterNum_three, sylvesterDen_three,
    sylvesterNum_four, sylvesterDen_four, sylvesterNum_five, sylvesterDen_five,
    sylvesterNum_six, sylvesterDen_six⟩

private theorem witness_ratio_hierarchy :
    2 * 1000 < 3 * 1000 ∧
      141 * 1536 < 217 * 1000 ∧
      36379 * 15401 < 56029 * 10000 ∧
      250995257 * 15401474 < 386569703 * 10000000 := by
  norm_num

/-! ### 2. Concrete Optimal Offline Packing Witnesses (`k = 2, 3, 4, 5`) -/

private theorem witness_prefix_two :
    sylvesterPrefix 2 1 1 = [2, 2] ∧
      sylvesterPrefix 2 1 0 = [2, 2, 3, 3] :=
  ⟨rfl, rfl⟩

private theorem witness_optPacking_two :
    sylvesterOptPacking 2 1 1 = [[2, 2]] ∧
      sylvesterOptPacking 2 1 0 = [[2, 3], [2, 3]] ∧
      IsPacking 5 [2, 2] [[2, 2]] ∧
      IsPacking 5 [2, 2, 3, 3] [[2, 3], [2, 3]] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have hpre : sylvesterPrefix 2 1 1 = [2, 2] := rfl
    have hopt : sylvesterOptPacking 2 1 1 = [[2, 2]] := rfl
    simpa only [sylvesterCap_two, hpre, hopt] using
      (isPacking_sylvesterOptPacking (k := 2) (r := 1) (p := 1) (by decide))
  · have hpre : sylvesterPrefix 2 1 0 = [2, 2, 3, 3] := rfl
    have hopt : sylvesterOptPacking 2 1 0 = [[2, 3], [2, 3]] := rfl
    simpa only [sylvesterCap_two, hpre, hopt] using
      (isPacking_sylvesterOptPacking (k := 2) (r := 1) (p := 0) (by decide))

private theorem witness_optBin_three :
    sylvesterOptBin 3 2 = [6, 6, 6, 6, 6, 6] ∧
      sylvesterOptBin 3 1 = [6, 6, 14, 14] ∧
      sylvesterOptBin 3 0 = [6, 14, 21] :=
  ⟨rfl, rfl, rfl⟩

private theorem witness_optCount_three :
    sylvesterOptCount 3 1 2 = 1 ∧
      sylvesterOptCount 3 1 1 = 3 ∧
      sylvesterOptCount 3 1 0 = 6 :=
  ⟨rfl, rfl, rfl⟩

private theorem witness_optPacking_three_isPacking :
    IsPacking 41 (sylvesterPrefix 3 1 2) (sylvesterOptPacking 3 1 2) ∧
      IsPacking 41 (sylvesterPrefix 3 1 1) (sylvesterOptPacking 3 1 1) ∧
      IsPacking 41 (sylvesterPrefix 3 1 0) (sylvesterOptPacking 3 1 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [sylvesterCap_three] using
      (isPacking_sylvesterOptPacking (k := 3) (r := 1) (p := 2) (by decide))
  · simpa only [sylvesterCap_three] using
      (isPacking_sylvesterOptPacking (k := 3) (r := 1) (p := 1) (by decide))
  · simpa only [sylvesterCap_three] using
      (isPacking_sylvesterOptPacking (k := 3) (r := 1) (p := 0) (by decide))

private theorem witness_optCount_four :
    sylvesterOptCount 4 1 3 = 1 ∧
      sylvesterOptCount 4 1 2 = 7 ∧
      sylvesterOptCount 4 1 1 = 21 ∧
      sylvesterOptCount 4 1 0 = 42 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem witness_optPacking_four_isPacking :
    IsPacking 1805 (sylvesterPrefix 4 1 0) (sylvesterOptPacking 4 1 0) ∧
      (sylvesterOptPacking 4 1 0).length = 42 := by
  rcases witness_optCount_four with ⟨_, _, _, h0⟩
  refine ⟨?_, ?_⟩
  · simpa only [sylvesterCap_four] using
      (isPacking_sylvesterOptPacking (k := 4) (r := 1) (p := 0) (by decide))
  · simp only [sylvesterOptPacking, List.length_replicate, h0]

private theorem witness_optCount_five :
    sylvesterOptCount 5 1 4 = 1 ∧
      sylvesterOptCount 5 1 3 = 43 ∧
      sylvesterOptCount 5 1 2 = 301 ∧
      sylvesterOptCount 5 1 1 = 903 ∧
      sylvesterOptCount 5 1 0 = 1806 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_optPacking_five_isPacking :
    IsPacking 3263441 (sylvesterPrefix 5 1 0) (sylvesterOptPacking 5 1 0) ∧
      (sylvesterOptPacking 5 1 0).length = 1806 := by
  rcases witness_optCount_five with ⟨_, _, _, _, h0⟩
  refine ⟨?_, ?_⟩
  · simpa only [sylvesterCap_five] using
      (isPacking_sylvesterOptPacking (k := 5) (r := 1) (p := 0) (by decide))
  · simp only [sylvesterOptPacking, List.length_replicate, h0]

/-! ### 3. Concrete Online Packer Runs (`C = 3, 5, 41, 1805, 3263441`) -/

/-- Baseline packer that always opens a fresh bin for every item. -/
private def newBinPacker (C : ℕ) : OnlinePacker C :=
  ⟨fun _ _ _ => none⟩

/-- Custom capacity-5 packer that splits identical size-2 items into separate bins so that
size-3 items later pair cleanly with them: achieves optimal 2 bins on `[2, 2, 3, 3]` (ratio 1),
forcing the adversary to witness ratio `2 ≥ 4/3` at phase 1 (`[2, 2]`). -/
private def splitPacker5 : OnlinePacker 5 :=
  ⟨fun _ bins a =>
    if a = 2 then none
    else bins.findIdx? (fun b => decide (b.sum + a ≤ 5))⟩

private theorem witness_firstFit_cap3 :
    ((firstFitPacker 3).run [1, 1, 1]).length = 1 ∧
      ((firstFitPacker 3).run [1, 1, 1, 2, 2, 2]).length = 4 ∧
      IsPacking 3 [1, 1, 1, 2, 2, 2] [[1, 2], [1, 2], [1, 2]] := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide

private theorem witness_firstFit_k2 :
    ((firstFitPacker 5).run (sylvesterPrefix 2 1 1)).length = 1 ∧
      ((firstFitPacker 5).run (sylvesterPrefix 2 1 0)).length = 3 :=
  ⟨rfl, rfl⟩

private theorem witness_splitPacker5_k2 :
    (splitPacker5.run (sylvesterPrefix 2 1 1)).length = 2 ∧
      (splitPacker5.run (sylvesterPrefix 2 1 0)).length = 2 :=
  ⟨rfl, rfl⟩

private theorem witness_newBinPacker_k2 :
    ((newBinPacker 5).run (sylvesterPrefix 2 1 1)).length = 2 ∧
      ((newBinPacker 5).run (sylvesterPrefix 2 1 0)).length = 4 :=
  ⟨rfl, rfl⟩

private theorem witness_firstFit_k3 :
    ((firstFitPacker 41).run (sylvesterPrefix 3 1 2)).length = 1 ∧
      ((firstFitPacker 41).run (sylvesterPrefix 3 1 1)).length = 4 ∧
      ((firstFitPacker 41).run (sylvesterPrefix 3 1 0)).length = 10 :=
  ⟨rfl, rfl, rfl⟩

private theorem witness_firstFit_small_1805 :
    ((firstFitPacker 1805).run [42, 258, 602, 903]).length = 1 ∧
      IsPacking 1805 [42, 258, 602, 903] ((firstFitPacker 1805).run [42, 258, 602, 903]) := by
  refine ⟨rfl, (firstFitPacker 1805).isPacking_run ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> omega

private theorem witness_firstFit_small_3263441 :
    ((firstFitPacker 3263441).run [1806, 75894, 466206, 1087814, 1631721]).length = 1 ∧
      IsPacking 3263441 [1806, 75894, 466206, 1087814, 1631721]
        ((firstFitPacker 3263441).run [1806, 75894, 466206, 1087814, 1631721]) := by
  refine ⟨rfl, (firstFitPacker 3263441).isPacking_run ?_⟩
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### 4. Arbitrary Large-Capacity Witnesses -/

private theorem witness_sylvesterCapSize_k3 :
    sylvesterCapSize 126 0 = 64 ∧ sylvesterCapSize 126 1 = 43 ∧ sylvesterCapSize 126 2 = 19 ∧
      sylvesterCapSize 200 0 = 101 ∧ sylvesterCapSize 200 1 = 67 ∧
      sylvesterCapSize 200 2 = 29 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterCapSize_k4 :
    sylvesterCapSize 7224 0 = 3613 ∧ sylvesterCapSize 7224 1 = 2409 ∧
      sylvesterCapSize 7224 2 = 1033 ∧ sylvesterCapSize 7224 3 = 169 ∧
      sylvesterCapSize 10000 0 = 5001 ∧ sylvesterCapSize 10000 1 = 3334 ∧
      sylvesterCapSize 10000 2 = 1429 ∧ sylvesterCapSize 10000 3 = 233 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_sylvesterCapSize_k5 :
    sylvesterCapSize 16317210 0 = 8158606 ∧ sylvesterCapSize 16317210 1 = 5439071 ∧
      sylvesterCapSize 16317210 2 = 2331031 ∧ sylvesterCapSize 16317210 3 = 379471 ∧
      sylvesterCapSize 16317210 4 = 9031 ∧
      sylvesterCapSize 20000000 0 = 10000001 ∧ sylvesterCapSize 20000000 1 = 6666667 ∧
      sylvesterCapSize 20000000 2 = 2857143 ∧ sylvesterCapSize 20000000 3 = 465117 ∧
      sylvesterCapSize 20000000 4 = 11069 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem witness_brown_liang_of_ge_10000 :
    ∃ l Q,
      IsPacking 10000 l Q ∧
      (∀ x ∈ l, x ≤ 10000) ∧
      (∀ Q' : List (List ℕ), IsPacking 10000 l Q' → Q.length ≤ Q'.length) ∧
      10 ≤ Q.length ∧
      217 * Q.length ≤ 141 * ((firstFitPacker 10000).run l).length :=
  (firstFitPacker 10000).brown_liang_lower_bound_of_ge (by omega) 10

private theorem witness_gt_1536_of_ge_10000 :
    ∃ l Q,
      IsPacking 10000 l Q ∧
      (∀ x ∈ l, x ≤ 10000) ∧
      (∀ Q' : List (List ℕ), IsPacking 10000 l Q' → Q.length ≤ Q'.length) ∧
      1536 * Q.length + 50 < 1000 * ((firstFitPacker 10000).run l).length :=
  (firstFitPacker 10000).exists_ratio_violation_gt_1536_of_ge
    (by omega) (by omega) (by omega) 50

private theorem witness_van_vliet_of_ge_20M :
    ∃ l Q,
      IsPacking 20000000 l Q ∧
      (∀ x ∈ l, x ≤ 20000000) ∧
      (∀ Q' : List (List ℕ), IsPacking 20000000 l Q' → Q.length ≤ Q'.length) ∧
      10 ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * ((firstFitPacker 20000000).run l).length :=
  (firstFitPacker 20000000).van_vliet_lower_bound_of_ge (by omega) 10

private theorem witness_gt_15401_of_ge_20M :
    ∃ l Q,
      IsPacking 20000000 l Q ∧
      (∀ x ∈ l, x ≤ 20000000) ∧
      (∀ Q' : List (List ℕ), IsPacking 20000000 l Q' → Q.length ≤ Q'.length) ∧
      15401 * Q.length + 50 < 10000 * ((firstFitPacker 20000000).run l).length :=
  (firstFitPacker 20000000).exists_ratio_violation_gt_15401_of_ge
    (by omega) (by omega) (by omega) 50

/-! ### 5. Canonical `Online.Problem` Bridge and `DetStrategy` Witnesses -/

private def req3_one : (binPackingProblem 3).Req := ⟨1, by omega⟩
private def req3_two : (binPackingProblem 3).Req := ⟨2, by omega⟩
private def reqs3_phase1 : List (binPackingProblem 3).Req := [req3_one, req3_one, req3_one]
private def reqs3_phase0 : List (binPackingProblem 3).Req :=
  [req3_one, req3_one, req3_one, req3_two, req3_two, req3_two]

private def req5_two : (binPackingProblem 5).Req := ⟨2, by omega⟩
private def req5_three : (binPackingProblem 5).Req := ⟨3, by omega⟩
private def reqs5_phase1 : List (binPackingProblem 5).Req := [req5_two, req5_two]
private def reqs5_phase0 : List (binPackingProblem 5).Req :=
  [req5_two, req5_two, req5_three, req5_three]

private theorem witness_binPackingProblem_cap3 :
    (firstFitPacker 3).toDetStrategy.cost [] reqs3_phase1 = 1 ∧
      (firstFitPacker 3).toDetStrategy.cost [] reqs3_phase0 = 4 ∧
      (binPackingProblem 3).ValidSchedule [] reqs3_phase0
        [[[1]], [[1], [1]], [[1], [1], [1]],
         [[1, 2], [1], [1]], [[1, 2], [1, 2], [1]], [[1, 2], [1, 2], [1, 2]]] ∧
      (binPackingProblem 3).scheduleCost [] reqs3_phase0
        [[[1]], [[1], [1]], [[1], [1], [1]],
         [[1, 2], [1], [1]], [[1, 2], [1, 2], [1]], [[1, 2], [1, 2], [1, 2]]] = 3 := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [(firstFitPacker 3).toDetStrategy_cost]; rfl
  · rw [(firstFitPacker 3).toDetStrategy_cost]; rfl
  · refine ⟨⟨none, rfl⟩, ⟨none, rfl⟩, ⟨none, rfl⟩,
      ⟨some 0, rfl⟩, ⟨some 1, rfl⟩, ⟨some 2, rfl⟩, trivial⟩

private theorem witness_binPackingProblem_validSchedule_ff :
    (binPackingProblem 5).ValidSchedule [] reqs5_phase0
      [[[2]], [[2, 2]], [[2, 2], [3]], [[2, 2], [3], [3]]] ∧
      (binPackingProblem 5).scheduleCost [] reqs5_phase0
        [[[2]], [[2, 2]], [[2, 2], [3]], [[2, 2], [3], [3]]] = 3 := by
  refine ⟨?_, rfl⟩
  refine ⟨⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨none, rfl⟩, ⟨none, rfl⟩, trivial⟩

private theorem witness_binPackingProblem_validSchedule_opt :
    (binPackingProblem 5).ValidSchedule [] reqs5_phase0
      [[[2]], [[2], [2]], [[2, 3], [2]], [[2, 3], [2, 3]]] ∧
      (binPackingProblem 5).scheduleCost [] reqs5_phase0
        [[[2]], [[2], [2]], [[2, 3], [2]], [[2, 3], [2, 3]]] = 2 := by
  refine ⟨?_, rfl⟩
  refine ⟨⟨none, rfl⟩, ⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨some 1, rfl⟩, trivial⟩

private theorem witness_findInsertedBin_concrete :
    findInsertedBin [] [[2]] = none ∧
      findInsertedBin [[2]] [[2, 2]] = some 0 ∧
      findInsertedBin [[2, 3], [2]] [[2, 3], [2, 3]] = some 1 ∧
      findInsertedBin [[2, 2]] [[2, 2], [3]] = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem witness_toDetStrategy_roundTrip :
    (firstFitPacker 5).toDetStrategy.cost [] reqs5_phase1 = 1 ∧
      (firstFitPacker 5).toDetStrategy.cost [] reqs5_phase0 = 3 ∧
      splitPacker5.toDetStrategy.cost [] reqs5_phase1 = 2 ∧
      splitPacker5.toDetStrategy.cost [] reqs5_phase0 = 2 ∧
      (DetStrategy.toOnlinePacker (firstFitPacker 5).toDetStrategy).run
        (reqs5_phase0.map Subtype.val) = [[2, 2], [3], [3]] ∧
      (DetStrategy.toOnlinePacker splitPacker5.toDetStrategy).toDetStrategy.cost [] reqs5_phase0 =
        2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(firstFitPacker 5).toDetStrategy_cost]; rfl
  · rw [(firstFitPacker 5).toDetStrategy_cost]; rfl
  · rw [splitPacker5.toDetStrategy_cost]; rfl
  · rw [splitPacker5.toDetStrategy_cost]; rfl
  · rw [DetStrategy.toOnlinePacker_run, OnlinePacker.toDetStrategy_finalState]; rfl
  · rw [OnlinePacker.toDetStrategy_cost, DetStrategy.toOnlinePacker_run_length,
      splitPacker5.toDetStrategy_cost]
    rfl

private theorem witness_firstFit_isCompetitive_two :
    (firstFitPacker 3).toDetStrategy.IsCompetitive 2 0 ∧
      (firstFitPacker 5).toDetStrategy.IsCompetitive 2 0 ∧
      (firstFitPacker 1805).toDetStrategy.IsCompetitive 2 0 ∧
      (firstFitPacker 3263441).toDetStrategy.IsCompetitive 2 0 :=
  ⟨firstFitPacker_toDetStrategy_isCompetitive_two 3,
    firstFitPacker_toDetStrategy_isCompetitive_two 5,
    firstFitPacker_toDetStrategy_isCompetitive_two 1805,
    firstFitPacker_toDetStrategy_isCompetitive_two 3263441⟩

private theorem witness_detStrategy_gt_1536 :
    ∃ reqs offStates,
      (binPackingProblem 1805).ValidSchedule [] reqs offStates ∧
      1536 * (binPackingProblem 1805).scheduleCost [] reqs offStates + 100 <
        1000 * (firstFitPacker 1805).toDetStrategy.cost [] reqs :=
  DetStrategy.exists_ratio_violation_gt_1536 (firstFitPacker 1805).toDetStrategy
    (by decide) (by decide) 100

private theorem witness_detStrategy_gt_15401 :
    ∃ reqs offStates,
      (binPackingProblem 3263441).ValidSchedule [] reqs offStates ∧
      15401 * (binPackingProblem 3263441).scheduleCost [] reqs offStates + 100 <
        10000 * (firstFitPacker 3263441).toDetStrategy.cost [] reqs :=
  DetStrategy.exists_ratio_violation_gt_15401 (firstFitPacker 3263441).toDetStrategy
    (by decide) (by decide) 100

private theorem witness_detStrategy_gt_15401_of_ge :
    ∃ reqs offStates,
      (binPackingProblem 20000000).ValidSchedule [] reqs offStates ∧
      15401 * (binPackingProblem 20000000).scheduleCost [] reqs offStates + 100 <
        10000 * (firstFitPacker 20000000).toDetStrategy.cost [] reqs :=
  DetStrategy.exists_ratio_violation_gt_15401_of_ge (by omega)
    (firstFitPacker 20000000).toDetStrategy (by decide) (by decide) 100

private theorem witness_detStrategy_gt_15401474 :
    ∃ reqs offStates,
      (binPackingProblem 10650056950805).ValidSchedule [] reqs offStates ∧
      15401474 * (binPackingProblem 10650056950805).scheduleCost [] reqs offStates + 100 <
        10000000 * (firstFitPacker 10650056950805).toDetStrategy.cost [] reqs :=
  DetStrategy.exists_ratio_violation_gt_15401474 (firstFitPacker 10650056950805).toDetStrategy
    (by decide) (by decide) 100

private theorem witness_detStrategy_not_isCompetitive_one :
    ¬ (firstFitPacker 3).toDetStrategy.IsCompetitive 1 100 ∧
      ¬ (firstFitPacker 5).toDetStrategy.IsCompetitive 1 100 ∧
      ¬ (firstFitPacker 1805).toDetStrategy.IsCompetitive 1 100 ∧
      ¬ (firstFitPacker 3263441).toDetStrategy.IsCompetitive 1 100 :=
  ⟨DetStrategy.not_isCompetitive_one_of_ge_three (by omega) _ 100,
    DetStrategy.not_isCompetitive_one_of_ge_three (by omega) _ 100,
    DetStrategy.not_isCompetitive_one_of_ge_three (by omega) _ 100,
    DetStrategy.not_isCompetitive_one (by omega) _ 100⟩

/-! ### 6. Concrete `RandStrategy` and `BehavioralStrategy` Witnesses and Lower Bounds -/

/-- Uniform distribution on `Fin 3` used to form the tight `(2 / 3, 1 / 3)` mixture of
`firstFitPacker 5` and `splitPacker5` on `binPackingProblem 5`. -/
private noncomputable def uniformFin3 : PMF (Fin 3) :=
  ⟨fun _ => (3 : ENNReal)⁻¹, by
    have hsum : ∑ _i : Fin 3, (3 : ENNReal)⁻¹ = 1 := by
      rw [Fin.sum_univ_three]
      have h3 : (3 : ENNReal) ≠ 0 := by norm_num
      have h3top : (3 : ENNReal) ≠ ⊤ := by norm_num
      calc
        (3 : ENNReal)⁻¹ + (3 : ENNReal)⁻¹ + (3 : ENNReal)⁻¹
            = (1 + 1 + 1) * (3 : ENNReal)⁻¹ := by ring
        _ = 3 * (3 : ENNReal)⁻¹ := by norm_num
        _ = 1 := ENNReal.mul_inv_cancel h3 h3top
    simpa only [hsum] using hasSum_fintype (fun _ : Fin 3 => (3 : ENNReal)⁻¹)⟩

/-- Uniform fair-coin distribution on `Bool`. -/
private noncomputable def uniformBool : PMF Bool :=
  ⟨fun _ => (2 : ENNReal)⁻¹, by
    have hsum : ∑ _b : Bool, (2 : ENNReal)⁻¹ = 1 := by
      rw [Fintype.sum_bool]
      have h2 : (2 : ENNReal) ≠ 0 := by norm_num
      have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
      calc
        (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹
            = (1 + 1) * (2 : ENNReal)⁻¹ := by ring
        _ = 2 * (2 : ENNReal)⁻¹ := by norm_num
        _ = 1 := ENNReal.mul_inv_cancel h2 h2top
    simpa only [hsum] using hasSum_fintype (fun _ : Bool => (2 : ENNReal)⁻¹)⟩

/-- Concrete randomized online bin-packing strategy (`RandStrategy (binPackingProblem 5)`)
playing `firstFitPacker 5` with probability `2 / 3` and `splitPacker5` with probability `1 / 3`.
On `[2, 2]` (`OPT = 1`) and `[2, 2, 3, 3]` (`OPT = 2`), its exact expected costs are `4 / 3` and
`8 / 3`, matching the Sylvester `k = 2` randomized lower bound `4 / 3` with equality. -/
private noncomputable def ffSplitMixture5 : RandStrategy (binPackingProblem 5) :=
  PMF.map
    (fun i : Fin 3 =>
      if i = 2 then splitPacker5.toDetStrategy else (firstFitPacker 5).toDetStrategy)
    uniformFin3

/-- Concrete 50/50 randomized mixture of `firstFitPacker C` and `newBinPacker C`. -/
private noncomputable def ffNewBinMixture (C : ℕ) : RandStrategy (binPackingProblem C) :=
  PMF.map
    (fun b : Bool =>
      if b then (firstFitPacker C).toDetStrategy else (newBinPacker C).toDetStrategy)
    uniformBool

private theorem witness_randStrategy_expectedCost_tight :
    RandStrategy.expectedCost ffSplitMixture5 [] reqs5_phase1 =
        (4 : ENNReal) * (3 : ENNReal)⁻¹ ∧
      RandStrategy.expectedCost ffSplitMixture5 [] reqs5_phase0 =
        (8 : ENNReal) * (3 : ENNReal)⁻¹ := by
  rcases witness_toDetStrategy_roundTrip with ⟨hff1, hff0, hsp1, hsp0, _, _⟩
  refine ⟨?_, ?_⟩
  · unfold ffSplitMixture5
    rw [RandStrategy.expectedCost_map, tsum_fintype, Fin.sum_univ_three]
    change (3 : ENNReal)⁻¹ * ↑((firstFitPacker 5).toDetStrategy.cost [] reqs5_phase1) +
        (3 : ENNReal)⁻¹ * ↑((firstFitPacker 5).toDetStrategy.cost [] reqs5_phase1) +
        (3 : ENNReal)⁻¹ * ↑(splitPacker5.toDetStrategy.cost [] reqs5_phase1) =
      (4 : ENNReal) * (3 : ENNReal)⁻¹
    rw [hff1, hsp1]
    norm_num
    ring
  · unfold ffSplitMixture5
    rw [RandStrategy.expectedCost_map, tsum_fintype, Fin.sum_univ_three]
    change (3 : ENNReal)⁻¹ * ↑((firstFitPacker 5).toDetStrategy.cost [] reqs5_phase0) +
        (3 : ENNReal)⁻¹ * ↑((firstFitPacker 5).toDetStrategy.cost [] reqs5_phase0) +
        (3 : ENNReal)⁻¹ * ↑(splitPacker5.toDetStrategy.cost [] reqs5_phase0) =
      (8 : ENNReal) * (3 : ENNReal)⁻¹
    rw [hff0, hsp0]
    norm_num
    ring

private theorem witness_randStrategy_not_isCompetitive_k2 :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture (sylvesterCap 2))
        ((1 : ENNReal) / (1 : ENNReal)) (100 : ENNReal) := by
  have hlt : sylvesterDen 2 * 1 < sylvesterNum 2 * 1 := by
    rw [sylvesterNum_two, sylvesterDen_two]
    omega
  simpa only [Nat.cast_one] using
    RandStrategy.not_isCompetitive_of_lt_sylvester (k := 2) (by decide)
      (ffNewBinMixture (sylvesterCap 2)) hlt (c_add := 100) (by norm_num)

private theorem witness_randStrategy_not_isCompetitive_twoPhase_three :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 3)
        ((5 : ENNReal) / (4 : ENNReal)) (100 : ENNReal) :=
  RandStrategy.not_isCompetitive_of_lt_twoPhase (by omega : 3 ≤ 3) (ffNewBinMixture 3)
    (a := 5) (b := 4) (by decide) (c_add := 100) (by norm_num)

private theorem witness_randStrategy_not_isCompetitive_one_ge_three :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 3) 1 (100 : ENNReal) ∧
      ¬ RandStrategy.IsCompetitive ffSplitMixture5 1 (100 : ENNReal) :=
  ⟨RandStrategy.not_isCompetitive_one_of_ge_three (by omega : 3 ≤ 3) (ffNewBinMixture 3)
      (c_add := 100) (by norm_num),
    RandStrategy.not_isCompetitive_one_of_ge_three (by omega : 3 ≤ 5) ffSplitMixture5
      (c_add := 100) (by norm_num)⟩

private theorem witness_randStrategy_not_isCompetitive_gt_1536 :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 1805)
      ((1536 : ENNReal) / (1000 : ENNReal)) (100 : ENNReal) :=
  RandStrategy.not_isCompetitive_gt_1536 (ffNewBinMixture 1805)
    (a := 1536) (b := 1000) (by decide) (by decide) (by norm_num)

private theorem witness_randStrategy_not_isCompetitive_gt_15401 :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 3263441)
      ((15401 : ENNReal) / (10000 : ENNReal)) (100 : ENNReal) :=
  RandStrategy.not_isCompetitive_gt_15401 (ffNewBinMixture 3263441)
    (a := 15401) (b := 10000) (by decide) (by decide) (by norm_num)

private theorem witness_randStrategy_not_isCompetitive_gt_15401474 :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 10650056950805)
      ((15401474 : ENNReal) / (10000000 : ENNReal)) (100 : ENNReal) :=
  RandStrategy.not_isCompetitive_gt_15401474 (ffNewBinMixture 10650056950805)
    (a := 15401474) (b := 10000000) (by decide) (by decide) (by norm_num)

private theorem witness_randStrategy_not_isCompetitive_gt_15401_of_ge :
    ¬ RandStrategy.IsCompetitive (ffNewBinMixture 20000000)
      ((15401 : ENNReal) / (10000 : ENNReal)) (100 : ENNReal) :=
  RandStrategy.not_isCompetitive_gt_15401_of_ge (by omega) (ffNewBinMixture 20000000)
    (a := 15401) (b := 10000) (by decide) (by decide) (by norm_num)

/-- Fresh-coin-per-step behavioural online bin packer: alternates opening a fresh bin on even steps
with tossing a fresh fair coin (`uniformBool`) on odd steps between placing into the last open bin
and opening a new bin. Because it draws an independent coin at unboundedly many steps, it naturally
inhabits `BehavioralStrategy` rather than a countably supported mixture `PMF (DetStrategy _)`. -/
private noncomputable def coinFlipBehavioralPacker (C : ℕ) :
    BehavioralStrategy (binPackingProblem C) where
  Mem := List (List ℕ) × Bool
  ValidMem _ := True
  project := Prod.fst
  init s₀ := (s₀, false)
  step m r :=
    if m.2 then
      uniformBool.map fun b =>
        (onlineInsert C r.val (if b then some (m.1.length - 1) else none) m.1, false)
    else
      PMF.pure (onlineInsert C r.val none m.1, true)
  valid_init _ := ⟨trivial, rfl⟩
  valid_step r _ m' hm' := by
    split_ifs at hm'
    · rw [PMF.mem_support_map_iff] at hm'
      rcases hm' with ⟨b, -, rfl⟩
      exact ⟨trivial, _, rfl⟩
    · rw [PMF.support_pure, Set.mem_singleton_iff] at hm'
      subst hm'
      exact ⟨trivial, none, rfl⟩

example :
    ¬ (coinFlipBehavioralPacker (sylvesterCap 2)).IsCompetitive
        ((1 : ENNReal) / (1 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 12).IsCompetitive
        ((1 : ENNReal) / (1 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 3).IsCompetitive
        ((5 : ENNReal) / (4 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 3).IsCompetitive 1 (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 1805).IsCompetitive
        ((1536 : ENNReal) / (1000 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 3263441).IsCompetitive
        ((15401 : ENNReal) / (10000 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 10650056950805).IsCompetitive
        ((15401474 : ENNReal) / (10000000 : ENNReal)) (100 : ENNReal) ∧
      ¬ (coinFlipBehavioralPacker 20000000).IsCompetitive
        ((15401 : ENNReal) / (10000 : ENNReal)) (100 : ENNReal) :=
  ⟨by
      have hlt : sylvesterDen 2 * 1 < sylvesterNum 2 * 1 := by
        rw [sylvesterNum_two, sylvesterDen_two]
        omega
      simpa only [Nat.cast_one] using
        BehavioralStrategy.not_isCompetitive_of_lt_sylvester (k := 2) (by decide)
          (coinFlipBehavioralPacker (sylvesterCap 2)) hlt (c_add := 100) (by norm_num),
    by
      have hlt : sylvesterDen 2 * 1 < sylvesterNum 2 * 1 := by
        rw [sylvesterNum_two, sylvesterDen_two]
        omega
      simpa only [Nat.cast_one] using
        BehavioralStrategy.not_isCompetitive_sylvester_of_ge_cap (k := 2) (C := 12) (by decide)
          (by decide) (coinFlipBehavioralPacker 12) hlt (c_add := 100) (by norm_num),
    BehavioralStrategy.not_isCompetitive_of_lt_twoPhase (by omega : 3 ≤ 3)
      (coinFlipBehavioralPacker 3) (a := 5) (b := 4) (by decide) (c_add := 100) (by norm_num),
    BehavioralStrategy.not_isCompetitive_one_of_ge_three (by omega : 3 ≤ 3)
      (coinFlipBehavioralPacker 3) (c_add := 100) (by norm_num),
    BehavioralStrategy.not_isCompetitive_gt_1536 (coinFlipBehavioralPacker 1805)
      (a := 1536) (b := 1000) (by decide) (by decide) (by norm_num),
    BehavioralStrategy.not_isCompetitive_gt_15401 (coinFlipBehavioralPacker 3263441)
      (a := 15401) (b := 10000) (by decide) (by decide) (by norm_num),
    BehavioralStrategy.not_isCompetitive_gt_15401474 (coinFlipBehavioralPacker 10650056950805)
      (a := 15401474) (b := 10000000) (by decide) (by decide) (by norm_num),
    BehavioralStrategy.not_isCompetitive_gt_15401_of_ge (by omega)
      (coinFlipBehavioralPacker 20000000) (a := 15401) (b := 10000) (by decide) (by decide)
      (by norm_num)⟩

example :
    (BehavioralStrategy.ofDetStrategy (firstFitPacker 3).toDetStrategy).IsCompetitive 2 0 ∧
      (BehavioralStrategy.ofDetStrategy (firstFitPacker 3263441).toDetStrategy).IsCompetitive
        2 0 :=
  ⟨by simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      (BehavioralStrategy.isCompetitive_ofDetStrategy_iff _ 2 0).mpr
        (firstFitPacker_toDetStrategy_isCompetitive_two 3),
    by simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      (BehavioralStrategy.isCompetitive_ofDetStrategy_iff _ 2 0).mpr
        (firstFitPacker_toDetStrategy_isCompetitive_two 3263441)⟩

/-! ### 7. Direct Instantiation of Every Canonical-Capacity `OnlinePacker` Headline Theorem -/

private theorem witness_yao_from_sylvester_firstFit :
    ∃ l Q,
      IsPacking 41 l Q ∧
      (∀ x ∈ l, x ≤ 41) ∧
      (∀ Q' : List (List ℕ), IsPacking 41 l Q' → Q.length ≤ Q'.length) ∧
      5 ≤ Q.length ∧
      3 * Q.length ≤ 2 * ((firstFitPacker 41).run l).length :=
  (firstFitPacker 41).yao_lower_bound_from_sylvester 5

private theorem witness_brown_liang_firstFit :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      10 ≤ Q.length ∧
      217 * Q.length ≤ 141 * ((firstFitPacker 1805).run l).length :=
  (firstFitPacker 1805).brown_liang_lower_bound 10

private theorem witness_brown_liang_violation_1536 :
    ∃ l Q,
      IsPacking 1805 l Q ∧
      (∀ x ∈ l, x ≤ 1805) ∧
      (∀ Q' : List (List ℕ), IsPacking 1805 l Q' → Q.length ≤ Q'.length) ∧
      1536 * Q.length + 100 < 1000 * ((firstFitPacker 1805).run l).length :=
  (firstFitPacker 1805).exists_ratio_violation_gt_1536 (by decide) (by decide) 100

private theorem witness_van_vliet_firstFit :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      10 ≤ Q.length ∧
      56029 * Q.length ≤ 36379 * ((firstFitPacker 3263441).run l).length :=
  (firstFitPacker 3263441).van_vliet_lower_bound 10

private theorem witness_van_vliet_violation_15401 :
    ∃ l Q,
      IsPacking 3263441 l Q ∧
      (∀ x ∈ l, x ≤ 3263441) ∧
      (∀ Q' : List (List ℕ), IsPacking 3263441 l Q' → Q.length ≤ Q'.length) ∧
      15401 * Q.length + 100 < 10000 * ((firstFitPacker 3263441).run l).length :=
  (firstFitPacker 3263441).exists_ratio_violation_gt_15401 (by decide) (by decide) 100

private theorem witness_van_vliet_six_firstFit :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      10 ≤ Q.length ∧
      386569703 * Q.length ≤ 250995257 * ((firstFitPacker 10650056950805).run l).length :=
  (firstFitPacker 10650056950805).van_vliet_six_phase_lower_bound 10

private theorem witness_van_vliet_six_violation :
    ∃ l Q,
      IsPacking 10650056950805 l Q ∧
      (∀ x ∈ l, x ≤ 10650056950805) ∧
      (∀ Q' : List (List ℕ), IsPacking 10650056950805 l Q' → Q.length ≤ Q'.length) ∧
      15401474 * Q.length + 100 < 10000000 * ((firstFitPacker 10650056950805).run l).length :=
  (firstFitPacker 10650056950805).exists_ratio_violation_van_vliet_six_phase (by decide) 100

end CslibFrontierTests.Algorithms.Lean.BinPacking.VanVlietLowerBound
