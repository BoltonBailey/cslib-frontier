/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Paging.LRU
public import CslibFrontier.DataStructure.Paging.Partition
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# Tests for the McGeoch–Sleator Partition Algorithm

Kernel-checked rational expected costs (`simp` + `norm_num` / `decide`, zero `native_decide`) for
`CslibFrontier.DataStructure.Paging.Partition`: concrete `k = 1`, `k = 2`, `k = 3`, and `k = 4`
traces (including warmup from empty and partial caches, empty intermediate blocks `S_i = ∅` with
`k_i < k_{i-1}`, cyclic nemesis comparison against deterministic LRU, concrete `k = 2, n = 4`
strict separation against `markingStrategy`, non-lazy offline schedule admissibility, and tight
`H_k` competitiveness instantiations).
-/

public section

namespace CslibFrontierTests.PagingPartition

open Cslib.DataStructure.Online Cslib.DataStructure.Paging
open scoped ENNReal

private theorem ofReal_div_nat (a b : ℕ) (hb : 0 < b) :
    ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [ENNReal.ofReal_div_of_pos hb', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-! ### `k = 1` (`H_1 = 1`) traces and competitiveness -/

/-- At `k = 1` from `∅`, `[0, 1, 0, 2]` incurs exact cost `4` (every request is outside after
dropping zero-quota blocks), matching `OPT = 4` and `H_1 = 1`. -/
example :
    partExpectedCost 1 (initPartTracker (∅ : Finset ℕ)) [0, 1, 0, 2] = 4 ∧
      outsideCount 1 (initPartTracker (∅ : Finset ℕ)) [0, 1, 0, 2] = 4 ∧
      harmonic 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [partExpectedCost, stepPartCost, blocksMissProb, stepPartTracker, initPartTracker,
      dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
    norm_num
  · simp [outsideCount, isOutsideReq, stepPartTracker, initPartTracker, dropZeroQuota,
      blocksPages, lastQuota, lastQuotaFrom]
  · simp only [harmonic_succ, harmonic_zero]
    norm_num

example :
    (partitionStrategy 1 (by omega)).expectedCost ({0} : Finset ℕ) [0, 0, 1, 1] = 1 := by
  have hvalid : ValidCache 1 ({0} : Finset ℕ) := by simp [ValidCache]
  have htr : partExpectedCost 1 (initPartTracker ({0} : Finset ℕ)) [0, 0, 1, 1] = 1 := by
    simp [partExpectedCost, stepPartCost, blocksMissProb, stepPartTracker, initPartTracker,
      dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
  rw [expectedCost_partitionStrategy_eq (by omega) hvalid, htr]
  norm_num

/-! ### `k = 2` (`H_2 = 3 / 2`) cyclic traces and separation from LRU and Marking -/

/-- On `[0, 1, 2, 0, 1, 2]` from `∅` (`k = 2`), Partition incurs expected cost `5` against
`OPT = 4` (`5 ≤ (3 / 2) * 4 = 6`). -/
example :
    partExpectedCost 2 (initPartTracker (∅ : Finset ℕ)) [0, 1, 2, 0, 1, 2] = 5 ∧
      outsideCount 2 (initPartTracker (∅ : Finset ℕ)) [0, 1, 2, 0, 1, 2] = 4 := by
  refine ⟨?_, ?_⟩
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num
  · simp [outsideCount, isOutsideReq, stepPartTracker, initPartTracker, dropZeroQuota,
      blocksPages, lastQuota, lastQuotaFrom, promoteBlocks, decQuotas]

/-- On the cyclic nemesis `[2, 0, 1, 2, 0, 1]` from `{0, 1}` (`k = 2`), Partition incurs exact
expected cost `9 / 2 = (3 / 2) * OPT` (with `OPT = 3`), strictly beating deterministic LRU
(`5` from `[0, 1]` and `6 = 2 * OPT` from `[1, 0]`). -/
example :
    (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] = 9 / 2 ∧
      lruFaults 2 [1, 0] [2, 0, 1, 2, 0, 1] = 6 ∧
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] <
        (lruFaults 2 [1, 0] [2, 0, 1, 2, 0, 1] : ℝ≥0∞) := by
  have hvalid : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  have htr :
      partExpectedCost 2 (initPartTracker ({0, 1} : Finset ℕ)) [2, 0, 1, 2, 0, 1] = 9 / 2 := by
    simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num
  have hpart_real :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] =
        ENNReal.ofReal ((9 : ℝ) / 2) := by
    rw [expectedCost_partitionStrategy_eq (by omega) hvalid, htr]
    norm_num
  have hpart :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset ℕ) [2, 0, 1, 2, 0, 1] =
        9 / 2 := by
    rw [hpart_real]
    simpa using ofReal_div_nat 9 2 (by omega)
  have hlru : lruFaults 2 [1, 0] [2, 0, 1, 2, 0, 1] = 6 := by decide
  refine ⟨hpart, hlru, ?_⟩
  rw [hpart_real, hlru, ← ENNReal.ofReal_natCast 6]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- **Concrete `k = 2, n = 4` separation between Partition and Marking:** on the FKLMSY 4-page
block `[2, 3, 0, 1, 3, 2, 1, 0]` from `{0, 1}` (`OPT = 5`), Partition incurs exact expected cost
`27 / 4 = 6.75 ≤ (3 / 2) * 5`, strictly less than randomized marking's exact expected cost `8`. -/
example :
    let reqs : List (Fin 4) := [2, 3, 0, 1, 3, 2, 1, 0]
    (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs = 27 / 4 ∧
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs = 8 ∧
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs <
        (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4)) reqs := by
  dsimp only
  have hvalid : ValidCache 2 ({0, 1} : Finset (Fin 4)) := by unfold ValidCache; decide
  have hpart_q :
      partExpectedCost 2 (initPartTracker ({0, 1} : Finset (Fin 4)))
        [2, 3, 0, 1, 3, 2, 1, 0] = 27 / 4 := by
    simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num
  have hmark_q :
      trackerExpectedCost 2 (initTracker ({0, 1} : Finset (Fin 4)))
        [2, 3, 0, 1, 3, 2, 1, 0] = 8 := by
    simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]
    norm_num
  have hpart_real :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = ENNReal.ofReal ((27 : ℝ) / 4) := by
    rw [expectedCost_partitionStrategy_eq (by omega) hvalid, hpart_q]
    norm_num
  have hpart :
      (partitionStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = 27 / 4 := by
    rw [hpart_real]
    simpa using ofReal_div_nat 27 4 (by omega)
  have hmark :
      (markingStrategy 2 (by omega)).expectedCost ({0, 1} : Finset (Fin 4))
        [2, 3, 0, 1, 3, 2, 1, 0] = 8 := by
    rw [expectedCost_markingStrategy_eq (by omega) hvalid, hmark_q]
    norm_num
  refine ⟨hpart, hmark, ?_⟩
  rw [hpart_real, hmark, ← ENNReal.ofReal_ofNat 8]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-! ### `k = 3` comparison and `k = 4` empty-block boundary witness -/

/-- At `k = 3` from `{0, 1, 2}` on `[3, 4, 0]`, Partition incurs expected cost `23 / 9`
(`1 + 1 + (1 - (2/3) * (2/3))`), strictly below randomized marking's `8 / 3 = 24 / 9`. -/
example :
    partExpectedCost 3 (initPartTracker ({0, 1, 2} : Finset ℕ)) [3, 4, 0] = 23 / 9 ∧
      trackerExpectedCost 3 (initTracker ({0, 1, 2} : Finset ℕ)) [3, 4, 0] = 8 / 3 := by
  refine ⟨?_, ?_⟩
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom]
    norm_num
  · simp only [trackerExpectedCost, stepTrackerCost, stepTracker, initTracker]
    norm_num

/-- **Empty intermediate block boundary (`S_i = ∅`, `k_i < k_{i-1}`):** at `k = 4` from
`{0, 1, 2, 3}`, serving `[4, 5, 4]` produces intermediate blocks `[({0, 1, 2, 3}, 3), (∅, 2)]`
where the second block is empty with strictly smaller quota `2 < 3`; subsequently requesting `0`
misses with probability `1 - (3/4)*(2/3) = 1/2`, for total expected cost `11 / 4`. -/
example :
    runPartTracker 4 (initPartTracker ({0, 1, 2, 3} : Finset ℕ)) [4, 5, 4] =
        ⟨[⟨{0, 1, 2, 3}, 3⟩, ⟨∅, 2⟩], {4, 5}⟩ ∧
      partExpectedCost 4 (initPartTracker ({0, 1, 2, 3} : Finset ℕ)) [4, 5, 4, 0] = 11 / 4 := by
  refine ⟨?_, ?_⟩
  · simp [runPartTracker, stepPartTracker, initPartTracker, dropZeroQuota, blocksPages,
      lastQuota, lastQuotaFrom, promoteBlocks, decQuotas]
  · simp [partExpectedCost, stepPartCost, blocksMissProb, tailHitProb, stepPartTracker,
      initPartTracker, dropZeroQuota, blocksPages, lastQuota, lastQuotaFrom, promoteBlocks,
      decQuotas]
    norm_num

/-! ### Non-lazy offline schedules and non-vacuity checks -/

/-- A non-lazy valid offline schedule from `{0, 1}` (`k = 2`) on `[2, 0]` that drops *both* pages
on the first miss (`{0, 1} ↦ {2} ↦ {2, 0}`): `partitionStrategy_expectedCost_le` applies directly
without any lazy-schedule restriction. -/
example :
    let s₀ : Finset ℕ := {0, 1}
    let reqs : List ℕ := [2, 0]
    let offStates : List (Finset ℕ) := [{2}, {2, 0}]
    (problem ℕ 2).ValidSchedule s₀ reqs offStates ∧
      (partitionStrategy 2 (by omega)).expectedCost s₀ reqs ≤
        ENNReal.ofReal (harmonic 2) * (problem ℕ 2).scheduleCost s₀ reqs offStates := by
  dsimp only
  have hs₀ : ValidCache 2 ({0, 1} : Finset ℕ) := by simp [ValidCache]
  have hv : (problem ℕ 2).ValidSchedule ({0, 1} : Finset ℕ) [2, 0] [{2}, {2, 0}] := by
    refine ⟨?_, ?_, trivial⟩
    · simp [ValidStep]
    · refine ⟨by simp, by simp, by simp, ?_⟩
      intro x hx
      simp at hx ⊢
      tauto
  exact ⟨hv, partitionStrategy_expectedCost_le (by omega) hs₀ hv⟩

/-! ### Concrete `BehavioralStrategy.IsCompetitive` and tightness instantiations -/

/-- For `k = 1`, `H_1 = 1`, so `partitionStrategy 1` is `(1, 0)`-competitive. -/
theorem partitionStrategy_one_isCompetitive :
    (partitionStrategy (α := ℕ) 1 (by omega)).IsCompetitive 1 0 := by
  have h := partitionStrategy_isCompetitive (α := ℕ) (k := 1) (by omega)
  have hH1 : ENNReal.ofReal (harmonic 1) = 1 := by
    simp only [harmonic_succ, harmonic_zero]
    norm_num
  rwa [hH1] at h

/-- For `k = 2`, `H_2 = 3 / 2`, so `partitionStrategy 2` is `(3 / 2, 0)`-competitive on `ℕ`. -/
theorem partitionStrategy_two_isCompetitive :
    (partitionStrategy (α := ℕ) 2 (by omega)).IsCompetitive (3 / 2) 0 := by
  have h := partitionStrategy_isCompetitive (α := ℕ) (k := 2) (by omega)
  have hH2 : ENNReal.ofReal (harmonic 2) = 3 / 2 := by
    have hq : (harmonic 2 : ℝ) = ((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by
      simp only [harmonic_succ, harmonic_zero]
      norm_num
    rw [hq, ofReal_div_nat 3 2 (by omega)]
    norm_cast
  rwa [hH2] at h

/-- For `k = 3`, `H_3 = 11 / 6`, so `partitionStrategy 3` is `(11 / 6, 0)`-competitive on `ℕ`. -/
theorem partitionStrategy_three_isCompetitive :
    (partitionStrategy (α := ℕ) 3 (by omega)).IsCompetitive (11 / 6) 0 := by
  have h := partitionStrategy_isCompetitive (α := ℕ) (k := 3) (by omega)
  have hH3 : ENNReal.ofReal (harmonic 3) = 11 / 6 := by
    have hq : (harmonic 3 : ℝ) = ((11 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) := by
      simp only [harmonic_succ, harmonic_zero]
      norm_num
    rw [hq, ofReal_div_nat 11 6 (by omega)]
    norm_cast
  rwa [hH3] at h

/-- **Tightness and separation on `Fin 4` at `k = 2`:** `partitionStrategy 2` achieves exact
`(3 / 2, 0)`-competitiveness, no behavioural strategy achieves `(7 / 5, b)`-competitiveness from
`∅` for any finite `b`, and `markingStrategy 2` fails `(3 / 2, b)`-competitiveness for every
finite `b`. -/
theorem partition_two_tight_and_beats_marking_fin4 {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (3 / 2) 0 ∧
      ¬ (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitiveFrom ∅ (7 / 5) b ∧
      ¬ (markingStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (3 / 2) b := by
  have hH2 : ENNReal.ofReal (harmonic 2) = (3 : ℝ≥0∞) / 2 := by
    have hq : (harmonic 2 : ℝ) = 3 / 2 := by
      simp only [harmonic_succ, harmonic_zero]
      norm_num
    rw [hq, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  obtain ⟨hcomp, hlb⟩ := partitionStrategy_tight_on_fin (k := 2) (n := 4) (by omega) (by omega)
  obtain ⟨_, hmark⟩ := partitionStrategy_vs_markingStrategy_fin_four
  rw [hH2] at hcomp
  refine ⟨hcomp, hlb (partitionStrategy 2 (by omega)) ?_ hb, ?_⟩
  · rw [hH2]
    have h75 : ((7 : ℝ≥0∞) / 5) = ENNReal.ofReal (7 / 5) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have h32 : ((3 : ℝ≥0∞) / 2) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h75, h32]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · simpa only [hH2] using hmark hb

end CslibFrontierTests.PagingPartition
