/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Strategic.ThreePlayerZeroSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Three-player zero-sum reduction tests

Checked witnesses exercising `CslibFrontier.GameTheory.Strategic.ThreePlayerZeroSum`
([TardosVazirani2007], Exercise 1.3, p. 26):

1. **Prisoner's Dilemma lifted to a 3-player zero-sum game**: verifies the game is zero-sum
   (`toThreePlayerZeroSum_isZeroSum`), that `(defect, defect, unit)` is a pure & mixed Nash
   equilibrium, and that `(cooperate, cooperate, unit)` is NOT a Nash equilibrium.
2. **Matching Pennies lifted to a 3-player zero-sum game**: verifies the unique mixed Nash
   equilibrium `(1/2, 1/2)` lifts to `threePlayerProfile ![1/2, 1/2] ![1/2, 1/2]`.
3. **Encoded `BimatrixCode` reduction**: verifies `toThreePlayerZeroSumCode` produces a
   well-formed zero-sum `ThreePlayerZeroSumCode` preserving rational Nash equilibria on a concrete
   non-zero-sum `2 × 2` bimatrix code (`[[3, 0], [5, 1]]`, `[[3, 5], [0, 1]]`).
-/

public section

namespace CslibFrontierTests.GameTheory.ThreePlayerZeroSum

open Cslib.GameTheory BimatrixGame

/-! ### 1. Prisoner's Dilemma lifted to 3-player zero-sum -/

/-- Prisoner's Dilemma payoff matrices (action `0` = cooperate, action `1` = defect). -/
def pdGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![3, 0; 5, 1], !![3, 5; 0, 1]⟩

/-- The lifted Prisoner's Dilemma is zero-sum, has `(1, 1, unit)` as a pure Nash equilibrium, and
does not have `(0, 0, unit)` as a pure Nash equilibrium. -/
theorem pd_threePlayerZeroSum_witness :
    pdGame.toThreePlayerZeroSum.IsZeroSum ∧
    pdGame.toThreePlayerZeroSum.IsPureNash
      (fun | 0 => ULift.up (1 : Fin 2) | 1 => ULift.up (1 : Fin 2) | 2 => PUnit.unit) ∧
    ¬ pdGame.toThreePlayerZeroSum.IsPureNash
      (fun | 0 => ULift.up (0 : Fin 2) | 1 => ULift.up (0 : Fin 2) | 2 => PUnit.unit) := by
  refine ⟨pdGame.toThreePlayerZeroSum_isZeroSum, ?_, ?_⟩
  · rw [pdGame.isPureNash_toThreePlayerZeroSum_iff]
    intro b a
    cases b <;> obtain ⟨k⟩ := a <;> fin_cases k <;> simp [pdGame, BimatrixGame.toCostGame]
  · rw [pdGame.isPureNash_toThreePlayerZeroSum_iff]
    intro h
    have h0 := h false (ULift.up 1)
    simp [pdGame, BimatrixGame.toCostGame] at h0
    norm_num at h0

/-! ### 2. Matching Pennies mixed Nash lifting -/

/-- Matching Pennies (`±1` zero-sum game). -/
def mpGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![1, -1; -1, 1], !![-1, 1; 1, -1]⟩

theorem mp_threePlayerZeroSum_mixed :
    mpGame.toThreePlayerZeroSum.IsMixedNash
      (BimatrixGame.threePlayerProfile ![1 / 2, 1 / 2] ![1 / 2, 1 / 2]) := by
  rw [← isNash_iff_isMixedNash_toThreePlayerZeroSum]
  have hmix : IsMixedStrategy (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    rw [isMixedStrategy_iff, Fin.sum_univ_two]
    exact ⟨fun i => by fin_cases i <;> norm_num, by norm_num⟩
  rw [isNash_iff, isBestResponse₁_iff, isBestResponse₂_iff]
  refine ⟨⟨hmix, fun i _ => isPureBestResponse₁_iff.2 fun i' => ?_⟩,
    ⟨hmix, fun j _ => isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
  · fin_cases i <;> fin_cases i' <;>
      simp [mpGame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · fin_cases j <;> fin_cases j' <;>
      simp [mpGame, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-! ### 3. Encoded `BimatrixCode` reduction witness -/

/-- Encoded Prisoner's Dilemma `BimatrixCode`. -/
def pdCode : BimatrixCode :=
  ⟨[[3, 0], [5, 1]], [[3, 5], [0, 1]]⟩

theorem pdCode_threePlayerZeroSum_witness :
    pdCode.toThreePlayerZeroSumCode.WellFormed ∧
    pdCode.toThreePlayerZeroSumCode.IsRationalNash [0, 1] [0, 1] [1] ∧
    ¬ pdCode.toThreePlayerZeroSumCode.IsRationalNash [1, 0] [1, 0] [1] := by
  have hwf : pdCode.WellFormed := by
    rw [BimatrixCode.wellFormed_iff_wellFormedB]
    decide
  have hsumR : ∀ f : Fin pdCode.rows → ℚ, ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  have hsumC : ∀ f : Fin pdCode.cols → ℚ, ∑ j, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
    fun f => Fin.sum_univ_two f
  refine ⟨(BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff pdCode).2 hwf, ?_, ?_⟩
  · rw [BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf]
    refine ⟨?_, rfl⟩
    refine ⟨rfl, rfl, by simp, by norm_num, by simp, by norm_num, fun i => ?_, fun j => ?_⟩
    · fin_cases i <;>
        · simp_rw [hsumC, hsumR]
          simp [pdCode, BimatrixCode.toMatA]
    · fin_cases j <;>
        · simp_rw [hsumC, hsumR]
          simp [pdCode, BimatrixCode.toMatB]
  · rw [BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf]
    rintro ⟨h, _⟩
    have h0 := h.2.2.2.2.2.2.1 ⟨1, by decide⟩
    simp_rw [hsumC, hsumR] at h0
    simp [pdCode, BimatrixCode.toMatA] at h0
    norm_num at h0

end CslibFrontierTests.GameTheory.ThreePlayerZeroSum
