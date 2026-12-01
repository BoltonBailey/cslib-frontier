/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Crypto.Game.Multiplicative
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Finite tests for multiplicative game comparisons
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.GameMultiplicative

open Cslib.Crypto
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped ENNReal NNReal

/-- Even two-sided comparisons with multiplier two allow a constant gap. -/
private theorem multiplicative_two_has_constant_advantage :
    let real : Game := PMF.pure true
    let ideal : Game := uniformOfFintype Bool
    (real.succProbability : ℝ) ≤ 2 * (ideal.succProbability : ℝ) ∧
    (real.failProbability : ℝ) ≤ 2 * (ideal.failProbability : ℝ) ∧
    (Game.advantage real ideal : ℝ) = 1 / 2 := by
  dsimp only
  rw [Game.coe_advantage]
  simp [Game.succProbability, Game.failProbability, uniformOfFintype_apply]
  norm_num [ENNReal.toNNReal_ofNat]

example : (Game.advantage (PMF.pure true) (uniformOfFintype Bool) : ℝ) ≤ 2 - 1 + 0 := by
  obtain ⟨hYes, hNo, _⟩ := multiplicative_two_has_constant_advantage
  exact Game.advantage_le_of_output_comparisons _ _ (by norm_num)
    (by simpa only [add_zero] using hYes) (by simpa only [add_zero] using hNo)

private noncomputable def idealWithProgrammingFailure : PMF (Option Bool) :=
  (uniformOfFintype Bool).map fun b => if b then some true else none

private theorem abortGame_accept :
    idealWithProgrammingFailure.map (· == some true) = uniformOfFintype Bool := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_id (uniformOfFintype Bool) using 2
  funext b
  cases b <;> rfl

private theorem abortGame_reject :
    idealWithProgrammingFailure.map (· == some false) = PMF.pure false := by
  rw [idealWithProgrammingFailure, PMF.map_comp]
  convert PMF.map_const (uniformOfFintype Bool) false using 2
  funext b
  cases b <;> rfl

private theorem abortGame_advantage_le {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ ρ - 1 + 1 / 2 := by
  apply Game.advantage_le_of_multiplicative_comparisons _ _ hρ
  · rw [abortGame_accept]
    have hap : (Game.succProbability (uniformOfFintype Bool) : ℝ) = 1 / 2 := by
      norm_num [Game.succProbability, uniformOfFintype_apply, ENNReal.toNNReal_ofNat]
    rw [hap]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one, NNReal.coe_one]
    linarith
  · rw [abortGame_reject]
    norm_num [Game.failProbability, Game.succProbability]

-- Rejecting after negation still requires `some false`; the ideal abort never counts as a hit.
example :
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) = 1 / 2 := by
  apply le_antisymm (by simpa using abortGame_advantage_le (ρ := 1) le_rfl)
  rw [abortGame_accept, multiplicative_two_has_constant_advantage.2.2]

-- Illustrative FAEST-EM Spend with CRT witness reuse: sHide = 54,069 and Q = 2^64.
-- Only the exponent is taken from the example; the accept/abort games above are finite fixtures.
example :
    let x := (2 : ℝ) ^ 64 * 54069 / (2 : ℝ) ^ 128
    (Game.advantage (PMF.pure true)
      (idealWithProgrammingFailure.map (· == some true)) : ℝ) ≤ x + x ^ 2 + 1 / 2 := by
  intro x
  have hx : |x| ≤ 1 := by norm_num [x, abs_of_nonneg]
  have hρ : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr (by dsimp [x]; positivity)
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  refine (abortGame_advantage_le hρ).trans ?_
  calc Real.exp x - 1 + 1 / 2 = (Real.exp x - 1 - x) + (x + 1 / 2) := by ring
    _ ≤ x ^ 2 + (x + 1 / 2) := add_le_add_left h _
    _ = x + x ^ 2 + 1 / 2 := by ring

end CslibFrontierTests.Crypto.GameMultiplicative
