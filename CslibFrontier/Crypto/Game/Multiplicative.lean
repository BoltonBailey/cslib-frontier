/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game

/-!
# Distinguishing under multiplicative game comparisons

A bound on the success probability of one test need not bound distinguishing advantage.
Applying the same comparison to both outcomes gives an additive bound, even when an ideal
experiment can abort and cannot accept after the test is negated.

## Main results

* `advantage_le_of_output_comparisons`: convert two Boolean output comparisons.
* `advantage_le_of_multiplicative_comparisons`: also accounts for ideal aborts.
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal NNReal

/-- If both Boolean outcomes obey a one-sided multiplicative and additive comparison,
the distinguishing advantage is at most the multiplier's excess over one plus the error. -/
theorem advantage_le_of_output_comparisons (real ideal : Game) {ρ ε : ℝ}
    (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤ ρ * (ideal.succProbability : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤ ρ * (ideal.failProbability : ℝ) + ε) :
    (advantage real ideal : ℝ) ≤ ρ - 1 + ε := by
  have total (g : Game) : (g.succProbability : ℝ) + (g.failProbability : ℝ) = 1 := by
    exact_mod_cast g.succProbability_add_failProbability
  have yesBound : (ideal.succProbability : ℝ) ≤ 1 := by
    exact_mod_cast ideal.succProbability_le_one
  have noBound : (ideal.failProbability : ℝ) ≤ 1 := by
    linarith [total ideal, NNReal.coe_nonneg ideal.succProbability]
  have hy := mul_le_mul_of_nonneg_left yesBound (sub_nonneg.mpr hρ)
  have hn := mul_le_mul_of_nonneg_left noBound (sub_nonneg.mpr hρ)
  rw [coe_advantage, abs_le]
  constructor <;> nlinarith only [hYes, hNo, hy, hn, total real, total ideal]

/-- When the ideal experiment can abort, compare the real acceptance and rejection probabilities
against `some true` and `some false` respectively, excluding `none` from both tests. The bound
compares the real game with the ideal one after mapping aborts to rejection. -/
theorem advantage_le_of_multiplicative_comparisons (real : Game) (ideal : PMF (Option Bool))
    {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤
      ρ * (Game.succProbability (ideal.map (· == some true)) : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤
      ρ * (Game.succProbability (ideal.map (· == some false)) : ℝ) + ε) :
    (advantage real (ideal.map (· == some true)) : ℝ) ≤ ρ - 1 + ε := by
  apply advantage_le_of_output_comparisons real _ hρ hYes
  have subset : (ideal.map (· == some false)) true ≤ (ideal.map (· == some true)) false := by
    simp only [PMF.map_apply]
    refine tsum_le_tsum fun x => ?_
    cases x with
    | none => simp
    | some b => cases b <;> simp
  have hsubset : (Game.succProbability (ideal.map (· == some false)) : ℝ) ≤
      (Game.failProbability (ideal.map (· == some true)) : ℝ) :=
    NNReal.coe_le_coe.mpr (ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) subset)
  exact hNo.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsubset (zero_le_one.trans hρ)) ε)

end Cslib.Crypto.Game
