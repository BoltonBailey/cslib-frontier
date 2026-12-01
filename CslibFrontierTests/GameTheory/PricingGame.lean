/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Strategic.PricingGame
import Mathlib.Tactic.NormNum

/-!
# Discontinuous `[0, 1]` pricing game: checked instances and boundary tests

Public-surface test client for `CslibFrontier.GameTheory.Strategic.PricingGame` (NRTV Chapter 1,
Section 1.3.5, Example 1.9, pp. 13–14), checking:
1. Tie-breaking boundary: at equal prices `p₁ = p₂ = 3 / 4`, seller 1 captures buyer `B` (`3 / 2`)
   while seller 2 only sells to buyer `C` (`3 / 4`).
2. Nonexistence of pure Nash equilibria (`not_exists_isPureNash`) and finitely supported mixed Nash
   equilibria (`not_exists_isFiniteMixedNash`).
3. Continuous Borel mixed Nash equilibrium (`isBorelMixedNash_pricingEqMeasure`): exact
   best-response payoff evaluation inside `[1 / 2, 1]` (`= 1`) and strictly below `1 / 2`
   (`= 2 p < 1`), and optimality against a pure-mass deviation at `1 / 4`.
-/

public section

namespace CslibFrontierTests.GameTheory.PricingGame

open Cslib.GameTheory.PricingGame MeasureTheory Set

/-- Tie-breaking boundary: at equal prices `3 / 4`, buyer `B` buys from seller 1 (`3 / 2` vs
`3 / 4`). -/
example : seller1Payoff (3 / 4) (3 / 4) = 3 / 2 ∧ seller2Payoff (3 / 4) (3 / 4) = 3 / 4 := by
  simp only [seller1Payoff, seller2Payoff, le_refl, ↓reduceIte, lt_irrefl]
  norm_num

/-- No pure Nash equilibrium exists in `pricingGame` (equivalently in `pricingGame.toCostGame`). -/
example : ¬ ∃ s, pricingGame.toCostGame.IsPureNash s := by
  rintro ⟨s, hs⟩
  exact not_exists_isPureNash ⟨s, pricingGame.isPureNash_toCostGame_iff.1 hs⟩

/-- No finitely supported mixed Nash equilibrium exists in `pricingGame`. -/
example : ¬ ∃ σ₁ σ₂, IsFiniteMixedNash σ₁ σ₂ :=
  not_exists_isFiniteMixedNash

/-- Against `pricingEqMeasure`, posting `3 / 4 ∈ [1 / 2, 1]` earns `1` for both sellers, while
posting `1 / 4 < 1 / 2` strictly underperforms (`1 / 2 < 1`). -/
example :
    borelPayoff₁Pure (3 / 4) pricingEqMeasure = 1 ∧
      borelPayoff₂Pure pricingEqMeasure (3 / 4) = 1 ∧
      borelPayoff₁Pure (1 / 4) pricingEqMeasure = 1 / 2 ∧
      borelPayoff₂Pure pricingEqMeasure (1 / 4) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [borelPayoff₁Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₂Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₁Pure_pricingEqMeasure (by norm_num)]; norm_num
  · rw [borelPayoff₂Pure_pricingEqMeasure (by norm_num)]; norm_num

/-- `pricingEqMeasure` is a symmetric Borel mixed Nash equilibrium with expected payoff `1`, and a
Dirac deviation at `1 / 4` cannot beat it. -/
example :
    IsBorelMixedNash pricingEqMeasure pricingEqMeasure ∧
      borelPayoff₁ pricingEqMeasure pricingEqMeasure = 1 ∧
      borelPayoff₁ (Measure.dirac (1 / 4 : ℝ)) pricingEqMeasure ≤
        borelPayoff₁ pricingEqMeasure pricingEqMeasure := by
  refine ⟨isBorelMixedNash_pricingEqMeasure, borelPayoff₁_pricingEqMeasure, ?_⟩
  refine isBorelMixedNash_pricingEqMeasure.borelPayoff₁_le ?_ (integrable_dirac (by simp))
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  have hmem : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  simp only [Set.indicator_apply, Set.mem_compl_iff, hmem, not_true_eq_false, ↓reduceIte]

end CslibFrontierTests.GameTheory.PricingGame
