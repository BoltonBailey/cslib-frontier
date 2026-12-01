/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.ResourceAllocation.PowerElasticity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests and boundary witnesses for Exercises 17.4–17.5, Example 17.6, and Exercises 21.1–21.2

Exercises:
* Exercise 17.4 (`KellyGame.strictConcaveOn_payoff`, `KellyGame.continuousOn_derivWithin_payoff`):
  strict concavity and `C¹` regularity of a user's payoff on a concrete linear-utility game.
* Exercise 17.5 (`KellyGame.IsNashEquilibrium.exists_two_pos_bids`) and Example 17.6
  (`KellyGame.twoToOneLinearGame_spec`): exact `n / (2n - 1)` allocation and welfare ratio
  `3/4 + 1 / (4 (2n - 1))` for `n = 2` (`2/3`, `5/6`) and `n = 5` (`5/9`, `7/9`).
* Exercise 21.1(a)–(c): explicit Nash KKT conditions for `powerElasticityMechanism c`, unique
  `GAME` optimality of the Nash allocation, `c = 1` agreement with `KellyGame.modifiedUtility`,
  strict concavity and strict monotonicity of `powerElasticityModifiedUtility` on `[0, C]`, and a
  negative boundary witness showing `powerElasticityModifiedUtility` decreases strictly beyond `C`
  and hence is not `IsAdmissibleUtility` on all of `[0, ∞)`.
* Exercise 21.2(a)–(c): variational inequality, exact evaluations `powerElasticityBeta 1 = 3 / 4`
  and `powerElasticityBeta 2 = 4 * √2 - 5`, `β(D_c) ≤ ρ(D_c)`, and `∀ δ > 0` tightness witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.PowerElasticity

open Cslib.GameTheory Set

/-! ### 1. Exercises 17.4–17.5 and Example 17.6 -/

section Chapter17ProportionalSharing

/-- Exercise 17.4 witness: on `twoToOneLinearGame 2`, user `0`'s payoff is strictly concave and
continuously differentiable on `[0, ∞)` whenever user `1` bids positively (`b_1 = 1`). -/
example :
    let G := KellyGame.twoToOneLinearGame 2
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun t => G.payoff (Function.update ![0, 1] 0 t) 0) ∧
    ContinuousOn (derivWithin (fun t => G.payoff (Function.update ![0, 1] 0 t) 0) (Ici 0))
      (Ici 0) := by
  intro G
  have hu : IsAdmissibleUtility (G.utility 0) := by
    simpa only [G, KellyGame.twoToOneLinearGame, Fin.val_zero, ↓reduceIte] using
      KellyGame.isAdmissibleUtility_linear two_pos
  have hs : 0 < ∑ j ∈ Finset.univ.erase (0 : Fin 2), (![0, 1] : Fin 2 → ℝ) j := by
    have h1 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [h1, Finset.sum_singleton]; norm_num
  exact ⟨G.strictConcaveOn_payoff zero_lt_one hu hs,
    G.continuousOn_derivWithin_payoff zero_lt_one hu hs⟩

/-- Example 17.6 and Exercise 17.5 witnesses for `n = 2` (`x_0 = 2/3`, welfare `5/3`, ratio `5/6`)
and `n = 5` (`x_0 = 5/9`, welfare `14/9`, ratio `7/9`). -/
example :
    let G2 := KellyGame.twoToOneLinearGame 2
    let b2 := KellyGame.twoToOneLinearBid 2
    let G5 := KellyGame.twoToOneLinearGame 5
    let b5 := KellyGame.twoToOneLinearBid 5
    (∃ i j : Fin 2, i ≠ j ∧ 0 < b2 i ∧ 0 < b2 j) ∧
    G2.allocation b2 ⟨0, by decide⟩ = 2 / 3 ∧
    G2.welfare (G2.allocation b2) = 5 / 3 ∧
    G5.allocation b5 ⟨0, by decide⟩ = 5 / 9 ∧
    G5.welfare (G5.allocation b5) = 14 / 9 := by
  intro G2 b2 G5 b5
  obtain ⟨hU2, hne2, _, ha2, _, _, _, hw2⟩ := KellyGame.twoToOneLinearGame_spec (n := 2) le_rfl
  obtain ⟨_, _, _, ha5, _, _, _, hw5⟩ := KellyGame.twoToOneLinearGame_spec (n := 5) (by decide)
  norm_num at ha2 hw2 ha5 hw5
  exact ⟨hne2.exists_two_pos_bids zero_lt_one (fun i => (hU2 i).strictMonoOn), ha2, hw2, ha5, hw5⟩

end Chapter17ProportionalSharing

/-! ### 2. Exercise 21.1(a)–(c) and domain boundary beyond `C` -/

section Exercise21_1

/-- At `c = 1`, `powerElasticityModifiedUtility` matches `KellyGame.modifiedUtility` up to
`u 0` on `[0, C]`, and satisfies strict concavity, strict monotonicity, and `C¹` continuity on
`[0, C]`. -/
example :
    let G : KellyGame (Fin 2) := ⟨1, fun _ x => 3 + x⟩
    (∀ x ∈ Icc (0 : ℝ) 1,
      powerElasticityModifiedUtility 1 1 (G.utility 0) x = G.modifiedUtility 0 x - 3) ∧
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (powerElasticityModifiedUtility 2 1 (G.utility 0)) ∧
    StrictMonoOn (powerElasticityModifiedUtility 2 1 (G.utility 0)) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (derivWithin (powerElasticityModifiedUtility 2 1 (G.utility 0)) (Ici 0))
      (Ici 0) := by
  intro G
  have hu : IsAdmissibleUtility (G.utility 0) := by
    have hlin : IsAdmissibleUtility (fun x : ℝ => 1 * x) :=
      KellyGame.isAdmissibleUtility_linear zero_lt_one
    refine ⟨⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩,
      fun x hx y hy hxy => by dsimp only [G]; linarith,
      (differentiableOn_const 3).add differentiableOn_id⟩
    have hc := hlin.concaveOn.2 hx hy ha hb hab
    simp only [G, smul_eq_mul, one_mul] at hc ⊢
    nlinarith
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1,
      powerElasticityModifiedUtility 1 1 (G.utility 0) x = G.modifiedUtility 0 x - 3 := by
    intro x hx
    simpa only [G, add_zero] using powerElasticityModifiedUtility_one (G := G) zero_lt_one hu hx
  exact ⟨h1,
    powerElasticityModifiedUtility_strictConcaveOn (by norm_num) zero_lt_one hu,
    powerElasticityModifiedUtility_strictMonoOn (by norm_num) zero_lt_one hu,
    continuousOn_derivWithin_powerElasticityModifiedUtility (by norm_num) zero_lt_one hu⟩

/-- Negative boundary witness for Exercise 21.1(c): beyond the capacity `C = 1`, the integrand of
Eq. (E1.1) is negative (`1 - z / C < 0`), so `powerElasticityModifiedUtility c 1 id` strictly
decreases from `1` to `2` and does NOT satisfy `IsAdmissibleUtility` on all of `[0, ∞)` (only on
the feasible domain `[0, C]`). -/
example :
    powerElasticityModifiedUtility 2 1 (fun x => x) 2 <
      powerElasticityModifiedUtility 2 1 (fun x => x) 1 ∧
    ¬ IsAdmissibleUtility (powerElasticityModifiedUtility 2 1 (fun x => x)) := by
  have hu : IsAdmissibleUtility (fun x : ℝ => x) := by
    simpa only [one_mul] using KellyGame.isAdmissibleUtility_linear zero_lt_one
  have hc : (1 : ℝ) ≤ 2 := by norm_num
  have hcont : ContinuousOn (powerElasticityModifiedUtility 2 1 (fun x => x)) (Icc 1 2) :=
    fun x hx => ((hasDerivWithinAt_powerElasticityModifiedUtility hc zero_lt_one hu
      (by linarith [hx.1])).mono
      (fun y (hy : y ∈ Icc (1 : ℝ) 2) => mem_Ici.mpr (by linarith [hy.1]))).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (powerElasticityModifiedUtility 2 1 (fun x => x)) (Ioo 1 2) :=
    fun x hx => ((hasDerivWithinAt_powerElasticityModifiedUtility hc zero_lt_one hu
      (by linarith [hx.1])).hasDerivAt
      (Ici_mem_nhds (by linarith [hx.1]))).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_deriv_eq_slope (powerElasticityModifiedUtility 2 1 (fun x => x))
      (by norm_num : (1 : ℝ) < 2) hcont hdiff
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hderiv_neg : deriv (powerElasticityModifiedUtility 2 1 (fun x => x)) ξ < 0 := by
    rw [((hasDerivWithinAt_powerElasticityModifiedUtility hc zero_lt_one hu hξ_pos.le).hasDerivAt
      (Ici_mem_nhds hξ_pos)).deriv]
    have hdu : derivWithin (fun t : ℝ => t) (Ici 0) ξ = 1 := by
      simpa only [one_mul] using KellyGame.derivWithin_linear (a := 1) hξ_pos.le
    rw [hdu, mul_one, div_one]
    exact div_neg_of_neg_of_pos (by linarith [hξ.1]) (by linarith [hξ.1])
  have hlt : powerElasticityModifiedUtility 2 1 (fun x => x) 2 <
      powerElasticityModifiedUtility 2 1 (fun x => x) 1 := by
    linarith [hslope, hderiv_neg]
  refine ⟨hlt, fun hadm => ?_⟩
  have hinc := hadm.strictMonoOn (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (1 : ℝ) < 2)
  linarith

/-- Exercising Exercise 21.1(a, b) and Exercise 21.2(a) on a 2-user symmetric linear instance under
`powerElasticityMechanism 2`: KKT conditions, unique `GAME` optimality, and variational
inequality. -/
example :
    let G : KellyGame (Fin 2) := ⟨1, fun _ x => x⟩
    let D := powerElasticityMechanism 2
    ∃! θ, IsMarketNashEquilibrium D G θ ∧
      IsPowerElasticityGameOptimum 2 G (marketAllocation D 1 θ) ∧
      (∀ d', IsPowerElasticityGameOptimum 2 G d' → d' = marketAllocation D 1 θ) ∧
      (∀ x, G.IsFeasibleAllocation x →
        ∑ i, derivWithin (powerElasticityModifiedUtility 2 1 (G.utility i)) (Ici 0)
            (marketAllocation D 1 θ i) * (x i - marketAllocation D 1 θ i) ≤ 0) := by
  intro G D
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i) := fun _ => by
    simpa only [G, one_mul] using KellyGame.isAdmissibleUtility_linear zero_lt_one
  have hc : (1 : ℝ) ≤ 2 := by norm_num
  obtain ⟨θ, hne, huniq⟩ :=
    (isRegularMarketClearing_powerElasticity hc).existsUnique_isMarketNashEquilibrium
      (G := G) (by decide) zero_lt_one hU
  obtain ⟨hopt, hopt_uniq⟩ := hne.isPowerElasticityGameOptimum_unique hc (by decide) zero_lt_one hU
  refine ⟨θ, ⟨hne, hopt, hopt_uniq, fun x hx =>
    hne.variational_inequality_powerElasticity hc (by decide) zero_lt_one hU hx⟩,
    fun θ' hθ' => huniq θ' hθ'.1⟩

end Exercise21_1

/-! ### 3. Exercise 21.2(a)–(c) -/

section Exercise21_2

/-- Concrete evaluations of `powerElasticityBeta` at `c = 1` (`3 / 4`) and `c = 2` (`4 √2 - 5`),
with `β(D_c) ≤ ρ(D_c)` and `δ`-tightness witness. -/
example :
    powerElasticityBeta 1 = 3 / 4 ∧
    powerElasticityBeta 2 = 4 * Real.sqrt 2 - 5 ∧
    powerElasticityBeta 2 ≤ efficiencyRatio (powerElasticityMechanism 2) ∧
    (∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity ∧
      (∀ r, IsAdmissibleUtility (G.utility r)) ∧
      (∀ r, 0 ≤ G.utility r 0) ∧
      G.IsSocialOptimum d ∧
      IsMarketNashEquilibrium (powerElasticityMechanism 2) G θ ∧
      G.welfare (marketAllocation (powerElasticityMechanism 2) G.capacity θ) / G.welfare d <
        4 * Real.sqrt 2 - 5 + 1 / 100) := by
  have hc2 : (1 : ℝ) ≤ 2 := by norm_num
  have hG2 : elasticityEfficiencyBound 2 = 4 * Real.sqrt 2 - 5 := by
    rw [elasticityEfficiencyBound_eq_of_one_lt (by norm_num : (1 : ℝ) < 2)]
    ring
  refine ⟨by rw [powerElasticityBeta_eq_elasticityEfficiencyBound le_rfl,
      elasticityEfficiencyBound_one],
    by rw [powerElasticityBeta_eq_elasticityEfficiencyBound hc2, hG2],
    powerElasticityBeta_le_efficiencyRatio hc2, ?_⟩
  rw [← hG2]
  exact exists_powerElasticity_nash_welfare_ratio_lt hc2 (by norm_num)

end Exercise21_2

end CslibFrontierTests.GameTheory.PowerElasticity
