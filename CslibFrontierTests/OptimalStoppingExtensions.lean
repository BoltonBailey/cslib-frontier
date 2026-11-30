/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Probability.OptimalStopping.FullInfoSecretary
import CslibFrontier.Probability.OptimalStopping.Mixtures
import CslibFrontier.Probability.OptimalStopping.MultiProphet

/-! Concrete checked witnesses for the three optimal-stopping extensions (#9297):
1. `Mixtures`: explicit fair-coin behavioral rule and explicit 50/50 deterministic mixture on a
   2-step horizon, instantiating the `Uniform[0, 1)` quantile coupling, finite-support discrete
   mixture theorem, mixed-to-behavioral converse, and optimality of deterministic backward
   induction against behavioral rules.
2. `MultiProphet`: Alaei's `1 - 1 / √(k + 3)` multiple-choice `k`-prophet guarantee, verifying
   `magicianGamma 1 = 1/2`, strict improvement `1/2 < magicianGamma 2`, convergence to `1`, and
   non-vacuous instantiation of `exists_multiProphet_bound` and `exists_multiProphet_bound_perm`
   on a concrete 3-item `PMF ℝ≥0` family with budget `k = 2`.
3. `FullInfoSecretary`: Gilbert–Mosteller optimal thresholds (`gmThreshold 1 = 1/2`,
   `gmThreshold 2 = (1 + √6)/5`), exact small-`n` optimal win probabilities (`1`, `3/4`,
   `(293 + 48 * √6) / 600`), optimality and monotonicity witnesses, numeric bracket
   `58/100 < gilbertMostellerConst < 581/1000`, asymptotic limit, universal `> 58/100` guarantee,
   and strict separation from the no-information secretary problem for all `n ≥ 2`. -/

namespace CslibFrontierTests.OptimalStoppingExtensions

open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Prophet
open Cslib.Probability.OptimalStopping.MatroidProphet
open Cslib.Probability.OptimalStopping.MultiProphet
open Cslib.Probability.OptimalStopping.FullInfoSecretary
open scoped ENNReal NNReal

/-! ### 1. General mixtures theorem (`Mixtures.lean`) -/

section Mixtures

/-- Fair coin `PMF Bool` assigning probability `1/2` to both `true` and `false`. -/
noncomputable def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- Fair-coin behavioral rule: at every history, stops with probability `1/2`. -/
noncomputable def fairCoinRule : BehavioralRule Bool :=
  fun _ => fairCoin

private theorem fairCoinRule_apply (h : List Bool) (b : Bool) : fairCoinRule h b = 2⁻¹ := by
  simp [fairCoinRule, fairCoin]

/-- On a 2-step sequence `[true, false]`, `fairCoinRule` stops at step `0` with probability `1/2`,
at step `1` with probability `1/4`, and fails to stop with probability `1/4`. -/
theorem fairCoinRule_stopIndex_values :
    randomizedStopIndex fairCoinRule [] [true, false] (some 0) = 2⁻¹ ∧
    randomizedStopIndex fairCoinRule [] [true, false] (some 1) = 4⁻¹ ∧
    randomizedStopIndex fairCoinRule [] [true, false] none = 4⁻¹ := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp [randomizedStopIndex, fairCoinRule_apply]
  · simp [randomizedStopIndex, fairCoinRule_apply, hhalf]
  · simp [randomizedStopIndex, fairCoinRule_apply, hhalf]

/-- The `Uniform[0, 1)` quantile coupling reproduces the exact stopping-time probabilities of
`fairCoinRule` on `[true, false]`. -/
example :
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = some 0} = 2⁻¹ ∧
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = some 1} = 4⁻¹ ∧
    unitUniform {u | stopIndex (quantileRule fairCoinRule u) [] [true, false] = none} = 4⁻¹ := by
  simp only [← randomizedStopIndex_eq_unitUniform_quantileRule]
  exact fairCoinRule_stopIndex_values

/-- The finite-support discrete mixture `mixedOfBehavioral 2 fairCoinRule` induces the exact same
stopping-time distribution on `[true, false]`. -/
example :
    (mixedOfBehavioral 2 fairCoinRule).map (fun stop => stopIndex stop [] [true, false]) =
      randomizedStopIndex fairCoinRule [] [true, false] :=
  (randomizedStopIndex_eq_map_mixedOfBehavioral 2 fairCoinRule (by simp)).symm

/-- Explicit 50/50 mixture over "always stop" (`fun _ => true`) and "never stop"
(`fun _ => false`), illustrating the converse `behavioralOfMixed`. -/
noncomputable def halfAlwaysHalfNever : PMF (List Bool → Bool) :=
  fairCoin.map fun b => fun _ => b

example :
    randomizedStopIndex (behavioralOfMixed halfAlwaysHalfNever) [] [true, false] (some 0) = 2⁻¹ ∧
    randomizedStopIndex (behavioralOfMixed halfAlwaysHalfNever) [] [true, false] none = 2⁻¹ := by
  rw [randomizedStopIndex_behavioralOfMixed, halfAlwaysHalfNever, PMF.map_comp]
  constructor
  · rw [PMF.map_apply, tsum_fintype]
    simp [stopIndex, fairCoin]
  · rw [PMF.map_apply, tsum_fintype]
    simp [stopIndex, fairCoin]

/-- On a 2-step independent problem, `fairCoinRule` cannot beat deterministic backward induction
(`optimalRule`), and the behavioral supremum equals the deterministic supremum. -/
example (reward : List Bool → List Bool → ℝ≥0∞) :
    ∑' xs, jointLaw [fairCoin, fairCoin] xs *
        randomizedPayoff fairCoinRule reward [] xs ≤
      ∑' xs, jointLaw [fairCoin, fairCoin] xs *
        payoff (optimalRule reward [fairCoin, fairCoin]) reward [] xs :=
  expectedRandomizedPayoff_le_optimalRule fairCoinRule reward _

example (reward : List Bool → List Bool → ℝ≥0∞) (μ : PMF (List Bool)) :
    (⨆ rule : BehavioralRule Bool, ∑' xs, μ xs * randomizedPayoff rule reward [] xs) =
      ⨆ stop : List Bool → Bool, ∑' xs, μ xs * payoff stop reward [] xs :=
  iSup_expectedRandomizedPayoff_eq_iSup_deterministic reward μ

end Mixtures

/-! ### 2. Multiple-choice `k`-prophet inequality (`MultiProphet.lean`) -/

section MultiProphet

/-- At `k = 1`, Alaei's guarantee recovers `1/2`, and at `k = 2` it strictly exceeds `1/2`. -/
example : magicianGamma 1 = 1 / 2 ∧ (1 / 2 : ℝ) < magicianGamma 2 :=
  ⟨magicianGamma_one, one_half_lt_magicianGamma (le_refl 2)⟩

/-- As `k → ∞`, Alaei's competitive ratio `1 - 1 / √(k + 3)` converges to `1`. -/
example : Filter.Tendsto magicianGamma Filter.atTop (nhds 1) :=
  tendsto_magicianGamma

/-- Concrete 3-item independent `PMF ℝ≥0` family: deterministic `2`, deterministic `1`, and
`longShot 1` (`2` w.p. `1/2`, `0` w.p. `1/2`). -/
noncomputable def triLaws : Fin 3 → PMF ℝ≥0
  | ⟨0, _⟩ => PMF.pure 2
  | ⟨1, _⟩ => PMF.pure 1
  | ⟨2, _⟩ => longShot 1

/-- Non-vacuous instantiation of Alaei's `k = 2` multiple-choice prophet inequality on `triLaws`,
paired with the hard budget constraint `≤ 2` on every realization. -/
theorem triLaws_multiProphet_k2 :
    ∃ policy : DetKPolicy 3,
      ENNReal.ofReal (1 - 1 / Real.sqrt 5) * expectedOpt (uniformMatroid (Fin 3) 2) triLaws ≤
        expectedDetKWeight 2 policy triLaws ∧
      ∀ w : Fin 3 → ℝ≥0, (detKRun 2 policy w).card ≤ 2 := by
  obtain ⟨policy, hbound⟩ := exists_multiProphet_bound (k := 2) (by omega) triLaws
  refine ⟨policy, ?_, fun w => detKRun_card_le 2 policy w⟩
  have h5 : magicianGamma 2 = 1 - 1 / Real.sqrt 5 := by
    simp [magicianGamma]; norm_num
  rwa [h5] at hbound

/-- Permutation-order instantiation on `Fin 3` for every arrival bijection `σ : Fin 3 ≃ Fin 3`. -/
example (σ : Fin 3 ≃ Fin 3) :
    ∃ policy : DetKPolicy 3,
      ENNReal.ofReal (magicianGamma 2) * expectedOpt (uniformMatroid (Fin 3) 2) triLaws ≤
        expectedDetKWeight 2 policy (triLaws ∘ σ) :=
  exists_multiProphet_bound_perm (k := 2) (by omega) triLaws σ

/-- Downstream `module` client usability: concrete evaluation of exposed `detKRun`, upper bound
of exposed `expectedDetKWeight` by `expectedOpt`, and public magician validity lemmas. -/
example : detKRun 2 (fun _ _ x => decide (1 ≤ x)) ![2, 0, 1] = {0, 2} := by
  ext i
  fin_cases i <;> simp [detKRun, List.finRange]

example {n k : ℕ} (policy : DetKPolicy n) (μ : Fin n → PMF ℝ≥0) :
    expectedDetKWeight k policy μ ≤ expectedOpt (uniformMatroid (Fin n) k) μ := by
  rw [expectedDetKWeight, expectedOpt, piFintype_eq_map_piFin μ (Equiv.refl (Fin n)),
    Cslib.Probability.PMF.tsum_map_mul]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  refine tsum_le_tsum fun w => mul_le_mul_right ?_ _
  have hle : ∑ i ∈ detKRun k policy w, w i ≤ optWeight (uniformMatroid (Fin n) k) w :=
    sum_le_optWeight (uniformMatroid_indep_finset_iff.mpr (detKRun_card_le k policy w))
  have hle' := ENNReal.coe_le_coe.mpr hle
  push_cast at hle'
  exact hle'

example {n k : ℕ} (γ : ℝ) {x : Fin n → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i ≤ 1)
    (i : ℕ) (s : Fin (k + 1)) :
    0 ≤ magicianOpenProb k γ (magicianDist k γ x i) s ∧
    magicianOpenProb k γ (magicianDist k γ x i) s ≤ 1 ∧
    magicianOpenProb k γ (magicianDist k γ x i) (Fin.last k) = 0 ∧
    ∑ t, magicianDist k γ x i t = 1 :=
  let h := magicianDist_valid k γ hx0 hx1 i
  let ho := magicianOpenProb_mem_Icc γ h.1 s
  ⟨ho.1, ho.2, magicianOpenProb_last k γ _, h.2⟩

end MultiProphet

/-! ### 3. Full-information secretary problem (`FullInfoSecretary.lean`) -/

section FullInfoSecretary

/-- Exact Gilbert–Mosteller thresholds for `r = 0, 1, 2` and strict monotonicity. -/
example :
    gmThreshold 0 = 0 ∧
    gmThreshold 1 = 1 / 2 ∧
    gmThreshold 2 = (1 + Real.sqrt 6) / 5 ∧
    gmThreshold 1 < gmThreshold 2 :=
  ⟨gmThreshold_zero, gmThreshold_one, gmThreshold_two, gmThreshold_strictMono (by omega)⟩

/-- Exact optimal full-information win probabilities for `n = 1, 2, 3`. -/
example :
    winProb (gmThresholdRule 1) 1 = 1 ∧
    winProb (gmThresholdRule 2) 2 = 3 / 4 ∧
    winProb (gmThresholdRule 3) 3 = (293 + 48 * Real.sqrt 6) / 600 := by
  simp only [winProb_gmThresholdRule]
  exact ⟨gmValue_one_zero, gmValue_two_zero, gmValue_three_zero⟩

/-- No measurable rule wins the `n = 2` full-information problem with probability above `3/4`. -/
example {stop : List ℝ → Bool} (hmeas : MeasurableRule stop 2) : winProb stop 2 ≤ 3 / 4 := by
  have h := winProb_le_winProb_gmThresholdRule hmeas
  rwa [winProb_gmThresholdRule, gmValue_two_zero] at h

/-- Monotonicity check: the optimal `n = 3` win probability does not exceed `n = 2`. -/
example : winProb (gmThresholdRule 3) 3 ≤ winProb (gmThresholdRule 2) 2 := by
  simp only [winProb_gmThresholdRule]
  exact gmValue_zero_succ_le (by omega)

/-- Asymptotic limit and numeric brackets for `gmC ≈ 0.804352` and `c_GM ≈ 0.580164`. -/
example :
    gmC ∈ Set.Ioo (8043 / 10000 : ℝ) (8044 / 10000) ∧
    (58 / 100 : ℝ) < gilbertMostellerConst ∧
    gilbertMostellerConst < (581 / 1000 : ℝ) ∧
    Filter.Tendsto (fun n : ℕ => winProb (gmThresholdRule n) n)
      Filter.atTop (nhds gilbertMostellerConst) := by
  refine ⟨gmC_mem_Ioo, gilbertMostellerConst_gt_58_div_100,
    gilbertMostellerConst_lt_581_div_1000, ?_⟩
  simpa only [winProb_gmThresholdRule] using tendsto_gmValue_zero

/-- Universal `> 0.58` lower bound and strict separation from every no-information secretary rule
for every `n ≥ 2`. -/
example {n : ℕ} (hn : 2 ≤ n) (rule : Secretary.Rule) :
    (58 / 100 : ℝ) < winProb (gmThresholdRule n) n ∧
    Secretary.successProb rule n < winProb (gmThresholdRule n) n :=
  ⟨winProb_gmThresholdRule_gt_58_div_100 (by omega), secretary_successProb_lt_fullInfo hn rule⟩

end FullInfoSecretary

end CslibFrontierTests.OptimalStoppingExtensions
