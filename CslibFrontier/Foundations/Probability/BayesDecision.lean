/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.Decision.BayesEstimator
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Decision.Risk.Countable

/-!
# Guessing a message with the smallest error probability

One of finitely many messages is sent, and a decoder guesses it from an observation. If the
observation has a density for every message, then a decoder that picks a message with the largest
product of prior weight and density is optimal.

The average risk in the sense of Mathlib, for the loss `errorLoss` that is one for a wrong guess, is
the sum over the messages of the mass of the wrong guesses, weighted by the prior. If the laws of
the observation and the guesses of the decoder are probability measures, then these masses are error
probabilities. If the prior is a probability measure too, then the average risk is the error
probability. In general it can be larger than one.

## Main definitions

* `Cslib.Probability.errorLoss`: the loss of a wrong guess.

## Main results

* `Cslib.Probability.isBayesEstimator_of_mul_le`: the most likely message is the best guess.

## Implementation notes

For a finite joint distribution of message and observation, the optimality of the most likely
message among deterministic decoders is `Cslib.Probability.PMF.errorProb_maxPosteriorGuess_le`.

The optimal decoder here is deterministic and breaks ties by any measurable choice, as in
Theorem 21.3.1 of the source. The rule of Theorem 21.3.3 breaks ties uniformly at random. That this
randomized rule is optimal too is not proved here.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 21.3, Theorem 21.3.1, pp. 444-445, and Theorem 21.3.3, p. 446.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Cslib.Probability

variable {M 𝓧 : Type*} [MeasurableSpace M] [MeasurableSingletonClass M] {m𝓧 : MeasurableSpace 𝓧}

/-- The loss of a guess: one if it is wrong. If the prior, the laws of the observation and the
guesses of the decoder are probability measures, then the average risk is the error probability. -/
noncomputable def errorLoss (m : M) : M → ℝ≥0∞ := ({m}ᶜ : Set M).indicator 1

/-- The average risk for `errorLoss` is the sum over the messages of the mass of the wrong guesses,
weighted by the prior. For Markov kernels `P` and `κ` these masses are error probabilities. -/
theorem avgRisk_errorLoss [Fintype M] (P : Kernel M 𝓧) (κ : Kernel 𝓧 M) (π : Measure M) :
    avgRisk errorLoss P κ π = ∑ m, (∫⁻ y, κ y {m}ᶜ ∂P m) * π {m} := by
  rw [avgRisk_fintype]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : MeasurableSet ({m}ᶜ : Set M) := (measurableSet_singleton m).compl
  rw [errorLoss, lintegral_indicator_one hm, Kernel.comp_apply' _ _ _ hm]

/-- For a deterministic decoder `g`, the average risk is `∑ m, P m {y | g y ≠ m} * π {m}`. -/
theorem avgRisk_errorLoss_deterministic [Fintype M] (P : Kernel M 𝓧) {g : 𝓧 → M} (hg : Measurable g)
    (π : Measure M) :
    avgRisk errorLoss P (Kernel.deterministic g hg) π = ∑ m, P m {y | g y ≠ m} * π {m} := by
  rw [avgRisk_errorLoss]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : MeasurableSet ({m}ᶜ : Set M) := (measurableSet_singleton m).compl
  congr 1
  rw [show {y | g y ≠ m} = g ⁻¹' {m}ᶜ from rfl, ← lintegral_indicator_one (hg hm)]
  refine lintegral_congr fun y => ?_
  rw [Kernel.deterministic_apply' _ _ hm]
  rfl

private theorem sum_wrong_le [Fintype M] [DecidableEq M] (κ : Measure M)
    [IsProbabilityMeasure κ] {w : M → ℝ≥0∞} {k : M} (hk : ∀ m, w m ≤ w k) :
    ∑ m, w m * (if k = m then 0 else 1) ≤ ∑ m, w m * κ {m}ᶜ := by
  have hc : κ {k}ᶜ = ∑ m ∈ Finset.univ.erase k, κ {m} := by
    rw [sum_measure_singleton]
    congr 1
    ext m
    simp
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    ← Finset.sum_erase_add _ (fun m => w m * κ {m}ᶜ) (Finset.mem_univ k), hc,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [ite_true, mul_zero, add_zero]
  refine Finset.sum_le_sum fun m hm => ?_
  have h : κ {m}ᶜ + κ {m} = 1 := by
    rw [add_comm, measure_add_measure_compl (measurableSet_singleton m), measure_univ]
  rw [ite_eq_right (Finset.ne_of_mem_erase hm).symm, ← h, mul_add]
  gcongr
  exact hk m

/-- **The most likely message is the best guess.** Let the observation have the density `f m` when
the message is `m`. A decoder that always picks a message with the largest product of
prior weight and density has the smallest average risk, also among randomized decoders. If the prior
and the laws `P m` are probability measures, this is the smallest error probability. The decoder is
deterministic; ties are broken by any measurable choice. -/
theorem isBayesEstimator_of_mul_le [Finite M] {P : Kernel M 𝓧} {π : Measure M}
    {ν : Measure 𝓧} {f : M → 𝓧 → ℝ≥0∞} (hf : ∀ m, AEMeasurable (f m) ν)
    (hP : ∀ m, P m = ν.withDensity (f m)) {g : 𝓧 → M} (hg : Measurable g)
    (h : ∀ᵐ y ∂ν, ∀ m, π {m} * f m y ≤ π {g y} * f (g y) y) :
    IsBayesEstimator errorLoss P (Kernel.deterministic g hg) π := by
  classical
  have := Fintype.ofFinite M
  refine le_antisymm (le_iInf₂ fun κ _ => ?_) (bayesRisk_le_avgRisk _ _ _ _)
  have key (κ : Kernel 𝓧 M) : avgRisk errorLoss P κ π =
      ∫⁻ y, ∑ m, π {m} * f m y * κ y {m}ᶜ ∂ν := by
    have hκ (m : M) : Measurable fun y => κ y {m}ᶜ :=
      κ.measurable_coe (measurableSet_singleton m).compl
    rw [avgRisk_errorLoss, lintegral_finsetSum' (f := fun m y => π {m} * f m y * κ y {m}ᶜ) _
      fun m _ => ((hf m).const_mul _).mul (hκ m).aemeasurable]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hP, lintegral_withDensity_eq_lintegral_mul₀ (hf m) (hκ m).aemeasurable, mul_comm,
      ← lintegral_const_mul'' _ ((hf m).mul (hκ m).aemeasurable)]
    simp only [Pi.mul_apply, mul_assoc]
  rw [key, key]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with y hy
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (sum_wrong_le (κ y) hy)
  rw [Kernel.deterministic_apply' _ _ (measurableSet_singleton m).compl]
  by_cases hm : g y = m
  · simp [hm]
  · rw [ite_eq_right hm, indicator_of_mem (by simpa using hm)]

end Cslib.Probability
