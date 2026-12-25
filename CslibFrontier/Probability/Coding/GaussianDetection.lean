/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.BayesDecision
public import CslibFrontier.Foundations.Probability.Gaussian.Observation
public import CslibFrontier.Foundations.Probability.Gaussian.WhiteNoise
public import CslibFrontier.Init
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Standard

/-!
# Detecting signals in Gaussian noise

A transmitter sends one of finitely many vectors, and the receiver sees it in Gaussian noise. This
file proves which receiver guesses the message with the smallest error probability, and bounds this
probability in terms of the distances between the vectors. The same bounds hold for a receiver of
waveforms in white noise that compares their correlations with the signals.

If the prior is a probability measure, then the error probability is an average risk in the sense of
Mathlib, for the loss `Cslib.Probability.errorLoss` that is one for a wrong guess. So the smallest
error probability is a `ProbabilityTheory.bayesRisk`, over all decoders, including randomized ones.
The prior weights need not sum to one. The average risk is then a weighted sum of error
probabilities, which can be larger than one.

The bounds use the standard normal distribution function `Φ`. The source uses the Gaussian tail
probability `Q x = 1 - Φ x`, which is `Φ (-x)`. For two messages that are equally likely and whose
vectors are at distance `d` in noise of standard deviation `σ`, the error probability is
`Φ (-d / (2 σ))`. For more messages, every other message gives a lower bound for the error
probability of the message that was sent, and the sum over the other messages is an upper bound.
These terms depend on the prior too, and have the form above if the two messages are equally likely.

## Main definitions

* `Cslib.Probability.gaussianScore`, `Cslib.Probability.correlationScore`: the scores of a message
  for an observed vector and for a received waveform.

## Main results

* `Cslib.Probability.isBayesEstimator_gaussianObservation`,
  `Cslib.Probability.isBayesEstimator_of_norm_sub_le`: the best decoders in Gaussian noise, for any
  prior probabilities and for equally likely messages.
* `Cslib.Probability.le_gaussianObservation_error`,
  `Cslib.Probability.gaussianObservation_error_le`: a lower bound and the union bound for the error
  probability of one message.
* `Cslib.Probability.bayesRisk_gaussianObservation_le`,
  `Cslib.Probability.le_bayesRisk_gaussianObservation`: the union bound and a lower bound for the
  smallest error probability.
* `Cslib.Probability.bayesRisk_gaussianObservation_bool`: the smallest error probability for two
  equally likely messages.
* `Cslib.IsWhiteNoise.le_correlationScore_error`, `Cslib.IsWhiteNoise.correlationScore_error_le`:
  the bounds for the correlation receiver of a waveform in white Gaussian noise.

## Implementation notes

For waveforms, only the error probability of the correlation receiver is bounded. That no other
receiver of the waveform is better needs the sufficiency of the correlations, which is not proved
here.

The optimal decoders here are deterministic and break ties by any measurable choice. The rules of
Proposition 21.6.1 of the source break ties uniformly at random. That these randomized rules are
optimal too is not proved here.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 20.14, Lemma 20.14.1, pp. 428-429 (its content is proved privately, not stated here), and
  (20.98), p. 430; Section 21.6, Proposition 21.6.1 (i) and (ii), pp. 460-461, and
  (21.58)-(21.67), pp. 463-464;
  Section 26.5, Theorem 26.5.3, p. 631 (its rule, not its optimality), and Section 26.6, (26.44) and
  (26.48), pp. 633-634.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Cslib.Probability

variable {M 𝓧 Ω : Type*} [MeasurableSpace M] [MeasurableSingletonClass M]
  {m𝓧 : MeasurableSpace 𝓧} {mΩ : MeasurableSpace Ω}

/-! ### Choosing a message with the largest score -/

omit [MeasurableSingletonClass M] in
private theorem exists_measurable_argmax [Finite M] [Nonempty M] {f : M → 𝓧 → ℝ}
    (hf : ∀ m, Measurable (f m)) :
    ∃ g : 𝓧 → M, Measurable g ∧ ∀ y m, f m y ≤ f (g y) y := by
  classical
  have := Fintype.ofFinite M
  let e := Fintype.equivFin M
  have hp (y : 𝓧) : ∃ n, ∃ m, (e m : ℕ) = n ∧ ∀ k, f k y ≤ f m y :=
    let ⟨m, hm⟩ := Finite.exists_max fun m => f m y
    ⟨_, m, rfl, hm⟩
  have hs (y : 𝓧) := Nat.find_spec (hp y)
  refine ⟨fun y => (hs y).choose, ?_, fun y => (hs y).choose_spec.2⟩
  have hN : Measurable fun y => Nat.find (hp y) := by
    refine measurable_find hp fun n => ?_
    simp only [ofPred_exists, ofPred_and, ofPred_forall]
    exact .iUnion fun m => (MeasurableSet.const _).inter (.iInter fun k =>
      measurableSet_le (hf k) (hf m))
  refine measurable_to_countable' fun m => ?_
  convert hN (measurableSet_singleton (e m : ℕ)) using 1
  ext y
  have h := (hs y).choose_spec.1
  exact ⟨fun hy => h.symm.trans (congrArg (fun m => (e m : ℕ)) hy),
    fun hy => e.injective (Fin.ext (h.trans hy))⟩

/-! ### Error probabilities from the differences of the scores -/

/-- The standard normal distribution function. -/
local notation "Φ" => cdf (gaussianReal 0 1)

private theorem gaussianReal_real_Ici {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ici 0) = Φ (a / δ - δ / 2) ∧
    (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ioi 0) = Φ (a / δ - δ / 2) := by
  have hv : (δ ^ 2).toNNReal ≠ 0 := by simpa using hδ.ne'
  have := nullSingletonClass_gaussianReal (μ := a - δ ^ 2 / 2) hv
  have h : (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal).real (Ici 0) = Φ (a / δ - δ / 2) := by
    have hm : gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal =
        (gaussianReal 0 1).map fun x => a - δ ^ 2 / 2 - δ * x := by
      have : (fun x : ℝ => a - δ ^ 2 / 2 - δ * x) =
          (fun x => a - δ ^ 2 / 2 + x) ∘ fun x => (-δ) * x := by ext x; simp; ring
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      congr 1
      · ring
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg δ)]
    rw [hm, map_measureReal_apply (by fun_prop) measurableSet_Ici, cdf_eq_real]
    congr 1
    ext x
    simp only [mem_preimage, mem_Ici, mem_Iic, sub_nonneg]
    rw [show a / δ - δ / 2 = (a - δ ^ 2 / 2) / δ by field_simp, le_div_iff₀ hδ, mul_comm]
  exact ⟨h, by rw [← h]; exact measureReal_congr Ioi_ae_eq_Ici⟩

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
/-- **A lower bound for a decoder that compares scores.** Let the message be `m`, and let the
decoder never pick a message with a smaller score `Z` than another message `k`. Let the difference
`Z k - Z m` have the normal law of mean `a - δ² / 2` and variance `δ²`. This gives a lower bound for
the error probability. -/
private theorem le_measureReal_error {P : Measure Ω} [IsProbabilityMeasure P] {Z : M → Ω → ℝ}
    {g : Ω → M} {k m : M} (hg : ∀ ω, Z k ω ≤ Z (g ω) ω) {a δ : ℝ} (hδ : 0 < δ)
    (hZ : HasLaw (fun ω => Z k ω - Z m ω) (gaussianReal (a - δ ^ 2 / 2) (δ ^ 2).toNNReal) P) :
    Φ (a / δ - δ / 2) ≤ P.real {ω | g ω ≠ m} := by
  rw [← (gaussianReal_real_Ici hδ a).2, ← hZ.map_eq,
    map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi]
  refine measureReal_mono fun ω hω h => ?_
  have := hg ω
  rw [h] at this
  exact absurd (mem_Ioi.1 hω) (by simpa using this)

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
/-- **The union bound for a decoder that compares scores.** Let the decoder never pick a message
with a smaller score than the message `m` that was sent. If the differences `Z k - Z m` have normal
laws as in `le_measureReal_error` for every other message `k`, then the sum of the terms is an upper
bound for the error probability. -/
private theorem measureReal_error_le [Fintype M] [DecidableEq M] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : M → Ω → ℝ} {g : Ω → M} {m : M}
    (hg : ∀ ω, Z m ω ≤ Z (g ω) ω)
    {a δ : M → ℝ} (hδ : ∀ k ≠ m, 0 < δ k)
    (hZ : ∀ k ≠ m, HasLaw (fun ω => Z k ω - Z m ω)
      (gaussianReal (a k - δ k ^ 2 / 2) (δ k ^ 2).toNNReal) P) :
    P.real {ω | g ω ≠ m} ≤ ∑ k ∈ Finset.univ.erase m, Φ (a k / δ k - δ k / 2) := by
  have hsub : {ω | g ω ≠ m} ⊆ ⋃ k ∈ Finset.univ.erase m, {ω | 0 ≤ Z k ω - Z m ω} := by
    intro ω hω
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_iUnion, exists_prop]
    exact ⟨g ω, hω, sub_nonneg.2 (hg ω)⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans_eq ?_)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.ne_of_mem_erase hk
  rw [← (gaussianReal_real_Ici (hδ k hk) (a k)).1, ← (hZ k hk).map_eq,
    map_measureReal_apply_of_aemeasurable (hZ k hk).aemeasurable measurableSet_Ici]
  rfl

/-! ### Vectors in Gaussian noise -/

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : M → E} {σ : ℝ} {π : Measure M}

/-- The score of the message `m` for the observation `y`: the logarithm of its prior probability,
minus the squared distance between `y` and `s m` over twice the variance of the noise. A message
whose prior weight is zero or infinite has the logarithm `0`, because `Measure.real` is then zero
and `Real.log 0 = 0`. For `σ = 0` the term with the distance is zero, by the convention for
division. -/
@[expose] noncomputable def gaussianScore (π : Measure M) (s : M → E) (σ : ℝ) (m : M) (y : E) : ℝ :=
  Real.log (π.real {m}) - ‖y - s m‖ ^ 2 / (2 * σ ^ 2)

private theorem gaussianObservation_eq_withDensity [Finite M] (hσ : 0 < σ) (m : M) :
    gaussianObservation s σ m = volume.withDensity fun y =>
      ENNReal.ofReal (Real.exp (-(‖y - s m‖ ^ 2 / (2 * σ ^ 2))) *
        ((σ * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) := by
  have hc : 0 < σ * √(2 * Real.pi) := by positivity
  have h := ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian (E := E) _ hc
  rw [mul_div_cancel_right₀ _ (by positivity)] at h
  have h₁ : (fun z => s m + σ • z) = (fun x => x + s m) ∘ fun z : E => σ • z := by
    ext z
    exact add_comm _ _
  rw [gaussianObservation_apply, h₁, ← Measure.map_map (by fun_prop) (by fun_prop), ← h,
    ProbabilityTheory.map_add_gaussianWeight_withDensity]
  congr 1 with y
  rw [gaussianWeight, mul_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv (Real.exp _)]
  congr 3
  field_simp

private theorem hasLaw_score_sub [Countable M] (hσ : 0 < σ) {k m : M} :
    HasLaw (fun y => gaussianScore π s σ k y - gaussianScore π s σ m y)
      (gaussianReal (Real.log (π.real {k}) - Real.log (π.real {m}) - (‖s k - s m‖ / σ) ^ 2 / 2)
        ((‖s k - s m‖ / σ) ^ 2).toNNReal) (gaussianObservation s σ m) := by
  have hm (k : M) : Measurable (gaussianScore π s σ k) := by unfold gaussianScore; fun_prop
  refine ⟨((hm k).sub (hm m)).aemeasurable, ?_⟩
  have hd : Measurable fun y => gaussianScore π s σ k y - gaussianScore π s σ m y :=
    (hm k).sub (hm m)
  rw [gaussianObservation_apply, Measure.map_map hd (by fun_prop)]
  set c := Real.log (π.real {k}) - Real.log (π.real {m}) - (‖s k - s m‖ / σ) ^ 2 / 2
  have h : (fun y => gaussianScore π s σ k y - gaussianScore π s σ m y) ∘ (fun z => s m + σ • z) =
      (fun x => c + x) ∘ fun z => ⟪σ⁻¹ • (s k - s m), z⟫ := by
    ext z
    have h₁ : ‖s m + σ • z - s k‖ ^ 2 =
        ‖s k - s m‖ ^ 2 - 2 * (σ * ⟪s k - s m, z⟫) + ‖σ • z‖ ^ 2 := by
      rw [show s m + σ • z - s k = σ • z - (s k - s m) by abel, norm_sub_sq_real,
        real_inner_smul_left, real_inner_comm]
      ring
    simp only [Function.comp_apply, gaussianScore, h₁, add_sub_cancel_left, real_inner_smul_left, c]
    field_simp
    ring
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    ProbabilityTheory.stdGaussian_map_inner, gaussianReal_map_const_add, zero_add]
  congr 1
  ext
  rw [Real.coe_toNNReal _ (sq_nonneg _), NNReal.coe_pow, coe_nnNorm, norm_smul, norm_inv,
    Real.norm_of_nonneg hσ.le, inv_mul_eq_div]

private theorem gaussianObservation_abs [Countable M] (s : M → E) (σ : ℝ) :
    gaussianObservation s |σ| = gaussianObservation s σ := by
  rcases abs_choice σ with h | h <;> rw [h]
  ext1 m
  have hn : (stdGaussian E).map (fun z => -z) = stdGaussian E :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  rw [gaussianObservation_apply, gaussianObservation_apply]
  conv_rhs => rw [← hn, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with z
  simp

private theorem isFiniteMeasure_of_pos [Finite M] (hπ : ∀ m, 0 < π.real {m}) :
    IsFiniteMeasure π := ⟨by
  have := Fintype.ofFinite M
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  exact ENNReal.sum_lt_top.2 fun m _ => (ENNReal.toReal_pos_iff.1 (hπ m)).2⟩

/-- **Optimal detection in Gaussian noise.** A decoder that always picks a message with the largest
score has the smallest error probability, also among randomized decoders. If all messages are
equally likely, this is a message whose vector is nearest to the observation. The decoder is
deterministic and breaks ties by any measurable choice, not uniformly at random as in the source. -/
theorem isBayesEstimator_gaussianObservation [Finite M] (hπ : ∀ m, 0 < π.real {m})
    (hσ : σ ≠ 0) {g : E → M} (hg : Measurable g)
    (h : ∀ y k, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y) :
    IsBayesEstimator errorLoss (gaussianObservation s σ) (Kernel.deterministic g hg) π := by
  have := isFiniteMeasure_of_pos hπ
  rw [← gaussianObservation_abs]
  refine isBayesEstimator_of_mul_le (fun m => by fun_prop)
    (gaussianObservation_eq_withDensity (abs_pos.2 hσ)) hg (.of_forall fun y m => ?_)
  have hexp (k : M) : π {k} * ENNReal.ofReal (Real.exp (-(‖y - s k‖ ^ 2 / (2 * σ ^ 2))) *
      ((|σ| * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) =
      ENNReal.ofReal (Real.exp (gaussianScore π s σ k y) *
        ((|σ| * √(2 * Real.pi)) ^ Module.finrank ℝ E)⁻¹) := by
    rw [gaussianScore, sub_eq_add_neg (Real.log _), Real.exp_add, Real.exp_log (hπ k), mul_assoc,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  simp only [sq_abs]
  rw [hexp, hexp]
  gcongr
  exact h y m

/-- **The nearest vector is the best guess.** If all messages are equally likely, then a decoder
that always picks a message whose vector is nearest to the observation has the smallest error
probability. This decoder does not depend on the variance of the noise, which may be zero. It is
deterministic and breaks ties by any measurable choice, not uniformly at random as in the source. -/
theorem isBayesEstimator_of_norm_sub_le [Finite M] (hπ : ∀ m k, π {m} = π {k}) {g : E → M}
    (hg : Measurable g) (h : ∀ y k, ‖y - s (g y)‖ ≤ ‖y - s k‖) :
    IsBayesEstimator errorLoss (gaussianObservation s σ) (Kernel.deterministic g hg) π := by
  classical
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine isBayesEstimator_of_mul_le (ν := Measure.count)
      (f := fun m => ({s m} : Set E).indicator 1)
      (fun m => (measurable_one.indicator (measurableSet_singleton _)).aemeasurable)
      (fun m => ?_) hg
      (.of_forall fun y m => ?_)
    · rw [gaussianObservation_apply, withDensity_indicator_one (measurableSet_singleton _),
        Measure.restrict_singleton]
      simp
    · rw [hπ m (g y)]
      refine mul_le_mul' le_rfl ?_
      by_cases hy : y = s m
      · have h₀ := h y m
        rw [hy, sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, ← hy] at h₀
        rw [indicator_of_mem (mem_singleton_iff.2 h₀)]
        exact indicator_le_self _ _ _
      · simp [hy]
  · rw [← gaussianObservation_abs]
    refine isBayesEstimator_of_mul_le (fun m => by fun_prop)
      (gaussianObservation_eq_withDensity (abs_pos.2 hσ)) hg (.of_forall fun y m => ?_)
    rw [hπ m (g y)]
    gcongr
    exact h y m

/-- **A lower bound in Gaussian noise.** Let a decoder never pick a message with a smaller score
than the message `k`, as is true for every `k` if it picks a message with the largest score. Let `δ`
be the distance between the vectors of two messages over the standard deviation of the noise. If `m`
was sent, then `Φ ((log π k - log π m) / δ - δ / 2)` is a lower bound for the error probability if
`k` has another vector. The decoder need not be measurable; the probability is then an outer
measure. A message whose prior weight is zero or infinite has the logarithm `0` in the scores and in
the bound, because `Measure.real` is then zero and `Real.log 0 = 0`. -/
theorem le_gaussianObservation_error [Countable M] (hσ : 0 < σ) {g : E → M}
    {k m : M} (h : ∀ y, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y)
    (hs : s k ≠ s m) :
    Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
      ‖s k - s m‖ / σ / 2) ≤ (gaussianObservation s σ m).real {y | g y ≠ m} :=
  le_measureReal_error (Z := gaussianScore π s σ) h
    (div_pos (norm_pos_iff.2 (sub_ne_zero.2 hs)) hσ) (hasLaw_score_sub hσ)

/-- **The union bound in Gaussian noise.** Let a decoder never pick a message with a smaller score
than the message `m`, as is true if it picks a message with the largest score. If `m` was sent and
its vector differs from those of the other messages, then the sum over the other messages of the
terms in `le_gaussianObservation_error` is an upper bound for the error probability. The same
conventions apply. -/
theorem gaussianObservation_error_le [Fintype M] [DecidableEq M] (hσ : 0 < σ) {g : E → M}
    {m : M} (h : ∀ y, gaussianScore π s σ m y ≤ gaussianScore π s σ (g y) y)
    (hs : ∀ k ≠ m, s k ≠ s m) :
    (gaussianObservation s σ m).real {y | g y ≠ m} ≤ ∑ k ∈ Finset.univ.erase m,
      Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
        ‖s k - s m‖ / σ / 2) :=
  measureReal_error_le (Z := gaussianScore π s σ) h
    (fun k hk => div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hs k hk))) hσ)
    fun _ _ => hasLaw_score_sub hσ

/-- The smallest error probability is the one of any decoder that maximizes the score. -/
private theorem exists_bayesRisk_eq [Fintype M] [Nonempty M] (hπ : ∀ m, 0 < π.real {m})
    (hσ : 0 < σ) : ∃ g : E → M, Measurable g ∧
      (∀ y k, gaussianScore π s σ k y ≤ gaussianScore π s σ (g y) y) ∧
      (bayesRisk errorLoss (gaussianObservation s σ) π).toReal =
        ∑ m, π.real {m} * (gaussianObservation s σ m).real {y | g y ≠ m} := by
  have := isFiniteMeasure_of_pos hπ
  obtain ⟨g, hg, h⟩ := exists_measurable_argmax (f := gaussianScore π s σ) fun m => by
    unfold gaussianScore; fun_prop
  refine ⟨g, hg, h, ?_⟩
  rw [← isBayesEstimator_gaussianObservation hπ hσ.ne' hg h, avgRisk_errorLoss_deterministic,
    ENNReal.toReal_sum fun m _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, mul_comm, measureReal_def]

/-- **The union bound for the smallest error probability** in Gaussian noise. For prior weights that
do not sum to one, both sides are weighted sums of error probabilities. -/
theorem bayesRisk_gaussianObservation_le [Fintype M] [DecidableEq M]
    (hπ : ∀ m, 0 < π.real {m}) (hs : Function.Injective s) (hσ : 0 < σ) :
    (bayesRisk errorLoss (gaussianObservation s σ) π).toReal ≤
      ∑ m, π.real {m} * ∑ k ∈ Finset.univ.erase m,
        Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) / (‖s k - s m‖ / σ) -
          ‖s k - s m‖ / σ / 2) := by
  cases isEmpty_or_nonempty M
  · simp
  obtain ⟨g, -, h, he⟩ := exists_bayesRisk_eq (s := s) hπ hσ
  rw [he]
  gcongr with m
  exact gaussianObservation_error_le hσ (fun y => h y m) fun _ hk => hs.ne hk

/-- **A lower bound for the smallest error probability** in Gaussian noise. It compares every
message `m` with one message `r m` that has another vector. The best choice is the one with the
largest term. For prior weights that do not sum to one, both sides are weighted sums of error
probabilities. -/
theorem le_bayesRisk_gaussianObservation [Fintype M]
    (hπ : ∀ m, 0 < π.real {m}) (hσ : 0 < σ) {r : M → M} (hs : ∀ m, s (r m) ≠ s m) :
    ∑ m, π.real {m} * Φ ((Real.log (π.real {r m}) - Real.log (π.real {m})) /
        (‖s (r m) - s m‖ / σ) - ‖s (r m) - s m‖ / σ / 2) ≤
      (bayesRisk errorLoss (gaussianObservation s σ) π).toReal := by
  classical
  cases isEmpty_or_nonempty M
  · simp
  obtain ⟨g, -, h, he⟩ := exists_bayesRisk_eq (s := s) hπ hσ
  rw [he]
  gcongr with m
  exact le_gaussianObservation_error hσ (fun y => h y _) (hs m)

/-- **Two equally likely messages.** The smallest error probability is `Φ (-d / (2 σ))`, where `d`
is the distance between the two vectors. -/
theorem bayesRisk_gaussianObservation_bool {s : Bool → E} {π : Measure Bool}
    (hπ : ∀ b, π.real {b} = 1 / 2) (hσ : 0 < σ) :
    (bayesRisk errorLoss (gaussianObservation s σ) π).toReal =
      Φ (-(‖s true - s false‖ / (2 * σ))) := by
  have hπ' (b : Bool) : 0 < π.real {b} := by rw [hπ]; norm_num
  by_cases hs : s false = s true
  · obtain ⟨g, hg, -, he⟩ := exists_bayesRisk_eq (s := s) hπ' hσ
    have hP : gaussianObservation s σ false = gaussianObservation s σ true := by
      rw [gaussianObservation_apply, gaussianObservation_apply, hs]
    have hc : {y | g y ≠ false} = {y | g y ≠ true}ᶜ := by ext y; simp
    have hm : MeasurableSet {y | g y ≠ true} := hg (measurableSet_singleton true).compl
    rw [he, Fintype.sum_bool, hπ, hπ, hP, hc, ← mul_add, probReal_add_probReal_compl hm, hs,
      sub_self, norm_zero, zero_div, neg_zero, cdf_gaussianReal_zero_zero one_ne_zero, mul_one,
      one_div]
  have hs' : Function.Injective s := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have e (x : ℝ) : 0 / (x / σ) - x / σ / 2 = -(x / (2 * σ)) := by
    rw [zero_div, zero_sub, div_div, mul_comm σ]
  refine le_antisymm ((bayesRisk_gaussianObservation_le hπ' hs' hσ).trans_eq ?_)
    (le_of_eq_of_le ?_
      (le_bayesRisk_gaussianObservation hπ' hσ (r := not) fun b => hs'.ne (by simp)))
  · rw [Fintype.sum_bool, show (Finset.univ.erase true : Finset Bool) = {false} from rfl,
      show (Finset.univ.erase false : Finset Bool) = {true} from rfl]
    simp only [Finset.sum_singleton, hπ, sub_self, e, norm_sub_rev (s false)]
    ring
  · rw [Fintype.sum_bool]
    simp only [Bool.not_true, Bool.not_false, hπ, sub_self, e, norm_sub_rev (s false)]
    ring

/-- The bounds are attained and not trivial. For the equally likely real signals `0` and `2` in
noise of standard deviation one, both bounds for a sent `0` and the smallest error probability are
`Φ (-1)`, which is strictly between `0` and `1 / 2`. -/
private example :
    ∃ (s : Bool → ℝ) (π : Measure Bool) (g : ℝ → Bool), s false = 0 ∧ s true = 2 ∧
      (∀ b, π.real {b} = 1 / 2) ∧
      (∀ y k, gaussianScore π s 1 k y ≤ gaussianScore π s 1 (g y) y) ∧
      (gaussianObservation s 1 false).real {y | g y ≠ false} = Φ (-1) ∧
      (bayesRisk errorLoss (gaussianObservation s 1) π).toReal = Φ (-1) ∧
      0 < Φ (-1) ∧ Φ (-1) < 1 / 2 := by
  let s : Bool → ℝ := fun b => if b then 2 else 0
  let π : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
  have hπ (b : Bool) : π.real {b} = 1 / 2 := by simp [π, measureReal_def]
  have hex (y : ℝ) := Finite.exists_max fun b => gaussianScore π s 1 b y
  choose g hg using hex
  have hs : s true ≠ s false := by simp [s]
  have h₁ := le_gaussianObservation_error one_pos (fun y => hg y true) hs
  have h₂ := gaussianObservation_error_le one_pos (m := false) (fun y => hg y false)
    (by simpa using hs)
  have h₃ := bayesRisk_gaussianObservation_bool (s := s) hπ one_pos
  have hd : ‖s true - s false‖ = 2 := by simp [s]
  rw [show (Finset.univ.erase false : Finset Bool) = {true} from rfl, Finset.sum_singleton] at h₂
  rw [hd, hπ, hπ, sub_self, zero_div, show (0 - 2 / 1 / 2 : ℝ) = -1 by norm_num] at h₁ h₂
  rw [hd, show (-(2 / (2 * 1)) : ℝ) = -1 by norm_num] at h₃
  have hlt := strictMono_cdf_gaussianReal 0 one_ne_zero (neg_one_lt_zero (R := ℝ))
  rw [cdf_gaussianReal_zero_zero one_ne_zero] at hlt
  exact ⟨s, π, g, rfl, rfl, hπ, hg, le_antisymm h₂ h₁, h₃,
    cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _, by simpa using hlt⟩

end Vector

/-! ### Signals in white noise -/

section WhiteNoise

variable {N : ℝ → Ω → ℝ} {N₀ W : ℝ} {P : Measure Ω} {s : M → ℝ → ℝ} {π : Measure M}

/-- The score of the message `m` for the received waveform `y`: the logarithm of its prior
probability, plus the correlation of `y` with the signal `s m`, corrected by half the energy of the
signal and scaled by `2 / N₀`. A message whose prior weight is zero or infinite has the logarithm
`0`, because `Measure.real` is then zero and `Real.log 0 = 0`. -/
@[expose] noncomputable def correlationScore (π : Measure M) (s : M → ℝ → ℝ) (N₀ : ℝ) (m : M)
    (y : ℝ → ℝ) : ℝ :=
  Real.log (π.real {m}) + 2 / N₀ * ((∫ t, y t * s m t) - (∫ t, s m t ^ 2) / 2)

omit [MeasurableSingletonClass M] in
private theorem hasLaw_correlationScore_sub (hN : IsWhiteNoise N N₀ W P) (h₀ : 0 < N₀) {k m : M}
    (hk : IsBandlimited (s k) W) (hm : IsBandlimited (s m) W) :
    HasLaw (fun ω => correlationScore π s N₀ k (fun t => s m t + N t ω) -
        correlationScore π s N₀ m fun t => s m t + N t ω)
      (gaussianReal (Real.log (π.real {k}) - Real.log (π.real {m}) -
        √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) ^ 2 / 2)
        (√(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) ^ 2).toNNReal) P := by
  set D := ∫ t, (s k t - s m t) ^ 2 with hD
  have hD₀ : 0 ≤ D := integral_nonneg fun t => sq_nonneg _
  set δ := √(2 * D / N₀)
  have hδ₂ : δ ^ 2 = 2 * D / N₀ := Real.sq_sqrt (by positivity)
  have hd := hk.sub hm
  have hlaw : HasLaw (fun ω => Real.log (π.real {k}) - Real.log (π.real {m}) - δ ^ 2 / 2 +
      2 / N₀ * ∫ t, (s k t - s m t) * N t ω)
      (gaussianReal (Real.log (π.real {k}) - Real.log (π.real {m}) - δ ^ 2 / 2)
        (δ ^ 2).toNNReal) P := by
    have h := gaussianReal_const_add (gaussianReal_const_mul (hN.hasLaw_integral hd) (2 / N₀))
      (Real.log (π.real {k}) - Real.log (π.real {m}) - δ ^ 2 / 2)
    convert h using 2
    · ring
    · ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (by positivity),
        hδ₂]
      change _ = (2 / N₀) ^ 2 * (N₀ / 2 * D)
      field_simp
  refine hlaw.congr ?_
  filter_upwards [hN.ae_integrable_mul hk.integrable, hN.ae_integrable_mul hm.integrable]
    with ω hk' hm'
  have hkk := hk.integrable_mul hk.integrable
  have hmk := hm.integrable_mul hk.integrable
  have hmm := hm.integrable_mul hm.integrable
  have h₁ (j : M) (hi : Integrable fun t => s m t * s j t)
      (hj : Integrable fun t => s j t * N t ω) :
      ∫ t, (s m t + N t ω) * s j t = (∫ t, s m t * s j t) + ∫ t, s j t * N t ω := by
    rw [← integral_add hi hj]
    congr 1 with t
    ring
  have h₂ : ∫ t, (s k t - s m t) * N t ω = (∫ t, s k t * N t ω) - ∫ t, s m t * N t ω := by
    rw [← integral_sub hk' hm']
    simp only [sub_mul]
  have h₃ : D = (∫ t, s k t ^ 2) - 2 * (∫ t, s m t * s k t) + ∫ t, s m t ^ 2 := by
    simp only [sq]
    rw [← integral_const_mul, ← integral_sub hkk (hmk.const_mul 2),
      ← integral_add (f := fun t => s k t * s k t - 2 * (s m t * s k t))
        (hkk.sub (hmk.const_mul 2)) hmm]
    simp only [hD]
    congr 1 with t
    ring
  simp only [correlationScore, h₁ k hmk hk', h₁ m hmm hm', hδ₂, h₂, h₃, ← sq]
  field_simp
  ring

omit [MeasurableSpace M] [MeasurableSingletonClass M] in
private theorem sqrt_energy_pos (h₀ : 0 < N₀) {k m : M} (hk : IsBandlimited (s k) W)
    (hm : IsBandlimited (s m) W) (hs : s k ≠ s m) :
    0 < √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) := by
  have := (hk.sub hm).integral_sq_pos fun h => hs (sub_eq_zero.1 h)
  positivity

omit [MeasurableSingletonClass M] in
/-- **A lower bound in white Gaussian noise.** Let a receiver never pick a message with a smaller
correlation score than the message `k`, as is true for every `k` if it picks a message with the
largest score. Let `δ² = 2 ∫ (s k - s m)² / N₀`. If `m` was sent, then
`Φ ((log π k - log π m) / δ - δ / 2)` is a lower bound for the error probability if `k` has another
signal. The receiver is deterministic and breaks ties by any choice, not uniformly at random as in
the source. It need not be measurable; the probability is then an outer measure. A message whose
prior weight is zero or infinite has the logarithm `0` in the scores and in the bound, because
`Measure.real` is then zero and `Real.log 0 = 0`. -/
theorem _root_.Cslib.IsWhiteNoise.le_correlationScore_error (hN : IsWhiteNoise N N₀ W P)
    (h₀ : 0 < N₀) {g : (ℝ → ℝ) → M} {k m : M}
    (hg : ∀ y, correlationScore π s N₀ k y ≤ correlationScore π s N₀ (g y) y)
    (hk : IsBandlimited (s k) W) (hm : IsBandlimited (s m) W) (hs : s k ≠ s m) :
    Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) /
        √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) - √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) / 2) ≤
      P.real {ω | g (fun t => s m t + N t ω) ≠ m} :=
  have := hN.isGaussianProcess.isProbabilityMeasure
  le_measureReal_error (Z := fun k ω => correlationScore π s N₀ k fun t => s m t + N t ω)
    (fun _ => hg _) (sqrt_energy_pos h₀ hk hm hs) (hasLaw_correlationScore_sub hN h₀ hk hm)

omit [MeasurableSingletonClass M] in
/-- **The union bound in white Gaussian noise.** Let a receiver never pick a message with a smaller
correlation score than the message `m`, as is true if it picks a message with the largest score. If
`m` was sent and its signal differs from those of the other messages, then the sum over the other
messages of the terms in `Cslib.IsWhiteNoise.le_correlationScore_error` is an upper bound for the
error probability. The same conventions apply. -/
theorem _root_.Cslib.IsWhiteNoise.correlationScore_error_le [Fintype M] [DecidableEq M]
    (hN : IsWhiteNoise N N₀ W P) (h₀ : 0 < N₀) (hb : ∀ m, IsBandlimited (s m) W)
    {g : (ℝ → ℝ) → M} {m : M}
    (hg : ∀ y, correlationScore π s N₀ m y ≤ correlationScore π s N₀ (g y) y)
    (hs : ∀ k ≠ m, s k ≠ s m) :
    P.real {ω | g (fun t => s m t + N t ω) ≠ m} ≤ ∑ k ∈ Finset.univ.erase m,
      Φ ((Real.log (π.real {k}) - Real.log (π.real {m})) /
        √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) - √(2 * (∫ t, (s k t - s m t) ^ 2) / N₀) / 2) :=
  have := hN.isGaussianProcess.isProbabilityMeasure
  measureReal_error_le (Z := fun k ω => correlationScore π s N₀ k fun t => s m t + N t ω)
    (fun _ => hg _) (fun k hk => sqrt_energy_pos h₀ (hb k) (hb m) (hs k hk))
    fun k _ => hasLaw_correlationScore_sub hN h₀ (hb k) (hb m)

/-- The hypotheses of the two bounds can hold together, and the bounds can agree. Let two equally
likely messages have the signals `u ≠ 0` and `0`, let the energy of `u` be `2 N₀`, and let the
receiver pick a message with the largest score. If the message with the signal `0` was sent, then
the error probability is exactly `Φ (-1)`, which is positive. -/
private example (hW : 0 < W) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → ℝ) (N₀ : ℝ)
      (s : Bool → ℝ → ℝ) (g : (ℝ → ℝ) → Bool), IsWhiteNoise N N₀ W P ∧ 0 < N₀ ∧
      (∀ b, IsBandlimited (s b) W) ∧ s true ≠ s false ∧
      (∀ y k, correlationScore ((2⁻¹ : ℝ≥0∞) • Measure.count) s N₀ k y ≤
        correlationScore ((2⁻¹ : ℝ≥0∞) • Measure.count) s N₀ (g y) y) ∧
      P.real {ω | g (fun t => s false t + N t ω) ≠ false} = Φ (-1) ∧ 0 < Φ (-1) := by
  obtain ⟨u, hu, hu₀⟩ := exists_isBandlimited_ne_zero hW
  have hE := hu.integral_sq_pos hu₀
  set E := ∫ t, u t ^ 2 with hEu
  obtain ⟨Ω, _, P, N, hN⟩ := exists_isWhiteNoise (N₀ := E / 2) (by positivity) W
  let s : Bool → ℝ → ℝ := fun b => if b then u else fun t => u t - u t
  have hb (b : Bool) : IsBandlimited (s b) W := by
    cases b
    exacts [hu.sub hu, hu]
  have hs : s true ≠ s false := fun h => hu₀ (h.trans (funext fun t => sub_self (u t)))
  have hex (y : ℝ → ℝ) := Finite.exists_max fun b =>
    correlationScore ((2⁻¹ : ℝ≥0∞) • Measure.count) s (E / 2) b y
  choose g hg using hex
  have hδ : √(2 * (∫ t, (s true t - s false t) ^ 2) / (E / 2)) = 2 := by
    have : ∫ t, (s true t - s false t) ^ 2 = E := by simp [s, hEu]
    rw [this, show 2 * E / (E / 2) = 2 ^ 2 by field_simp, Real.sqrt_sq two_pos.le]
  have h₁ := hN.le_correlationScore_error (by positivity) (fun y => hg y true) (hb true)
    (hb false) hs
  have h₂ := hN.correlationScore_error_le (by positivity) hb (fun y => hg y false)
    (m := false) (by simpa using hs)
  rw [show (Finset.univ.erase false : Finset Bool) = {true} from rfl, Finset.sum_singleton] at h₂
  have hΦ : (0 - 2 / 2 : ℝ) = -1 := by norm_num
  have hπ : Real.log (((2⁻¹ : ℝ≥0∞) • Measure.count).real {true}) -
      Real.log (((2⁻¹ : ℝ≥0∞) • Measure.count).real {false}) = 0 := by simp [measureReal_def]
  rw [hδ, hπ, zero_div, hΦ] at h₁ h₂
  refine ⟨Ω, _, P, N, E / 2, s, g, hN, by positivity, hb, hs, hg, le_antisymm h₂ h₁,
    ProbabilityTheory.cdf_pos (gaussianReal_absolutelyContinuous' 0 one_ne_zero) _⟩

end WhiteNoise

end Cslib.Probability
