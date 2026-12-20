/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Conditioning
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Comparing unnormalized kernels after conditioning

For a joint law with a sampled first coordinate and a second-coordinate kernel, condition on
an event in the second coordinate. The filtered joint masses recover the original restricted
kernel masses after multiplication by the event probability. This relates total variation on
the filtered laws to an absolute difference of the original kernel masses.

## Main results

* `Cslib.Probability.PMF.mul_filter_bind_pair_apply_toReal`: the restricted joint mass identity.
* `Cslib.Probability.PMF.weighted_abs_kernelEventProbability_sub_le`: bound a slice's event
  probability deviation by the filtered first-coordinate marginal distance.
* `Cslib.Probability.PMF.conditionalSnd_filteredKernel_eq_filter`: conditioning a filtered
  joint kernel on a supported first coordinate gives the filtered kernel.
* `Cslib.Probability.PMF.restrictedKernelL1_le`: recover the absolute difference on the
  original event from filtered joint and marginal distances.
-/

public section

open Finset

namespace Cslib.Probability.PMF

variable {U R : Type*}

/-- Multiplying the filtered joint mass by the event probability recovers the restricted
joint mass, even for a null first-coordinate slice. -/
theorem mul_filter_bind_pair_apply_toReal (μ : PMF U) (K : U → PMF R) (E : Set R)
    [DecidablePred (· ∈ E)]
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ (μ.bind fun q => (K q).map (q, ·)).support)
    (q : U) (r : R) :
    let J := μ.bind fun u => (K u).map (u, ·)
    let p := (J.toOuterMeasure (Prod.snd ⁻¹' E)).toReal
    let Q := J.filter (Prod.snd ⁻¹' E) hE
    p * (Q (q, r)).toReal = if r ∈ E then (μ q).toReal * (K q r).toReal else 0 := by
  classical
  intro J p Q
  rw [filter_apply_toReal]
  by_cases hr : r ∈ E
  · simp only [Set.mem_preimage, hr, ↓reduceIte]
    rw [mul_div_cancel₀ _ ((toOuterMeasure_toReal_pos_iff J _).mpr hE).ne',
      bind_map_prodMk_apply, ENNReal.toReal_mul]
  · simp only [Set.mem_preimage, hr, ↓reduceIte, mul_zero]

private theorem mul_kernelEventProbability_eq (μ : PMF U) (K : U → PMF R) (E : Set R)
    (J : PMF (U × R))
    (hJ : J = μ.bind fun q => (K q).map (q, ·))
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J.support) (a : U) :
    let p := (J.toOuterMeasure (Prod.snd ⁻¹' E)).toReal
    let Q := J.filter (Prod.snd ⁻¹' E) hE
    (μ a).toReal * ((K a).toOuterMeasure E).toReal = p * ((Q.map Prod.fst) a).toReal := by
  subst J
  intro p Q
  have henn : (Q.map Prod.fst) a *
      (μ.bind fun q => (K q).map (q, ·)).toOuterMeasure (Prod.snd ⁻¹' E) =
      μ a * (K a).toOuterMeasure E := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      toOuterMeasure_filter_mul_eq_inter, PMF.toOuterMeasure_bind_apply, tsum_eq_single a]
    · rw [PMF.toOuterMeasure_map_apply]
      congr 2
      ext r
      simp
    · intro q hq
      rw [PMF.toOuterMeasure_map_apply,
        show (fun r => (q, r)) ⁻¹' (Prod.snd ⁻¹' E ∩ Prod.fst ⁻¹' {a}) = ∅ by ext r; simp [hq]]
      simp
  ennreal_to_real at henn
  linarith

private theorem mul_conditionalSnd_filteredKernel_apply_toReal (μ : PMF U) (K : U → PMF R)
    (E : Set R) [DecidablePred (· ∈ E)] (J : PMF (U × R))
    (hJ : J = μ.bind fun q => (K q).map (q, ·))
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J.support) (a : U) (ha : (μ a).toReal ≠ 0) (r : R) :
    let Q := J.filter (Prod.snd ⁻¹' E) hE
    ((K a).toOuterMeasure E).toReal * (conditionalSnd Q a r).toReal =
      if r ∈ E then (K a r).toReal else 0 := by
  classical
  subst J
  intro Q
  apply mul_left_cancel₀ ha
  have h : ((Q.map Prod.fst) a).toReal * (conditionalSnd Q a r).toReal = (Q (a, r)).toReal := by
    ennreal_to_real using marginal_mul_conditionalSnd Q a r
  rw [← mul_assoc, mul_kernelEventProbability_eq μ K E _ rfl hE a, mul_assoc, h,
    mul_filter_bind_pair_apply_toReal μ K E hE a r]
  split_ifs <;> simp

/-- Conditioning the filtered law on a supported prior slice gives the kernel restricted
to the event, whenever the event has positive probability in that slice. -/
theorem conditionalSnd_filteredKernel_eq_filter (μ : PMF U) (K : U → PMF R)
    (E : Set R) (J : PMF (U × R)) (hJ : J = μ.bind fun q => (K q).map (q, ·))
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J.support) (a : U) (ha : (μ a).toReal ≠ 0)
    (hEa : ∃ r ∈ E, r ∈ (K a).support) :
    conditionalSnd (J.filter (Prod.snd ⁻¹' E) hE) a = (K a).filter E hEa := by
  classical
  have hp := (toOuterMeasure_toReal_pos_iff (K a) E).mpr hEa
  ext r
  ennreal_to_real
  have h := mul_conditionalSnd_filteredKernel_apply_toReal μ K E J hJ hE a ha r
  rw [filter_apply_toReal]
  split_ifs with hr
  · exact (eq_div_iff hp.ne').mpr (by rw [mul_comm]; simpa only [hr, ↓reduceIte] using h)
  · exact (mul_eq_zero.mp (by simpa only [hr, ↓reduceIte] using h)).resolve_left hp.ne'

variable [Fintype U]

/-- The deviation of a slice's event probability costs at most the distance of the filtered
first-coordinate marginal from its prior, with the appropriate prior and event weights. -/
theorem weighted_abs_kernelEventProbability_sub_le (μ : PMF U) (K : U → PMF R)
    (E : Set R) (J : PMF (U × R))
    (hJ : J = μ.bind fun q => (K q).map (q, ·))
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J.support) (a : U) :
    let p := (J.toOuterMeasure (Prod.snd ⁻¹' E)).toReal
    let Q := J.filter (Prod.snd ⁻¹' E) hE
    (μ a).toReal * |p - ((K a).toOuterMeasure E).toReal| ≤ p * dist (Q.map Prod.fst) μ := by
  intro p Q
  have ha := mul_kernelEventProbability_eq μ K E J hJ hE a
  have h := abs_toOuterMeasure_toReal_sub_le_dist (Q.map Prod.fst) μ {a}
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  calc (μ a).toReal * |p - ((K a).toOuterMeasure E).toReal|
      = |(μ a).toReal * (p - ((K a).toOuterMeasure E).toReal)| := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = |p * (((Q.map Prod.fst) a).toReal - (μ a).toReal)| := by
        rw [← abs_neg (p * _)]
        exact congrArg abs (by linarith)
    _ ≤ p * dist (Q.map Prod.fst) μ := by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left h ENNReal.toReal_nonneg

variable [Fintype R]

/-- Compare the original kernels on the retained event. The factor `μ a` pays for
using the filtered conditional law of one particular first coordinate. The weight of
the event in that slice may be zero. -/
theorem restrictedKernelL1_le (μ : PMF U) (K : U → PMF R) (E : Set R)
    [DecidablePred (· ∈ E)] (J : PMF (U × R))
    (hJ : J = μ.bind fun q => (K q).map (q, ·))
    (hE : ∃ z ∈ Prod.snd ⁻¹' E, z ∈ J.support) (a : U) :
    let p := (J.toOuterMeasure (Prod.snd ⁻¹' E)).toReal
    let Q := J.filter (Prod.snd ⁻¹' E) hE
    let Q₀ := μ.bind fun q => (conditionalSnd Q a).map (q, ·)
    (μ a).toReal * (∑ q, (μ q).toReal * ∑ r ∈ univ.filter (· ∈ E),
      |(K q r).toReal - (K a r).toReal|) ≤
      p * (2 * (μ a).toReal * dist Q Q₀ + dist (Q.map Prod.fst) μ) := by
  classical
  subst J
  intro p Q Q₀
  by_cases hb0 : (μ a).toReal = 0
  · rw [hb0, zero_mul]
    positivity
  set p₀ := ((K a).toOuterMeasure E).toReal
  have hpoint (q : U) (r : R) (hr : r ∈ E) :
      (μ q).toReal * |(K q r).toReal - (K a r).toReal| ≤
        p * |(Q (q, r)).toReal - (Q₀ (q, r)).toReal| + |p - p₀| * (Q₀ (q, r)).toReal := by
    have h1 := mul_filter_bind_pair_apply_toReal μ K E hE q r
    have h2 := mul_conditionalSnd_filteredKernel_apply_toReal μ K E _ rfl hE a hb0 r
    have h0 : (Q₀ (q, r)).toReal = (μ q).toReal * (conditionalSnd Q a r).toReal := by
      rw [bind_map_prodMk_apply, ENNReal.toReal_mul]
    simp only [hr, ↓reduceIte] at h1 h2
    calc (μ q).toReal * |(K q r).toReal - (K a r).toReal|
        = |p * ((Q (q, r)).toReal - (Q₀ (q, r)).toReal) + (p - p₀) * (Q₀ (q, r)).toReal| := by
          rw [← abs_of_nonneg (ENNReal.toReal_nonneg (a := μ q)), ← abs_mul]
          exact congrArg abs (by
            rw [mul_sub, ← h1, ← h2, h0]
            ring)
      _ ≤ _ := by
          simpa only [abs_mul, abs_of_nonneg (show 0 ≤ p from ENNReal.toReal_nonneg),
            abs_of_nonneg ENNReal.toReal_nonneg] using
            abs_add_le (p * ((Q (q, r)).toReal - (Q₀ (q, r)).toReal))
              ((p - p₀) * (Q₀ (q, r)).toReal)
  have hsum : (∑ q, (μ q).toReal * ∑ r ∈ univ.filter (· ∈ E),
      |(K q r).toReal - (K a r).toReal|) ≤ 2 * p * dist Q Q₀ + |p - p₀| := by
    calc _ ≤ ∑ z : U × R, (p * |(Q z).toReal - (Q₀ z).toReal| + |p - p₀| * (Q₀ z).toReal) := by
          rw [Fintype.sum_prod_type]
          refine sum_le_sum fun q _ => ?_
          rw [mul_sum]
          exact (sum_le_sum fun r hr => hpoint q r (mem_filter.mp hr).2).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      _ = 2 * p * dist Q Q₀ + |p - p₀| := by
          simp only [sum_add_distrib, ← mul_sum, sum_toReal, mul_one, dist_eq]
          ring
  have htail := weighted_abs_kernelEventProbability_sub_le μ K E _ rfl hE a
  nlinarith [mul_le_mul_of_nonneg_left hsum (ENNReal.toReal_nonneg (a := μ a))]

end Cslib.Probability.PMF
