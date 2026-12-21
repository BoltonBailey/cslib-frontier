/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The partition integral and the learning coefficient

For a loss `K` and a ball about `w`, `partitionIntegral K w r n` is the integral of
`exp (-n * K)` over the ball. For a ball of finite positive volume, dividing by it gives the
normalizing constant for a uniform prior with the empirical loss replaced by its population
value `K`. This division changes the logarithm by a constant.

## Main results

* `mul_sublevelVolume_le_partitionIntegral`: a sublevel bound for a.e. measurable `K` and `n ≥ 0`.
* `partitionIntegral_le_of_lt_volumeExponent`: for `0 ≤ a` below the volume exponent, the
  integral is at most a constant times `n ^ (-a)` for every `n > 0`.
* `liminf_log_partitionIntegral_eq_volumeExponent`: on a ball of finite volume on which `K` is
  almost everywhere measurable and almost everywhere nonnegative, the lower limit of
  `log (partitionIntegral K w r n) / log n⁻¹` as `n → ∞` is `volumeExponent K w r`.
* `learningCoeff_eq_iSup_partitionIntegral`: for locally finite volume, if `K` is almost everywhere
  measurable and almost everywhere nonnegative on one ball of positive radius, the supremum
  of the lower limits over all positive radii is `learningCoeff K w`.

## What is not proved

These are statements about the lower limit of a ratio of logarithms. They give the power of `n`
at which the integral decays and nothing finer. They give no asymptotic equivalent, logarithmic
factor or constant. The loss is the population loss, so nothing is said about the stochastic
free energy of [Watanabe2009] or about estimators of the coefficient.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory
open scoped ENNReal Topology

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- The integral of `exp (-n * K)` over the ball of radius `r` about `w` gives the population
partition integral at sample size `n`, without normalization by the volume of the ball. -/
noncomputable def partitionIntegral (K : E → ℝ) (w : E) (r n : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Metric.ball w r, ENNReal.ofReal (Real.exp (-(n * K x)))

/-- Evaluate the partition integral as a lower integral on the ball. -/
theorem partitionIntegral_eq (K : E → ℝ) (w : E) (r n : ℝ) :
    partitionIntegral K w r n =
      ∫⁻ x in Metric.ball w r, ENNReal.ofReal (Real.exp (-(n * K x))) := by
  rfl

/-- On the set where `K ≤ ε` the integrand is at least `exp (-n * ε)`, so that set's volume in the
ball, times `exp (-n * ε)`, bounds the partition integral from below. -/
theorem mul_sublevelVolume_le_partitionIntegral {K : E → ℝ} {w : E} {r n : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) (hn : 0 ≤ n) (ε : ℝ) :
    ENNReal.ofReal (Real.exp (-(n * ε))) * sublevelVolume K w r ε ≤
      partitionIntegral K w r n := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-(n * K x))))
      (volume.restrict (Metric.ball w r)) :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (aemeasurable_const.mul hK).neg).ennreal_ofReal
  refine le_trans (mul_le_mul_right ?_ _) (mul_meas_ge_le_lintegral₀ hm _)
  rw [sublevelVolume, Set.inter_comm]
  refine (Measure.le_restrict_apply _ _).trans (measure_mono ?_)
  intro x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left hx hn)))

private theorem exp_neg_bound {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (u : ℝ) :
    ENNReal.ofReal (Real.exp (-(n * u))) ≤
      (ENNReal.ofReal (a ^ a) * ENNReal.ofReal (n ^ (-a))) * ENNReal.ofReal u ^ (-a) := by
  rcases le_or_gt u 0 with hu | hu
  · rw [ENNReal.ofReal_of_nonpos hu, ENNReal.rpow_neg, ENNReal.zero_rpow_of_pos ha,
      ENNReal.inv_zero, ENNReal.mul_top (by positivity)]
    exact le_top
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_pos hu,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hn, Real.rpow_def_of_pos hu,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hn hu) ha)
  rw [Real.log_div (by positivity) ha.ne', Real.log_mul hn.ne' hu.ne'] at h
  have h' := mul_le_mul_of_nonneg_right h ha.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ha.ne'] at h'
  linarith

/-- For `0 ≤ a` below the volume exponent of a ball of finite volume, the partition integral is at
most a constant times `n ^ (-a)` for `n > 0`. No sign or measurability hypothesis is needed. An
exponent above `a` forces the negative moment of an order above `a` to be finite. -/
theorem partitionIntegral_le_of_lt_volumeExponent {K : E → ℝ} {w : E} {r a : ℝ}
    (hv : volume (Metric.ball w r) ≠ ⊤) (ha : 0 ≤ a) (hlt : (a : EReal) < volumeExponent K w r) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℝ, 0 < n →
      partitionIntegral K w r n ≤ C * ENNReal.ofReal (n ^ (-a)) := by
  rcases ha.eq_or_lt with rfl | ha
  · obtain ⟨b, hb, h⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hb' := EReal.coe_lt_coe_iff.1 hb
    refine ⟨_, ENNReal.add_ne_top.mpr
      ⟨hv, negPowerIntegral_ne_top_of_lt_volumeExponent hv hb'.le h⟩, fun n hn => ?_⟩
    rw [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, mul_one, negPowerIntegral_eq]
    have hvol : volume (Metric.ball w r) = ∫⁻ _ in Metric.ball w r, (1 : ℝ≥0∞) := by simp
    rw [hvol, ← lintegral_add_left measurable_const]
    refine lintegral_mono fun x => ?_
    rcases le_total 0 (K x) with hx | hx
    · exact le_add_right (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hn.le hx))))
    · rw [ENNReal.ofReal_of_nonpos hx, ENNReal.rpow_neg, ENNReal.zero_rpow_of_pos hb',
        ENNReal.inv_zero, add_top]
      exact le_top
  have hf := negPowerIntegral_ne_top_of_lt_volumeExponent hv ha.le hlt
  refine ⟨ENNReal.ofReal (a ^ a) * negPowerIntegral K w r a,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf, fun n hn => ?_⟩
  rw [mul_right_comm, negPowerIntegral_eq, ← lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact lintegral_mono fun x => exp_neg_bound ha hn (K x)

private theorem partitionExponent_le {K : E → ℝ} {w : E} {r : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r))) :
    liminf (fun n : ℝ => (partitionIntegral K w r n).log / (Real.log n⁻¹ : EReal)) atTop ≤
      volumeExponent K w r := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  refine le_volumeExponent_of_eventually_le ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (eventually_lt_of_lt_liminf hb),
    eventually_const_mul_rpow_lt (C := ENNReal.ofReal (Real.exp 1)) ENNReal.ofReal_ne_top
      (EReal.coe_lt_coe_iff.1 hab), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht hpow ht0 ht1
  have ht' : 0 < t := ht0
  simp only [inv_inv] at ht
  have hub := (lt_log_div_log_iff ht' ht1).1 ht
  have hlb := mul_sublevelVolume_le_partitionIntegral hK (inv_pos.2 ht').le t
  rw [inv_mul_cancel₀ ht'.ne'] at hlb
  refine le_trans ?_ hpow.le
  calc
    _ = ENNReal.ofReal (Real.exp 1) *
        (ENNReal.ofReal (Real.exp (-1)) * sublevelVolume K w r t) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
          simp
    _ ≤ _ := mul_le_mul_right (hlb.trans hub.le) _

/-- On a ball of finite volume on which `K` is almost everywhere measurable and almost everywhere
nonnegative, the partition integral decays like `n` to the power of minus the volume exponent, in
the sense of the lower limit of the ratio of logarithms. -/
theorem liminf_log_partitionIntegral_eq_volumeExponent {K : E → ℝ} {w : E} {r : ℝ}
    (hK : AEMeasurable K (volume.restrict (Metric.ball w r)))
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w r), 0 ≤ K x)
    (hv : volume (Metric.ball w r) ≠ ⊤) :
    liminf (fun n : ℝ => (partitionIntegral K w r n).log / (Real.log n⁻¹ : EReal)) atTop =
      volumeExponent K w r := by
  refine le_antisymm (partitionExponent_le hK) ?_
  refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hpow : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℝ, 1 ≤ n →
      partitionIntegral K w r n ≤ C * ENNReal.ofReal (n ^ (-b)) := by
    rcases le_total 0 b with h | h
    · obtain ⟨C, hc, hC⟩ := partitionIntegral_le_of_lt_volumeExponent hv h hb
      exact ⟨C, hc, fun n hn => hC n (zero_lt_one.trans_le hn)⟩
    refine ⟨_, hv, fun n hn => ?_⟩
    have he : partitionIntegral K w r n ≤ volume (Metric.ball w r) := by
      have hle : ∀ᵐ x ∂volume.restrict (Metric.ball w r),
          ENNReal.ofReal (Real.exp (-(n * K x))) ≤ 1 := by
        filter_upwards [hp] with x hx
        exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hn) hx)))
      exact (lintegral_mono_ae hle).trans (by simp)
    exact he.trans (le_mul_of_one_le_right (bot_le) (ENNReal.one_le_ofReal.mpr
      (Real.one_le_rpow hn (neg_nonneg.mpr h))))
  obtain ⟨C, hc, hC⟩ := hpow
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_inv_atTop_nhdsGT_zero.eventually
    (eventually_const_mul_rpow_lt hc (EReal.coe_lt_coe_iff.1 hab))] with n hn h
  have hn' := zero_lt_one.trans hn
  refine ((lt_log_div_log_iff (inv_pos.2 hn') (inv_lt_one_of_one_lt₀ hn)).2 ?_).le
  rw [← Real.rpow_neg_eq_inv_rpow] at h
  exact (hC n hn.le).trans_lt h

/-- For locally finite volume, if `K` is almost everywhere measurable and almost everywhere
nonnegative on one positive-radius ball about `w`, the local learning coefficient is the supremum
over all balls of the decay exponents of the partition integral. -/
theorem learningCoeff_eq_iSup_partitionIntegral [IsLocallyFiniteMeasure (volume : Measure E)]
    {K : E → ℝ} {w : E} {δ : ℝ} (hδ : 0 < δ)
    (hK : AEMeasurable K (volume.restrict (Metric.ball w δ)))
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w δ), 0 ≤ K x) :
    learningCoeff K w = ⨆ r : {r : ℝ // 0 < r},
      liminf (fun n : ℝ => (partitionIntegral K w r n).log / (Real.log n⁻¹ : EReal)) atTop := by
  obtain ⟨ρ, hρ, hfin⟩ := (volume.finiteAt_nhds w).exists_mem_basis Metric.nhds_basis_ball
  let Z := fun r : ℝ => liminf
    (fun n : ℝ => (partitionIntegral K w r n).log / (Real.log n⁻¹ : EReal)) atTop
  have eq {t : ℝ} (h : t ≤ δ) (h' : t ≤ ρ) : Z t = volumeExponent K w t := by
    have hle := Measure.restrict_mono (μ := (volume : Measure E))
      (Metric.ball_subset_ball (x := w) h) le_rfl
    exact liminf_log_partitionIntegral_eq_volumeExponent (hK.mono_measure hle)
      (ae_mono hle hp) ((measure_mono (Metric.ball_subset_ball h')).trans_lt hfin).ne
  have anti : Antitone Z := by
    intro u v huv
    refine liminf_le_liminf ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with n hn
    apply EReal.div_le_div_right_of_nonpos
    · exact_mod_cast (Real.log_neg (inv_pos.2 (zero_lt_one.trans hn))
        (inv_lt_one_of_one_lt₀ hn)).le
    exact ENNReal.log_monotone (lintegral_mono_set (Metric.ball_subset_ball huv))
  apply le_antisymm
  · refine learningCoeff_le_iff.2 fun r hr => ?_
    let t := min (min δ ρ) r
    refine le_iSup_of_le (⟨t, lt_min (lt_min hδ hρ) hr⟩ : {r : ℝ // 0 < r}) ?_
    change volumeExponent K w r ≤ Z t
    rw [eq ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _))]
    exact volumeExponent_anti K w (min_le_right _ _)
  · refine iSup_le fun r => ?_
    let t := min (min δ ρ) r.val
    refine (anti (show t ≤ r.val from min_le_right _ _)).trans ?_
    rw [eq ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _))]
    exact volumeExponent_le_learningCoeff K w (lt_min (lt_min hδ hρ) r.property)

end Cslib.MachineLearning
