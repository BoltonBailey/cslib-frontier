/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate (Mathlib, a new file in `Mathlib/Probability/Distributions/Gaussian/`)

public import CslibFrontier.Init
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Planar standard Gaussian probabilities in polar coordinates

The product of two standard Gaussian measures becomes a radial weight
`r exp (-r² / 2) / (2π)` times Lebesgue measure in the angle. This lets one integrate the angular
section of a planar event at each radius. Comparing these angular lengths at almost every positive
radius orders the event probabilities. Integrating the radial weight over a tail gives
`exp (-a² / 2) / (2π)`, so the disk of radius `a` has probability `1 - exp (-a² / 2)`
(`measureReal_prod_gaussianReal_disk`). Centered Gaussians of other variances are rescaled standard
ones (`gaussianReal_map_sqrt_mul`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Cslib.ForMathlib.ProbabilityTheory

/-- The planar standard Gaussian density in polar coordinates, including the factor `r` from the
Jacobian. -/
@[expose] noncomputable def planarGaussianRadialWeight (r : ℝ) : ℝ :=
  (2 * π)⁻¹ * (r * exp (-(r ^ 2) / 2))

private theorem integrable_radialGauss :
    Integrable fun r : ℝ => r * exp (-(r ^ 2) / 2) :=
  (integrable_mul_exp_neg_mul_sq (b := 2⁻¹) (by norm_num)).congr
    (ae_of_all _ fun _ => by simp only [div_eq_mul_inv, neg_mul, mul_comm (2 : ℝ)⁻¹])

/-- The polar weight, extended by the same formula to the real line, is integrable. -/
theorem integrable_planarGaussianRadialWeight : Integrable planarGaussianRadialWeight :=
  integrable_radialGauss.const_mul _

/-- The integral of the polar weight over the radial tail above `a`. -/
theorem integral_Ioi_planarGaussianRadialWeight (a : ℝ) :
    ∫ r in Ioi a, planarGaussianRadialWeight r = (2 * π)⁻¹ * exp (-(a ^ 2) / 2) := by
  simp only [planarGaussianRadialWeight, integral_const_mul]
  congr 1
  have hderiv : ∀ r ∈ Ici a, HasDerivAt (fun x => -exp (-(x ^ 2) / 2))
      (r * exp (-(r ^ 2) / 2)) r := fun r _ =>
    (((hasDerivAt_pow 2 r).neg.div_const 2).exp.neg).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  have hquad : Tendsto (fun x : ℝ => -(x ^ 2) / 2) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const two_pos
  have htend : Tendsto (fun x : ℝ => -exp (-(x ^ 2) / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hquad).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_radialGauss.integrableOn htend]
  simp only [zero_sub, neg_neg]

private theorem gaussianPDFReal_mul_polar (r φ : ℝ) :
    gaussianPDFReal 0 1 (r * cos φ) * gaussianPDFReal 0 1 (r * sin φ) =
      (2 * π)⁻¹ * exp (-(r ^ 2) / 2) := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_mul_mul_comm, ← mul_inv, mul_self_sqrt (by positivity), ← exp_add]
  congr 2
  rw [← add_div, ← neg_add, mul_pow, mul_pow, ← mul_add, add_comm (cos φ ^ 2),
    sin_sq_add_cos_sq, mul_one]

/-- Length of the angles in `(-π, π)` whose polar point at radius `r` belongs to `A`. -/
@[expose] noncomputable def polarAngularLength (A : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  ∫ φ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (r * cos φ, r * sin φ)

private theorem integrable_polarDensity {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    Integrable (fun p : ℝ × ℝ => planarGaussianRadialWeight p.1 *
      A.indicator (fun _ => (1 : ℝ)) (p.1 * cos p.2, p.1 * sin p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
  refine (integrable_planarGaussianRadialWeight.integrableOn.norm.mul_prod
    (integrable_const (1 : ℝ))).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hrad : Measurable planarGaussianRadialWeight := by
      unfold planarGaussianRadialWeight
      fun_prop
    exact ((hrad.comp measurable_fst).mul
      ((measurable_const.indicator hA).comp
        continuous_polarCoord_symm.measurable)).aestronglyMeasurable
  · rw [norm_mul, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((norm_indicator_le_norm_self _ _).trans_eq norm_one)

/-- The angular slice length of a measurable event is integrable against the radial weight. -/
theorem integrableOn_planarGaussianRadialWeight_mul_polarAngularLength
    {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    IntegrableOn (fun r => planarGaussianRadialWeight r * polarAngularLength A r) (Ioi 0) := by
  rw [IntegrableOn]
  simpa only [polarAngularLength, integral_const_mul] using
    (integrable_polarDensity hA).integral_prod_left

/-- The standard planar Gaussian probability of an event integrates the angular section of the
event against the radial weight. -/
theorem measureReal_prod_gaussianReal_polar {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real A =
      ∫ r in Ioi (0 : ℝ), planarGaussianRadialWeight r *
        ∫ φ in Ioo (-π) π, A.indicator (fun _ => (1 : ℝ)) (r * cos φ, r * sin φ) := by
  rw [← integral_indicator_one hA]
  change ∫ z, A.indicator (fun _ => (1 : ℝ)) z ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    integral_withDensity_eq_integral_toReal_smul]
  · rw [← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm, polarCoord_target]
    let f : ℝ × ℝ → ℝ := fun p => planarGaussianRadialWeight p.1 *
      A.indicator (fun _ => (1 : ℝ)) (p.1 * cos p.2, p.1 * sin p.2)
    calc
      _ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, f p :=
        setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => by
          simp only [polarCoord_symm_apply, ENNReal.toReal_mul, toReal_gaussianPDF, smul_eq_mul,
            gaussianPDFReal_mul_polar, planarGaussianRadialWeight, f]
          ac_rfl
      _ = _ := by
        rw [Measure.volume_eq_prod]
        rw [setIntegral_prod _ (by
          rw [IntegrableOn, ← Measure.prod_restrict]
          exact integrable_polarDensity hA)]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by
          dsimp only [f]
          rw [integral_const_mul]
  · exact ((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)
  · exact ae_of_all _ fun _ => ENNReal.mul_lt_top gaussianPDF_lt_top gaussianPDF_lt_top

/-- Planar standard Gaussian probability of the closed disk `{z | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2}`
(`0 ≤ a`). -/
theorem measureReal_prod_gaussianReal_disk {a : ℝ} (ha : 0 ≤ a) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2} = 1 - exp (-(a ^ 2) / 2) := by
  rw [measureReal_prod_gaussianReal_polar (measurableSet_le (by fun_prop) measurable_const)]
  have hD_iff (r φ : ℝ) (hr : 0 < r) :
      (r * cos φ, r * sin φ) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ a ^ 2} ↔ r ≤ a := by
    change (r * cos φ) ^ 2 + (r * sin φ) ^ 2 ≤ a ^ 2 ↔ r ≤ a
    rw [mul_pow, mul_pow, ← mul_add, add_comm (cos φ ^ 2), sin_sq_add_cos_sq, mul_one]
    exact sq_le_sq₀ hr.le ha
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic a).indicator
        (fun r => planarGaussianRadialWeight r * (2 * π)) r :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr => by
        simp only [indicator_apply, hD_iff r _ hr, mem_Iic]
        by_cases h : r ≤ a
        · simp only [h, ite_true, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
            Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos] : 0 ≤ π - -π)]
          ring
        · simp [h]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
        ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_Ioi_sub_Ioi
          integrable_planarGaussianRadialWeight.integrableOn ha,
        integral_Ioi_planarGaussianRadialWeight, integral_Ioi_planarGaussianRadialWeight]
      simp only [zero_pow two_ne_zero, neg_zero, zero_div, exp_zero, mul_one]
      field_simp

/-- `gaussianReal 0 s` is the image of the standard Gaussian under `x ↦ √s x`. -/
theorem gaussianReal_map_sqrt_mul (s : ℝ≥0) :
    (gaussianReal 0 1).map (fun x => √(s : ℝ) * x) = gaussianReal 0 s := by
  rw [gaussianReal_map_const_mul, mul_zero]
  exact congrArg (gaussianReal 0) (NNReal.eq (by simp))

/-- Planar Gaussian event probabilities are ordered by almost-everywhere comparison of angular
slice lengths. -/
theorem measureReal_prod_gaussianReal_le_of_polarAngularLength_le
    {A B : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ r ∂(volume.restrict (Ioi 0)), polarAngularLength A r ≤ polarAngularLength B r) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real A ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real B := by
  rw [measureReal_prod_gaussianReal_polar hA, measureReal_prod_gaussianReal_polar hB]
  refine integral_mono_ae (integrableOn_planarGaussianRadialWeight_mul_polarAngularLength hA)
    (integrableOn_planarGaussianRadialWeight_mul_polarAngularLength hB) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h] with r hr hab
  have hr' : 0 ≤ r := le_of_lt hr
  apply mul_le_mul_of_nonneg_left hab
  unfold planarGaussianRadialWeight
  positivity

end Cslib.ForMathlib.ProbabilityTheory
