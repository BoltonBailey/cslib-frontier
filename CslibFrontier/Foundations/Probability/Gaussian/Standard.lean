/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Gaussian density and standard law)

public import CslibFrontier.Foundations.Probability.Gaussian.Measure
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The normalized Gaussian density as a scaled standard Gaussian

## Main results

* `ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian`: identifies the actual
  normalized density with a scaled standard Gaussian measure.
* `ProbabilityTheory.gaussianWeight_withDensity_map_inner`: computes its projection law,
  including the zero vector and dimension zero.
* `ProbabilityTheory.integrable_norm_sq_gaussianWeight`,
  `ProbabilityTheory.integral_norm_sq_gaussianWeight`: squared-norm integrability and second moment
  `∫ ‖x‖² dν_s = dim(E) · s² / (2π)`.

## References

The width convention is [Regev2009], equation (5), printed page 13 of the May 2, 2009
author version. The identification below is an original assembly of Gaussian Fourier
transformation and characteristic-function uniqueness. It is an identity of analytic
probability measures, without a sampling algorithm or a finite-precision claim.
-/

public section

noncomputable section

open MeasureTheory Module
open Cslib.ForMathlib.ProbabilityTheory (fourier_gaussianWeight)
open scoped FourierTransform NNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem charFun_gaussianWeight (s : ℝ) (hs : 0 < s) (t : E) :
    charFun (volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) t =
      (gaussianWeight (1 / s) (-(2 * Real.pi)⁻¹ • t) : ℂ) := by
  rw [charFun_eq_fourierIntegral', VectorFourier.fourierIntegral,
    integral_withDensity_eq_integral_toReal_smul (by unfold gaussianWeight; fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (div_nonneg (gaussianWeight_pos s _).le (pow_pos hs _).le),
    Pi.one_apply, innerₗ_apply_apply, Circle.smul_def, smul_eq_mul, mul_one, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, integral_div]
  simp_rw [mul_comm (gaussianWeight s _ : ℂ), ← smul_eq_mul, ← Circle.smul_def]
  rw [← Real.fourier_eq, fourier_gaussianWeight s hs]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))

/-- The positive-width normalized Gaussian density is a scaled standard Gaussian measure. -/
theorem gaussianWeight_withDensity_eq_map_stdGaussian (s : ℝ) (hs : 0 < s) :
    volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)) =
      (stdGaussian E).map (fun x ↦ (s / Real.sqrt (2 * Real.pi)) • x) := by
  let := isProbabilityMeasure_gaussianWeight (E := E) s hs
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianWeight s hs, charFun_map_smul, charFun_stdGaussian,
    gaussianWeight, Complex.ofReal_exp]
  have hexp : -Real.pi * ‖-(2 * Real.pi)⁻¹ • t‖ ^ 2 / (1 / s) ^ 2 =
      -‖(s / Real.sqrt (2 * Real.pi)) • t‖ ^ 2 / 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt Real.two_pi_pos.le]
    field_simp
  rw [hexp]
  push_cast
  rfl

/-- The projection of the actual normalized density has variance `(s ‖z‖)² / (2π)`.
The zero vector and dimension zero give the same statement, with variance zero. -/
theorem gaussianWeight_withDensity_map_inner (s : ℝ) (hs : 0 < s) (z : E) :
    (volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))).map
        (fun x ↦ ⟪z, x⟫) =
      gaussianReal 0 (((s * ‖z‖) ^ 2 / (2 * Real.pi)).toNNReal) := by
  rw [gaussianWeight_withDensity_eq_map_stdGaussian s hs,
    Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
  simp_rw [inner_smul_right, ← real_inner_smul_left]
  rw [stdGaussian_map_inner]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_pow, coe_nnNorm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt Real.two_pi_pos.le]
  ring

/-- Squared Euclidean norm is integrable under the normalized continuous Gaussian of width `s`. -/
theorem integrable_norm_sq_gaussianWeight (s : ℝ) (hs : 0 < s) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) (volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) := by
  let e := stdOrthonormalBasis ℝ E
  have hsum : (fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i, ⟪e i, x⟫ ^ 2 :=
    funext fun x ↦ (e.sum_sq_inner_right x).symm
  rw [hsum]
  refine integrable_finsetSum _ fun i _ ↦ ?_
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2)
      (gaussianReal 0 (((s * ‖e i‖) ^ 2 / (2 * Real.pi)).toNNReal)) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← gaussianWeight_withDensity_map_inner s hs (e i)] at hsq
  exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp hsq

/-- Second moment of the normalized continuous Gaussian of width `s` on `E`:
`∫ ‖x‖² dν_s = dim(E) · s² / (2π)`. -/
theorem integral_norm_sq_gaussianWeight (s : ℝ) (hs : 0 < s) :
    ∫ x : E, ‖x‖ ^ 2 ∂(volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) =
      finrank ℝ E * s ^ 2 / (2 * Real.pi) := by
  let ν := volume.withDensity
    (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))
  let e := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (finrank ℝ E)) :
      Integrable (fun x : E ↦ ⟪e i, x⟫ ^ 2) ν ∧
        ∫ x : E, ⟪e i, x⟫ ^ 2 ∂ν = s ^ 2 / (2 * Real.pi) := by
    let v : ℝ≥0 := (s ^ 2 / (2 * Real.pi)).toNNReal
    have hmap : ν.map (fun x : E ↦ ⟪e i, x⟫) = gaussianReal 0 v := by
      simpa [ν, v, e.orthonormal.1 i] using gaussianWeight_withDensity_map_inner s hs (e i)
    have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mp (hmap ▸ hsq), ?_⟩
    rw [← integral_map (f := fun y : ℝ ↦ y ^ 2) (by fun_prop) (by fun_prop), hmap]
    have hvar := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_of_integral_eq_zero (memLp_id_gaussianReal 2).aemeasurable
      integral_id_gaussianReal] at hvar
    simpa [v, Real.coe_toNNReal _ (by positivity : 0 ≤ s ^ 2 / (2 * Real.pi))] using hvar
  have hsum : (fun x : E ↦ ‖x‖ ^ 2) = fun x ↦ ∑ i, ⟪e i, x⟫ ^ 2 :=
    funext fun x ↦ (e.sum_sq_inner_right x).symm
  rw [hsum, integral_finsetSum _ fun i _ ↦ (hcoord i).1]
  simp only [fun i ↦ (hcoord i).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

end ProbabilityTheory
