/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Poisson
public import CslibFrontier.Foundations.Probability.Gaussian.Fourier
public import CslibFrontier.Foundations.Probability.Gaussian.Periodization

/-!
# Poisson summation for shifted lattice Gaussian mass

## Main results

* `ZLattice.gaussianMass_eq_tsum_dual`: the shifted Gaussian mass equals its convergent
  dual-lattice Fourier series, with width and covolume factors explicit.
* `ZLattice.gaussianMass_eq_tsum_dual_cos`: real-valued cosine Poisson summation for the shifted
  Gaussian mass at any center and positive width.
* `ZLattice.gaussianMass_zero_poisson_eq`: real-valued Poisson summation for the centered
  Gaussian mass at positive width.

## References

The Gaussian Fourier identity and Poisson formula appear immediately before and in
[Regev2009], Lemma 2.14, printed page 18 of the May 2, 2009 author version. This theorem
uses canonical volume, the covolume form of Poisson summation, positive width, and an
arbitrary center. It proves all convergence hypotheses and includes dimension zero.
Dimension-uniform mass comparisons, smoothing, sampling and the quantum reduction are
separate results.
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory Asymptotics Filter
open Cslib.ForMathlib.ProbabilityTheory (integrable_gaussianWeight fourier_gaussianWeight)
open Cslib.ForMathlib.ZLattice
  (summable_fourier_gaussianWeight tsum_eq_tsum_fourier_of_rpow_decay)
open scoped FourierTransform RealInnerProductSpace Topology

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Poisson summation for the Gaussian mass at any center and positive width. The negative
phase comes from evaluating the periodization at `-c`. -/
theorem gaussianMass_eq_tsum_dual (s : ℝ) (hs : 0 < s) (c : E) :
    (gaussianMass L s c : ℂ) = (s : ℂ) ^ finrank ℝ E / (covolume L : ℂ) *
      ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
        (gaussianWeight (1 / s) (w : E) : ℂ) * (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ) := by
  have := discreteTopology_dualSubmodule L
  let f : C(E, ℂ) := ⟨fun x ↦ (gaussianWeight s x : ℂ),
    Complex.continuous_ofReal.comp (continuous_gaussianWeight s)⟩
  have hd : f =O[cocompact E] (fun x ↦ ‖x‖ ^ (-((finrank ℤ L : ℝ) + 1))) := by
    simpa only [f, ContinuousMap.coe_mk, Asymptotics.isBigO_iff, Complex.norm_real] using
      isBigO_gaussianWeight_cocompact (E := E) s hs (-((finrank ℤ L : ℝ) + 1))
  have h := tsum_eq_tsum_fourier_of_rpow_decay L f (r := (finrank ℤ L : ℝ) + 1) (by linarith) hd
    (integrable_gaussianWeight s hs) (summable_fourier_gaussianWeight _ s hs) (-c)
  simp only [f, ContinuousMap.coe_mk, neg_add_eq_sub, inner_neg_left,
    fourier_gaussianWeight s hs, mul_assoc, tsum_mul_left] at h
  rw [gaussianMass, Complex.ofReal_tsum, h]
  ring

/-- Real-valued cosine Poisson summation for the shifted Gaussian mass at any center and
positive width. -/
theorem gaussianMass_eq_tsum_dual_cos (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass L s c = s ^ finrank ℝ E / covolume L *
      ∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
        gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪c, (w : E)⟫) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hsum :
      Summable (fun w : D ↦ (gaussianWeight (1 / s) (w : E) : ℂ) *
        (Real.fourierChar (-⟪c, (w : E)⟫) : ℂ)) := by
    apply summable_norm_iff.mp
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianWeight_pos _ _).le,
      Circle.norm_coe, mul_one, sub_zero] using
        summable_gaussianWeight D (1 / s) (one_div_pos.mpr hs) 0
  have h := congrArg Complex.re (gaussianMass_eq_tsum_dual L s hs c)
  rw [Complex.ofReal_re, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.re_ofReal_mul] at h
  rw [h, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
  congr 1
  refine tsum_congr fun w ↦ ?_
  rw [Complex.reCLM_apply, Real.fourierChar_apply, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, show 2 * Real.pi * -⟪c, (w : E)⟫ = -(2 * Real.pi * ⟪c, (w : E)⟫)
      by ring, Real.cos_neg]

/-- Real-valued Poisson summation for the centered Gaussian mass at positive width:
`ρ_s(L) = (s ^ n / covolume L) * ρ_{1 / s}(L*)`. -/
theorem gaussianMass_zero_poisson_eq (s : ℝ) (hs : 0 < s) :
    gaussianMass L s 0 = s ^ finrank ℝ E / covolume L volume *
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 := by
  simpa only [inner_zero_left, mul_zero, Real.cos_zero, mul_one, gaussianMass, sub_zero] using
    gaussianMass_eq_tsum_dual_cos L s hs 0

end ZLattice
