/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Poisson

/-!
# Gaussian lattice theta series and Poisson summation bridge

Complex-valued Gaussian theta sums `∑ x ∈ L, exp (-a ‖x‖²)` over discrete lattices `L ⊂ E`
and their Poisson summation identity against the inner-product dual lattice
`LinearMap.BilinForm.dualSubmodule (innerₗ E) L`, bridged directly from
`CslibFrontier.Foundations.Probability.Gaussian.Poisson`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.latticeTheta`: complex Gaussian theta series
  `∑' x : L, Complex.exp (-a * ‖(x : E)‖ ^ 2)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.summable_latticeGaussian`: absolute convergence
  of the Gaussian sum on any discrete lattice for `0 < a`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.latticeTheta_eq_gaussianMass`: identification
  with `ZLattice.gaussianMass L √(π / a) 0`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.latticeTheta_map_linearIsometryEquiv`: invariance
  of `latticeTheta` under linear isometries of the ambient space.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.latticeGaussian_poissonSummation`: Poisson
  summation identity for `latticeTheta` on any full-rank discrete lattice for `0 < a`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §2,
  pp. 82–84 (lattice Gaussian Poisson summation in arbitrary signature).
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`GaussianLattice.lean`, derived from
  `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0) and bridged
  to `ZLattice.gaussianMass_zero_poisson_eq`.
-/

public section

noncomputable section

open Module MeasureTheory
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable {E : Type*} [NormedAddCommGroup E]

/-- The complex-valued Gaussian theta series `∑' x : L, exp (-a * ‖x‖ ^ 2)` on a `ℤ`-submodule
`L ⊂ E`. -/
@[expose] def latticeTheta (L : Submodule ℤ E) (a : ℝ) : ℂ :=
  ∑' x : L, Complex.exp (-(a : ℂ) * (‖(x : E)‖ : ℂ) ^ 2)

/-- The Gaussian weights on a discrete lattice `L` are summable whenever `0 < a`. -/
theorem summable_latticeGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] {a : ℝ} (ha : 0 < a) :
    Summable (fun x : L ↦ Complex.exp (-(a : ℂ) * (‖(x : E)‖ : ℂ) ^ 2)) := by
  let s : ℝ := Real.sqrt (Real.pi / a)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hsq : s ^ 2 = Real.pi / a := Real.sq_sqrt (div_pos Real.pi_pos ha).le
  have hreal : Summable (fun x : L ↦ Real.exp (-a * ‖(x : E)‖ ^ 2)) := by
    convert ZLattice.summable_gaussianWeight L s hs 0 using 2 with x
    rw [ProbabilityTheory.gaussianWeight, sub_zero, hsq]
    congr 1
    field_simp [Real.pi_ne_zero]
  convert Complex.summable_ofReal.mpr hreal using 2 with x
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- For `0 < a`, `latticeTheta L a` equals the real Gaussian mass at width `√(π / a)`. -/
theorem latticeTheta_eq_gaussianMass
    (L : Submodule ℤ E) {a : ℝ} (ha : 0 < a) :
    latticeTheta L a = (ZLattice.gaussianMass L (Real.sqrt (Real.pi / a)) 0 : ℂ) := by
  unfold latticeTheta ZLattice.gaussianMass
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun x ↦ ?_
  rw [ProbabilityTheory.gaussianWeight, Complex.ofReal_exp, sub_zero,
    Real.sq_sqrt (div_pos Real.pi_pos ha).le]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- `latticeTheta` is invariant under linear isometry equivalences of the ambient space. -/
theorem latticeTheta_map_linearIsometryEquiv [NormedSpace ℝ E]
    (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] E) (a : ℝ) :
    latticeTheta (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) a =
      latticeTheta L a := by
  let eZ : E ≃ₗ[ℤ] E := e.toLinearEquiv.restrictScalars ℤ
  let eL : L ≃ₗ[ℤ] L.map eZ.toLinearMap :=
    Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective L
  rw [latticeTheta, latticeTheta, ← eL.toEquiv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hx : ((eL.toEquiv x : L.map eZ.toLinearMap) : E) = e x := rfl
  rw [hx, e.norm_map]

/-- Poisson summation for `latticeTheta` on any full-rank discrete lattice at `0 < a`:
`Θ_L(a) = (covolume L)⁻¹ * (π / a) ^ (dim E / 2) * Θ_{L*}(π² / a)`. -/
theorem latticeGaussian_poissonSummation [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {a : ℝ} (ha : 0 < a) :
    latticeTheta L a =
      (ZLattice.covolume L : ℂ)⁻¹ *
        (((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) *
          latticeTheta (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (Real.pi ^ 2 / a)) := by
  let s : ℝ := Real.sqrt (Real.pi / a)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hpi_a : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hdual_param : Real.sqrt (Real.pi / (Real.pi ^ 2 / a)) = 1 / s := by
    rw [show Real.pi / (Real.pi ^ 2 / a) = (Real.pi / a)⁻¹ by
      field_simp [Real.pi_ne_zero], Real.sqrt_inv, one_div]
  have hdim : (s ^ Module.finrank ℝ E : ℝ) = (Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [show s = (Real.pi / a) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast, ← Real.rpow_mul hpi_a.le]
    ring_nf
  have hpois := congrArg (Complex.ofReal) (ZLattice.gaussianMass_zero_poisson_eq L s hs)
  rw [← latticeTheta_eq_gaussianMass L ha,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, ← hdual_param,
    ← latticeTheta_eq_gaussianMass _ (div_pos (sq_pos_of_pos Real.pi_pos) ha)] at hpois
  have hpow : ((s : ℂ) ^ Module.finrank ℝ E) =
      ((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) := by
    calc
      ((s : ℂ) ^ Module.finrank ℝ E) = (((s ^ Module.finrank ℝ E : ℝ) : ℂ)) := by push_cast; rfl
      _ = (((Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by rw [hdim]
      _ = ((Real.pi / a : ℝ) : ℂ) ^ (Module.finrank ℝ E / 2 : ℂ) := by
        rw [Complex.ofReal_cpow hpi_a.le]
        congr 1
        push_cast
        rfl
      _ = ((Real.pi : ℂ) / a) ^ (Module.finrank ℝ E / 2 : ℂ) := by push_cast; rfl
  rw [hpois, hpow, div_eq_mul_inv]
  ring

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
