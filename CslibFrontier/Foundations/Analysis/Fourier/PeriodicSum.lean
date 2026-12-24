/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# The sum of the translates of an integrable function

The translates of an integrable function on the line by the multiples of a period `P` add up, at
almost every point, to a periodic function. This file integrates that function over one period and
finds its Fourier coefficients. Mathlib has the same facts for continuous functions with decay, as
steps of the Poisson summation formula. For a lattice in any dimension,
`Cslib.ForMathlib.ZLattice.integral_fourierChar_tsum_translate` gives the Fourier integral over a
fundamental domain.

## Main results

* `Cslib.ForMathlib.PeriodicSum.integrableOn_tsum`: the sum is integrable over one period.
* `Cslib.ForMathlib.PeriodicSum.setIntegral_tsum`: its integral over one period is the integral over
  the line.
* `Cslib.ForMathlib.PeriodicSum.fourierCoeff_lift`: its Fourier coefficients are samples of the
  Fourier transform.

## References

This is an original assembly of Mathlib's API.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace Cslib.ForMathlib.PeriodicSum

variable {X : ℝ → ℂ} {P : ℝ}

/-- The sum of the translates is periodic. -/
theorem periodic_tsum (X : ℝ → ℂ) (P : ℝ) :
    Function.Periodic (fun f => ∑' m : ℤ, X (f + m * P)) P := by
  intro f
  beta_reduce
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun m : ℤ => X (f + m * P)]
  refine tsum_congr fun m => congrArg X ?_
  rw [Equiv.coe_addRight]
  push_cast
  ring

private theorem integrable_translate (hX : Integrable X) (a P : ℝ) (m : ℤ) :
    Integrable (fun f => X (f + m * P)) (volume.restrict (Ioc a (a + P))) :=
  ((measurePreserving_add_right volume (m * P)).integrable_comp_of_integrable hX).restrict

/-- The integrals of the norm over the periods add up. -/
private theorem hasSum_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hP : 0 < P) (hF : Integrable F) (a : ℝ) :
    HasSum (fun m : ℤ => ∫ f in Ioc a (a + P), F (f + m * P)) (∫ f, F f) := by
  have h := hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
    (Set.pairwise_disjoint_Ioc_add_zsmul a P)
    (hF.integrableOn (s := ⋃ n : ℤ, Ioc (a + n • P) (a + (n + 1) • P)))
  rw [iUnion_Ioc_add_zsmul hP, setIntegral_univ] at h
  refine h.congr_fun fun m => ?_
  rw [← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_right (fun f => F f),
    intervalIntegral.integral_of_le (by linarith)]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]
  congr 3
  ring

/-- The sum of the translates is integrable over one period. -/
theorem integrableOn_tsum (hP : 0 < P) (hX : Integrable X) (a : ℝ) :
    IntegrableOn (fun f => ∑' m : ℤ, X (f + m * P)) (Ioc a (a + P)) := by
  have int := integrable_translate hX a P
  have fin : ∫⁻ f in Ioc a (a + P), ∑' m : ℤ, ‖X (f + m * P)‖ₑ < ⊤ := by
    rw [lintegral_tsum fun m => (int m).1.eNorm]
    simp only [← ofReal_integral_norm_eq_lintegral_eNorm (int _)]
    exact (hasSum_translate hP hX.norm a).summable.tsum_ofReal_lt_top
  have sum : ∀ᵐ f ∂volume.restrict (Ioc a (a + P)), Summable fun m : ℤ => X (f + m * P) := by
    filter_upwards [ae_lt_top' (.tsum fun m => (int m).1.eNorm) fin.ne] with f hf
    exact .of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hf.ne))
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun (s : Finset ℤ) f => ∑ m ∈ s, X (f + m * P))
    (fun s => (integrable_finsetSum s fun m _ => int m).1) ?_, lt_of_le_of_lt ?_ fin⟩
  · filter_upwards [sum] with f hf using hf.hasSum
  · exact lintegral_mono fun f => eNorm_tsum_le_tsum_eNorm

/-- The integral of the sum of the translates over one period is the integral over the line. -/
theorem setIntegral_tsum (hP : 0 < P) (hX : Integrable X) (a : ℝ) :
    ∫ f in Ioc a (a + P), ∑' m : ℤ, X (f + m * P) = ∫ f, X f := by
  rw [← integral_tsum_of_summable_integral_norm (integrable_translate hX a P)
    (hasSum_translate hP hX.norm a).summable]
  exact (hasSum_translate hP hX a).tsum_eq

/-- The Fourier coefficients of the sum of the translates are samples of the Fourier transform. -/
theorem fourierCoeff_lift [hP : Fact (0 < P)] (hX : Integrable X) (n : ℤ) :
    AddCircle.fourierCoeff (periodic_tsum X P).lift n = P⁻¹ * 𝓕 X (n / P) := by
  have hP' := hP.out.ne'
  have int : Integrable fun f : ℝ => (𝐞 (-(f * (n / P))) : ℂ) * X f :=
    (Real.fourierIntegral_convergent_iff (n / P)).2 hX |>.congr
      (ae_of_all _ fun f => by simp [Circle.smul_def, mul_comm])
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ n 0, zero_add,
    intervalIntegral.integral_of_le hP.out.le, one_div, Complex.real_smul, Complex.ofReal_inv,
    Real.fourier_real_eq]
  simp only [Circle.smul_def, smul_eq_mul]
  rw [← setIntegral_tsum hP.out int 0, zero_add]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  beta_reduce
  rw [Function.Periodic.lift_coe, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  congr 1
  rw [AddCircle.fourier_coe_apply, Real.fourierChar_apply, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m * n, ?_⟩
  push_cast
  field_simp
  ring

end Cslib.ForMathlib.PeriodicSum
