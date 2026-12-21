/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Probability.LogisticCentering
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# The logistic measure and quadratic truncation error

The standard logistic probability law has sigmoid distribution function. Its excess
beyond a symmetric cutoff has second moment at most four times the exponential upper
tail. This gives the truncation estimate used in [OpenAI2026HamiltonianPermanent, Section 10.3].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 10.2–10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Real Filter

namespace Cslib.Logistic

/-- The cumulative distribution function of a standard logistic variable. -/
@[expose] noncomputable def stieltjes : StieltjesFunction ℝ :=
  ⟨sigmoid, sigmoid_monotone, fun _ => continuous_sigmoid.continuousWithinAt⟩

/-- The standard logistic probability measure. -/
@[expose] noncomputable def measure : Measure ℝ := stieltjes.measure

instance : IsProbabilityMeasure measure :=
  stieltjes.isProbabilityMeasure tendsto_sigmoid_atBot tendsto_sigmoid_atTop

theorem measure_Ioi (t : ℝ) : measure (Ioi t) = ENNReal.ofReal (sigmoid (-t)) := by
  rw [measure, stieltjes.measure_Ioi tendsto_sigmoid_atTop]
  exact congrArg ENNReal.ofReal (sigmoid_neg t).symm

/-- The mean squared excess beyond a symmetric cutoff, in the nonnegative integral.
In particular the bound at zero supplies the second moment. -/
theorem lintegral_sq_excess_le (a : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((max 0 (|x| - a)) ^ 2) ∂measure ≤ ENNReal.ofReal (4 * exp (-a)) := by
  calc ∫⁻ x, ENNReal.ofReal ((max 0 (|x| - a)) ^ 2) ∂measure
      = ENNReal.ofReal 2 * ∫⁻ t in Ioi 0,
          measure {x | t < max 0 (|x| - a)} * ENNReal.ofReal t := by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
          lintegral_rpow_eq_lintegral_meas_lt_mul measure (f := fun x => max 0 (|x| - a))
            (.of_forall fun _ => le_max_left _ _) (by fun_prop) (p := 2) (by norm_num)
    _ ≤ ENNReal.ofReal 2 * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (2 * exp (-a)) * ENNReal.ofReal (t * exp (-t)) := by
        refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        refine (mul_le_mul' ((measure_mono fun x hx => ?_).trans
          (measure_lt_abs_le_logistic measure_Ioi (a + t))) le_rfl).trans_eq ?_
        · rcases lt_max_iff.1 (mem_ofPred.1 hx) with _ | _ <;>
            exact mem_ofPred.2 (by linarith [mem_Ioi.1 ht])
        · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            neg_add, exp_add]
          exact congrArg ENNReal.ofReal (by ring)
    _ = ENNReal.ofReal (4 * exp (-a)) := by
        rw [lintegral_const_mul _ (by fun_prop),
          ← ofReal_integral_eq_lintegral_ofReal
            (show IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi 0) volume by
              simpa using integrableOn_rpow_mul_exp_neg_rpow (s := 1) (p := 1) (by norm_num)
                (by norm_num))
            ((ae_restrict_mem measurableSet_Ioi).mono
              fun _ ht => mul_nonneg (mem_Ioi.1 ht).le (exp_pos _).le),
          show ∫ t : ℝ in Ioi 0, t * exp (-t) = 1 by
            simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
              integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num),
          ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_mul (by norm_num)]
        exact congrArg ENNReal.ofReal (by ring)

/-- A standard logistic variable has a finite second moment. -/
theorem memLp_id : MemLp (fun x : ℝ => x) 2 measure := by
  rw [memLp_two_iff_integrable_sq (by fun_prop),
    ← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun _ => sq_nonneg _)]
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 4))
    (by simpa using lintegral_sq_excess_le 0)

/-- The law of a standard logistic variable multiplied by `r`, including the point mass at
zero when `r = 0`. -/
@[expose] noncomputable def scaledMeasure (r : ℝ) : Measure ℝ := measure.map (fun x => r * x)

instance (r : ℝ) : IsProbabilityMeasure (scaledMeasure r) :=
  inferInstanceAs (IsProbabilityMeasure (measure.map _))

theorem scaledMeasure_real_Ioi {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (scaledMeasure r).real (Ioi t) = sigmoid (-(t / r)) := by
  rw [Measure.real, scaledMeasure, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    show (fun x : ℝ => r * x) ⁻¹' Ioi t = Ioi (t / r) from Set.ext fun _ => (div_lt_iff₀' hr).symm,
    measure_Ioi, ENNReal.toReal_ofReal (sigmoid_nonneg _)]

theorem memLp_scaled_id (r : ℝ) : MemLp (fun x : ℝ => x) 2 (scaledMeasure r) := by
  rw [scaledMeasure, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact memLp_id.const_mul r

/-- The standard logistic law is invariant under reflection about the origin. -/
theorem map_neg_measure : measure.map (fun x => -x) = measure := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    show (fun x : ℝ => -x) ⁻¹' Iic x = Ici (-x) from Set.ext fun _ => neg_le,
    measure, stieltjes.measure_Ici tendsto_sigmoid_atTop,
    stieltjes.measure_Iic tendsto_sigmoid_atBot,
    show Function.leftLim stieltjes (-x) = sigmoid (-x) from
      continuous_sigmoid.continuousWithinAt.leftLim_eq,
    sigmoid_neg, sub_sub_cancel, sub_zero]
  rfl

/-- The scaled logistic law is centered at every scale, including zero. -/
theorem integral_scaled_id (r : ℝ) : (∫ x, x ∂scaledMeasure r) = 0 := by
  have hs : ∫ x, x ∂measure = -(∫ x, x ∂measure) := by
    conv_lhs => rw [← map_neg_measure]
    rw [integral_map (by fun_prop) (by fun_prop), integral_neg]
  rw [scaledMeasure, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    show ∫ x, x ∂measure = 0 by linarith, mul_zero]

/-- The second moment of a standard logistic variable is strictly positive. -/
theorem integral_sq_pos : 0 < ∫ x, x ^ 2 ∂measure :=
  (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) memLp_id.integrable_sq).2 <|
    ((ENNReal.ofReal_pos.2 (sigmoid_pos (-0))).trans_eq (measure_Ioi 0).symm).trans_le
      (measure_mono fun _ (hx : 0 < _) => pow_ne_zero 2 hx.ne')

end Cslib.Logistic
