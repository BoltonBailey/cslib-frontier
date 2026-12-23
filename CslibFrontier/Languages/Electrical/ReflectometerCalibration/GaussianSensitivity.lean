/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.ReflectometerCalibration.Sensitivity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import CslibFrontier.Foundations.Probability.Gaussian.PlanarTail

/-!
# OSL calibration with Gaussian errors in the standards' definitions

The definitions `x + ε` of the three standards of a one-port OSL calibration often come from a
characterization of the standards that is itself noisy. By `correct_oslSolve_sub` the corrected
value of a load `z` is then off by `oslErrNum x ε z / oslErrDen x ε z`, whose first-order part is
the linear combination `∑ εᵢ ℓᵢ(z)` of the errors. If the errors are independent centered Gaussian
vectors of the plane (not necessarily circular) whose projections onto unit vectors have variance
at most `Λᵢ`, that part is a single planar Gaussian, whose tail
`exp (-t² / (2 ∑ |ℓᵢ(z)|² Λᵢ))` adds the errors in quadrature
(`Cslib.ForMathlib.ProbabilityTheory.measure_lt_norm_sum_mul_le`). The remaining second-order terms
are bounded, not dropped, on the event that every `|εᵢ| ≤ rᵢ`
(`measure_lt_norm_correct_oslSolve_sub_le`). Independence and the variances are declared inputs.

The bounded event is that the solve is nonsingular (`oslDenom ≠ 0`) **and** the error exceeds the
bound. The determinant condition belongs to the event and is not proved: with a zero error box,
for instance, the solve is always singular, the corrected value is a value of totalized division,
and its error can be large with probability one. The determinant is computed from the readings and
the definitions, so a user can check it.

## Main results

* `Cslib.Electrical.Reflectometer.measure_lt_norm_correct_oslSolve_sub_le`: the probability that
  the solve is nonsingular and the corrected value is off by more than a computable bound.

The statement and its proof do not follow a source.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open Cslib.ForMathlib.ProbabilityTheory
  (measure_lt_norm_le_of_variance_inner_le measure_lt_norm_sum_mul_le)

namespace Cslib.Electrical.Reflectometer

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **OSL with Gaussian definition errors.** Three pairwise distinct standards `x` are defined as
`x + ε` with independent centered Gaussian errors `εᵢ`, every projection of `εᵢ` onto a unit vector
having variance at most `Λᵢ`, and a load `z` is read through the box `e` and corrected with the
OSL solve. For any `t ≥ 0` and `rᵢ ≥ 0` with `∑ rᵢ |κᵢ(z)| < 1`, the probability that **both** the
solve is nonsingular (`oslDenom ≠ 0`) and the corrected value is off by more than
`(t + ∑ r (i+1) r (i+2) |κᵢ(z)|) / (1 - ∑ rᵢ |κᵢ(z)|)` is at most
`exp (-t² / (2 ∑ |ℓᵢ(z)|² Λᵢ)) + ∑ exp (-rᵢ² / (2 Λᵢ))`. Nothing is claimed about the error when the
solve is singular. -/
theorem measure_lt_norm_correct_oslSolve_sub_le {e : OnePortError ℂ} {x : Fin 3 → ℂ}
    (hx : x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 2 ≠ x 0) (hS : ∀ i, 1 - e.S * x i ≠ 0) {z : ℂ}
    (hz : 1 - e.S * z ≠ 0) {ε : Fin 3 → Ω → ℂ} (hind : iIndepFun ε P)
    (hε : ∀ i, HasGaussianLaw (ε i) P) (hmean : ∀ i, P[ε i] = 0) {Λ r : Fin 3 → ℝ}
    (hΛ : ∀ i (u : ℂ), ‖u‖ = 1 → Var[fun ω => ⟪u, ε i ω⟫; P] ≤ Λ i) (hr : ∀ i, 0 ≤ r i)
    (h1 : ∑ i, r i * ‖nodeFactor x z i‖ < 1) {t : ℝ} (ht : 0 ≤ t) :
    P {ω | oslDenom (fun i => x i + ε i ω) (fun i => e.measure (x i)) ≠ 0 ∧
        (t + ∑ i, r (i + 1) * r (i + 2) * ‖nodeFactor x z i‖) /
            (1 - ∑ i, r i * ‖nodeFactor x z i‖) <
          ‖(oslSolve (fun i => x i + ε i ω) fun i => e.measure (x i)).correct (e.measure z) - z‖} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * ∑ i, ‖lagrangeFactor x z i‖ ^ 2 * Λ i))) +
        ∑ i, ENNReal.ofReal (Real.exp (-r i ^ 2 / (2 * Λ i))) := by
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_lt_norm_sum_mul_le hind hε hmean hΛ (lagrangeFactor x z) ht)
    ((measure_iUnion_fintype_le P fun i => {ω | r i < ‖ε i ω‖}).trans (Finset.sum_le_sum fun i _ =>
      measure_lt_norm_le_of_variance_inner_le (hε i) (hmean i) (hΛ i) (hr i)))))
  by_contra hno
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hno
  have he : (fun i => x i + ε i ω) - x = fun i => ε i ω := funext fun i => add_sub_cancel_left _ _
  obtain ⟨hQ, hb⟩ := norm_oslErr_le_of_linear hno.2 h1
    ((congrArg norm (Finset.sum_congr rfl fun i _ => mul_comm _ _)).trans_le hno.1)
  have h := correct_oslSolve_sub (c' := fun i => x i + ε i ω) hx hS hz hω.1 (by rwa [he])
  rw [he] at h
  exact absurd (h ▸ hω.2) hb.not_gt

/-- Synthetic values, not taken from a measurement: ideal short, open and load, defined with
errors of projected variance at most `10⁻⁶`, and a load `1/2` read through any box. The probability
that the solve is nonsingular and the corrected value is off by more than `0.0041` is at most
`exp (-11) + 3 exp (-25/2)`, while the worst-case bound over `|εᵢ| ≤ 0.005` (`norm_oslErr_le`) is
above `0.006`. -/
private example {e : OnePortError ℂ} (hS : ∀ i, 1 - e.S * ![(-1 : ℂ), 1, 0] i ≠ 0)
    (hz : 1 - e.S * (1 / 2) ≠ 0) {ε : Fin 3 → Ω → ℂ} (hind : iIndepFun ε P)
    (hε : ∀ i, HasGaussianLaw (ε i) P) (hmean : ∀ i, P[ε i] = 0)
    (hΛ : ∀ i (u : ℂ), ‖u‖ = 1 → Var[fun ω => ⟪u, ε i ω⟫; P] ≤ 1 / 10 ^ 6) :
    P {ω | oslDenom (fun i => ![(-1 : ℂ), 1, 0] i + ε i ω)
          (fun i => e.measure (![(-1 : ℂ), 1, 0] i)) ≠ 0 ∧
        (0.0041 : ℝ) < ‖(oslSolve (fun i => ![(-1 : ℂ), 1, 0] i + ε i ω)
          fun i => e.measure (![(-1 : ℂ), 1, 0] i)).correct (e.measure (1 / 2)) - 1 / 2‖} ≤
      ENNReal.ofReal (Real.exp (-11)) + 3 * ENNReal.ofReal (Real.exp (-(25 / 2))) := by
  have hκ (i : Fin 3) : ‖nodeFactor ![(-1 : ℂ), 1, 0] (1 / 2) i‖ = ![3 / 4, 1 / 4, 1 / 2] i := by
    fin_cases i <;> norm_num [nodeFactor]
  have hl (i : Fin 3) :
      ‖lagrangeFactor ![(-1 : ℂ), 1, 0] (1 / 2) i‖ = ![1 / 8, 3 / 8, 3 / 4] i := by
    fin_cases i <;> norm_num [lagrangeFactor]
  have h := measure_lt_norm_correct_oslSolve_sub_le (x := ![(-1 : ℂ), 1, 0]) (z := 1 / 2)
    (by norm_num) hS hz hind hε hmean hΛ (r := fun _ => 0.005) (fun _ => by norm_num)
    (by simp only [hκ, Fin.sum_univ_three]; norm_num) (t := 0.004) (by norm_num)
  simp only [hκ, hl, Fin.sum_univ_three] at h
  refine (measure_mono ?_).trans (h.trans ?_)
  · rintro ω ⟨h0, h1⟩
    exact ⟨h0, lt_of_le_of_lt (by norm_num) h1⟩
  · rw [show ∀ a : ENNReal, 3 * a = a + a + a from fun a => by ring]
    gcongr <;> norm_num

end Cslib.Electrical.Reflectometer
