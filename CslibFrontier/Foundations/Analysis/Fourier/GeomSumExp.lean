/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Lower bounds for geometric sums of roots of unity

A geometric sum `∑_{b < B} e^{2πitb}` whose total phase `2π B |t|` stays below `3π/2` does not
cancel much: its modulus is at least `2B / (3π)` (`Cslib.ForMathlib.Complex.le_norm_geom_sum_exp`).
This is the amplitude estimate behind approximate quantum period finding and phase estimation.

## Main results

* `Cslib.ForMathlib.Complex.le_norm_geom_sum_exp`: the lower bound `2B / (3π)`.
-/

public section

namespace Cslib.ForMathlib.Complex

open _root_.Complex Real Finset

/-- A Jordan-type bound: `sin x ≥ 2x / (3π)` on `[0, 3π/4]`. -/
private theorem two_div_three_pi_mul_le_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3 * π / 4) :
    2 / (3 * π) * x ≤ Real.sin x := by
  rcases le_total x (π / 2) with h | h
  · have := Real.mul_le_sin hx h
    have hc : 2 / (3 * π) ≤ 2 / π :=
      div_le_div_of_nonneg_left (by norm_num) Real.pi_pos (by linarith [Real.pi_pos])
    nlinarith [mul_le_mul_of_nonneg_right hc hx]
  · have h1 := Real.mul_le_sin (x := π - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h1
    have hpi := Real.pi_pos
    have : 2 / (3 * π) * x ≤ 2 / π * (π - x) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpi]
      nlinarith
    linarith

/-- `‖e^{2πis} - 1‖ = 2 |sin(π |s|)|`. -/
private theorem norm_exp_two_pi_mul_sub_one (s : ℝ) :
    ‖Complex.exp (2 * π * I * s) - 1‖ = 2 * |Real.sin (π * |s|)| := by
  rw [show 2 * π * I * (s : ℂ) = I * ((2 * π * s : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two,
    show 2 * π * s / 2 = π * s by ring]
  rcases abs_cases s with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
  · rw [h, mul_neg, Real.sin_neg, abs_neg]

/-- A geometric sum of `B` unit roots whose total phase `2π B |t|` is at most `3π/2` has modulus
at least `2B/(3π)`. -/
theorem le_norm_geom_sum_exp (B : ℕ) (t : ℝ) (ht : B * |t| ≤ 3 / 4) :
    2 / (3 * π) * B ≤ ‖∑ b ∈ range B, Complex.exp (2 * π * I * t) ^ b‖ := by
  have hpi := Real.pi_pos
  have h3 : 2 / (3 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow, sum_const, card_range,
      nsmul_eq_mul, mul_one, Complex.norm_natCast]
    nlinarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)]
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have htpos : 0 < |t| := abs_pos.mpr ht0
  -- `0 < π |t| < π`, so the denominator `2 |sin(π |t|)|` is positive and at most `2π |t|`
  have hden : 0 < Real.sin (π * |t|) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hz1 : Complex.exp (2 * π * I * t) ≠ 1 := fun h => by
    have := norm_exp_two_pi_mul_sub_one t
    rw [h, sub_self, norm_zero, abs_of_pos hden] at this
    linarith
  have hzB : Complex.exp (2 * π * I * t) ^ B = Complex.exp (2 * π * I * ((B * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  -- the numerator: `x = π B |t| ∈ [0, 3π/4]`, so `sin x ≥ 2x / (3π)`
  have hnum : 2 / (3 * π) * (π * (B * |t|)) ≤ |Real.sin (π * |B * t|)| := by
    rw [abs_mul, Nat.abs_cast]
    exact (two_div_three_pi_mul_le_sin (by positivity) (by nlinarith)).trans (le_abs_self _)
  rw [geom_sum_eq hz1, norm_div, hzB, norm_exp_two_pi_mul_sub_one, norm_exp_two_pi_mul_sub_one,
    abs_of_pos hden, le_div_iff₀ (by positivity)]
  calc 2 / (3 * π) * B * (2 * Real.sin (π * |t|))
      ≤ 2 / (3 * π) * B * (2 * (π * |t|)) := by
        gcongr
        exact Real.sin_le (by positivity)
    _ = 2 * (2 / (3 * π) * (π * (B * |t|))) := by ring
    _ ≤ 2 * |Real.sin (π * |B * t|)| := by gcongr

end Cslib.ForMathlib.Complex
