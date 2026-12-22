/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Bennett exponential inequalities

Convexity and monotonicity inequalities for `exp u - 1 - u` used by one-step Bennett/Bernstein
MGF bounds and centered-square (`ψ₂²`) sub-exponential MGF bounds.

## Main results

* `Cslib.ForMathlib.Real.exp_sub_one_sub_le_half_sq_of_nonpos`: for `u ≤ 0`,
  `exp u - 1 - u ≤ u ^ 2 / 2`.
* `Real.exp_sub_one_sub_le_mul_sq`: for `0 < b` and any `u ≤ b`,
  `exp u - 1 - u ≤ (u ^ 2 / b ^ 2) * (exp b - 1 - b)`.
-/

public section

open Set

namespace Cslib.ForMathlib.Real

/-- For every nonpositive real `u ≤ 0`, `exp u - 1 - u ≤ u ^ 2 / 2`. -/
theorem exp_sub_one_sub_le_half_sq_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 2 / 2 - (Real.exp t - 1 - t)) (x + 1 - Real.exp x) x :=
    (((hasDerivAt_pow 2 x).div_const 2).sub
      (((Real.hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x))).congr_deriv (by ring)
  have hant : Antitone fun x : ℝ => x ^ 2 / 2 - (Real.exp x - 1 - x) :=
    antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]
      linarith [Real.add_one_le_exp x]
  simpa using hant hu

end Cslib.ForMathlib.Real

namespace Real

private theorem sub_two_mul_exp_add_add_two_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (u - 2) * exp u + u + 2 := by
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => (y - 2) * exp y + y + 2) ((x - 1) * exp x + 1) x :=
    (((((hasDerivAt_id' x).sub_const 2).mul (hasDerivAt_exp x)).add
      (hasDerivAt_id' x)).add_const 2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun y : ℝ => (y - 2) * exp y + y + 2) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      fun x _ => by
        rw [(hd x).deriv]
        have h1 : (1 - x) * exp x ≤ 1 := by
          calc
            (1 - x) * exp x ≤ exp (-x) * exp x :=
              mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-x)]) (exp_pos x).le
            _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        linarith
  simpa using hmono (mem_Ici.mpr le_rfl : (0 : ℝ) ∈ Ici 0) hu hu

/-- **Scalar Bennett inequality**: since `u ↦ (exp u - 1 - u) / u²` is nondecreasing on `ℝ`, for
every `b > 0` and every `u ≤ b` (including `u ≤ 0`),
`exp u - 1 - u ≤ (u² / b²) * (exp b - 1 - b)`. -/
theorem exp_sub_one_sub_le_mul_sq {b u : ℝ} (hb : 0 < b) (hu : u ≤ b) :
    exp u - 1 - u ≤ (u ^ 2 / b ^ 2) * (exp b - 1 - b) := by
  rcases le_or_gt u 0 with hu0 | hu0
  · calc
      exp u - 1 - u ≤ u ^ 2 / 2 :=
        Cslib.ForMathlib.Real.exp_sub_one_sub_le_half_sq_of_nonpos hu0
      _ = (u ^ 2 / b ^ 2) * (b ^ 2 / 2) := by field_simp
      _ ≤ (u ^ 2 / b ^ 2) * (exp b - 1 - b) :=
        mul_le_mul_of_nonneg_left (by linarith [quadratic_le_exp_of_nonneg hb.le]) (by positivity)
  · have hd (x : ℝ) (hx : 0 < x) :
        HasDerivAt (fun t => (exp t - 1 - t) / t ^ 2) (((x - 2) * exp x + x + 2) / x ^ 3) x :=
      ((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id' x)).div
        (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx.ne')).congr_deriv (by
          dsimp only [Pi.sub_apply]
          field_simp [hx.ne']
          ring)
    have hle := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Ioi] at hx
        exact (hd x hx).deriv.symm ▸
          div_nonneg (sub_two_mul_exp_add_add_two_nonneg hx.le) (pow_nonneg hx.le 3))
      hu0 hb hu
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

end Real
