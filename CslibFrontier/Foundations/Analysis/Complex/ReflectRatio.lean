/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.PhragmenLindelof`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reflected shifted-norm ratio on vertical half-planes

Provides the reflected shifted-norm inequality `Cslib.ForMathlib.Complex.norm_add_reflect_le_ratio`
on the half-plane `a ≤ z.re` with `a ≤ b` and `0 < Q + a`, shared by
`CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity` and
`CslibFrontier.Foundations.NumberTheory.RiemannZetaConvexity`.
-/

public section

namespace Cslib.ForMathlib.Complex

/-- Reflected shifted-norm inequality on a vertical half-plane: for `a ≤ b`, `0 < Q + a`, and
`a ≤ z.re`, `‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ≤ ((Q + b) / (Q + a)) * ‖(Q : ℂ) + z‖`. -/
theorem norm_add_reflect_le_ratio {a b Q : ℝ} (hab : a ≤ b) (hQ : 0 < Q + a)
    {z : ℂ} (hza : a ≤ z.re) :
    ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ≤ ((Q + b) / (Q + a)) * ‖(Q : ℂ) + z‖ := by
  have hQb : 0 < Q + b := by linarith
  have hQz : 0 ≤ Q + z.re := by linarith
  have hM : 1 ≤ (Q + b) / (Q + a) := (one_le_div hQ).mpr (by linarith)
  have hsq : ‖(Q : ℂ) + (((a + b : ℝ) : ℂ) - z)‖ ^ 2 ≤
      (((Q + b) / (Q + a)) * ‖(Q : ℂ) + z‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.sub_re,
      Complex.add_im, Complex.ofReal_im, Complex.sub_im, zero_add, zero_sub]
    have hre_sq : (Q + (a + b - z.re)) ^ 2 ≤ ((Q + b) / (Q + a)) ^ 2 * (Q + z.re) ^ 2 := by
      rw [← mul_pow]
      exact sq_le_sq' (by linarith [le_mul_of_one_le_left hQz hM]) (by
        calc Q + (a + b - z.re) ≤ Q + b := by linarith
          _ = ((Q + b) / (Q + a)) * (Q + a) := by field_simp [hQ.ne']
          _ ≤ ((Q + b) / (Q + a)) * (Q + z.re) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have him_sq : (-z.im) * (-z.im) ≤ ((Q + b) / (Q + a)) ^ 2 * (z.im * z.im) := by
      rw [neg_mul_neg]
      exact le_mul_of_one_le_left (mul_self_nonneg _) (one_le_pow₀ hM)
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hQb.le hQ.le) (norm_nonneg _))

end Cslib.ForMathlib.Complex
