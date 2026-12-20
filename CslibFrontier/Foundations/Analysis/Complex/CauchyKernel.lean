/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, complex analysis)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise estimates for the complex Cauchy kernel

Basic upper-half-plane estimates and real/imaginary decompositions of `(x - z)⁻¹` for real `x` and
complex `z`, shared by Stieltjes-transform developments in random matrix theory.

## Main results

* `Cslib.ForMathlib.Complex.ofReal_sub_ne_zero_of_im_pos`: `(x : ℂ) - z ≠ 0` when `0 < z.im`.
* `Cslib.ForMathlib.Complex.norm_inv_ofReal_sub_le`: `‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹` when `0 < z.im`.
* `Cslib.ForMathlib.Complex.im_inv_ofReal_sub`: imaginary part of `((x : ℂ) - z)⁻¹`.
* `Cslib.ForMathlib.Complex.re_inv_ofReal_sub`: real part of `((x : ℂ) - z)⁻¹`.
-/

public section

namespace Cslib.ForMathlib.Complex

/-- For `z` in the open upper half-plane and `x : ℝ`, `(x : ℂ) - z ≠ 0`. -/
theorem ofReal_sub_ne_zero_of_im_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    (x : ℂ) - z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

/-- Upper-half-plane pointwise bound `‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹` for real `x`. -/
theorem norm_inv_ofReal_sub_le {x : ℝ} {z : ℂ} (hz : 0 < z.im) :
    ‖((x : ℂ) - z)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ hz ?_
  have him : |((x : ℂ) - z).im| = z.im := by simp [abs_of_pos hz]
  exact him ▸ Complex.abs_im_le_norm ((x : ℂ) - z)

/-- Imaginary part of the Cauchy kernel `((x : ℂ) - z)⁻¹` for real `x`. -/
theorem im_inv_ofReal_sub (x : ℝ) (z : ℂ) :
    (((x : ℂ) - z)⁻¹).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_def, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg, div_eq_mul_inv]
  ring

/-- Real part of the Cauchy kernel `((x : ℂ) - z)⁻¹` for real `x`. -/
theorem re_inv_ofReal_sub (x : ℝ) (z : ℂ) :
    (((x : ℂ) - z)⁻¹).re = (x - z.re) / ((x - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_def, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_neg, mul_zero, sub_zero, div_eq_mul_inv]
  ring

end Cslib.ForMathlib.Complex
