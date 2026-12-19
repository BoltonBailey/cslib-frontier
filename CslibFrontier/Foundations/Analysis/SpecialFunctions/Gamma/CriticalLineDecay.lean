/-
Copyright (c) 2026 PrimeNumberTheoremAnd contributors, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PrimeNumberTheoremAnd contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Critical-line Gamma decay

Exact squared modulus of `Complex.Gamma` on the critical line `Re s = 1 / 2` together with its
exponential decay bound in the imaginary part `τ`.

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_sq`:
  `‖Complex.Gamma (1 / 2 + τ * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * τ)` ([DLMF], §5.4.4).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_vertical_norm_le_exp`:
  `‖Complex.Gamma (1 / 2 + τ * I)‖ ≤ Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |τ| / 2))`.

## References

* [DLMF], §5.4(i), Eq. 5.4.4 (`|Γ(1/2 + iy)|² = π / cosh(π y)`) and §5.5(ii), Eq. 5.5.3
  (Euler reflection formula).
* Ported and adapted from `CriticalLineDecay.lean` (`Gamma` submodule) in
  [`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9)
  (Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).
-/

public section

namespace Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma

open Complex Real

private lemma sin_pi_half_add_mul_I (τ : ℝ) :
    Complex.sin (Real.pi * (1 / 2 + (τ : ℂ) * I)) = (Real.cosh (Real.pi * τ) : ℂ) := by
  have harg : (Real.pi : ℂ) * (1 / 2 + (τ : ℂ) * I) =
      (Real.pi / 2 : ℂ) + ((Real.pi * τ : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg]
  simp [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
    Complex.sin_mul_I, Complex.ofReal_cosh]

/-- Exact critical-line identity: `‖Γ(1 / 2 + iτ)‖² = π / cosh(πτ)` ([DLMF], §5.4.4). -/
theorem half_vertical_norm_sq (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * τ) := by
  let z : ℂ := 1 / 2 + (τ : ℂ) * I
  have hconj : (starRingEnd ℂ) z = 1 - z := by
    apply Complex.ext
    · simp [z]; norm_num
    · simp [z]
  have hleft : Complex.Gamma z * Complex.Gamma (1 - z) = ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcomplex :
      ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ) = ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) := by
    calc
      ((‖Complex.Gamma z‖ ^ 2 : ℝ) : ℂ)
          = Complex.Gamma z * Complex.Gamma (1 - z) := hleft.symm
      _ = (Real.pi : ℂ) / Complex.sin (Real.pi * z) := Complex.Gamma_mul_Gamma_one_sub z
      _ = ((Real.pi / Real.cosh (Real.pi * τ) : ℝ) : ℂ) := by
        rw [show z = 1 / 2 + (τ : ℂ) * I from rfl, sin_pi_half_add_mul_I]
        simp [Complex.ofReal_div]
  exact Complex.ofReal_injective hcomplex

/-- Critical-line Gamma decay: `‖Γ(1 / 2 + iτ)‖ ≤ √(2π) exp(-π|τ| / 2)`. -/
theorem half_vertical_norm_le_exp (τ : ℝ) :
    ‖Complex.Gamma (1 / 2 + (τ : ℂ) * I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |τ| / 2)) := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hrhs_sq :
      (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |τ| / 2))) ^ 2 =
        2 * Real.pi * Real.exp (-(Real.pi * |τ|)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    ring_nf
  have hcosh_lower : Real.exp (Real.pi * |τ|) / 2 ≤ Real.cosh (Real.pi * τ) := by
    have h1 : Real.exp (|Real.pi * τ|) / 2 ≤ Real.cosh (Real.pi * τ) := by
      rw [← Real.cosh_abs, Real.cosh_eq]
      linarith [Real.exp_pos (-|Real.pi * τ|)]
    simpa [abs_mul, abs_of_pos Real.pi_pos] using h1
  have hinv : (Real.cosh (Real.pi * τ))⁻¹ ≤ (Real.exp (Real.pi * |τ|) / 2)⁻¹ :=
    inv_anti₀ (by positivity) hcosh_lower
  rw [hrhs_sq, half_vertical_norm_sq, div_eq_mul_inv]
  calc
    Real.pi * (Real.cosh (Real.pi * τ))⁻¹
        ≤ Real.pi * (Real.exp (Real.pi * |τ|) / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv Real.pi_pos.le
    _ = 2 * Real.pi * Real.exp (-(Real.pi * |τ|)) := by
          rw [div_eq_mul_inv, mul_inv_rev, inv_inv, ← Real.exp_neg]
          ring

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
