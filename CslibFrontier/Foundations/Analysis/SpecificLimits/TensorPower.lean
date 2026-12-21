/-
Copyright (c) 2026 OpenAI, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecificLimits/Normed.lean`)

public import CslibFrontier.Init
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow

/-!
# The tensor-power trick

If `x ^ N ≤ C (N + 1) ^ a B ^ N` for every `N`, then `x ≤ B`: a factor polynomial in `N` is lost
under `N`-th roots. Bounds on ranks and spectral points of tensors are proved this way, by
applying a bound with a polynomial loss to every tensor power.

## Main results

* `Cslib.le_of_forall_pow_le_poly_mul_pow`: the real form, with a polynomial factor.
* `Cslib.le_of_forall_pow_le_mul_pow`: the `ℝ≥0` form, with a constant factor.
-/

public section

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

open scoped NNReal

namespace Cslib

/-- **The tensor-power trick.** If `x ^ N ≤ C (N + 1) ^ a B ^ N` for every `N`, then `x ≤ B`. -/
theorem le_of_forall_pow_le_poly_mul_pow {x B C : ℝ} (a : ℕ)
    (h : ∀ N : ℕ, x ^ N ≤ C * ((N : ℝ) + 1) ^ a * B ^ N) : x ≤ B := by
  rcases le_or_gt B 0 with hB | hB
  · have h0 := h 0
    have h1 := h 1
    simp only [pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two,
      one_pow, mul_one] at h0 h1
    have h2 : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul h0 h2 zero_le_one (by linarith)]
  by_contra! hlt
  obtain ⟨N, hN⟩ := (eventually_mul_add_one_pow_lt_pow C a ((one_lt_div hB).2 hlt)).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hB N)] at hN
  exact (h N).not_gt hN

/-- **The tensor-power trick** in `ℝ≥0` with a constant factor: if `x ^ r ≤ C y ^ r` for every
`r`, then `x ≤ y`. -/
theorem le_of_forall_pow_le_mul_pow {x y C : ℝ≥0} (h : ∀ r : ℕ, x ^ r ≤ C * y ^ r) : x ≤ y :=
  NNReal.coe_le_coe.1 <| le_of_forall_pow_le_poly_mul_pow (C := C) 0 fun N => by
    simpa using NNReal.coe_le_coe.2 (h N)

end Cslib
