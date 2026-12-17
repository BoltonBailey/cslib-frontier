/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Dyadic denominators absorb polynomial length factors

A polynomial factor `(n + L + 1) ^ deg` in a security parameter `n` and an unbounded length `L`
(such as a description length) over the dyadic denominator `2 ^ (n + L)` is bounded, uniformly in
`L`, by a polynomial factor in `n` alone over `2 ^ n`. Reductions use this to turn a query bound
that grows with the description length into an error term depending only on `n`. It sits in its own
module so that the few clients that need it do not widen the import fan-out of
`CslibFrontier.Crypto.Negligible.Dyadic`.

## Main results

* `Cslib.Crypto.exists_mul_pow_div_two_pow_add_le`:
  `C * (n + L + 1) ^ deg / 2 ^ (n + L) ≤ C * K * (n + 1) ^ deg / 2 ^ n` for one `K` depending only
  on `deg`.
-/

public section

namespace Cslib.Crypto

open scoped NNReal

/-- The exponential denominator `2 ^ (n + L)` absorbs polynomial `(n + L + 1) ^ deg` growth
uniformly in `L`: a single `K`, depending only on `deg`, bounds
`C * (n + L + 1) ^ deg / 2 ^ (n + L)` by `C * K * (n + 1) ^ deg / 2 ^ n` for all `C`, `n`, and
`L`. -/
theorem exists_mul_pow_div_two_pow_add_le (deg : ℕ) :
    ∃ K : ℕ, ∀ (C n L : ℕ),
      ((C * (n + L + 1) ^ deg : ℕ) : ℝ≥0) / 2 ^ (n + L) ≤
        ((C * K * (n + 1) ^ deg : ℕ) : ℝ≥0) / 2 ^ n := by
  obtain ⟨K, hK⟩ :=
    (show PolynomiallyBounded (fun L : ℕ => (L + 1) ^ deg) by fun_prop).exists_le_mul_two_pow
  refine ⟨K, fun C n L => ?_⟩
  have hnum : C * (n + L + 1) ^ deg * 2 ^ n ≤ C * K * (n + 1) ^ deg * (2 ^ n * 2 ^ L) := by
    have hprod : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (L + 1) ^ deg := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) deg
    have hL := hK L
    calc C * (n + L + 1) ^ deg * 2 ^ n
        ≤ C * ((n + 1) ^ deg * (K * 2 ^ L)) * 2 ^ n := by
          have hstep : (n + L + 1) ^ deg ≤ (n + 1) ^ deg * (K * 2 ^ L) :=
            hprod.trans (by gcongr)
          gcongr
      _ = C * K * (n + 1) ^ deg * (2 ^ n * 2 ^ L) := by ring
  rw [pow_add, div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast hnum

end Cslib.Crypto
