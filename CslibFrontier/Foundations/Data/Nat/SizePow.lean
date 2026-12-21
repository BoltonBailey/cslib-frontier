/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Ring

/-!
# Polynomial powers of binary length are linear in the value

For every fixed degree `K`, `(n.size + 1) ^ K = O(n + 1)`. This follows directly from
`Cslib.PolynomiallyBounded.exists_le_mul_two_pow` and `Nat.two_pow_size_le`.

## Main results

* `Cslib.ForMathlib.Nat.size_pow_le_const_mul`: `∃ C, ∀ n, (n.size + 1) ^ K ≤ C * (n + 1)`.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- For every degree `K`, `(n.size + 1) ^ K = O(n + 1)`. -/
theorem size_pow_le_const_mul (K : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (n.size + 1) ^ K ≤ C * (n + 1) := by
  obtain ⟨C, hC⟩ := Cslib.PolynomiallyBounded.exists_le_mul_two_pow
    (p := fun k => (k + 1) ^ K) (by fun_prop)
  refine ⟨2 * C, fun n => (hC n.size).trans ?_⟩
  have hsz : 2 ^ n.size ≤ 2 * (n + 1) := (Nat.two_pow_size_le n).trans (by omega)
  calc C * 2 ^ n.size ≤ C * (2 * (n + 1)) := Nat.mul_le_mul_left C hsz
    _ = 2 * C * (n + 1) := by ring

end Cslib.ForMathlib.Nat
