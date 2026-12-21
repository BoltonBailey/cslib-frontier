/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Lower bound on Chebyshev polynomials beyond `1`

For `μ ≥ 0` and every `n : ℕ`, the Chebyshev polynomial `T_n` of the first kind satisfies
`T_n(1 + μ) ≥ 1 + n² μ` (`Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`), since
its successive differences at `1 + μ` grow by at least `(2 k + 1) μ`.

## Main results

* `Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`:
  `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace Cslib.ForMathlib.Polynomial.Chebyshev

/-- **Growth of Chebyshev polynomials beyond `1`**: `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`. -/
theorem one_add_sq_mul_le_eval_T (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 + n ^ 2 * μ ≤ (T ℝ n).eval (1 + μ) := by
  set a : ℕ → ℝ := fun k => (T ℝ k).eval (1 + μ)
  have hrec (k : ℕ) : a (k + 2) = 2 * (1 + μ) * a (k + 1) - a k := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
      eval_ofNat, eval_X]
  -- the increments grow: `a (k + 1) - a k ≥ (2k + 1) μ`
  suffices h : ∀ k : ℕ, 1 + k ^ 2 * μ ≤ a k ∧ (2 * k + 1) * μ ≤ a (k + 1) - a k from (h n).1
  intro k
  induction k with
  | zero => simp [a]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have h₃ : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 * μ ≤ a (k + 1) := by cast_nlinarith
    refine ⟨h₃, ?_⟩
    have ha1 : 1 ≤ a (k + 1) := (le_add_of_nonneg_right (by positivity)).trans h₃
    have ha : μ ≤ μ * a (k + 1) := by nlinarith
    rw [hrec]
    cast_nlinarith

end Cslib.ForMathlib.Polynomial.Chebyshev
