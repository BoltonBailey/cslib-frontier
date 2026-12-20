/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Identities for `Nat.choose · 2`

Small pure-`ℕ` identities for the binomial coefficient `n.choose 2` without importing `ℝ`.

## Main results

* `Cslib.ForMathlib.Nat.two_mul_choose_two_le`: `2 * n.choose 2 ≤ n ^ 2`.
* `Nat.choose_two_succ`: `(n + 1).choose 2 = n.choose 2 + n`.
-/

public section

namespace Nat

/-- Pascal's step identity for `n.choose 2`: `(n + 1).choose 2 = n.choose 2 + n`. -/
theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

end Nat

namespace Cslib.ForMathlib.Nat

/-- Twice the number of unordered pairs of distinct elements is at most the square
of the number of elements. -/
theorem two_mul_choose_two_le (n : ℕ) : 2 * n.choose 2 ≤ n ^ 2 := by
  rw [Nat.two_mul_choose_two, Nat.pow_succ, Nat.pow_one]
  exact Nat.mul_le_mul_left n (Nat.sub_le n 1)

end Cslib.ForMathlib.Nat
