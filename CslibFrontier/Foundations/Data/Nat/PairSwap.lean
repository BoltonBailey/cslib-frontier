/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Exchanging the numbers `2 k` and `2 k + 1`

If the two directions of an edge, or the two children of a node, have the numbers `2 k` and
`2 k + 1`, then `pairSwap` takes each to the other. It flips the last binary digit.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- The other number of the pair `2 k`, `2 k + 1`. -/
@[expose] def pairSwap (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

@[simp] theorem pairSwap_pairSwap (n : ℕ) : pairSwap (pairSwap n) = n := by
  unfold pairSwap
  split_ifs <;> omega

theorem pairSwap_ne (n : ℕ) : pairSwap n ≠ n := by
  unfold pairSwap
  split_ifs <;> omega

theorem pairSwap_lt_two_mul {n m : ℕ} (h : n < 2 * m) : pairSwap n < 2 * m := by
  unfold pairSwap
  split_ifs <;> omega

end Cslib.ForMathlib.Nat
