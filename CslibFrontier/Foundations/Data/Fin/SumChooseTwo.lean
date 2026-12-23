/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Triangular-number sum over `Fin n`

Evaluates `∑ i : Fin n, i.val` as `Nat.choose n 2` via `Fin.sum_univ_eq_sum_range`,
`Finset.sum_range_id`, and `Nat.choose_two_right`, without importing `ℝ`.

## Main results

* `Cslib.ForMathlib.Fin.sum_val_eq_choose_two`: `(∑ i : Fin n, i.val) = Nat.choose n 2`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- The sum of the values of `Fin n` is `Nat.choose n 2`. -/
theorem sum_val_eq_choose_two (n : ℕ) : (∑ i : Fin n, i.val) = Nat.choose n 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k) n, Finset.sum_range_id, Nat.choose_two_right]

end Cslib.ForMathlib.Fin
