/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib general order lemma)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Ring.WithTop

/-!
# Finite nonnegative weights on `WithTop`

Multiplying an element of `WithTop α` by a finite nonnegative element of `α` preserves order.
The zero-weight case remains valid when one of the compared values is `⊤`.

## Main results

* `Cslib.ForMathlib.WithTop.mul_le_mul_of_nonneg_coe_left`: multiply an inequality in `WithTop α`
  by a finite nonnegative element of `α` on the left.
-/

public section

namespace Cslib.ForMathlib.WithTop

/-- A finite nonnegative left multiplier preserves order on `WithTop α`. -/
theorem mul_le_mul_of_nonneg_coe_left {α : Type*} [DecidableEq α] [MulZeroClass α]
    [PartialOrder α] [PosMulStrictMono α] {a : α} (ha : 0 ≤ a)
    {b c : WithTop α} (h : b ≤ c) : (a : WithTop α) * b ≤ (a : WithTop α) * c := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  · exact (WithTop.mul_right_strictMono (WithTop.coe_pos.mpr ha)
      WithTop.coe_ne_top).monotone h

end Cslib.ForMathlib.WithTop
