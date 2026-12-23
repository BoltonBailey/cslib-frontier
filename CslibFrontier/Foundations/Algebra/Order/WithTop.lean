/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib general order lemma)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Ring.WithTop
import Mathlib.Algebra.Order.Group.Basic

/-!
# Finite elements and order on `WithTop`

Multiplying an element of `WithTop α` by a finite nonnegative element of `α` preserves order.
The zero-weight case remains valid when one of the compared values is `⊤`. An inequality
`t ≤ a + c` with `a` and `t` finite bounds `c` from below.

## Main results

* `Cslib.ForMathlib.WithTop.mul_le_mul_of_nonneg_coe_left`: multiply an inequality in `WithTop α`
  by a finite nonnegative element of `α` on the left.
* `Cslib.ForMathlib.WithTop.nonneg_of_coe_le_coe_add`: if `a ≤ b ≤ a + c` with `a` and `b` finite,
  then `c` is nonnegative.
* `Cslib.ForMathlib.WithTop.coe_le_coe_add_iff`: `t ≤ a + c` exactly when `t - a ≤ c`, for finite
  `a` and `t`.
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

/-- If `a ≤ b ≤ a + c` with `a` and `b` finite, then `c` is nonnegative. -/
theorem nonneg_of_coe_le_coe_add {α : Type*} [AddCommMonoid α] [PartialOrder α]
    [IsOrderedCancelAddMonoid α] {a b : α} {c : WithTop α} (h : (b : WithTop α) ≤ a + c)
    (hab : a ≤ b) : 0 ≤ c := by
  cases c with
  | top => exact le_top
  | coe c =>
    have h : b ≤ a + c := by exact_mod_cast h
    exact_mod_cast (le_add_iff_nonneg_right a).mp (hab.trans h)

/-- A finite summand moves to the other side of an inequality with a finite lower bound. -/
theorem coe_le_coe_add_iff {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α]
    {a t : α} {c : WithTop α} : (t : WithTop α) ≤ a + c ↔ ((t - a : α) : WithTop α) ≤ c := by
  cases c with
  | top => simp
  | coe c => exact_mod_cast sub_le_iff_le_add'.symm

end Cslib.ForMathlib.WithTop
