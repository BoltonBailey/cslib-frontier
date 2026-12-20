/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul

/-!
# Natural ceilings of quotients

## Main results

* `Nat.ceil_div_eq_ceilDiv`: real quotient ceilings equal natural ceiling division.
* `Nat.le_ceilDiv_mul`, `Nat.ceilDiv_mul_lt`: covering and overshoot bounds.
* `Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv`: `d * (m ⌈/⌉ (D * d)) ≤ 2 * (m ⌈/⌉ D)` when
  `d ≤ m ⌈/⌉ D`.

## References

Adapted from [Ceil.lean](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Util/Ceil.lean) at
`anthropics/formal-math@16a5ce41304fcdaea4e0be7c132e1c361dc26da5`.
-/

public section

namespace Nat

/-! ## The ceiling of a quotient of natural numbers -/

/-- `a ⌈/⌉ b ≤ k` says that `k` pieces of size `b` cover `a`. Mathlib's `ceilDiv_le_iff_le_mul` has
`b * k` on the right. -/
theorem ceilDiv_le_iff {a b k : ℕ} (hb : 0 < b) : a ⌈/⌉ b ≤ k ↔ a ≤ k * b := by
  rw [ceilDiv_le_iff_le_mul hb, Nat.mul_comm]

/-- `a ⌈/⌉ b` pieces of size `b` cover `a`. -/
theorem le_ceilDiv_mul {a b : ℕ} (hb : 0 < b) : a ≤ a ⌈/⌉ b * b :=
  (ceilDiv_le_iff hb).1 le_rfl

/-- `a ⌈/⌉ b` pieces of size `b` overshoot `a` by less than one piece. -/
theorem ceilDiv_mul_lt {a b : ℕ} (hb : 0 < b) : a ⌈/⌉ b * b < a + b := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self (a + b - 1) b)
    (Nat.sub_lt (Nat.add_pos_right a hb) Nat.one_pos)

/-- The ceiling of the real quotient of two natural numbers, in natural numbers. -/
theorem ceil_div_eq_ceilDiv (a : ℕ) {b : ℕ} (hb : 0 < b) : ⌈(a : ℝ) / (b : ℝ)⌉₊ = a ⌈/⌉ b := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.2 hb), ceilDiv_le_iff hb, ← Nat.cast_mul, Nat.cast_le]

/-- Coarsening a ceiling quotient by factor `d ≤ m ⌈/⌉ D` at most doubles the bound after
multiplying by `d`. -/
theorem mul_ceilDiv_mul_le_two_mul_ceilDiv {m D d : ℕ} (hD : 0 < D) (hd : 0 < d)
    (hfactor : d ≤ m ⌈/⌉ D) :
    d * (m ⌈/⌉ (D * d)) ≤ 2 * (m ⌈/⌉ D) := by
  rw [← Nat.ceilDiv_ceilDiv hD hd, Nat.mul_comm, Nat.two_mul]
  exact Nat.le_of_lt ((Nat.ceilDiv_mul_lt hd).trans_le (Nat.add_le_add_left hfactor _))

end Nat
