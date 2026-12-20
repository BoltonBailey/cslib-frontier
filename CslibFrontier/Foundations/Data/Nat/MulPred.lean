/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Nat/Init.lean`)

public import CslibFrontier.Init

/-!
# A per-level charge over a positive number of levels

A bound of the form `a + m * (h - 1)` charges `a` at the top level of a structure of height `h`
and `m` at each level below it. When `a ≤ m` and there is a top level, that is at most `m` per
level.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- A charge of at most `m` at one level and `m` at each of the other `h - 1` levels is at most
`m * h`. -/
theorem add_mul_pred_le {a m h : ℕ} (ha : a ≤ m) (hh : 0 < h) : a + m * (h - 1) ≤ m * h := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [Nat.succ_sub_one, Nat.mul_succ]
  omega

end Cslib.ForMathlib.Nat
