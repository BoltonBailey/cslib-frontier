/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Defs

/-!
# Distinctness of cyclic neighbors in `ZMod m`

Elementary inequalities showing that in `ZMod m`, an element `x` differs from its cyclic successor
`x + 1` and predecessor `x - 1` whenever `2 ≤ m`, and that `x + 1 ≠ x - 1` whenever `3 ≤ m`.

## Main results

* `Cslib.ForMathlib.ZMod.add_one_ne_self`: `x + 1 ≠ x` in `ZMod m` for `2 ≤ m`.
* `Cslib.ForMathlib.ZMod.sub_one_ne_self`: `x - 1 ≠ x` in `ZMod m` for `2 ≤ m`.
* `Cslib.ForMathlib.ZMod.add_one_ne_sub_one`: `x + 1 ≠ x - 1` in `ZMod m` for `3 ≤ m`.
-/

public section

namespace Cslib.ForMathlib.ZMod

/-- In `ZMod m` with `2 ≤ m`, adding `1` moves every element. -/
theorem add_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x + 1 ≠ x :=
  match m, hm, x with
  | n + 2, _, x => fun h => by
    have h1 : (1 : ZMod (n + 2)) = 0 := add_left_cancel (a := x) (h.trans (add_zero x).symm)
    have hv : 1 % (n + 2) = 0 := congrArg Fin.val h1
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos n))] at hv
    exact Nat.one_ne_zero hv

/-- In `ZMod m` with `2 ≤ m`, subtracting `1` moves every element. -/
theorem sub_one_ne_self {m : ℕ} (hm : 2 ≤ m) (x : ZMod m) : x - 1 ≠ x := fun h =>
  add_one_ne_self hm (x - 1) (by rw [sub_add_cancel, h])

/-- In `ZMod m` with `3 ≤ m`, the cyclic successor `x + 1` differs from the predecessor `x - 1`. -/
theorem add_one_ne_sub_one {m : ℕ} (hm : 3 ≤ m) (x : ZMod m) : x + 1 ≠ x - 1 :=
  match m, hm, x with
  | n + 3, _, x => fun h => by
    have h2 : ((2 : ℕ) : ZMod (n + 3)) = 0 := by
      have := congrArg (· - (x - 1)) h
      rwa [sub_self, sub_sub_eq_add_sub, add_assoc, add_sub_cancel_left, one_add_one_eq_two,
        ← Nat.cast_ofNat] at this
    have hv : 2 % (n + 3) = 0 := congrArg Fin.val h2
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n)))] at hv
    exact Nat.succ_ne_zero 1 hv

end Cslib.ForMathlib.ZMod
