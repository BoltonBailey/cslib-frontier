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
# Casts of natural-number expressions to `ZMod`

Programs that work on natural numbers subtract a residue `b` modulo `q` as `a + q - b % q`,
which avoids truncated subtraction below zero. This module shows that the cast of `q - b % q` to
`ZMod q` is `-b`, that the cast of `(a + q - b % q) % q` is `a - b`, and that the cast of `q - 1`
is `-1`.

## Main results

* `ZMod.natCast_sub_mod_eq_neg`: `((q - b % q : ℕ) : ZMod q) = -b` for `q ≠ 0`.
* `ZMod.natCast_add_sub_mod_eq_sub`: `(((a + q - b % q) % q : ℕ) : ZMod q) = a - b` for `q ≠ 0`.
* `ZMod.natCast_add_sub_one_mod_eq_sub`: `(((a + q - 1) % q : ℕ) : ZMod q) = a - 1` for `q ≠ 0`.
* `ZMod.natCast_self_sub_one`: `((q - 1 : ℕ) : ZMod q) = -1` for `q ≠ 0`.
-/

public section

namespace ZMod

private theorem natCast_self_aux : ∀ (q : ℕ) [NeZero q], (q : ZMod q) = 0
  | 0, h => (h.out rfl).elim
  | n + 1, _ => Fin.ext (Nat.mod_self (n + 1))

private theorem natCast_mod_aux : ∀ (q a : ℕ) [NeZero q], ((a % q : ℕ) : ZMod q) = (a : ZMod q)
  | 0, _, h => (h.out rfl).elim
  | n + 1, a, _ => Fin.ext (Nat.mod_mod a (n + 1))

/-- For `q ≠ 0`, the natural number `q - b % q` casts to `-b` in `ZMod q`. -/
theorem natCast_sub_mod_eq_neg (q b : ℕ) [NeZero q] :
    ((q - b % q : ℕ) : ZMod q) = -(b : ZMod q) := by
  rw [Nat.cast_sub (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))).le, natCast_self_aux,
    natCast_mod_aux, zero_sub]

/-- For `q ≠ 0`, the natural number `(a + q - b % q) % q` casts to `a - b` in `ZMod q`. -/
theorem natCast_add_sub_mod_eq_sub (q a b : ℕ) [NeZero q] :
    (((a + q - b % q) % q : ℕ) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [natCast_mod_aux,
    Nat.cast_sub ((Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne q))).le.trans (Nat.le_add_left q a)),
    Nat.cast_add, natCast_self_aux, add_zero, natCast_mod_aux]

/-- For `q ≠ 0`, the natural number `q - 1` casts to `-1` in `ZMod q`. -/
theorem natCast_self_sub_one (q : ℕ) [NeZero q] : ((q - 1 : ℕ) : ZMod q) = -1 := by
  rw [Nat.cast_pred (Nat.pos_of_ne_zero (NeZero.ne q)), natCast_self_aux, zero_sub]

/-- For `q ≠ 0`, the natural number `(a + q - 1) % q` casts to `a - 1` in `ZMod q`. -/
theorem natCast_add_sub_one_mod_eq_sub (q a : ℕ) [NeZero q] :
    (((a + q - 1) % q : ℕ) : ZMod q) = (a : ZMod q) - 1 := by
  rw [natCast_mod_aux, Nat.add_sub_assoc (Nat.pos_of_ne_zero (NeZero.ne q)), Nat.cast_add,
    ZMod.natCast_self_sub_one, sub_eq_add_neg]

end ZMod
