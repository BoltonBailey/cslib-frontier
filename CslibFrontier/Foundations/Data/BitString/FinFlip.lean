/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Bitwise

/-!
# Flipping one bit of a number below `2 ^ m`

A number below `2 ^ m` is a bit string of length `m` (`Cslib.BitString.equivFin`).
`Cslib.BitString.finFlip u i` is the number reached from `u` by flipping bit `i`, that is, the
exclusive or of `u` with `2 ^ i`; it stays below `2 ^ m`. It is the edge of the hypercube and of
the butterfly network, and the partner index of one pass of the fast Möbius and zeta transforms.

## Main definitions

* `Cslib.BitString.finFlip`: flip one bit of a number below `2 ^ m`.

## Main results

* `Cslib.BitString.finFlip_finFlip`: flipping the same bit twice returns to the start.
* `Cslib.BitString.finFlip_ne`, `Cslib.BitString.finFlip_injective`: flipping a bit changes the
  number, and flipping different bits gives different numbers.
-/

@[expose] public section

namespace Cslib.BitString

/-- The number below `2 ^ m` reached from `u` by flipping bit `i`. -/
def finFlip {m : ℕ} (u : Fin (2 ^ m)) (i : Fin m) : Fin (2 ^ m) :=
  ⟨u.val ^^^ 2 ^ i.val, Nat.xor_lt_two_pow u.isLt (Nat.pow_lt_pow_right Nat.one_lt_two i.isLt)⟩

@[simp] theorem val_finFlip {m : ℕ} (u : Fin (2 ^ m)) (i : Fin m) :
    (finFlip u i).val = u.val ^^^ 2 ^ i.val := rfl

/-- Flipping the same bit twice returns to the starting number. -/
theorem finFlip_finFlip {m : ℕ} (u : Fin (2 ^ m)) (i : Fin m) :
    finFlip (finFlip u i) i = u :=
  Fin.ext (by simp only [val_finFlip, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])

/-- Flipping a bit changes the number. -/
theorem finFlip_ne {m : ℕ} (u : Fin (2 ^ m)) (i : Fin m) : finFlip u i ≠ u := by
  intro h
  have := congrArg (fun x : Fin (2 ^ m) => x.val.testBit i.val) h
  simp at this

/-- Flipping different bits gives different numbers. -/
theorem finFlip_injective {m : ℕ} (u : Fin (2 ^ m)) : Function.Injective (finFlip u) := by
  intro i j h
  have h' := congrArg (fun x : Fin (2 ^ m) => x.val.testBit i.val) h
  simp only [val_finFlip, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.bne_true,
    Nat.testBit_two_pow, Bool.not_eq_eq_eq_not] at h'
  by_cases hji : (j : ℕ) = i
  · exact Fin.ext hji.symm
  · simp [hji] at h'

end Cslib.BitString
