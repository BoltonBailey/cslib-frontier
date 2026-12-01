/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Foundations/Data/BitString.lean`)

public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.CharP.Two

/-!
# Reading bits in characteristic two

Over an `AddMonoidWithOne` of characteristic two, reading a bit as `0` or `1`
(`Cslib.BitString.bitVal`) turns Boolean exclusive or into addition
(`Cslib.BitString.bitVal_xor_of_char_two`).

## Main results

* `Cslib.BitString.bitVal_xor_of_char_two`: XOR becomes addition in characteristic two.
-/

public section

namespace Cslib.BitString

variable {K : Type*} [AddMonoidWithOne K] [CharP K 2]

/-- Reading bits in characteristic two takes XOR to addition. -/
theorem bitVal_xor_of_char_two (a b : Bool) :
    bitVal K (a ^^ b) = bitVal K a + bitVal K b := by
  have h2 : (1 : K) + 1 = 0 := one_add_one_eq_two.trans CharTwo.two_eq_zero
  cases a <;> cases b <;> simp [h2]

end Cslib.BitString
