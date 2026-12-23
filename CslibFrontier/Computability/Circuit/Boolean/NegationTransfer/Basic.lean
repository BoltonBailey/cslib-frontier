/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Attaching control pairs to a Boolean function

Given a function `h` and two blocks of `b` control bits, `attach b h` accepts if the
first block has a one missing in the second block or if `h` accepts the remaining
input. Raising the two members of each pair in turn forces a drop per pair when
the remaining input is rejected. Equal control blocks recover the original function.
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

open Cslib.BitString

variable {n b : ℕ}

/-- The disjunction of the seed with the `b` terms `a i && !z i`. -/
def attach (b : ℕ) (h : BooleanFunction n) (w : BitString (b + (b + n))) : Bool :=
  decide (∃ i, fstBits w i = true ∧ fstBits (sndBits w) i = false) || h (sndBits (sndBits w))

/-- Evaluate the attached function on its three input blocks. -/
@[simp] theorem attach_append (h : BooleanFunction n) (a z : BitString b) (x : BitString n) :
    attach b h (Fin.append a (Fin.append z x)) =
      (decide (∃ i, a i = true ∧ z i = false) || h x) := by
  simp only [attach, fstBits_append, sndBits_append]

/-- Setting both control blocks to the same word leaves the seed unchanged. -/
theorem attach_diag (h : BooleanFunction n) (a : BitString b) (x : BitString n) :
    attach b h (Fin.append a (Fin.append a x)) = h x := by
  simp [attach_append]

end Cslib.Circuits.Boolean.NegationTransfer
