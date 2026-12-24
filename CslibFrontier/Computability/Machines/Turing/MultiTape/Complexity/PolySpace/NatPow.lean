/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow

/-!
# Binary powers of two in polynomial space

Computing `2 ^ f a` in binary (`Turing.MultiTapeTM.encNat`) is polynomial space whenever `f` is
computable in polynomial space and polynomially bounded in the input length, lifting
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_twoPow`.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.twoPow`: `2 ^ f a` in binary in polynomial space.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolySpace

/-- Computing `2 ^ f a` in binary is polynomial space when `f` is computable in polynomial space
and polynomially bounded in the encoded input length. -/
theorem twoPow {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolySpace f enc encNat)
    (hb : PolyBounded (fun a => (enc a).length) f) :
    ComputableInPolySpace (fun a => 2 ^ f a) enc encNat := by
  obtain ⟨S, hS, hfS⟩ := hf.exists_inSpace
  exact .of_inSpace (hS.add hb)
    (ComputableInSpaceWithOutput.budget_twoPow
      (hfS.mono_le fun _ => Nat.le_add_right _ _)
      (.of_le fun _ => Nat.le_add_left _ _))

end Turing.MultiTapeTM.ComputableInPolySpace
