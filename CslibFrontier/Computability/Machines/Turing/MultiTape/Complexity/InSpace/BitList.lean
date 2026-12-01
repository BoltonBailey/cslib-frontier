/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Removing Boolean-list framing in native linear space

`listToBits` copies a framed list of Boolean values to a raw word without changing its contents.
This permits state-returning serializers to supply raw words to runtime codecs.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

/-- Remove list framing in work space linear in the actual framed input. -/
theorem listToBits : ComputableInSpace (fun l : List Bool => l) (encList encBool) encBits
    (fun l => (encList encBool l).length) :=
  ((budget_id (enc := encBits) (.refl _)).comp_logSpace ComputableInLogSpace.listToBits).weaken
    (.of_le_linear 2 0 fun l => by
      have h₁ := length_le_length_encList encBool l
      have h₂ := Nat.log2_le_self (encList encBool l).length
      simp only [encBits_apply]
      omega)

end Turing.MultiTapeTM.ComputableInSpace
