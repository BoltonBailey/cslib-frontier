/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Computing the number of bounded AuxPDA surfaces

The finite surface encoding has one ternary digit per work-tape cell. The binary surface count
can therefore be computed in workspace linear in the window radius and the binary input length
for a fixed machine.
-/

public section

namespace Turing.AuxPDA

open MultiTapeTM MultiTapeTM.ComputableInSpace

/-- Compute the exact surface count with a budget covering the radius and the binary input
length. The tape count, state count and stack alphabet size are fixed. -/
theorem boundedSurfaceCard_inSpace {α : Type} {enc : α ↪ List Bool}
    {n s budget : α → ℕ} (stackSize stateCount tapes : ℕ)
    (hn : ComputableInSpace n enc encNat budget)
    (hs : ComputableInSpace s enc encNat budget) (hRadius : s ≼ budget) :
    ComputableInSpace (fun x => boundedSurfaceCard stackSize stateCount tapes (n x) (s x))
      enc encNat budget := by
  have hwidth : ComputableInSpace (fun x => 2 * s x + 1) enc encNat budget := by fun_prop
  have hwords : ComputableInSpace (fun x => 3 ^ (2 * s x + 1)) enc encNat budget := by
    exact budget_natPow_constBase 3 hwidth
      (BigOLe.trans (.of_le_linear 2 1 fun _ => le_rfl) hRadius)
  unfold boundedSurfaceCard
  fun_prop

end Turing.AuxPDA
