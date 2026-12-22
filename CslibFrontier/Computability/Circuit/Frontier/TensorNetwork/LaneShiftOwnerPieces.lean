/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPlacement

/-!
# Owner fields of a translated shrinking recipe

`fiberWidth_shift` and `halfPiece_shift` transport the owner portion
of a hidden word. Only slot widths at owners of the chosen position
are compared.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

variable {K K' : Type} {n j r out oc : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {N : A.Network K} {N' : A.Network K'} (t : BitString r)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  (owners : {u // step.place u = v} ≃ Fin oc)
  (slot : ∀ u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v},
    step.geometry.slotWidth (step.inputNetwork N').width (shiftOld t u.val) =
      step.geometry.slotWidth (step.inputNetwork N).width u.val)

local notation "translated" => Equiv.trans (Equiv.symm (step.fiberShift t v)) owners

include slot

private theorem halfWidth_shift :
    step.halfWidth N' (shiftNum t v) translated = step.halfWidth N v owners := by
  funext o i
  exact (congrArg (fun u => step.geometry.slotWidth (step.inputNetwork N').width u
    (finSumFinEquiv.symm i)) (step.fiberEquiv_fiberShift t v (owners.symm o))).trans
      (congrFun (slot (step.ownerAt v owners o)) _)

/-- The translated order gives the same aggregate width to the owner fields. -/
theorem fiberWidth_shift :
    step.fiberWidth N' (shiftNum t v) translated = step.fiberWidth N v owners := by
  unfold fiberWidth ownerWidth
  rw [step.halfWidth_shift t v owners slot]

/-- Both the offset and width of an individual owner field are unchanged. -/
theorem halfPiece_shift (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    step.halfPiece N' (shiftNum t v) translated (step.fiberShift t v u) s =
      step.halfPiece N v owners u s := by
  unfold halfPiece halfOffset ownerWidth
  simp only [step.halfWidth_shift t v owners slot,
    Equiv.trans_apply, Equiv.symm_apply_apply]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
