/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkPieces
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords

/-!
# Private words under translation of a shrinking recipe

`privateWidth_shift` compares the complete private suffix of the hidden word.
For `privPiece_shift` the two owner prefixes need only have equal total widths.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K K' : Type} {n j r out pc : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {N : A.Network K} {N' : A.Network K'} (t : BitString r)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  (widths : ∀ (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (e : Private step.layout a.val.2),
    term'.width (step.geometry.shiftMotif t a.val.1) e.val = term.width a.val.1 e.val)

local notation "translated" => Equiv.trans (Equiv.symm (step.privShift t v)) privOrder

include widths

private theorem privWidth_shift :
    step.privWidth N' term' (shiftNum t v) translated = step.privWidth N term v privOrder :=
  funext fun i => widths (privOrder.symm i).1 (privOrder.symm i).2

/-- The sum of private word widths is unchanged in the transported order. -/
theorem privateWidth_shift :
    step.privateWidth N' term' (shiftNum t v) translated =
      step.privateWidth N term v privOrder := by
  unfold privateWidth
  rw [step.privWidth_shift t v privOrder widths]

/-- A private word keeps both its starting offset and its width. -/
theorem privPiece_shift {oc oc' : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (owners' : {u // step.place u = shiftNum t v} ≃ Fin oc')
    (prefixWidth : step.fiberWidth N' (shiftNum t v) owners' = step.fiberWidth N v owners)
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    step.privPiece N' term' (shiftNum t v) owners' translated (step.privShift t v x) =
      step.privPiece N term v owners privOrder x := by
  unfold privPiece privOffset
  simp only [step.privWidth_shift t v privOrder widths, prefixWidth, Equiv.trans_apply,
    Equiv.symm_apply_apply]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
