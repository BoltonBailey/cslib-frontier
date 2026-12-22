/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkSupply
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPrivatePieces

/-!
# Translating the supply pieces of a shrinking map

A private supply uses the same offset in the translated hidden word.
A retained supply lists the same addresses in the same order, since
translation acts on the slots and their record keys together.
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
local notation "next" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))

include widths

/-- An incident supply has the same description after transporting the record order.
Only a retained supply needs its total width compared separately. -/
theorem supplyPieces_shift {oc oc' count : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (owners' : {u // step.place u = shiftNum t v} ≃ Fin oc')
    (prefixWidth : step.fiberWidth N' (shiftNum t v) owners' = step.fiberWidth N v owners)
    (order : step.Records v ≃ Fin count)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (e : Incident m.party)
    (retained : firstGroup e.val ≠ step.layout →
      term'.width (step.geometry.shiftMotif t m.motif) e.val = term.width m.motif e.val) :
    step.supplyPieces N' term' (shiftNum t v) owners' translated
        ((step.recordsShift t v).symm.trans order) (step.localMapShift t v m) e =
      step.supplyPieces N term v owners privOrder order m e := by
  unfold supplyPieces
  split
  · rename_i absorbed
    exact congrArg (fun x => [x]) (step.privPiece_shift t v privOrder widths owners owners'
      prefixWidth ⟨m.fst, step.absorbedArgument v m e absorbed⟩)
  · rename_i shared
    have key (i : Fin (keptCount (2 ^ j) out step.layout e.val)) :
        step.incidentSlotKey (shiftNum t v)
            (step.geometry.mapPiece next _ (step.localMapShift t v m) e i) =
          step.recordsShift t v (step.incidentSlotKey v (step.geometry.mapPiece next _ m e i)) :=
      step.incidentSlotKey_shiftNum t v _ _ rfl
    simp only [key, Equiv.trans_apply, Equiv.symm_apply_apply,
      localMapShift_motif, retained shared]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
