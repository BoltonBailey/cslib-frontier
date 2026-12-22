/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOwnerPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPrivatePieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftSupplyPieces
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftDemandPieces

/-!
# Translating the fields of a shrinking recipe

Transport the three address orders together. The input widths are needed
only at local owners and demand darts. The output data is read at received
arcs, private edges and the retained supplies of local maps.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry Recipe SixPartyLayout

variable {K : Type} [CommSemiring K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) {N N' : A.Network K}
  {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {term' : step.geometry.PackedTerm (step.inputNetwork N') step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))}
  {S : ShrinkGrid K} (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (grid' : S.SelectedGridTerm (step.inputNetwork N') term')
  (t : BitString r) (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
  {count : ℕ} (order : step.Records v ≃ Fin count)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "rel" => relativeBundleOrder step.geometry

open Cslib.ForMathlib.Fin

private theorem incident_width
    (received : levelRecWidth B (shiftNum t v) (step.outputNumbering.network term'.network).width =
      levelRecWidth B v (step.outputNumbering.network term.network).width)
    (a : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) here) :
    step.geometry.paddedWidth term'.width (step.geometry.shiftSlot t a.val) =
      step.geometry.paddedWidth term.width a.val := by
  let b := step.outputNumbering.edges a.val
  have incident : ∃ s, B.halfArc v s = b := by
    rcases a.property with src | dst
    · have h : BinaryLane.site b = v := (step.outputNumbering.source_eq a.val).trans
        (by rw [src, Equiv.apply_symm_apply])
      exact ⟨.inl b.slot, by rw [← h]; rfl⟩
    · have h : BinaryLane.site (B.route b) = v := (step.outputNumbering.target_eq a.val).trans
        (by rw [dst, Equiv.apply_symm_apply])
      exact ⟨.inr (Arc.slot (B.route b)), by rw [← h]; exact B.route.symm_apply_apply b⟩
  obtain ⟨s, hs⟩ := incident
  have width := congrFun received (finSumFinEquiv s)
  unfold levelRecWidth at width
  rw [Equiv.symm_apply_apply, Level.halfArc_shiftNum, hs] at width
  unfold b at width
  rw [← step.outputEdges_shiftSlot] at width
  change step.geometry.paddedWidth term'.width
      (step.outputNumbering.edges.symm
        (step.outputNumbering.edges (step.geometry.shiftSlot t a.val))) =
    step.geometry.paddedWidth term.width
      (step.outputNumbering.edges.symm (step.outputNumbering.edges a.val)) at width
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at width
  exact width

private theorem retained_width
    (received : levelRecWidth B (shiftNum t v) (step.outputNumbering.network term'.network).width =
      levelRecWidth B v (step.outputNumbering.network term.network).width)
    (m : step.geometry.LocalMap step.layout here) (e : Incident m.party)
    (shared : firstGroup e.val ≠ step.layout) :
    term'.width (step.geometry.shiftMotif t m.motif) e.val = term.width m.motif e.val := by
  refine (sum_balancedBlockSize _ (term'.kept_pos ⟨e.val, shared⟩)).symm.trans
    ((Finset.sum_congr rfl fun i _ => ?_).trans
      (sum_balancedBlockSize _ (term.kept_pos ⟨e.val, shared⟩)))
  let a := step.geometry.mapPiece (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) here m e i
  exact step.incident_width t v received a

/-- Translating the local reads preserves the full list of fields in address order. -/
theorem shrinkFields_shift (ho : term.order = rel) (ho' : term'.order = rel)
    (received : levelRecWidth B (shiftNum t v) (step.outputNumbering.network term'.network).width =
      levelRecWidth B v (step.outputNumbering.network term.network).width)
    (slot : ∀ u : {u // step.geometry.relocate step.layout u = here},
      step.geometry.slotWidth (step.inputNetwork N').width (shiftOld t u.val) =
        step.geometry.slotWidth (step.inputNetwork N).width u.val)
    (widths : ∀ (a : step.geometry.LocalSite step.layout here) (e : Private step.layout a.val.2),
      term'.width (step.geometry.shiftMotif t a.val.1) e.val = term.width a.val.1 e.val)
    (demand : ∀ m : step.geometry.LocalMap step.layout here, ∀ e,
      (rel).DemandDart m.motif e →
        (step.inputNetwork N').width (shiftDart t e) = (step.inputNetwork N).width e) :
    step.shrinkFields N' term' (shiftNum t v) ((step.fiberShift t v).symm.trans owners)
        ((step.privShift t v).symm.trans privOrder) ((step.recordsShift t v).symm.trans order)
        S grid' = step.shrinkFields N term v owners privOrder order S grid := by
  suffices same : ∀ key : step.Records v,
      step.recordPieces N' term' (shiftNum t v) ((step.fiberShift t v).symm.trans owners)
          ((step.privShift t v).symm.trans privOrder) ((step.recordsShift t v).symm.trans order)
          S grid' (step.recordsShift t v key) =
        step.recordPieces N term v owners privOrder order S grid key from
    congrArg List.ofFn (funext fun i => same (order.symm i))
  have prefixWidth := step.fiberWidth_shift t v owners slot
  intro key
  match key with
  | .inl s =>
    change [recvPiece B (shiftNum t v) (step.outputNumbering.network term'.network).width s] =
      [recvPiece B v (step.outputNumbering.network term.network).width s]
    simp only [recvPiece, received]
  | .inr (.inl (u, s)) => exact congrArg (fun x => [x]) (step.halfPiece_shift t v owners slot u s)
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact step.demandPieces_shift grid grid' t v order
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ ho ho' (demand _)
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    let m : step.geometry.LocalMap step.layout here :=
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    exact step.supplyPieces_shift t v privOrder widths owners _ prefixWidth order m e
      (step.retained_width t v received m e)
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    exact congrArg (fun x => [x]) (step.privPiece_shift t v privOrder widths owners _ prefixWidth
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩,
        ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
