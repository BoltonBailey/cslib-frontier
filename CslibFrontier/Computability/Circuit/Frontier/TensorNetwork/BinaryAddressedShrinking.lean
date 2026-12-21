/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.AddressedContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalRecords

/-!
# Typed map and field reads of one selected shrinking term

A party operation has separate keys for its selected scalar, exterior word,
and supply words. The two orientations of the old half-wires and every
absorbed field are read at their specific keys before evaluating the maps.

`addressedTerm` uses the same local sum and products as `termEvaluation`.
Its correctness field concerns the original tensors and readers that return the
supplied values. It does not require arbitrary readers to respect those values.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- The numbered half-wire key of an old tensor in this relocation fiber. -/
@[expose] def halfKey (u : {u // step.place u = v}) (slot : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    step.Records v := .inr (.inl (u, slot))

/-- Keys for a party operation and its typed argument words. -/
@[expose] def partyKey (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (key : PartyRecord step.layout m.party) : step.Records v :=
  .inr (.inr ⟨⟨m.party, m.motif, key⟩, m.roleSite_eq⟩)

/-- The corresponding numbered source slot, or the numbered arrival slot. -/
@[expose] def incidentSlotKey (e : step.geometry.IncidentSlots (first := step.layout) (out := out)
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) (step.outputNumbering.nodes.symm v)) :
    step.Records v :=
  let arc := step.outputNumbering.edges e.val
  let ((_, source), _) := arc
  let ((_, target), _) := B.route arc
  .inl (if BinaryLane.site arc = v then .inl source else .inr target)

variable {K : Type*} [CommSemiring K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))

/-- Read the old exterior argument at this party's demand key. -/
@[expose] def demandWord (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v)) :
    BitString (targetWidth (term.order.demandAt (step.inputNetwork N).width m.motif) m.party) :=
  let x := extendArgs a
  reads.field (step.partyKey v m (.inr (.inl ()))) _
    (term.order.fieldsAt (step.inputNetwork N).width
      (srcField x) (dstField x) m.motif m.party)

/-- The installed party map uses the addressed demand, supply, and scalar reads. -/
@[expose] def addressedMap (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (supply : SourceFields (term.width m.motif) m.party) : K :=
  reads.scalar (step.partyKey v m (.inl ())) (term.entry m.motif m.party
    (step.demandWord v N term reads a m)
    (fun e => reads.field (step.partyKey v m (.inr (.inr (.inl e)))) _ (supply e)))

/-- Evaluate the packed coefficient with the actual typed keys for all its local argument reads. -/
@[expose] noncomputable def addressedTerm :
    AddressedEvaluation N (step.outputNumbering.network term.network) step.place step.Records where
  read v old reads bits :=
    let here := step.outputNumbering.nodes.symm v
    let halves (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout here) :
        step.geometry.FiberArgs (step.inputNetwork N).width step.layout here := fun u =>
      let owner := (step.fiberEquiv v).symm u
      ⟨fun e => reads.field (step.halfKey v owner (.inl e)) _ ((a u).1 e),
        fun e => reads.field (step.halfKey v owner (.inr e)) _ ((a u).2 e)⟩
    let absorbed (a : step.geometry.LocalSite step.layout here)
        (e : Private step.layout a.val.2) : step.Records v :=
      .inr (.inr ⟨⟨supplySrc e.val, a.val.1, .inr (.inr (.inr ⟨e.val, rfl, e.property.1⟩))⟩,
        (congrArg (step.geometry.roleSite step.layout a.val.1) e.property.2).trans a.property⟩)
    step.geometry.foldLocalMaps (first := step.layout) term.width here
      (step.inputNetwork N).width
      (fun a u => old ((step.fiberEquiv v).symm u)
        (step.originalArguments N v u (halves a u)))
      (fun a y m => step.addressedMap v N term reads (halves a) m
        (step.geometry.localMapInput term.width term.kept_pos
          (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) _
          (fun e => reads.field (step.incidentSlotKey v e) _ (step.packedArguments term v bits e))
          (fun a e => reads.field (absorbed a e) _ (y a e)) m))
  correct := step.termEvaluation_eq N term

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
