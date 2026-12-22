/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedShrinking

/-!
# Immediate records under lane translation

`localSiteShift`, `localMapShift` and `privShift` transport the operation data.
`localMapShift_motif` identifies the underlying motif.
`recordsShift` transports the record addresses. The key equalities
`partyKey_shiftNum`, `halfKey_shiftNum` and `incidentSlotKey_shiftNum`
identify the resulting reads.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (t : BitString r) (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "here'" => step.outputNumbering.nodes.symm (shiftNum t v)
local notation "embed" => shrinkLaneEmbed j r t

/-- The local sites of a position and of its translate. -/
@[expose] def localSiteShift : step.geometry.LocalSite step.layout here ≃
    step.geometry.LocalSite step.layout here' :=
  Equiv.subtypeEquiv ((step.geometry.motifShift t).prodCongr (Equiv.refl Site)) fun a => by
    rw [here_shiftNum]
    change _ ↔ step.geometry.roleSite _ (step.geometry.shiftMotif t a.1) a.2 = _
    rw [roleSite_laneShift _ step.commute]
    exact (shiftPosition_injective t).eq_iff.symm

/-- The local maps of a position and of its translate. -/
@[expose] def localMapShift : step.geometry.LocalMap step.layout here ≃
    step.geometry.LocalMap step.layout here' :=
  Equiv.sigmaCongr (step.localSiteShift t v) fun _ => Equiv.refl _

/-- Translation preserves the map role and shifts the motif. -/
theorem localMapShift_motif (m : step.geometry.LocalMap step.layout here) :
    (step.localMapShift t v m).motif = step.geometry.shiftMotif t m.motif :=
  rfl

/-- The private supply words of a position and of its translate. -/
@[expose] def privShift :
    ((a : step.geometry.LocalSite step.layout here) × Private step.layout a.val.2) ≃
      ((a : step.geometry.LocalSite step.layout here') × Private step.layout a.val.2) :=
  Equiv.sigmaCongr (step.localSiteShift t v) fun _ => Equiv.refl _

/-- The immediate records of a position and of its translate. -/
@[expose] def recordsShift : step.Records v ≃ step.Records (shiftNum t v) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr ((step.fiberShift t v).prodCongr (Equiv.refl _))
    (Equiv.subtypeEquiv (Equiv.sigmaCongrRight fun _ =>
      (step.geometry.motifShift t).prodCongr (Equiv.refl _)) fun a => by
        rw [here_shiftNum]
        obtain ⟨p, m, k⟩ := a
        change _ ↔ step.geometry.recordSite _ _ ⟨p, step.geometry.shiftMotif t m, k⟩ = _
        rw [recordSite_laneShift _ step.commute]
        exact (shiftPosition_injective t).eq_iff.symm))

/-! ### The record keys -/

/-- The party key of a translated map. -/
theorem partyKey_shiftNum (m : step.geometry.LocalMap step.layout here)
    (key : PartyRecord step.layout m.party) :
    step.partyKey (shiftNum t v) (step.localMapShift t v m) key =
      step.recordsShift t v (step.partyKey v m key) := rfl

/-- The half-wire key of a translated owner. -/
theorem halfKey_shiftNum (u : {u // step.place u = v})
    (u' : {u // step.place u = shiftNum t v}) (hu : u'.val = shiftNum embed u.val)
    {s s' : Fin (2 ^ j) ⊕ Fin (2 ^ j)} (hs : s' = s) :
    step.halfKey (shiftNum t v) u' s' = step.recordsShift t v (step.halfKey v u s) := by
  obtain rfl : u' = step.fiberShift t v u := Subtype.ext hu
  subst hs
  rfl

/-- The departure or arrival key of a translated incident slot. -/
theorem incidentSlotKey_shiftNum
    (a : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) here)
    (a' : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) here')
    (ha : a'.val = step.geometry.shiftSlot t a.val) :
    step.incidentSlotKey (shiftNum t v) a' = step.recordsShift t v (step.incidentSlotKey v a) := by
  have site_shiftNum (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) :
      site (shiftNum t a) = shiftNum t (site a) := rfl
  simp only [incidentSlotKey, ha, outputEdges_shiftSlot, B.route_shiftNum, site_shiftNum,
    (shiftNum t).injective.eq_iff]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
