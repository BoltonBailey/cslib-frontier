/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder

/-!
# Demand records under lane translation

`cdHalfKey_shiftNum` follows the single old endpoint at C or D.
`abHalfKey_shiftNum` follows each component of the thick bundle at A
or B in the relative bundle order.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (t : BitString r) (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)

local notation "here" => step.outputNumbering.nodes.symm v
local notation "embed" => shrinkLaneEmbed j r t

/-- The CD demand key of a translated map. -/
theorem cdHalfKey_shiftNum (m : step.geometry.LocalMap step.layout here) (atC : Bool)
    (partyEq : m.party = cdParty atC) :
    step.cdHalfKey (shiftNum t v) (step.localMapShift t v m) atC partyEq =
      step.recordsShift t v (step.cdHalfKey v m atC partyEq) := by
  have he : step.cdEndpoint (shiftNum t v) (step.localMapShift t v m) atC =
      shiftNum embed (step.cdEndpoint v m atC) := by
    rw [cdEndpoint, cdEndpoint, localMapShift_motif, cdDart_laneShift _ step.commute,
      inputEdges_symm_shiftDart]
  exact step.halfKey_shiftNum t v _ _ (congrArg site he)
    (by rw [localMapShift_motif, cdIncoming_laneShift, he]; rfl)

private theorem orientedHalfKey_shiftNum
    {e e' : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)}
    (he : e' = shiftDart t e) (incoming : Bool)
    (o : step.geometry.relocate step.layout (oldPosition e) = here)
    (o' : step.geometry.relocate step.layout (oldPosition e') =
      step.outputNumbering.nodes.symm (shiftNum t v)) :
    step.orientedHalfKey (shiftNum t v) e' incoming o' =
      step.recordsShift t v (step.orientedHalfKey v e incoming o) := by
  subst e'
  exact step.halfKey_shiftNum t v _ _ (congrArg site (step.inputEdges_symm_shiftDart t e)) rfl

/-- Translating a map preserves the ordinal of each component in its AB bundle. -/
theorem abHalfKey_shiftNum (m : step.geometry.LocalMap step.layout here) (outgoing : Bool)
    (partyEq : m.party = abParty outgoing) (i : Fin (quarter (2 ^ j))) :
    step.abHalfKey (shiftNum t v) (step.localMapShift t v m) outgoing
        (relativeBundleOrder step.geometry) partyEq i =
      step.recordsShift t v
        (step.abHalfKey v m outgoing (relativeBundleOrder step.geometry) partyEq i) := by
  apply step.orientedHalfKey_shiftNum t v
  rw [localMapShift_motif, abDart_laneShift _ step.commute]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
