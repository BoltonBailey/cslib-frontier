/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkSlotComparison

/-!
# Endpoint ranks in the numbered child graph

On a common endpoint fiber, comparing the ranks assigned by the child graph is equivalent
to comparing the compact keys after moving that endpoint to lane zero. The two numbered
darts of a physical slot are related by the child route, including for padding slots.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open SixPartyLayout Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "k" => tagBits (2 ^ j)
local notation "G" => ShrinkVertexStep.geometry step
local notation "pad" => cyclicTag (BitString.zmodEquivFin k)
local notation "Id" => Geometry.PaddedSlot G (ShrinkVertexStep.layout step) out

/-- The actual endpoint and local rank in the direction chosen for the scan. -/
def rankedEndpoint (outgoing : Bool) : Id ≃
    Position (Fin n) (Fin k → ZMod 2) (BitString r) × Fin out :=
  letI := (G).compactIdentifierOrder supplyOrder step.layout out
  (G).relativeSlots step.commute step.layout outgoing pad

/-- The slot ordinal within an endpoint group compares its normalized identifier. -/
theorem rankedEndpoint_lt (outgoing : Bool) (a b : Id)
    (same : (G).paddedEnd pad step.layout outgoing a = (G).paddedEnd pad step.layout outgoing b) :
    (step.rankedEndpoint outgoing a).2 < (step.rankedEndpoint outgoing b).2 ↔
      step.childSlotKey outgoing a < step.childSlotKey outgoing b := by
  let := (G).compactIdentifierOrder supplyOrder step.layout out
  let v := (G).paddedEnd pad step.layout outgoing a
  let aa : {i : Id // (G).paddedEnd pad step.layout outgoing i = v} := ⟨a, rfl⟩
  let bb : {i : Id // (G).paddedEnd pad step.layout outgoing i = v} := ⟨b, same.symm⟩
  let move := (G).relativeFiber (out := out) step.commute step.layout outgoing pad v
  let reference := {i : Id // (G).paddedEnd pad step.layout outgoing i = laneZero v}
  have card : Fintype.card reference = out := by
    simpa only [reference, ← Nat.card_eq_fintype_card] using
      (G).card_paddedEnd pad step.layout outgoing out (laneZero v)
  let ref : reference ≃o Fin out := (Fintype.orderIsoFinOfCardEq reference card).symm
  have rank (i : {i : Id // (G).paddedEnd pad step.layout outgoing i = v}) :
      (step.rankedEndpoint outgoing i.val).2 = ref (move i) :=
    congrArg Prod.snd ((G).relativeSlots_coe step.commute step.layout outgoing pad v i)
  rw [show a = aa.val from rfl, show b = bb.val from rfl, rank aa, rank bb, ref.lt_iff_lt]
  change ((G).compactIdentifierKey supplyOrder step.layout out
      ((G).shiftSlot (-laneCoord v) a) : Fin _) <
    (G).compactIdentifierKey supplyOrder step.layout out
      ((G).shiftSlot (-laneCoord v) b) ↔ _
  unfold childSlotKey slotReference
  rw [← same]

/-- The actual outgoing or incoming numbered child dart for this physical arc. -/
def slotDart (outgoing : Bool) (a : Id) : Arc (n * 2 ^ k) out r :=
  letI := (G).compactIdentifierOrder supplyOrder step.layout out
  GeometryNumbering.endpoint G step.commute step.layout pad
    (packedNumbers n k) outgoing a

/-- The two directions refer to the same child arc before and after its actual route. -/
theorem slotDart_route (a : Id) : B.route (step.slotDart true a) = step.slotDart false a := by
  let := (G).compactIdentifierOrder supplyOrder step.layout out
  exact (step.outputRoute (baseCoordinates
    ((G).relativeSlots step.commute step.layout true pad a))).trans
      (congrArg (GeometryNumbering.darts (packedNumbers n k))
        ((G).inBaseCoordinates_baseCoordinates step.commute step.layout pad a))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
