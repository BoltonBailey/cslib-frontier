/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkGroupedRanks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySlotEnumeration

/-!
# Count smaller keys in the actual fixed-degree endpoint groups

The endpoint gather preserves scratch order within each group. The local rank
of any entry is the number of smaller normalized keys in that group, even
before rearranging the gathered tape. The equivalence `groupedSlots` indexes the gathered
positions, and `groupedSlots_rank` computes the port of the corresponding dart.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout
open PlacementTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "V" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Id" => Geometry.PaddedSlot (ShrinkVertexStep.geometry step)
  (ShrinkVertexStep.layout step) out

local notation "posEquiv" =>
  Equiv.trans (compactPosition (n := n) (k := tagBits (2 ^ j)) (r := r))
    (finCongr (Eq.symm (Nat.mul_assoc n (2 ^ tagBits (2 ^ j)) (2 ^ r))))

/-- The endpoint group of a scratch ordinal, for either direction. -/
def endpointKey (outgoing : Bool) := step.slotGroup outgoing ∘ step.slotRow

/-- Each numbered endpoint occurs once for each slot of its vertex. -/
theorem card_endpointKey (outgoing : Bool) (v : Fin V) :
    Nat.card {i // step.endpointKey outgoing i = v} = out := by
  let pad := cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))
  let endp := step.geometry.paddedEnd (out := out) pad step.layout outgoing
  let e : {i // step.endpointKey outgoing i = v} ≃ {a // endp a = (posEquiv).symm v} :=
    Equiv.subtypeEquiv step.slotRow (fun _ => (posEquiv).eq_symm_apply.symm)
  exact (Nat.card_congr e).trans (step.geometry.card_paddedEnd pad step.layout outgoing out _)

/-- The native endpoint gather's physical row order, before ordering inside each group. -/
def groupedSlots (outgoing : Bool) : Fin V × Fin out ≃ Id :=
  (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight
      (sourceAt (step.endpointKey outgoing) (step.card_endpointKey outgoing))).trans
      ((Equiv.sigmaFiberEquiv (step.endpointKey outgoing)).trans step.slotRow))

private theorem groupedSlots_apply (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.groupedSlots outgoing (pos, i) =
      step.slotRow
        (sourceAt (step.endpointKey outgoing) (step.card_endpointKey outgoing) pos i).val := by
  simp only [groupedSlots, Equiv.trans_apply, Equiv.sigmaEquivProd_symm_apply,
    Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]

/-- The position index of a gathered row is its actual endpoint. -/
theorem groupedSlots_group (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.slotGroup outgoing (step.groupedSlots outgoing (pos, i)) = pos := by
  rw [step.groupedSlots_apply]
  exact (sourceAt (step.endpointKey outgoing) (step.card_endpointKey outgoing) pos i).property

/-- The row payload of the endpoint gather is the actual scratch ordinal. -/
theorem groupedSlots_scratch (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    step.slotRow.symm (step.groupedSlots outgoing (pos, i)) =
      (sourceAt (step.endpointKey outgoing) (step.card_endpointKey outgoing) pos i).val := by
  rw [step.groupedSlots_apply, Equiv.symm_apply_apply]

/-- Counting keys below one gathered row gives that row's exact numbered local slot. -/
theorem groupedSlots_rank (outgoing : Bool) (pos : Fin V) (i : Fin out) :
    let group := step.groupedSlots outgoing
    let a := group (pos, i)
    let ((_, port), _) := step.slotDart outgoing a
    (∑ h : Fin out, if step.childSlotKey outgoing (group (pos, h)) <
      step.childSlotKey outgoing a then 1 else 0) =
      port.val := by
  intro group a
  let rank := fun h => (step.rankedEndpoint outgoing (group (pos, h))).2
  have same (h k' : Fin out) :
      (step.rankedEndpoint outgoing (group (pos, h))).1 =
      (step.rankedEndpoint outgoing (group (pos, k'))).1 :=
    (posEquiv).injective ((step.groupedSlots_group outgoing pos h).trans
      (step.groupedSlots_group outgoing pos k').symm)
  have inj : Function.Injective rank := by
    intro h k' eq
    exact congrArg Prod.snd (group.injective ((step.rankedEndpoint outgoing).injective
      (Prod.ext (same h k') eq)))
  have cmp (h : Fin out) : step.childSlotKey outgoing (group (pos, h)) <
        step.childSlotKey outgoing a ↔ rank h < rank i := by
    apply (step.rankedEndpoint_lt outgoing _ _ ?_).symm
    exact same h i
  change _ = (rank i).val
  simp only [cmp]
  let e := Equiv.ofBijective rank (Finite.injective_iff_bijective.mp inj)
  change (∑ h, if e h < rank i then 1 else 0) = _
  rw [Equiv.sum_comp e (fun b : Fin out => if b < rank i then 1 else 0)]
  rw [Finset.sum_boole]
  rw [Nat.cast_id]
  rw [Finset.filter_gt_eq_Iio]
  exact Fin.card_Iio _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
