/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftHalfKeys
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkDemand
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder

/-!
# Demand slices of a translated shrinking recipe

For a map in the relative bundle order, translating the widths of its
demand darts preserves the addressed half-wires, the balanced interval
within the bundle and the amount of padding.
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
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

local notation "rel" => relativeBundleOrder step.geometry
local notation "translated" => Equiv.trans (Equiv.symm (step.recordsShift t v)) order
local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "wide'" => WidthNetwork.width (step.inputNetwork N')

/-- The translated map reads exactly the same slices and padding at the transported addresses. -/
theorem demandPieces_shift (ho : term.order = rel) (ho' : term'.order = rel)
    (width : ∀ e, (rel).DemandDart m.motif e → wide' (shiftDart t e) = wide e) :
    step.demandPieces N' term' (shiftNum t v) translated (step.localMapShift t v m) S grid' =
      step.demandPieces N term v order m S grid := by
  have dem : term'.order.demandAt wide' (step.localMapShift t v m).motif =
      term.order.demandAt wide m.motif := by
    rw [ho', ho, localMapShift_motif, demandAt_laneShift _ step.commute t m.motif width]
  have dir := ShrinkGrid.SelectedGridTerm.direction_eq_of_demand S grid grid' dem
  have ab (b : Bool) (hp : m.party = abParty b) :
      step.abSlice N' term' (shiftNum t v) translated (step.localMapShift t v m) b hp =
        step.abSlice N term v order m b hp := by
    unfold abSlice
    rw [dem, ho', ho]
    simp only [step.abHalfKey_shiftNum, Equiv.trans_apply, Equiv.symm_apply_apply,
      localMapShift_motif, abWidths_laneShift _ step.commute t m.motif width,
      motifOrder_laneShift _ step.commute]
    rfl
  have cd (b : Bool) (hp : m.party = cdParty b) :
      step.cdSlice N' term' (shiftNum t v) translated (step.localMapShift t v m) b hp =
        step.cdSlice N term v order m b hp := by
    unfold cdSlice
    rw [dem, cdHalfKey_shiftNum, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  unfold demandPieces
  rw [dem, dir]
  obtain ⟨a, party, h⟩ := m
  cases party
  · exact congrArg₂ List.cons (ab true rfl) rfl
  · exact congrArg₂ List.cons (ab false rfl) rfl
  · exact congrArg₂ List.cons (cd true rfl) rfl
  · exact congrArg₂ List.cons (cd false rfl) rfl
  · rfl
  · rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
