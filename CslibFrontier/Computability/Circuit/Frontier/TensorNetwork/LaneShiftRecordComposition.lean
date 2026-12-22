/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecords

/-!
# Successive translations at a shrinking position

`privShift_add`, `localMapShift_add` and `recordsShift_add` compare
translation by two lanes with translation by their sum. The equivalences
`privTo`, `mapTo` and `recordsTo` identify the types at equal endpoints.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {v v' : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r}

/-- The local sites of equal positions. -/
private def siteTo (h : v = v') :
    step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v) ≃
    step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v') :=
  Equiv.subtypeEquivRight fun a => by rw [h]

/-- The private words of equal positions. -/
def privTo (h : v = v') :
    ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) ≃
    ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v')) ×
      Private step.layout a.val.2) :=
  Equiv.sigmaCongr (step.siteTo h) fun _ => Equiv.refl _

/-- The local maps of equal positions. -/
def mapTo (h : v = v') : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃
    step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v') :=
  Equiv.sigmaCongr (step.siteTo h) fun _ => Equiv.refl _

/-- The immediate records of equal positions. -/
def recordsTo (h : v = v') : step.Records v ≃ step.Records v' :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr ((step.fiberTo h).prodCongr (Equiv.refl _))
    (Equiv.subtypeEquivRight fun a => by rw [h]))

/-- Transport along reflexivity fixes the private supply indices. -/
theorem privTo_rfl : step.privTo (v := v) rfl = Equiv.refl _ := by
  exact Equiv.ext fun _ => rfl

/-- Transport along reflexivity fixes the local maps. -/
theorem mapTo_rfl : step.mapTo (v := v) rfl = Equiv.refl _ := by
  exact Equiv.ext fun _ => rfl

/-- Transport along reflexivity fixes all three kinds of record. -/
theorem recordsTo_rfl : step.recordsTo (v := v) rfl = Equiv.refl _ := by
  apply Equiv.ext
  rintro (s | h | a) <;> rfl

variable {w : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r} (a t : BitString r)
  (hv : shiftNum a w = v) (hv' : shiftNum (a + t) w = shiftNum t v)

private theorem site_cocycle
    (x : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm w)) :
    step.localSiteShift t v (step.siteTo hv (step.localSiteShift a w x)) =
      step.siteTo hv' (step.localSiteShift (a + t) w x) :=
  Subtype.ext (Prod.ext (Subtype.ext (shiftDart_shiftDart a t x.val.1.val)) rfl)

/-- Two successive translations of private supply words act by their sum. -/
theorem privShift_add
    (x : (b : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm w)) ×
      Private step.layout b.val.2) :
    step.privShift t v (step.privTo hv (step.privShift a w x)) =
      step.privTo hv' (step.privShift (a + t) w x) :=
  Sigma.ext (step.site_cocycle a t hv hv' x.1) HEq.rfl

/-- Two successive translations of local maps act by their sum. -/
theorem localMapShift_add
    (x : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm w)) :
    step.localMapShift t v (step.mapTo hv (step.localMapShift a w x)) =
      step.mapTo hv' (step.localMapShift (a + t) w x) :=
  Sigma.ext (step.site_cocycle a t hv hv' x.1) HEq.rfl

/-- Two successive translations of immediate record keys act by their sum. -/
theorem recordsShift_add (x : step.Records w) :
    step.recordsShift t v (step.recordsTo hv (step.recordsShift a w x)) =
      step.recordsTo hv' (step.recordsShift (a + t) w x) := by
  rcases x with i | ⟨u, s⟩ | ⟨⟨p, m, k⟩, hm⟩
  · rfl
  · exact congrArg (fun y => Sum.inr (Sum.inl (y, s)))
      (step.fiberShift_add a t hv hv' u)
  · refine congrArg (fun y => Sum.inr (Sum.inr y)) (Subtype.ext ?_)
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext (shiftDart_shiftDart a t m.val)) rfl))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
