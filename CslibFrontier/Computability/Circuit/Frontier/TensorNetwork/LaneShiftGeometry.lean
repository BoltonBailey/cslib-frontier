/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkSlotTranslations
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# Lane translations of shrinking geometry

The remaining lane can move without changing the first two coordinates
of a bundle, the orientation of a CD endpoint or the thick-wire predicate.
When routing commutes with translation, record sites and old tensor
placements move by the same amount.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d : ℕ} [AddGroup T] (G : Geometry X T L d)

/-- Shift only the last lane of an old position. -/
def shiftOld [Add L] (t : L) : OldPosition X T L d → OldPosition X T L d
  | (x, mask, h, k, g) => (x, mask, h, k, g + t)

/-- Translation permutes positions, including bundles with first coordinate in `X × Fin d`. -/
def positionShift [AddGroup L] (t : L) : Equiv.Perm (Position X T L) where
  toFun := shiftPosition t
  invFun := shiftPosition (-t)
  left_inv b := by obtain ⟨a, k, g⟩ := b; simp [shiftPosition]
  right_inv b := by obtain ⟨a, k, g⟩ := b; simp [shiftPosition]

/-- Translation of the remaining lane as a permutation of the motifs. -/
def motifShift [AddGroup L] (t : L) : Equiv.Perm G.Motif where
  toFun := G.shiftMotif t
  invFun := G.shiftMotif (-t)
  left_inv m := Subtype.ext (shiftDart_neg t m.val)
  right_inv m := Subtype.ext (by
    change shiftDart t (shiftDart (-t) m.val) = m.val
    simpa using shiftDart_neg (-t) m.val)

variable [Add L]

private theorem key_laneShift (t : L) (e : Dart X T L d) :
    G.key (shiftDart t e) = shiftPosition t (G.key e) := by
  obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
  rfl

omit [AddGroup T] in
private theorem thick_laneShift (t : L) (e : Dart X T L d) :
    G.thick (shiftDart t e) = G.thick e := by
  obtain ⟨⟨x, i⟩, mask, h, k, g⟩ := e
  rfl

omit [AddGroup T] in
private theorem representative_laneShift (t : L) (u : OldPosition X T L d) :
    representative (shiftOld t u) = shiftDart t (representative u) := by
  obtain ⟨x, mask, h, k, g⟩ := u
  rfl

omit [AddGroup T] in
/-- An incident slot translates with its old position. -/
theorem incidentDart_laneShift (t : L) (u : OldPosition X T L d) (i : Fin d) :
    incidentDart (shiftOld t u) i = shiftDart t (incidentDart u i) := by
  obtain ⟨x, mask, h, k, g⟩ := u
  rfl

omit [AddGroup T] in
/-- Translation preserves which CD endpoint uses the incoming wire. -/
theorem cdIncoming_laneShift (t : L) (m : G.Motif) (atC : Bool) :
    G.cdIncoming (G.shiftMotif t m) atC = G.cdIncoming m atC := by
  unfold cdIncoming
  change (if atC then G.thick (shiftDart t m.val) else !G.thick (shiftDart t m.val)) = _
  rw [G.thick_laneShift]

variable (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t)
include commutes

omit [AddGroup T] in
/-- Inverse routing commutes with translation. -/
theorem move_symm_laneShift (t : L) (e : Dart X T L d) :
    G.move.symm (shiftDart t e) = shiftDart t (G.move.symm e) := by
  apply G.move.injective
  rw [Equiv.apply_symm_apply, G.move_laneShift commutes, Equiv.apply_symm_apply]

/-- The bundle of a motif translates with the motif. -/
theorem assignedBundle_laneShift (t : L) (m : G.Motif) :
    G.assignedBundle (G.shiftMotif t m) = shiftPosition t (G.assignedBundle m) := by
  unfold assignedBundle
  rw [G.thinEnd_laneShift commutes, key_laneShift]

/-- Record placement commutes with translation. -/
theorem recordSite_laneShift {I : Type*} {R : I → Type*} (first : Bool) (label : I → Site)
    (t : L) (i : I) (m : G.Motif) (k : R i) :
    G.recordSite first label ⟨i, G.shiftMotif t m, k⟩ =
      shiftPosition t (G.recordSite first label ⟨i, m, k⟩) :=
  G.roleSite_laneShift commutes first t m (label i)

/-- Old positions move to the translated packed positions. -/
theorem relocate_laneShift (first : Bool) (t : L) (u : OldPosition X T L d) :
    G.relocate first (shiftOld t u) = shiftPosition t (G.relocate first u) := by
  unfold relocate
  rw [representative_laneShift, G.place_laneShift commutes]

omit [AddGroup T] in
/-- The old CD endpoint of a translated motif is the translated endpoint. -/
theorem cdDart_laneShift (t : L) (m : G.Motif) (atC : Bool) :
    G.cdDart (G.shiftMotif t m) atC = shiftDart t (G.cdDart m atC) := by
  unfold cdDart
  rw [cdIncoming_laneShift]
  split
  · exact G.move_laneShift commutes t m.val
  · rfl

omit commutes [AddGroup T] in
/-- Shifting the source dart preserves thickness at both ends of the wire. -/
def shiftHeavy (t : L) (a : G.Heavy) : G.Heavy := ⟨shiftDart t a.val, a.property⟩

omit commutes [AddGroup T] in
/-- A translated thick wire belongs to the translated bundle. -/
theorem heavyBundle_laneShift (t : L) (a : G.Heavy) :
    G.heavyBundle (G.shiftHeavy t a) = shiftPosition t (G.heavyBundle a) := by
  obtain ⟨⟨⟨x, i⟩, mask, h, k, g⟩, _⟩ := a
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
