/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Read the true old half-wire of a prepared CD demand

C uses the thin end of the actual CD arc. D uses its other end. The oriented
old record at that endpoint is the very old value which the map demand pads.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

/-- The interior CD convention chooses C on true and D on false. -/
def cdParty (atC : Bool) : Party := if atC then .c else .d

/-- The physical old half-wire is incoming when the required endpoint is the routed one. -/
def cdIncoming (m : G.Motif) (atC : Bool) : Bool :=
  if atC then G.thick m.val else !G.thick m.val

/-- The actual representative of the selected old endpoint, including its incident slot. -/
def cdDart (m : G.Motif) (atC : Bool) : Dart X T L d :=
  if G.cdIncoming m atC then G.move m.val else m.val

/-- The CD argument owner is the same packed position as the party's map record. -/
private theorem cdDart_owner (m : G.Motif) (atC first : Bool) :
    G.relocate first (oldPosition (G.cdDart m atC)) =
      G.roleSite first m (site first (cdParty atC)) := by
  rw [relocate_oldPosition]
  cases atC
  · have other : G.cdDart m false = G.otherEnd m := by
      cases hh : G.thick m.val <;> simp [cdDart, cdIncoming, otherEnd, hh]
    rw [other]
    rfl
  · have thin : G.cdDart m true = G.thinEnd m := rfl
    rw [thin, G.place_thinEnd]
    rfl

variable (O : G.BundleOrder) (w : Dart X T L d → ℕ)

/-- In the demand's field tuple, the CD input is a single physical half-wire. -/
private theorem BundleOrder.fieldsAt_cd (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (atC : Bool) :
    (⟨targetWidth (O.demandAt w m) (cdParty atC),
      O.fieldsAt w (srcField x) (dstField x) m (cdParty atC)⟩ : PreparedWord) =
      if G.cdIncoming m atC then ⟨w (G.move.symm (G.move m.val)), dstField x (G.move m.val)⟩
      else ⟨w m.val, srcField x m.val⟩ := by
  let q := O.motifOrder.symm m
  have cd : O.cdArc q.fst q.snd = m.val :=
    congrArg Subtype.val (O.motifOrder.apply_symm_apply m)
  have incoming (a : Dart X T L d) :
      (⟨w a, G.move.symm_apply_apply a ▸ dstField x (G.move a)⟩ : PreparedWord) =
        ⟨w (G.move.symm (G.move a)), dstField x (G.move a)⟩ :=
    PreparedWord.reindex_eq G.move w (dstField x) a
  let sideD (a : Dart X T L d) : PreparedWord :=
    ⟨w a, if G.thick a then srcField x a else G.move.symm_apply_apply a ▸ dstField x (G.move a)⟩
  let sideC (a : Dart X T L d) : PreparedWord :=
    ⟨w a, if G.thick a then G.move.symm_apply_apply a ▸ dstField x (G.move a) else srcField x a⟩
  cases atC
  · change sideD (O.cdArc q.fst q.snd) = _
    rw [cd]
    cases hh : G.thick m.val
    · simpa only [sideD, cdIncoming, hh, Bool.false_eq_true, Bool.not_false, ite_true, ite_false]
        using incoming m.val
    · simp [sideD, cdIncoming, hh]
  · change sideC (O.cdArc q.fst q.snd) = _
    rw [cd]
    cases hh : G.thick m.val
    · simp [sideC, cdIncoming, hh]
    · simpa only [sideC, cdIncoming, hh, ite_true] using incoming m.val

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (atC : Bool)

/-- The exact numbered endpoint dart used for the CD's old half-slot. -/
def cdEndpoint : Arc n (2 ^ j) (shrinkBits j r) :=
  step.inputNumbering.edges.symm (step.geometry.cdDart m.motif atC)

/-- The endpoint belongs to the selected numbered tensor fiber. -/
theorem cdEndpoint_owner (partyEq : m.party = cdParty atC) :
    step.place (BinaryLane.site (step.cdEndpoint v m atC)) = v := by
  rw [step.place_site, cdEndpoint, Equiv.apply_symm_apply, ← relocate_oldPosition, cdDart_owner,
    ← partyEq, m.roleSite_eq, Equiv.apply_symm_apply]

/-- The demand reads the actual incoming or outgoing record of that old endpoint. -/
def cdHalfKey (partyEq : m.party = cdParty atC) : step.Records v :=
  let e := step.cdEndpoint v m atC
  let slot := e.slot
  step.halfKey v ⟨BinaryLane.site e, step.cdEndpoint_owner v m atC partyEq⟩
    (if step.geometry.cdIncoming m.motif atC then .inr slot else .inl slot)

variable (t : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))

/-- The canonical prepared record of an oriented old dart at the selected tensor. -/
def orientedHalfKey (incoming : Bool)
    (owner : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v) : step.Records v :=
  let slot := incidentSlot t
  step.halfKey v ((step.fiberEquiv v).symm ⟨oldPosition t, owner⟩)
    (if incoming then .inr slot else .inl slot)

variable {K : Type} [CommSemiring K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))

/-- A canonical old record reads the chosen side of its actual old dart. -/
theorem sourceWord_orientedHalf (incoming : Bool)
    (owner : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v) :
    let eval := step.preparedTerm N term S grid
    let w := (step.inputNetwork N).width
    let x := extendArgs h.1
    eval.sourceWord v h bits (step.orientedHalfKey v t incoming owner) =
      if incoming then ⟨w (step.geometry.move.symm t), dstField x t⟩
      else ⟨w t, srcField x t⟩ := by
  intro eval w x
  let u := (step.fiberEquiv v).symm ⟨oldPosition t, owner⟩
  let slot := incidentSlot t
  have uEq : step.fiberEquiv v u = ⟨oldPosition t, owner⟩ := Equiv.apply_symm_apply _ _
  have assigned : x (oldPosition t) = h.1 ⟨oldPosition t, owner⟩ := by
    simp [x, extendArgs, owner]
  cases incoming
  · change (⟨_, (h.1 (step.fiberEquiv v u)).1 slot⟩ : PreparedWord) =
      ⟨_, (x (oldPosition t)).1 slot⟩
    rw [uEq, assigned]
    rfl
  · change (⟨_, (h.1 (step.fiberEquiv v u)).2 slot⟩ : PreparedWord) =
      ⟨_, (x (oldPosition t)).2 slot⟩
    rw [uEq, assigned]
    rfl

/-- The literal old half-wire record contains exactly the unpadded CD argument at this party. -/
theorem sourceWord_cdHalf (partyEq : m.party = cdParty atC) :
    let eval := step.preparedTerm N term S grid
    let old := term.order.demandAt (step.inputNetwork N).width m.motif
    eval.sourceWord v h bits (step.cdHalfKey v m atC partyEq) =
      ⟨targetWidth old m.party,
        step.demandWord v N term (ContractionReads.actual _ _) h.1 m⟩ := by
  intro eval old
  let w := (step.inputNetwork N).width
  let x := extendArgs h.1
  have assigned : step.geometry.relocate step.layout
      (oldPosition (step.geometry.cdDart m.motif atC)) =
        step.outputNumbering.nodes.symm v := by
    rw [cdDart_owner, ← partyEq, m.roleSite_eq]
  have demand :
      (⟨targetWidth old m.party, step.demandWord v N term (ContractionReads.actual _ _) h.1 m⟩ :
        PreparedWord) =
      if step.geometry.cdIncoming m.motif atC then
        ⟨w (step.geometry.move.symm (step.geometry.move m.motif.val)),
          dstField x (step.geometry.move m.motif.val)⟩
      else ⟨w m.motif.val, srcField x m.motif.val⟩ := by
    change (⟨targetWidth old m.party, term.order.fieldsAt w (srcField x)
      (dstField x) m.motif m.party⟩ : PreparedWord) = _
    rw [partyEq]
    exact Geometry.BundleOrder.fieldsAt_cd term.order w x m.motif atC
  rw [demand]
  have reads := step.sourceWord_orientedHalf v (step.geometry.cdDart m.motif atC)
    N term S grid h bits (step.geometry.cdIncoming m.motif atC) assigned
  change eval.sourceWord v h bits (step.cdHalfKey v m atC partyEq) = _ at reads
  refine reads.trans ?_
  by_cases incoming : step.geometry.cdIncoming m.motif atC
  · have dart : step.geometry.cdDart m.motif atC = step.geometry.move m.motif.val :=
      ite_eq_left incoming
    simp only [ite_eq_left incoming]
    exact congrArg (fun a => (⟨w (step.geometry.move.symm a), dstField x a⟩ : PreparedWord)) dart
  · have dart : step.geometry.cdDart m.motif atC = m.motif.val := ite_eq_right incoming
    simp only [ite_eq_right incoming]
    exact congrArg (fun a => (⟨w a, srcField x a⟩ : PreparedWord)) dart

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
