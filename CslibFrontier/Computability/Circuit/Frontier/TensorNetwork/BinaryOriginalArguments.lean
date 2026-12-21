/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Reading both ends of an original wire after shrinking

A numbered old vertex supplies one incoming and one outgoing field per slot.
The original tensor reads the same bits with their original widths on the
corresponding numbered darts. Looplessness distinguishes the two reads.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

private theorem transport_packedWord {A : Type} (width : A → ℕ) {a b : A}
    (h : a = b) (word : BitString (width a)) :
    (⟨width b, h ▸ word⟩ : PreparedWord) = ⟨width a, word⟩ := by
  cases h
  rfl

private theorem oldAssignment_departure {X T L : Type} {d : ℕ}
    [DecidableEq X] [DecidableEq T] [DecidableEq L] (G : Geometry X T L d)
    (width : Dart X T L d → ℕ) (u : OldPosition X T L d) (args : G.OldArgs width u)
    (slot : Fin d) :
    G.oldAssignment width u args (incidentDart u slot) = args.1 slot := by
  cases u
  simp [Geometry.oldAssignment, incidentDart, oldPosition, incidentSlot]

private theorem oldAssignment_arrival {X T L : Type} {d : ℕ}
    [DecidableEq X] [DecidableEq T] [DecidableEq L] (G : Geometry X T L d)
    (width : Dart X T L d → ℕ) (u : OldPosition X T L d) (args : G.OldArgs width u)
    (slot : Fin d) (noLoop : oldPosition (G.move.symm (incidentDart u slot)) ≠ u) :
    G.oldAssignment width u args (G.move.symm (incidentDart u slot)) = args.2 slot := by
  let e := G.move.symm (incidentDart u slot)
  have hit : G.move e = incidentDart u slot := G.move.apply_symm_apply _
  have hAt : oldPosition (G.move e) = u := (congrArg oldPosition hit).trans (by cases u; rfl)
  have hSlot : incidentSlot (G.move e) = slot := (congrArg incidentSlot hit).trans (by cases u; rfl)
  change G.oldAssignment width u args e = _
  rw [Geometry.oldAssignment, dite_eq_right noLoop, dite_eq_left hAt]
  have hDart := (congrArg G.move.symm (incident_eq (G.move e) u hAt)).trans
    (G.move.symm_apply_apply e)
  exact eq_of_heq ((eqRec_heq (φ := fun a => BitString (width a)) hDart
    (args.2 (incidentSlot (G.move e)))).trans (congr_arg_heq args.2 hSlot))

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {K : Type} (N : A.Network K)
  (u : {u // step.place u = v})
  (args : step.geometry.OldArgs (step.inputNetwork N).width (step.fiberEquiv v u).val)

private theorem originalArguments_numberedWord (e : Arc n (2 ^ j) (shrinkBits j r)) :
    let num := step.inputNumbering
    let assignment := step.geometry.oldAssignment (step.inputNetwork N).width
      (step.fiberEquiv v u).val args
    (⟨N.width e, step.originalArguments N v (step.fiberEquiv v u) args e⟩ :
      PreparedWord) = ⟨(step.inputNetwork N).width (num.edges e), assignment (num.edges e)⟩ := by
  intro num assignment
  let transported (b) : BitString (N.width (num.edges.symm b)) := assignment b
  change (⟨N.width e, (Equiv.piCongrLeft' (fun a => BitString (N.width a)) num.edges).symm
    transported e⟩ : PreparedWord) = ⟨N.width (num.edges.symm (num.edges e)),
      transported (num.edges e)⟩
  rw [Equiv.piCongrLeft'_symm_apply]
  exact transport_packedWord N.width (num.edges.symm_apply_apply e) _

/-- The original callback reads the supplied departure half-field on that
same numbered dart. Equality of packed words includes equality of widths. -/
theorem originalArguments_departure (slot : Fin (2 ^ j)) :
    let a := ((u.val.1, slot), u.val.2)
    (⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩ : PreparedWord) =
      ⟨_, args.1 slot⟩ := by
  intro a
  apply (step.originalArguments_numberedWord v N u args a).trans
  let site := (step.fiberEquiv v u).val
  change (⟨(step.inputNetwork N).width (incidentDart site slot),
    step.geometry.oldAssignment (step.inputNetwork N).width site args (incidentDart site slot)⟩ :
    PreparedWord) = ⟨_, args.1 slot⟩
  rw [oldAssignment_departure]

/-- The original callback reads the supplied arrival half-field on the
inverse-routed dart. The level's loop-free base forces the arrival branch. -/
theorem originalArguments_arrival (slot : Fin (2 ^ j)) :
    let atSlot := ((u.val.1, slot), u.val.2)
    let a := A.route.symm atSlot
    (⟨N.width a, step.originalArguments N v (step.fiberEquiv v u) args a⟩ : PreparedWord) =
      ⟨_, args.2 slot⟩ := by
  intro atSlot a
  apply (step.originalArguments_numberedWord v N u args a).trans
  let num := step.inputNumbering
  let pos := (step.fiberEquiv v u).val
  let dest := incidentDart pos slot
  have route := (step.inputNumbering_route a).symm
  have arrives : A.route a = atSlot := A.route.apply_symm_apply atSlot
  have oldArc : num.edges a = step.geometry.move.symm dest := by
    apply step.geometry.move.injective
    rw [route, arrives, Equiv.apply_symm_apply]
    rfl
  have noLoop : oldPosition (step.geometry.move.symm dest) ≠ pos := by
    intro same
    rw [← oldArc, num.source_eq] at same
    have hSite : BinaryLane.site a = u.val := num.nodes.injective same
    have hOrigin := congrArg Prod.fst hSite
    have hTarget := congrArg (fun e => (BinaryLane.site e).1) arrives
    exact A.loopless a.1 (hTarget.trans hOrigin.symm)
  change (⟨(step.inputNetwork N).width (num.edges a),
    step.geometry.oldAssignment (step.inputNetwork N).width pos args (num.edges a)⟩ :
    PreparedWord) = _
  rw [oldArc, oldAssignment_arrival _ _ _ _ _ noLoop]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
