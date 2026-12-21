/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalExpansion

/-!
# Evaluate a selected shrinking term through its numbered ownership fiber

The evaluator reconstructs the original numbered arguments from their half-wires.
It passes the original factor read through the actual relocation fiber and
evaluates the installed party maps on their chosen shared and private arguments.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type*} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)

/-- Present the old numbered network on the physical darts of the selected term. -/
@[expose] def inputNetwork : step.geometry.InputNetwork K :=
  step.inputNumbering.network N

variable [CommSemiring K]

/-- Every selected field fits the public bound propagated from the input widths. -/
theorem selected_supply_le {S : ShrinkGrid K} {R : ℕ}
    {pad} (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (bounded : ∀ e, N.width e ≤ R)
    (a : step.geometry.Motif) (e : Supply) : term.width a e ≤ (R + 1) * S.fieldFactor := by
  rw [grid.width_eq]
  exact S.supplyField_le term.order (step.inputNetwork N).width (fun arc => bounded _)
    a (grid.direction a) e (grid.choice a)

variable (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- Every numbered output width, including a padded slot, satisfies the selected field bound. -/
theorem selected_output_le {S : ShrinkGrid K} {R : ℕ}
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (bounded : ∀ e, N.width e ≤ R) :
    ∀ a, (step.outputNumbering.network term.network).width a ≤ (R + 1) * S.fieldFactor := by
  intro a
  change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
  rw [show term.width = fun m => (grid.choice m).width from funext grid.width_eq]
  exact S.paddedField_le term.order (step.inputNetwork N).width (fun _ => bounded _)
    step.layout grid.direction grid.choice (step.outputNumbering.edges.symm a)

/-- Arguments of an original coefficient on the numbered darts before this step. -/
@[expose] def originalArguments
    (u : {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v})
    (a : step.geometry.OldArgs (step.inputNetwork N).width u.val) :
    (e : Arc n (2 ^ j) (shrinkBits j r)) → BitString (N.width e) :=
  let input := step.inputNumbering
  (Equiv.piCongrLeft' _ input.edges).symm
    (step.geometry.oldAssignment (step.inputNetwork N).width u.val a)

variable {N} in
/-- The incident numbered arguments used at one position in a packed term. -/
@[expose] def packedArguments
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (e : step.geometry.IncidentSlots (first := step.layout) (out := out)
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) (step.outputNumbering.nodes.symm v)) :
    BitString (step.geometry.paddedWidth term.width e.val) :=
  ((Equiv.piCongrLeft' (fun e => BitString (term.network.width e))
    step.outputNumbering.edges).symm bits) e.val

/-- Evaluate the selected numbered term with callbacks to its actual old owners. -/
@[expose] noncomputable def termEvaluation
    (old : {u // step.place u = v} → ((e : Arc n (2 ^ j) (shrinkBits j r)) →
      BitString (N.width e)) → K)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) : K :=
  step.geometry.foldLocalMaps (first := step.layout) term.width (step.outputNumbering.nodes.symm v)
    (step.inputNetwork N).width
    (fun a u => old ((step.fiberEquiv v).symm u) (step.originalArguments N v u (a u)))
    (fun a y m => partyMaps term.order (step.inputNetwork N).width term.width term.entry
      (extendArgs a) m.motif m.party (step.geometry.localMapInput term.width term.kept_pos
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) _
        (step.packedArguments term v bits) y m))

/-- With the original tensors as callbacks the numbered evaluation gives the output entry. -/
theorem termEvaluation_eq
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    step.termEvaluation N term v (fun u => N.tensor u.val) bits =
      (step.outputNumbering.network term.network).tensor v bits := by
  exact (step.geometry.packedTensor_eq_sum_localMaps term.width term.kept_pos
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) _
    (step.packedArguments term v bits) term.order (step.inputNetwork N).width
    (step.geometry.inputTensor (step.inputNetwork N)) term.entry).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
