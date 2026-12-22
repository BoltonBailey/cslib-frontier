/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnerQuery
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkSlotComparison

/-!
# Endpoint addresses of the three physical motif roles

The old CD arc has a source and a routed target. Its source thickness chooses which is C and
which is D, including the thin–thin case. The merged and opposite positions come from reading
C with the two possible layouts. The remote position comes from D with the selected layout.
The theorem `roleSite_owner` uses `roleLayout` and `roleAtTarget` to make these choices.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Layout bit passed to the old position's owner query for this role. -/
def roleLayout (first : Bool) : Site → Bool
  | .opposite => !first
  | _ => first

/-- True when the role reads the routed CD target, false when it reads the original source. -/
def roleAtTarget (thick : Bool) : Site → Bool
  | .remote => !thick
  | _ => thick

/-- The two numerical arguments of the existing native placement query give the actual
role position. The original arc and its routed image are taken on the numbered graph. -/
theorem roleSite_owner (m : step.geometry.Motif) (role : Site) :
    let arc := step.motifArc m
    let old := if roleAtTarget (step.geometry.thick m.val) role then A.route arc else arc
    (compactPosition (step.geometry.roleSite step.layout m role)).val =
      (step.layoutOwner (roleLayout step.layout role) (site old)).val := by
  let G := step.geometry
  let num := step.inputNumbering
  let arc := step.motifArc m
  have owner (first : Bool) (v : Fin n × BitString (shrinkBits j r)) :
      (step.layoutOwner first v).val =
        (compactPosition (G.relocate first (num.nodes v))).val := by
    rw [compactPosition_val]
    rfl
  have src (first : Bool) : (step.layoutOwner first (site arc)).val =
      (compactPosition (G.place first m.val)).val := by
    rw [owner, ← num.source_eq, relocate_oldPosition]
    exact congrArg (fun e => (compactPosition (G.place first e)).val)
      (num.edges.apply_symm_apply _)
  have dst (first : Bool) : (step.layoutOwner first (site (A.route arc))).val =
      (compactPosition (G.place first (G.move m.val))).val := by
    rw [owner]
    change (compactPosition (G.relocate first (num.nodes ((site ∘ A.route) arc)))).val = _
    rw [← num.target_eq]
    change (compactPosition (G.relocate first (oldPosition (G.move (num.edges arc))))).val = _
    rw [relocate_oldPosition]
    exact congrArg (fun e => (compactPosition (G.place first (G.move e))).val)
      (num.edges.apply_symm_apply _)
  cases role <;> cases h : G.thick m.val <;>
    simp [roleSite, ← G.place_thinEnd, roleAtTarget, roleLayout, thinEnd, otherEnd, G, h,
      arc, src, dst]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
