/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftNumbering
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftGeometry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement

/-!
# Lane translations across vertex shrinkage

Extend a residual lane by zeros on the mask, slot and tag coordinates.
The numbered placement then intertwines input and output translations.
Restrict the input permutation to obtain an equivalence of owner fibers.
`shrinkLaneEmbed_add` gives the input shift for a sum of lanes.
`fiberShift_add` uses `fiberTo` to compare the two routes between owner fibers.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout BitString

/-- A remaining lane as an input lane of a shrinking level, with zero mask, slot and tag bits. -/
@[expose] def shrinkLaneEmbed (j r : ℕ) (t : BitString r) : BitString (shrinkBits j r) :=
  Fin.append 0 (Fin.append 0 (Fin.append 0 t))

private theorem append_zero_add {α : Type*} [AddZeroClass α] {m k : ℕ} (a b : Fin k → α) :
    Fin.append (0 : Fin m → α) (a + b) = Fin.append 0 a + Fin.append 0 b := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The embedding of a remaining lane into a shrinking level is additive. -/
theorem shrinkLaneEmbed_add (j r : ℕ) (a b : BitString r) :
    shrinkLaneEmbed j r (a + b) = shrinkLaneEmbed j r a + shrinkLaneEmbed j r b := by
  simp only [shrinkLaneEmbed, append_zero_add]

/-- Adding an embedded remaining lane translates only the remaining lane of the split. -/
theorem readShrinkLane_add_embed {j r : ℕ} (t : BitString r) (g : BitString (shrinkBits j r)) :
    readShrinkLane j r (g + shrinkLaneEmbed j r t) =
      let (mask, slot, tag, suffix) := readShrinkLane j r g
      (mask, slot, tag, suffix + t) := by
  have hf {a b : ℕ} (x y : BitString (a + b)) : fstBits (x + y) = fstBits x + fstBits y := rfl
  have hs {a b : ℕ} (x y : BitString (a + b)) : sndBits (x + y) = sndBits x + sndBits y := rfl
  change (fstBits (g + shrinkLaneEmbed j r t),
      BitString.equivFin j (fstBits (sndBits (g + shrinkLaneEmbed j r t))),
      toZModSpace (Fin (tagBits (2 ^ j))) (fstBits (sndBits (sndBits (g + shrinkLaneEmbed j r t)))),
      sndBits (sndBits (sndBits (g + shrinkLaneEmbed j r t)))) = _
  simp only [hf, hs, shrinkLaneEmbed, fstBits_append, sndBits_append, add_zero]
  rfl

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (t : BitString r)

local notation "embed" => shrinkLaneEmbed j r t

/-! ### The two numberings -/

theorem inputNodes_shiftNum (u : Fin n × BitString (shrinkBits j r)) :
    step.inputNumbering.nodes (shiftNum embed u) = shiftOld t (step.inputNumbering.nodes u) :=
  Prod.ext rfl (readShrinkLane_add_embed t u.2)

theorem inputEdges_shiftNum (a : Arc n (2 ^ j) (shrinkBits j r)) :
    step.inputNumbering.edges (shiftNum embed a) = shiftDart t (step.inputNumbering.edges a) :=
  Prod.ext rfl (readShrinkLane_add_embed t a.2)

theorem inputEdges_symm_shiftDart
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    step.inputNumbering.edges.symm (shiftDart t e) =
      shiftNum embed (step.inputNumbering.edges.symm e) :=
  step.inputNumbering.edges.injective (by
    rw [Equiv.apply_symm_apply, inputEdges_shiftNum, Equiv.apply_symm_apply])

/-- The physical position of a translated numbered output position. -/
theorem here_shiftNum (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    step.outputNumbering.nodes.symm (shiftNum t v) =
      shiftPosition t (step.outputNumbering.nodes.symm v) := rfl

theorem outputNodes_shiftPosition
    (p : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r)) :
    step.outputNumbering.nodes (shiftPosition t p) = shiftNum t (step.outputNumbering.nodes p) :=
  rfl

/-- **The vertex placement commutes with translation.** -/
theorem place_shiftNum (u : Fin n × BitString (shrinkBits j r)) :
    step.place (shiftNum embed u) = shiftNum t (step.place u) := by
  simp only [place, inputNodes_shiftNum, relocate_laneShift _ step.commute,
    outputNodes_shiftPosition]

/-- The output numbering commutes with translation. -/
theorem outputEdges_shiftSlot (a : step.geometry.PaddedSlot step.layout out) :
    step.outputNumbering.edges (step.geometry.shiftSlot t a) =
      shiftNum t (step.outputNumbering.edges a) := by
  let _ := step.geometry.compactIdentifierOrder supplyOrder step.layout out
  have h := step.geometry.relativeSlots_shift step.commute step.layout true
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))) t a
  change GeometryNumbering.darts _ (baseCoordinates (step.geometry.relativeSlots step.commute
      step.layout true _ (step.geometry.shiftSlot t a))) = _
  rw [h]
  rfl

/-! ### The correspondences at a position and its translate -/

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)

/-- The fiber of a position and the fiber of its translate. -/
@[expose] def fiberShift : {u // step.place u = v} ≃ {u // step.place u = shiftNum t v} :=
  Equiv.subtypeEquiv (shiftNum embed) fun u => by
    rw [step.place_shiftNum]
    exact (shiftNum t).injective.eq_iff.symm

theorem fiberEquiv_fiberShift (u : {u // step.place u = v}) :
    (step.fiberEquiv (shiftNum t v) (step.fiberShift t v u)).val =
      shiftOld t (step.fiberEquiv v u).val :=
  step.inputNodes_shiftNum t u.val

/-- Relabel the owner fiber along an equality of target positions. -/
@[expose] def fiberTo {v v' : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r} (h : v = v') :
    {u // step.place u = v} ≃ {u // step.place u = v'} :=
  Equiv.subtypeEquivRight fun _ => by rw [h]

variable {w v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r}

/-- Transporting an owner by two successive lane shifts gives the owner
obtained by shifting once by the sum, after identifying target positions. -/
theorem fiberShift_add (a t : BitString r) (hv : shiftNum a w = v)
    (hv' : shiftNum (a + t) w = shiftNum t v) (u : {u // step.place u = w}) :
    step.fiberShift t v (step.fiberTo hv (step.fiberShift a w u)) =
      step.fiberTo hv' (step.fiberShift (a + t) w u) :=
  Subtype.ext (by
    change shiftNum (shrinkLaneEmbed j r t) (shiftNum (shrinkLaneEmbed j r a) u.val) =
      shiftNum (shrinkLaneEmbed j r (a + t)) u.val
    rw [shrinkLaneEmbed_add]
    exact Prod.ext rfl (add_assoc _ _ _))

end ShrinkVertexStep

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
