/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftGeometry
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder

/-!
# Lane translation on the shrinking descriptor tape

Translate a bundle while preserving its within-bundle index. The resulting
row permutation is an involution even for empty rows. For the physical
motif count it intertwines row lookup with translation of the motif.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

/-- Permute descriptor rows by translating the bundle and leaving the local index fixed. -/
@[expose] def rowShift (n j r Q : ℕ) (t : BitString r) : Equiv.Perm (Fin (bundleCount n j r * Q)) :=
  let move := ((bundleNumber n j r).symm.trans (positionShift t)).trans (bundleNumber n j r)
  (finProdFinEquiv.symm.trans (move.prodCongr (Equiv.refl _))).trans finProdFinEquiv

theorem rowShift_involutive (n j r Q : ℕ) (t : BitString r) :
    Function.Involutive (rowShift n j r Q t) := by
  intro i
  have twice (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
      shiftPosition t (shiftPosition t b) = b := by
    obtain ⟨x, k, g⟩ := b
    simp [shiftPosition, add_assoc]
  simp only [rowShift, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply, positionShift, Equiv.coe_fn_mk, twice, Equiv.refl_apply,
    Prod.mk.eta, Equiv.apply_symm_apply]

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The translated motif of a motif of the relative bundle order. -/
private theorem shiftMotif_motifOrder (t : BitString r)
    (p : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) ×
      Fin (3 * quarter (2 ^ j))) :
    step.geometry.shiftMotif t ((relativeBundleOrder step.geometry).motifOrder p) =
      (relativeBundleOrder step.geometry).motifOrder (shiftPosition t p.1, p.2) :=
  (relativeBundleOrder step.geometry).motifOrder.symm.injective (by
    rw [motifOrder_laneShift _ step.commute, Equiv.symm_apply_apply, Equiv.symm_apply_apply])

/-- Translating the row selects the translated motif in the relative bundle order. -/
theorem motifAt_rowShift (t : BitString r)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    step.motifAt (rowShift n j r (3 * quarter (2 ^ j)) t i) =
      step.geometry.shiftMotif t (step.motifAt i) := by
  simp only [motifAt, rowShift, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.symm_apply_apply, Equiv.refl_apply]
  rw [shiftMotif_motifOrder]
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
