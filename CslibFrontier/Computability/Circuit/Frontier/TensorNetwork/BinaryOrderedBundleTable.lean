/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcRanks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable

/-!
# Flat addresses of the ordered fibers of all shrinking bundles

The native stable gather and the weighted physical order enumerate the same
fiber. Reindexing each bundle separately gives one permutation of the whole
table, including bundles whose surviving source lane is nonzero.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout PlacementTable

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Number of thick and CD positions stored at each physical bundle. -/
abbrev bundleStride (j : ℕ) := 4 * quarter (2 ^ j)

/-- The weighted sublist order indexed by a numeric bundle and physical offset. -/
def orderedAt (v : Fin (bundleCount n j r)) : Fin (bundleStride j) ≃ {u // step.arcGroup u = v} :=
  let b := (bundleNumber n j r).symm v
  let G := step.orderedBundle b
  (finCongr (by unfold bundleStride; omega)).trans (G.trans (Equiv.subtypeEquivRight
    (fun u => by rw [(bundleNumber n j r).apply_symm_apply])))

local notation "Q" => quarter (2 ^ j)
local notation "Bundles" => Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)

private theorem orderedAt_val (b : Bundles) (i : Fin (Q + 3 * Q)) :
    ((step.orderedAt (bundleNumber n j r b))
      (i.cast (by unfold bundleStride; omega))).val =
      (step.orderedBundle b i).val :=
  congrArg (fun b' => (step.orderedBundle b' i).val) ((bundleNumber n j r).symm_apply_apply b)

/-- Reading either part of the physical bundle gives the original arc ordinal. -/
theorem orderedAt_ordinal (b : Bundles) (x : Fin Q ⊕ Fin (3 * Q)) :
    let O := relativeBundleOrder step.geometry
    (step.orderedAt (bundleNumber n j r b)
      ((finSumFinEquiv x).cast (by unfold bundleStride; omega))).val =
      arcNumber n _ _ (step.inputNumbering.edges.symm (Sum.elim (O.abArc b) (O.cdArc b) x)) := by
  dsimp only
  rw [step.orderedAt_val b (finSumFinEquiv x), step.orderedBundle_val]
  generalize relativeBundleOrder step.geometry = O
  cases x <;> rfl

/-- Old ordinal at one flat row in the native stable gather. -/
def gatheredArc (i : Fin (bundleCount n j r * bundleStride j)) : Fin (arcCount n j r) :=
  let read (p : Fin (bundleCount n j r) × Fin (bundleStride j)) :=
    (sourceAt step.arcGroup step.card_arcGroup p.1 p.2).val
  read (finProdFinEquiv.symm i)

/-- A flat gathered row stores the original ordinal of its bundle member. -/
theorem gatheredArc_pair (v : Fin (bundleCount n j r)) (h : Fin (bundleStride j)) :
    step.gatheredArc (finProdFinEquiv (v, h)) =
      (sourceAt step.arcGroup step.card_arcGroup v h).val := by
  unfold gatheredArc
  rw [Equiv.symm_apply_apply]

/-- The destination of every gathered entry, retaining its bundle and changing only its offset. -/
def orderedDestination : Equiv.Perm (Fin (bundleCount n j r * bundleStride j)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongrRight (fun v =>
    (sourceAt step.arcGroup step.card_arcGroup v).trans (step.orderedAt v).symm)).trans
      finProdFinEquiv)

/-- Reordering within a bundle preserves its number and returns the physical rank. -/
theorem orderedDestination_pair (v : Fin (bundleCount n j r)) (h : Fin (bundleStride j)) :
    step.orderedDestination (finProdFinEquiv (v, h)) =
      finProdFinEquiv (v, (step.orderedAt v).symm
        (sourceAt step.arcGroup step.card_arcGroup v h)) := by
  simp only [orderedDestination, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongrRight_apply]

/-- The entire fixed-stride region contains one cell per original numbered dart. -/
theorem bundle_table_size (n j r : ℕ) : bundleCount n j r * bundleStride j = arcCount n j r := by
  have div : 4 ∣ 2 ^ (2 * 2 ^ j + 1) * 2 ^ j := by
    have pos := Nat.one_le_two_pow (n := j)
    exact dvd_mul_of_dvd_left (show 2 ^ 2 ∣ 2 ^ (2 * 2 ^ j + 1) from pow_dvd_pow 2 (by omega)) _
  unfold bundleStride quarter arcCount bundleCount
  rw [Nat.mul_div_cancel' div, shrink_positions]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
