/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping

/-!
# Numbering weighted motifs in physical descriptor order

`motifAt` enumerates the CD slots within each bundle. `motifAt_index` recovers the
physical offset. By `motifArc_at_eq`, the row selects the same original arc for
every step from the same level, even when the output degree changes.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)

/-- The physical descriptor rows enumerate the actual motifs of the shrinking geometry. -/
def motifAt : Fin (bundleCount n j r * (3 * Q)) ≃ step.geometry.Motif :=
  (finProdFinEquiv.symm.trans ((bundleNumber n j r).symm.prodCongr (Equiv.refl _))).trans
    (relativeBundleOrder step.geometry).motifOrder

/-- The row of the paired CD slot is exactly its offset in the descriptor scan. -/
theorem motifAt_index (b) (i : Fin (3 * Q)) :
    (step.motifAt.symm ((relativeBundleOrder step.geometry).motifOrder (b, i))).val =
      (bundleNumber n j r b).val * (3 * Q) + i.val := by
  simp [motifAt, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Original outgoing numbered arc of the physical CD motif. -/
def motifArc (m : step.geometry.Motif) : Arc n (2 ^ j) (shrinkBits j r) :=
  step.inputNumbering.edges.symm m.val

/-- The descriptor may be built before a payload or its layout has been selected. -/
theorem motifArc_at_eq {out' : ℕ} {B' : Level (n * 2 ^ tagBits (2 ^ j)) out' r}
    (other : ShrinkVertexStep A B')
    (t : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    step.motifArc (step.motifAt t) = other.motifArc (other.motifAt t) := by
  obtain ⟨G, canon, first, route⟩ := step
  obtain ⟨H, same, first', route'⟩ := other
  subst G
  subst H
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
