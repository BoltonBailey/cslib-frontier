/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOrderedBundleTable

/-!
# From physical bundle descriptors to numbered motif rows

The native piece pass emits a four-word record at each CD offset of a bundle.
The admission pass uses the flat motif number. The two views agree on both
demand widths and on the ordinal of the original CD arc.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Q" => quarter (2 ^ j)

/-- Reindex the three fields used by admission. The first word of each descriptor
is an AB offset and can be arbitrary here. -/
theorem motifDescriptor_read (demand : step.geometry.Motif → Demand → ℕ)
    (mem : ℕ → ℕ) (dst : ℕ)
    (pieces : ∀ b (i : Fin (3 * Q)),
      let v := bundleNumber n j r b
      let a := dst + v.val * (4 * (3 * Q)) + 4 * i.val
      let m := (relativeBundleOrder step.geometry).motifOrder (b, i)
      mem (a + 1) = demand m .ab ∧
        mem (a + 2) = (step.orderedAt v ⟨Q + i.val, by
          have := i.isLt; unfold bundleStride; omega⟩).val.val ∧
        mem (a + 3) = demand m .cd)
    (t : Fin (bundleCount n j r * (3 * Q))) :
    let a := dst + t.val * 4
    mem (a + 1) = demand (step.motifAt t) .ab ∧
      mem (a + 3) = demand (step.motifAt t) .cd ∧
      mem (a + 2) = (arcNumber n _ _ (step.motifArc (step.motifAt t))).val := by
  obtain ⟨m, rfl⟩ := step.motifAt.symm.surjective t
  obtain ⟨⟨b, i⟩, rfl⟩ := (relativeBundleOrder step.geometry).motifOrder.surjective m
  have addr : dst + ((bundleNumber n j r b).val * (3 * Q) + i.val) * 4 =
      dst + (bundleNumber n j r b).val * (4 * (3 * Q)) + 4 * i.val := by
    rw [Nat.add_mul]; ac_rfl
  simp only [Equiv.apply_symm_apply, step.motifAt_index, addr]
  obtain ⟨ab, arc, cd⟩ := pieces b i
  refine ⟨ab, cd, arc.trans (congrArg Fin.val ?_)⟩
  refine (step.orderedAt_ordinal b (.inr i)).trans ?_
  rw [Sum.elim_inr]
  generalize relativeBundleOrder step.geometry = O
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
