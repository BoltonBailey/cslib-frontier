/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSlotRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena

/-!
# Preserving admitted shrinking rows during child ranking

`Rows` records the cuts, motif identifiers, widths and piece assignments
left by admission. `Rows.of_frame` shows that the whole record survives
writes at or above the ranking workspace.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry SixPartyLayout ShrinkVertexStep

/-- Shrinking records retained for later reconstruction of the local contraction. -/
structure Rows {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (a : Arena) (width : step.geometry.Motif → Supply → ℕ)
    (network : A.Network K) (mem : ℕ → ℕ) : Prop where
  /-- The six fields of each physical slot. -/
  cuts : ∀ slot (col : Fin 6), mem (a.slots + (step.slotRow.symm slot).val * 6 + col.val) =
    NativeSlotRecord.fields step width slot col
  /-- The source arc of each motif. -/
  motif : ∀ i, mem (a.desc + i.val * 4 + 2) =
    (arcNumber n _ _ (step.motifArc (step.motifAt i))).val
  /-- All eight supply widths in layout order. -/
  supply : ∀ i (col : Fin 8), mem (a.desc + a.motifs * 4 + i.val * 8 + col.val) =
    width (step.motifAt i) (supplyOrder col)
  /-- The four-word descriptors encode the demand widths. -/
  demand : NativeGraphAdmission.DemandImage
    (fun i : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) =>
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork network).width
        (step.motifAt i))
    a.desc mem
  /-- The original wires and offsets agree with the network. -/
  pieces : NativePieceTable.PieceImage step network a.desc mem

variable {K : Type} {n j r out base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B}
    {width : step.geometry.Motif → Supply → ℕ} {network : A.Network K}
    {old newMem : ℕ → ℕ}

/-- Read a cut by its physical index in the slot table. -/
theorem Rows.slot {a : Arena} (rows : Rows step a width network old) :
    ∀ i (col : Fin 6), old (a.slots + Fin.val i * 6 + col.val) =
      NativeSlotRecord.fields step width (step.slotRow i) col := by
  intro i col
  simpa only [Equiv.symm_apply_apply] using rows.cuts (step.slotRow i) col

/-- Writes starting at the ranking workspace leave the admitted rows intact. -/
theorem Rows.of_frame (rows : Rows step (arena n j r out base) width network old)
    (frame : ∀ addr < (arena n j r out base).rankBase, newMem addr = old addr) :
    Rows step (arena n j r out base) width network newMem := by
  set a := arena n j r out base
  have size := slotRow_count n j r out step.layout
  change _ = a.count at size
  have slots : a.slots + a.count * 6 = a.rankBase := rfl
  have supplyEnd : a.desc + a.motifs * 4 + a.motifs * 8 ≤ a.slots := Nat.le_add_right ..
  have descriptor (addr : ℕ) (h : addr < a.desc + a.motifs * 4) : newMem addr = old addr :=
    frame addr (by omega)
  refine ⟨fun s col => ?_, fun k => ?_, fun k col => ?_,
    rows.demand.congr_prefix descriptor, rows.pieces.congr_prefix descriptor⟩
  · have h := (step.slotRow.symm s).isLt.trans_le size.le
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.cuts s col)
  · have h : k.val < a.motifs := k.isLt
    exact (frame _ (by omega)).trans (rows.motif k)
  · have h : k.val < a.motifs := k.isLt
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.supply k col)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
