/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress

/-!
# Read the weight of the recovered terminal tick

## Main results

* `physical_exec` runs the terminal weight check from the actual outgoing port
  or the initial header for a trace with no active ticks. Off the final lane
  neither memory image nor any address bound is needed.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal

open Layers Clock RowAdjacency

private theorem recovered_row {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h)
    (src : Offset low → BitString (tickWidth r k w + memoryWidth h low w)) (o : Offset low) :
    field pre cap (@Tick.row r k w) (fun _ => start) l (recoverTicks pre cap l src) o =
      if pre ≤ (Batcher.row l o).val ∧ (Batcher.row l o).val < pre + t then
        rowPart (src o ∘ Fin.castAdd (memoryWidth h low w)) else start := by
  unfold field
  dsimp only
  split_ifs with ho
  · have he : position pre cap ⟨(Batcher.row l o).val - pre, by omega⟩ = Batcher.row l o :=
      Fin.ext (by dsimp [position]; omega)
    simp [recoverTicks, he, Batcher.coordinates_row, Tick.row]
  · rfl

/-- The initial header is used only on a zero-tick trace. Otherwise layer zero
of the outgoing port contains the claimed final row. -/
theorem physical_exec {h low t r k w base m : ℕ} (v : Position h)
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : PublicWiring.Row r k) (fixedAt : ℕ)
    (mem : ℕ → ℕ) (out : Bool → Port h low r k w → Bool) :
    let q := Batcher.coordinates h low (finalPos h low)
    let p := physicalSchedule h low r k w
    let P := RelayScan.physical v.1 low (tickWidth r k w + memoryWidth h low w) base
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask p) v.1 out)
    let atWord := if t = 0 then fixedAt else BucketCompare.wordBase p v.1 P.outBase 0 q.2
    Fits m 1 →
    (v.2 = q.1 → Fits m (atWord + k + k) ∧ k ≤ m) →
    (v.2 = q.1 → t ≠ 0 → ∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (v.2 = q.1 → t = 0 → ∀ j : Fin ((r + 2) * k),
      mem (fixedAt + j.val) = (packedRow start j).toNat) →
    ∃ y, ExecWithin m code (initial atWord k (decide (v.2 = q.1)) mem) y (22 * k + 9) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      y.regs verdict = lastWeight pre cap start haltOne v.2 (recoverTicks pre cap.le v.2 src) := by
  intro q p P src atWord one room ports fixed
  apply exec pre cap start v.2 (recoverTicks pre cap.le v.2 src) atWord mem one
  intro last
  have qr : (Batcher.row v.2 q.2).val = 2 ^ (h + low) - 1 :=
    last ▸ congrArg Fin.val ((Batcher.coordinates h low).symm_apply_apply (Clock.finalPos h low))
  let before := if t = 0 then pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
    else src q.2 ∘ Fin.castAdd (memoryWidth h low w)
  have row : field pre cap.le (@Tick.row r k w) (fun _ => start) v.2
      (recoverTicks pre cap.le v.2 src) q.2 = rowPart before := by
    rw [recovered_row]
    by_cases ht : t = 0
    · rw [ite_eq_right (by omega), show before = _ from ite_eq_left ht, row_pack]
    · have := Nat.two_pow_pos (h + low)
      rw [ite_eq_left (by omega), show before = _ from ite_eq_right ht]
  have image : PackedFieldScan.bits mem atWord ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) := by
    funext j
    have read {n : ℕ} {b : Bool} (h : n = b.toNat) : decide (n = 1) = b := by
      cases b <;> simp [h]
    by_cases ht : t = 0
    · simpa only [PackedFieldScan.bits, atWord, ht, ite_true, before,
        Function.comp_apply, pack, Fin.append_left] using read (fixed last ht j)
    · let b := Fin.castAdd (memoryWidth h low w)
        (Fin.castAdd (EventOutput.outputWidth w) (Fin.castAdd (w + 1) j))
      have cell := BucketCompare.wordBase_read p v.1 P.outBase 0 q.2 mem out (ports last ht) b
      simpa only [PackedFieldScan.bits, atWord, ht, ite_false, before, Function.comp_apply,
        b, Fin.val_castAdd, src, FreeInput.input] using read cell
  refine ⟨(room last).1, (room last).2, ?_⟩
  rw [row]
  have h₀ := Chronological.Header.block_read mem before image (0 : Fin (r + 2))
  have h₁ := Chronological.Header.block_read mem before image (0 : Fin (r + 1)).succ
  simp only [Fin.val_zero, Nat.zero_mul, Nat.add_zero] at h₀
  simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mul] at h₁
  rw [h₀, h₁]
  exact ⟨rfl, rfl⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketTerminal
