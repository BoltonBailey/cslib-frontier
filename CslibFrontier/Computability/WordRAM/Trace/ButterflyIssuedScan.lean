/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralScan
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Check the clipped literal slice in a strided bucket

## Main results

* `exec_issued` checks exactly the rows before the first active tick.
  Its address bounds use the clipped source rectangle and the actual local tape.
  Rows outside that rectangle need no source image.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan

open Layers Clock

private theorem row_time {h low : ℕ} (l : Lane h) (o : Offset low) :
    (Batcher.row l o).val = l.val * 2 ^ low + o.val :=
  (Nat.add_comm ..).trans (congrArg (· + o.val) (Nat.mul_comm ..))

private theorem tape_bounds {m pad n base size i tape w : ℕ}
    (room : Fits m (tape + LiteralSlices.count pad n base size * w))
    (lo : base ≤ i) (hi : i < base + size) (stop : i < pad + n) (hit : pad ≤ i) :
    let first := pad + LiteralSlices.cut pad n base
    first ≤ i ∧ Fits m (tape + (i - first + 1) * w) := by
  intro first
  have inside : LiteralSlices.cut pad n base ≤ i - pad ∧
      i - pad < LiteralSlices.cut pad n base + LiteralSlices.count pad n base size :=
    LiteralSlices.mem_slice_iff.mpr ⟨by omega, by omega, by omega⟩
  unfold first
  exact ⟨by omega, room.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right w (by omega)) _)⟩

/-- Scan a strided chronological prefix, using the common initial row and only
the advice issued to this lane. The verdict also covers an empty intersection. -/
theorem exec_issued {h low t r k w m : ℕ} (l : Lane h)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k) (fixedAt tape source stride : ℕ) (mem : ℕ → ℕ)
    (src : Offset low → BitString (tickWidth r k w)) :
    let pre := (literals h low t advice).length
    let base := l.val * 2 ^ low
    let G : Geometry := ⟨min (2 ^ low) (pre - base), tickWidth r k w, stride, source, base⟩
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length base
    let plen := (r + 2) * k + (w + 1)
    let L : Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := bucketAdvice h low t advice l
    let issued := issuedLiteral base pad first slice
    h + low ≤ m → G.chron ≤ stride → Fits m (source + G.rows * stride) →
    Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
    (∀ o : Offset low, (Batcher.row l o).val < pre → ∀ b : Fin G.chron,
      mem (source + o.val * stride + b.val) = (src o b).toNat) →
    (∀ j : Fin plen, mem (fixedAt + j.val) = (fixedWord w start j).toNat) →
    (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
      (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m code (initial G L mem) y (30 * (G.rows * G.chron) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ o : Offset low, (Batcher.row l o).val < pre →
        src o = pack start (false, 0) (issued o)) := by
  intro pre base G pad first plen L slice issued time span room header tapeEnd read fixed image
  have inactive (o : Offset low) : o.val < G.rows ↔ (Batcher.row l o).val < pre := by
    rw [row_time]
    change o.val < min (2 ^ low) (pre - base) ↔ base + o.val < pre
    omega
  have ready : Ready G L m := by
    refine ⟨span, room, fun i hi => ?_⟩
    let o : Offset low := ⟨i, hi.trans_le (Nat.min_le_left ..)⟩
    have ht : Fits m (base + i) := by
      rw [show base + i = (Batcher.row l o).val from (row_time l o).symm]
      exact Fits.mono (show Fits (h + low) _ from (Batcher.row l o).isLt) time
    have endBit : L.commandStart + 3 = G.chron := by
      change plen + 1 + (w + 1) + w + 3 = plen + ((w + 1 + w) + 1 + 3)
      omega
    have stop : base + i < pad + advice.length := by
      have hp := (inactive o).mp hi
      rw [row_time] at hp
      simpa only [pre, literals, Probe.paddedAdviceRows, List.length_append, List.length_replicate,
        List.length_map, pad] using hp
    rw [show slice.length = LiteralSlices.count pad advice.length base (2 ^ low) from
      bucketAdvice_length ..] at tapeEnd
    have bounds := tape_bounds tapeEnd (Nat.le_add_right base i) (Nat.add_lt_add_left o.isLt _) stop
    refine ⟨header, ?_, ht, fun hit => (bounds hit).1, fun hit => (bounds hit).2⟩
    rw [endBit]
    exact room.of_le (span.trans ((Nat.le_mul_of_pos_left _ (lt_of_le_of_lt
      (Nat.zero_le i) hi)).trans (Nat.le_add_left ..)))
  have compare (o : Offset low) (ho : (Batcher.row l o).val < pre) (b : Fin G.chron) :
      mem (source + o.val * stride + b.val) = expected L mem (base + o.val) b.val ↔
        src o b = pack start (false, 0) (issued o) b := by
    rw [read o ho b, show base + o.val = _ from (row_time l o).symm,
      show expected L mem (Batcher.row l o).val b.val = _ from
        expected_issued (t := t) advice dense l start fixedAt tape mem fixed image o ho b]
    exact Bool.toNat_inj
  obtain ⟨y, he, hm, hb, hv⟩ := exec G L ready mem
  exact ⟨y, he, hm, hb, hv.trans
    ⟨fun h o ho => funext fun b => (compare o ho b).mp (h o.val ((inactive o).mpr ho) b.val b.isLt),
     fun h i hi b hb =>
      let o : Offset low := ⟨i, hi.trans_le (Nat.min_le_left ..)⟩
      (compare o ((inactive o).mp hi) ⟨b, hb⟩).mpr (congrFun (h o ((inactive o).mp hi)) ⟨b, hb⟩)⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLiterals.Scan
