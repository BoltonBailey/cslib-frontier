/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketPrefix
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyWeightedReplay

/-!
# Replay the selected rows of a physical clock bucket

## Main results

* `exec` combines the physical prefix, a supplied read-only chronological verifier
  and the sorted memory and terminal checks. Its output is the physical tensor
  coefficient at a layer-zero bucket.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay

open Layers Clock SortedMemoryGeometry

/-- Compute the layer-zero tensor coefficient with a read-only chronological verifier.
The packet, tape and header bounds provide the addresses for all the other checks.
Only the lane of the final clock position needs the terminal word width. -/
theorem exec {h low t r k w m base s T : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (fixedAt tape : ℕ) (x : Data s)
    (bits : Arc h → Port h low r k w → Bool) (scratch : Data 79)
    (chron : Code .exact s) (ok : Fin s) :
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let mem := x.mem
    let pre := (Clock.literals h low t advice).length
    let cap := Clock.length_literals advice cover
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G : BucketLiterals.Scan.Geometry :=
      ⟨min E.rows (pre - E.time), Clock.tickWidth r k w, width, E.source, E.time⟩
    let pad := 2 ^ (h + low) - (advice.length + t)
    let first := LiteralSlices.cut pad advice.length E.time
    let plen := (r + 2) * k + (w + 1)
    let L : BucketLiterals.Layout :=
      ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let copies := P.outBase true + SlotDirection.cells h low * width
    let last := P.outBase false + (SlotDirection.cells h low - 1) * width
    let C := Chronological.physical v low r k w base fixedAt pre t
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      h + low ≤ m → Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
    (Fits m (2 ^ low) →
      (∀ o : Offset low, Fits m (C.origin + o.val) ∧
        Fits m (C.previous o.val + (r + 2) * k) ∧
        Fits m (C.current o.val + Clock.tickWidth r k w)) →
      (∀ j : Fin ((r + 2) * k),
        mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
      ∃ y, ExecWithin m chron x y T ∧ y.mem = mem ∧ y.regs ok ≤ 1 ∧
        (y.regs ok = 1 ↔ Chronological.ReplayChecks cmp control alu p v C start out inc)) →
    let q := Batcher.coordinates h low (finalPos h low)
    w + 1 ≤ m → (v.2 = q.1 → k ≤ m) →
    let atWord := if t = 0 then fixedAt else
      BucketCompare.wordBase (physicalSchedule h low r k w) v.1 P.outBase 0 q.2
    let a := SortedMemoryBucket.initial (layout v low r k w base) h low r k w mem scratch
    let b := BucketTerminal.initial atWord k (decide (v.2 = q.1)) mem
    let test := BucketPrefix.code.both chron BucketPrefix.verdict ok
    let flag := Fin.natAdd (75 + 70) ok
    let input := ((BucketLaunch.initial P (h * width) copies last E G L mem).banks
      (ComparatorLoop.initial v low r k w base mem).regs).banks x.regs
    let cost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      30 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 124) +
      14 + T + 1
    let result := Fin.natAdd (75 + 70 + s) MemoryTerminal.verdict
    ∃ y, ExecWithin m (test.both MemoryTerminal.code flag MemoryTerminal.verdict)
        (input.banks (a.banks b.regs).regs) y
        (cost + (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 22 * k + 12) + 1) ∧
      y.mem = mem ∧ y.regs result ≤ 1 ∧ y.regs result =
        (physicalNetwork (literals h low t advice) cap cmp control alu p start
          BucketTerminal.haltOne).tensor v bits := by
  intro out inc mem pre cap width P E G pad first plen L slice copies last C
    room timeFit header tapeEnd ho hi fixed image run q hw hk atWord a b test flag input cost result
  obtain ⟨limit, rows⟩ := Chronological.address_bounds (low := low) (r := r) (k := k) (w := w)
    (base := base) v fixedAt pre t timeFit (room.of_le (Nat.le_add_right ..))
    (header.of_le (by unfold plen; omega))
  have row (j : Fin ((r + 2) * k)) :
      mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat := by
    simpa only [BucketLiterals.fixedWord, Fin.append_left, Fin.val_castAdd] using
      fixed (Fin.castAdd (w + 1) j)
  refine weightedReplay (base := base) (T := cost) advice cover cmp control alu p start
    v hv bits fixedAt scratch test flag input timeFit (room.of_le (Nat.le_add_right ..)) hw
    hk ho hi (fun _ _ => ⟨header.of_le (by
      unfold plen
      rw [Nat.add_mul]
      omega), fun j _ => row j⟩) ?_
  obtain ⟨u, ha, am, ab, av⟩ :=
    BucketPrefix.exec (base := base) v hv advice cover dense start fixedAt tape mem out inc
      room timeFit header tapeEnd ho hi fixed image
  obtain ⟨z, hb, bm, bb, bv⟩ := run limit rows row
  obtain ⟨y, hy, ym, yb, yv⟩ := ha.both hb BucketPrefix.verdict ok
    (room.of_le (by omega)) rfl am bm ab bb
  refine ⟨y, hy, ym, yb, yv.trans ?_⟩
  rw [av, bv]
  exact and_assoc

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay
