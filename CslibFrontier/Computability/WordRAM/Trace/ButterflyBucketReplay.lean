/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketPrefix
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyReplayChecks
public import CslibFrontier.Computability.WordRAM.BankConjunction
import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBounds

/-!
# Replay the selected rows of a physical clock bucket

## Main results

* `exec` combines the physical prefix with both chronological checks.
  The resulting verdict covers every bucket predicate except sorted memory.
  Its inputs are the same fixed header and port image used by the prefix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay

open Layers

/-- Run a read-only chronological verifier after routing and reconstruction.
The physical packet bounds give all row addresses, and the fixed literal
header supplies the initial register row. -/
theorem exec {h low t r k w m base s T : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (fixedAt tape : ℕ) (x : Data s)
    (out inc : Bool → Clock.Port h low r k w → Bool)
    (chron : Code .exact s) (ok : Fin s) :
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
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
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
      (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
      ∃ y, ExecWithin m chron x y T ∧ y.mem = mem ∧ y.regs ok ≤ 1 ∧
        (y.regs ok = 1 ↔ Chronological.ReplayChecks cmp control alu p v C start out inc)) →
    ∃ y, ExecWithin m (BucketPrefix.code.both chron BucketPrefix.verdict ok)
        (((BucketLaunch.initial P (h * width) copies last E G L mem).banks
          (ComparatorLoop.initial v low r k w base mem).regs).banks x.regs) y
        (55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
          30 * (G.rows * G.chron) +
          ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 124) +
          14 + T + 1) ∧
      y.mem = mem ∧ y.regs (Fin.natAdd (75 + 70) ok) ≤ 1 ∧
      (y.regs (Fin.natAdd (75 + 70) ok) = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
        (Clock.localRows pre cap.le start v.2 issued
          (Clock.recoverTicks pre cap.le v.2 src) = src ∧
          Neighbors.checks (Clock.physicalSchedule h low r k w) (fun _ => src) v.2 selected
            (Butterfly.selected mask ((finRotate _).symm v.1) inc)) ∧
        Chronological.ReplayChecks cmp control alu p v C start out inc) := by
  intro mem pre cap width P E G pad first plen L slice issued mask selected src copies last C
    room timeFit header tapeEnd ho hi fixed image run
  obtain ⟨limit, rows⟩ := Chronological.address_bounds (low := low) (r := r) (k := k) (w := w)
    (base := base) v fixedAt pre t timeFit (room.of_le (Nat.le_add_right ..))
    (header.of_le (by unfold plen; omega))
  have row (j : Fin ((r + 2) * k)) :
      mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat := by
    simpa only [BucketLiterals.fixedWord, Fin.append_left, Fin.val_castAdd] using
      fixed (Fin.castAdd (w + 1) j)
  obtain ⟨a, ha, am, ab, av⟩ :=
    BucketPrefix.exec (base := base) v hv advice cover dense start fixedAt tape mem out inc
      room timeFit header tapeEnd ho hi fixed image
  obtain ⟨b, hb, bm, bb, bv⟩ := run limit rows row
  obtain ⟨y, hy, ym, yb, yv⟩ := ha.both hb BucketPrefix.verdict ok
    (room.of_le (by omega)) rfl am bm ab bb
  refine ⟨y, hy, ym, yb, yv.trans ?_⟩
  rw [av, bv, and_assoc]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay
