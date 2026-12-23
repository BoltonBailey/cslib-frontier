/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketCopies
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventRead
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyIssuedScan
import CslibFrontier.Computability.WordRAM.BankConjunction

/-!
# Native launch check for a physical clock bucket

## Main definitions

* `code` combines the copy, event and literal checks over one immutable image.

## Main results

* `exec` identifies acceptance with port consistency, carry replication and
  equality of the source with the rows recovered from its active ticks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch

open Layers Probe

/-- Check padding and copies, then the event and literal parts of the same source. -/
def code : Code .exact 75 :=
  BucketCopies.launchCode.both
    (BucketEvents.code.both BucketLiterals.Scan.code
      BucketEvents.verdict BucketLiterals.Scan.verdict)
    BucketCopies.launchVerdict (Fin.natAdd 19 BucketLiterals.Scan.verdict)

/-- The final conjunction uses the literal bank's verdict register. -/
def verdict : Fin 75 := Fin.natAdd 34 (Fin.natAdd 19 BucketLiterals.Scan.verdict)

/-- All three banks share the four port buffers and the clipped advice tape. -/
@[expose] def initial (P : RelayScan.Layout) (length copies last : ℕ) (E : BucketEvents.Layout)
    (G : BucketLiterals.Scan.Geometry) (L : BucketLiterals.Layout) (mem : ℕ → ℕ) : Data 75 :=
  (BucketCopies.launchInput P length copies last mem).banks
    ((BucketEvents.initial E mem).banks (BucketLiterals.Scan.initial G L mem).regs).regs

/-- The native launch prefix accepts exactly when the physical port padding, carry
copies and complete layer-zero source word are correct. The dense literal data and
all four port buffers survive for the scheduled, memory and terminal checks. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (start : PublicWiring.Row r k) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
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
    let L : BucketLiterals.Layout := ⟨fixedAt, plen, pad, plen + 1 + (w + 1), w, pad + first, tape⟩
    let slice := Clock.bucketAdvice h low t advice v.2
    let issued := Clock.issuedLiteral E.time pad first slice
    let mask := Neighbors.mask (Clock.physicalSchedule h low r k w)
    let selected := Butterfly.selected mask v.1 out
    let src := FreeInput.input selected
    let copies := P.outBase true + SlotDirection.cells h low * width
    let last := P.outBase false + (SlotDirection.cells h low - 1) * width
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      h + low ≤ m → Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
      ∃ y, ExecWithin m code (initial P (h * width) copies last E G L mem) y
          (55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
            30 * (G.rows * G.chron) + 11) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
          (∀ (j : Fin h) (b : Fin width),
            selected (.inr (j, b)) =
              selected (.inl (Fin.last ((h + low) * (h + low)), Neighbors.last low, b))) ∧
          Clock.localRows pre cap.le start v.2 issued
            (Clock.recoverTicks pre cap.le v.2 src) = src) := by
  intro pre cap width P E G pad first plen L slice issued mask selected src copies last
    room timeFit header tapeEnd ho hi fixed image
  let key := Memory.sortKey (h + low) (w + 1) w
  have hPos : 0 < h + low := by have := v.1.isLt; omega
  have hOne : Fits m 1 := room.of_le (by omega)
  have evtReady : BucketEvents.Ready E m := BucketEvents.physical_ready v timeFit
    (room.of_le (show base + 2 * P.slots ≤ _ by omega)).le
  have srcRoom : Fits m (E.source + G.rows * width) := by
    have side := Nat.mul_le_mul_right P.slots (Bool.toNat_le (decide (low = 0)))
    have len : 2 ^ low * width ≤ P.slots := Nat.mul_le_mul_right _ <|
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
    have := (Nat.mul_le_mul_right width (show G.rows ≤ 2 ^ low from Nat.min_le_left ..)).trans len
    apply room.of_le
    change base + (decide (low = 0)).toNat * P.slots + G.rows * width ≤ _
    omega
  obtain ⟨a, ha, hma, hba, hva⟩ := BucketCopies.launch_exec (base := base)
    (side := Clock.tickWidth r k w) key v hv mem out inc room ho hi
  obtain ⟨b, hb, hmb, hbb, hvb⟩ :=
    BucketEvents.physical_exec (base := base) v hv mem out evtReady ho
  obtain ⟨c, hc, hmc, hbc, hvc⟩ := BucketLiterals.Scan.exec_issued (t := t) (low := low)
    v.2 advice dense start fixedAt tape E.source width mem
    (fun o => src o ∘ Fin.castAdd (Clock.memoryWidth h low w))
    timeFit (Nat.le_add_right ..) srcRoom header tapeEnd
    (fun o _ b => BucketEvents.source_read (base := base) v hv mem out o
      (Fin.castAdd (Clock.memoryWidth h low w) b) ho) fixed image
  obtain ⟨d, hd, hmd, hbd, hvd⟩ := hb.both hc BucketEvents.verdict BucketLiterals.Scan.verdict
    hOne rfl hmb hmc hbb hbc
  obtain ⟨e, he, hme, hbe, hve⟩ := ha.both hd BucketCopies.launchVerdict
    (Fin.natAdd 19 BucketLiterals.Scan.verdict) hOne rfl hma hmd hba hbd
  have run : ExecWithin m code (initial P (h * width) copies last E G L mem) e
      ((55 * P.slots + 11 * (h * width) + 5) +
        ((23 * (E.rows * E.suffix) + 2) + (30 * (G.rows * G.chron) + 2) + 1) + 1) := he
  refine ⟨e, run.mono (by omega), hme, hbe, ?_⟩
  have hBoth := hvd.trans (and_congr hvb hvc)
  have hSource := (BucketEvents.launch_iff pre cap.le start v.2 issued src).trans
    (and_congr_left' (BucketEvents.chronological_iff pre cap start v.2 issued src))
  exact hve.trans ((and_congr hva (hBoth.trans (and_comm.trans hSource.symm))).trans and_assoc)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketLaunch
