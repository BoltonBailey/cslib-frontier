/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketReplay
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflySuccessorSweep

/-!
# The word-RAM verifier of a physical clock bucket

`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketReplay.exec` computes the tensor
coefficient of the physical clock network at a layer-zero bucket, given any read-only
chronological verifier whose verdict is
`Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ReplayChecks`. The successor sweep
and the event sweep check the two halves of that predicate. This file runs both sweeps in
separate register banks, multiplies their verdicts, and supplies the result to `BucketReplay`.
The outcome is a single fixed word-RAM program that reads the four ports, the fixed word, the
issued advice and the program tape from memory, leaves memory unchanged, and ends with the
coefficient in its verdict register.

## Main definitions

* `BucketVerifier.code`: the bucket prefix, both chronological sweeps, and the sorted memory and
  terminal checks, on `75 + 70 + 1534 + 180 = 1859` registers.
* `BucketVerifier.initial`: the initial registers of `code` at a bucket.
* `BucketVerifier.verdict`: the output register.

## Main results

* `BucketVerifier.exec`: from a memory image of the bucket, `code` halts within an explicit
  clock, preserves memory, and leaves the physical tensor coefficient in `verdict`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

open Layers Clock SortedMemoryGeometry

namespace Chronological

/-- The successor sweep in the low bank and the event sweep in the high bank. -/
private def replay : Code .exact ((4 + 528 + 528) + (4 + 235 + 235)) :=
  Geometry.successorSweep.both Geometry.eventSweep (OffsetSweep.verdict 528)
    (OffsetSweep.verdict 235)

/-- The conjoined verdict of both sweeps. -/
private abbrev replayVerdict : Fin ((4 + 528 + 528) + (4 + 235 + 235)) :=
  Fin.natAdd (4 + 528 + 528) (OffsetSweep.verdict 235)

/-- Both sweeps start at offset zero of the same chronological layout. -/
private theorem replay_exec {h low r k w base m : ℕ} (tape : Fetch.ProgramTape.Layout)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h) (fixedAt pre ticks : ℕ)
    (start : PublicWiring.Row r k) (mem : ℕ → ℕ) (inner : Data 262) (columns : Data 528)
    (events : Data 235) (out inc : Bool → Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let x := Geometry.initial tape L 0 r k w mem
    let column := 88 * k + 11 * (w + 1) + 185 + ((r + 2) * (8 + (22 * k + 78) + 262 + 6) + 2)
    let event := 88 * k + 11 * (w + 1) + 185 + (16 * EventOutput.probeWidth w + 75)
    Fits m (r + 2) → Fits m (2 ^ k) → Fits m (Arithmetic.budget w) →
    (∀ pc < tape.count, Fits m (tape.base + 4 * pc + 3)) →
    Fetch.ProgramTape.Image tape p mem →
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    Fits m (2 ^ low) →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∃ y, ExecWithin m replay
        ((OffsetSweep.initial (2 ^ low) (Geometry.successorInput r k w x inner) columns).banks
          (OffsetSweep.initial (2 ^ low) (EventReplay.Caller.liveInput r k w x) events).regs) y
        ((2 ^ low * (28 + (column + 2) + 528 + 6) + 2) +
          (2 ^ low * (28 + (event + 2) + 235 + 6) + 2) + 1) ∧
      y.mem = mem ∧ y.regs replayVerdict ≤ 1 ∧
      (y.regs replayVerdict = 1 ↔ ReplayChecks cmp control alu p v L start out inc) := by
  intro L P x column event rFit kFit wide tapeFit image ho hi limit bounds fixed
  have kle : k ≤ m := (kFit.lt_of_pow_le le_rfl).le
  obtain ⟨a, ha, am, ab, av⟩ := Geometry.successorSweep_exec (base := base) tape cmp control alu
    p v fixedAt pre ticks start mem inner columns out inc rFit kFit limit (fun o => (bounds o).1)
    (fun o _ => ⟨(bounds o).2.1, (bounds o).2.2.of_le (by dsimp only [L]; unfold tickWidth; omega),
      tapeFit _⟩) wide image ho hi fixed
  obtain ⟨b, hb, bm, bb, bv⟩ := Geometry.eventSweep_exec (base := base) tape control alu p v
    fixedAt pre ticks start mem events out inc limit (fun o => (bounds o).1)
    (fun o _ => ⟨(bounds o).2.1, (bounds o).2.2, tapeFit _⟩) kle wide image ho hi fixed
  have frame : (Geometry.successorInput r k w x inner).mem = mem := AllColumns.initial_mem ..
  obtain ⟨y, hy, ym, yb, yv⟩ := ha.both hb (OffsetSweep.verdict 528) (OffsetSweep.verdict 235)
    (limit.of_le Nat.one_le_two_pow) frame.symm (am.trans frame.symm) bm ab bb
  exact ⟨y, hy, ym.trans frame, yb, yv.trans (and_congr av bv)⟩

end Chronological

namespace BucketVerifier

/-- The bucket verifier: `BucketReplay`'s assembly with both chronological sweeps as the
chronological verifier. -/
def code : Code .exact (75 + 70 + ((4 + 528 + 528) + (4 + 235 + 235)) + (162 + 18)) :=
  (BucketPrefix.code.both Chronological.replay BucketPrefix.verdict
    Chronological.replayVerdict).both MemoryTerminal.code
    (Fin.natAdd (75 + 70) Chronological.replayVerdict) MemoryTerminal.verdict

/-- The register holding the tensor coefficient when `code` halts. -/
abbrev verdict : Fin (75 + 70 + ((4 + 528 + 528) + (4 + 235 + 235)) + (162 + 18)) :=
  Fin.natAdd (75 + 70 + ((4 + 528 + 528) + (4 + 235 + 235))) MemoryTerminal.verdict

/-- The initial registers of `code` at bucket `v`, with the program tape at `program`, the fixed
word at `fixedAt`, the issued advice at `tape`, and the four ports from `base` on. The banks
`inner`, `columns`, `events` and `scratch` are scratch space of the sweeps; their values are
irrelevant. -/
@[expose] noncomputable def initial {h w : ℕ} (program : Chronological.Fetch.ProgramTape.Layout)
    (v : Position h) (low t r k base fixedAt tape : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (mem : ℕ → ℕ) (inner : Data 262)
    (columns : Data 528) (events : Data 235) (scratch : Data 79) :
    Data (75 + 70 + ((4 + 528 + 528) + (4 + 235 + 235)) + (162 + 18)) :=
  let pre := (Clock.literals h low t advice).length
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
  let copies := P.outBase true + SlotDirection.cells h low * width
  let last := P.outBase false + (SlotDirection.cells h low - 1) * width
  let x := Chronological.Geometry.initial program
    (Chronological.physical v low r k w base fixedAt pre t) 0 r k w mem
  let chron := (Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.Geometry.successorInput r k w x inner) columns).banks
    (Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.EventReplay.Caller.liveInput r k w x) events).regs
  let q := Batcher.coordinates h low (finalPos h low)
  let atWord := if t = 0 then fixedAt else
    BucketCompare.wordBase (physicalSchedule h low r k w) v.1 P.outBase 0 q.2
  let a := SortedMemoryBucket.initial (layout v low r k w base) h low r k w mem scratch
  let b := BucketTerminal.initial atWord k (decide (v.2 = q.1)) mem
  (((BucketLaunch.initial P (h * width) copies last E G L mem).banks
    (ComparatorLoop.initial v low r k w base mem).regs).banks chron.regs).banks
    (a.banks b.regs).regs

/-- **The bucket verifier computes the tensor coefficient.** Let `v` be a bucket at cursor zero,
let the advice rows be numbered in order, and let the advice and the `t` clock ticks together
take at most the `2 ^ (h + low)` rows of the clock (`cover`). Start `code` on a memory holding
the four ports of `v` (outgoing at `P.outBase`, incoming at `P.incBase`), the fixed word of
`start` at `fixedAt`, the issued advice of the bucket at `tape`, and the instruction records of
`p` at `program`. If `h + low ≤ m` and the packet with `2 * (h + low)` further cells, the fixed
word, the advice, every program record, `r + 2`, `2 ^ k` and the arithmetic budget fit a word of
`m` bits, then `code` halts within the stated clock, leaves memory unchanged, and ends with the
physical tensor coefficient at `v` in `verdict`. -/
theorem exec {h low t r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (cover : advice.length + t ≤ 2 ^ (h + low))
    (dense : ∀ j : Fin advice.length, (advice[j]).1.val = j.val)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (program : Chronological.Fetch.ProgramTape.Layout) (fixedAt tape : ℕ) (mem : ℕ → ℕ)
    (inner : Data 262) (columns : Data 528) (events : Data 235) (scratch : Data 79)
    (bits : Arc h → Port h low r k w → Bool) :
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let pre := (Clock.literals h low t advice).length
    let width := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low width base
    let E := BucketEvents.physical v.1 v.2 low r k w base
    let G : BucketLiterals.Scan.Geometry :=
      ⟨min E.rows (pre - E.time), Clock.tickWidth r k w, width, E.source, E.time⟩
    let plen := (r + 2) * k + (w + 1)
    let slice := Clock.bucketAdvice h low t advice v.2
    let column := 88 * k + 11 * (w + 1) + 185 + ((r + 2) * (8 + (22 * k + 78) + 262 + 6) + 2)
    let event := 88 * k + 11 * (w + 1) + 185 + (16 * EventOutput.probeWidth w + 75)
    let chron := (2 ^ low * (28 + (column + 2) + 528 + 6) + 2) +
      (2 ^ low * (28 + (event + 2) + 235 + 6) + 2) + 1
    let cost := 55 * P.slots + 11 * (h * width) + 23 * (E.rows * E.suffix) +
      30 * (G.rows * G.chron) +
      ComparatorLoop.Count h low * (14 * (w + 1 + (h + low)) + 11 * width + 124) +
      14 + chron + 1
    Fits m (base + 4 * P.slots + 2 * (h + low)) →
      h + low ≤ m → Fits m (fixedAt + plen) → Fits m (tape + slice.length * w) →
      Fits m (r + 2) → Fits m (2 ^ k) → Fits m (Chronological.Arithmetic.budget w) →
      (∀ pc < program.count, Fits m (program.base + 4 * pc + 3)) →
      Chronological.Fetch.ProgramTape.Image program p mem →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      (∀ j : Fin plen, mem (fixedAt + j.val) = (BucketLiterals.fixedWord w start j).toNat) →
      (∀ i : Fin slice.length, ∀ j : Fin w, mem (tape + i.val * w + j.val) =
        (BitString.highBits w (slice[i]).2.val j).toNat) →
    ∃ y, ExecWithin m code
        (initial program v low t r k base fixedAt tape advice mem inner columns events scratch) y
        (cost + (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 22 * k + 12) + 1) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ y.regs verdict =
        (physicalNetwork (literals h low t advice) (Clock.length_literals advice cover) cmp control
          alu p start BucketTerminal.haltOne).tensor v bits := by
  intro out inc pre width P E G plen slice column event chron cost
    room timeFit header tapeEnd rFit kFit wide programFit image ho hi fixed clipped
  have kle : k < m := kFit.lt_of_pow_le le_rfl
  have wle : w + 1 < m := wide.lt_of_pow_le (by
    rw [Chronological.Arithmetic.budget, Nat.pow_succ]
    omega)
  let x := Chronological.Geometry.initial program
    (Chronological.physical v low r k w base fixedAt pre t) 0 r k w mem
  let input := (Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.Geometry.successorInput r k w x inner) columns).banks
    (Chronological.OffsetSweep.initial (2 ^ low)
      (Chronological.EventReplay.Caller.liveInput r k w x) events).regs
  have frame : input.mem = mem := Chronological.AllColumns.initial_mem ..
  have run := BucketReplay.exec (m := m) (base := base) (T := chron) v hv advice cover dense cmp
    control alu p start fixedAt tape input bits scratch Chronological.replay
    Chronological.replayVerdict
  rw [frame] at run
  exact run room timeFit header tapeEnd ho hi fixed clipped
    (Chronological.replay_exec program cmp control alu p v fixedAt pre t start mem inner columns
      events out inc rFit kFit wide programFit image ho hi) wle.le fun _ => kle.le

end BucketVerifier

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
