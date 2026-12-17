/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
public import Mathlib.Data.List.SplitLengths

/-!
# Reading back the reserved public job stream

The public trace writes its private jobs to a stream in a separate address space, one bit per
cell, and on halt reads every reserved cell back in address order. This file defines the final
read pass and the layout of the bits it reads. `streamReads` is the ordered pass of read probes
over consecutive stream cells, and replaying it from a memory succeeds exactly when that memory
holds the claimed bits. `writer` flattens the reserved job stream into a bit vector of public
length `processorCount w n ticks * (n / 8)`. Cutting that vector into `processorCount w n ticks`
blocks of `n / 8` bits recovers the reserved stream whenever the stream has this shape, so each
block can be wired to one private processor.

## Main definitions

* `streamReads`: the read probes of one ordered pass over consecutive stream cells.
* `writer`: the reserved job stream as a bit vector of public length.

## Main results

* `isSome_replayMemory_streamReads_iff`: replaying a read pass succeeds exactly when memory holds
  every claimed bit.
* `writer_blocks`: fixed-width blocks of `writer` recover a correctly shaped reserved stream.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.2, proof of Theorem 14.1(1), “Wiring the smaller clock” (pp. 60–61)
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

/-- One ordered pass of reads through consecutive cells of the separate stream address space,
claiming bit `xs i` at address `base + i`. -/
@[expose] def streamReads (base : ℕ) {n : ℕ} (xs : BitString n) : List Probe :=
  List.ofFn fun i => .read (base + i) (xs i).toNat

private theorem streamReads_succ (base : ℕ) {n : ℕ} (xs : BitString (n + 1)) :
    streamReads base xs = .read base (xs 0).toNat :: streamReads (base + 1) (Fin.tail xs) := by
  simp [streamReads, List.ofFn_succ, Fin.tail, Nat.add_left_comm, Nat.add_comm]

/-- Replaying a final pass of read claims from memory `mem` succeeds exactly when `mem` holds
every claimed bit. -/
theorem isSome_replayMemory_streamReads_iff {n base : ℕ} (ys : BitString n) (mem : ℕ → ℕ) :
    (Probe.replayMemory (streamReads base ys) mem).isSome ↔
      ∀ i : Fin n, mem (base + i) = (ys i).toNat := by
  induction n generalizing base with
  | zero => simp [streamReads, Probe.replayMemory]
  | succ n ih =>
    simp only [streamReads_succ, Probe.replayMemory]
    by_cases hb : mem base = (ys 0).toNat
    · simp only [ite_eq_left hb, ih]
      constructor
      · intro ht i
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · simpa using hb
        · simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht j
      · intro hs j
        simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs j.succ
    · simp only [ite_eq_right hb, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hs => hb (by simpa using hs 0)

/-- The reserved job stream, flattened and cut or padded with `false` to the public length. -/
@[expose] def writer (w n ticks : ℕ) (js : List (List Bool)) :
    BitString (processorCount w n ticks * (n / 8)) :=
  fun i => ((reservedStream w n ticks js).flatten[i.val]?).getD false

/-- Cutting a flattened list of lists at the lengths of its pieces recovers it. -/
private theorem splitLengths_flatten {α : Type*} (L : List (List α)) :
    (L.map List.length).splitLengths L.flatten = L := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [ih]

/-- Cutting `writer` into `processorCount w n ticks` blocks of `n / 8` bits recovers the reserved
stream when it has exactly that many chunks, each of `n / 8` bits. -/
theorem writer_blocks (w n ticks : ℕ) (js : List (List Bool))
    (hs : (reservedStream w n ticks js).length = processorCount w n ticks)
    (hw : ∀ bs ∈ reservedStream w n ticks js, bs.length = n / 8) :
    (List.replicate (processorCount w n ticks) (n / 8)).splitLengths
      (List.ofFn (writer w n ticks js)) = reservedStream w n ticks js := by
  have hl : (reservedStream w n ticks js).map List.length =
      List.replicate (processorCount w n ticks) (n / 8) := by
    rw [List.map_congr_left (g := fun _ => n / 8) hw, List.map_const', hs]
  have hlen : (reservedStream w n ticks js).flatten.length =
      processorCount w n ticks * (n / 8) := by
    rw [List.length_flatten, hl, List.sum_replicate, smul_eq_mul]
  have hbits : List.ofFn (writer w n ticks js) = (reservedStream w n ticks js).flatten := by
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro i _ hj
    simp only [List.getElem_ofFn, writer, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hbits, ← hl]
  exact splitLengths_flatten _

end Cslib.WordRAM.RegisterTrace.Jobs
