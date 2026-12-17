/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.ReplayJobs

/-!
# Replay of the private jobs read from a public chunk

Each private processor parses its fixed-size chunk into jobs and runs the private machine on
them; `chunkCount` is the resulting signed count. This file restates that count as a sum over
private witness words, one word per parsed job, all checked by the single batch verifier
`checkReplayJobs`. A malformed chunk counts zero on both sides.

## Main definitions

* `attachReplayWords`: pair each parsed job with its private witness word.

## Main results

* `chunkCount_eq_sum_checkReplayJobs`: the count of a chunk processor is the number of
  families of witness words, one per parsed job, that the batch verifier accepts.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §14.2,
  proof of Theorem 14.1(1), “Wire each chunk’s J outputs” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing.MultiTapeTM.Universal Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal.Signed

/-- Pair each parsed job, as a list of `eBit` symbols, with its private witness word,
keeping job order and repeated jobs. -/
@[expose] def attachReplayWords (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) : List (List ℕ × List Bool) :=
  List.ofFn fun i => ((js.get i).map eBit, List.ofFn (words i))

/-- The count of a chunk processor is the number of families of witness words, one of `n ^ 20`
bits per parsed job, that the batch verifier accepts. A malformed chunk counts zero. -/
theorem chunkCount_eq_sum_checkReplayJobs (d : Desc) (n : ℕ) (bits : List Bool) :
    chunkCount n d bits =
      (readChunk (headerWidth n) n.sqrt (n / 8) bits).elim 0 fun js =>
        ∑ words : Fin js.length → Fin (n ^ 20) → Bool,
          if checkReplayJobs d (attachReplayWords js words) then (1 : ℤ) else 0 := by
  unfold chunkCount
  cases h : readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => rfl
  | some js =>
    have hj := (readChunk_bounds h).1
    refine Eq.trans ?_ (sum_checkReplayJobs d js (n ^ 20)).symm
    rcases Nat.lt_or_ge n 2 with hn | hn
    · obtain rfl : js = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact count_start _ _ _ [] _ (by simp)
    · exact count_private_machine d js n hn (by omega)

end Cslib.WordRAM.RegisterTrace.Jobs
