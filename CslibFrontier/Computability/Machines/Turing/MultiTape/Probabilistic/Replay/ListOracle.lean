/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Tactic.PolyTime

/-!
# Replaying a list oracle

The instruction-indexed transcript of oracle replies (`Turing.MultiTapePTM.oracleReplies`) of a
coin-fixed run depends only on the replies to words shorter than the clock: the pending request of
the instruction at index `i` has at most `i` symbols
(`Turing.MultiTapePTM.length_pendingRequest_replayPrefix_le`), so oracles that agree on those words
give the same transcript (`Turing.MultiTapePTM.oracleReplies_congr`).

The transcript against a finite list of words is built one bit at a time
(`Turing.MultiTapePTM.listReplyStep`): each step replays the transcript so far, and if the next
instruction makes a query, looks its request up in the list. The step is polynomial-time jointly
in the input, the list and the transcript
(`Turing.MultiTapePTM.computableInPolyTime_listReplyStep`), so a finite list that agrees with an
oracle language on short words can replace it
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_listOracle`).

## Main definitions

* `Turing.MultiTapePTM.listReplyStep`: extend a transcript by the reply of a list oracle.

## Main results

* `Turing.MultiTapePTM.oracleReplies_congr`: transcripts depend only on the replies to words
  shorter than the clock.
* `Turing.MultiTapePTM.oracleReplies_succ`: a transcript one instruction longer extends the
  shorter one by the reply at its last instruction.
* `Turing.MultiTapePTM.iterate_listReplyStep`: iterating the step builds the transcript of the
  list oracle.
* `Turing.MultiTapePTM.computableInPolyTime_listReplyStep`: the step is polynomial-time.
* `Turing.MultiTapePTM.computableInPolyTime_oracleReplies`: the transcript against an oracle that
  is itself polynomial-time computable is polynomial-time computable, uniformly in a parameter on
  which the oracle and the clock may depend.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Section 3.4.
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine MultiTapeTM

variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
  (machine : MultiTapePTM k Bool Control Operation)

/-- **Transcripts depend only on short replies.** Oracles that agree on every word of length less
than the clock give the same transcript: the request pending before instruction `i` has at most
`i` symbols. -/
theorem oracleReplies_congr {g g' : List Bool → Bool} {fuel : ℕ} (input : List Bool)
    (h : ∀ w : List Bool, w.length < fuel → g w = g' w) :
    machine.oracleReplies g fuel input = machine.oracleReplies g' fuel input := by
  set t := machine.oracleReplies g fuel input
  set t' := machine.oracleReplies g' fuel input
  have hlen : t.length = fuel := machine.length_oracleReplies g fuel input
  have hlen' : t'.length = fuel := machine.length_oracleReplies g' fuel input
  have htake : ∀ i ≤ fuel, t.take i = t'.take i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < fuel := hi
      have ih := ih hlt.le
      have hcfg : machine.replayPrefix input t i = machine.replayPrefix input t' i := by
        simp only [replayPrefix, ih]
      have hreq : (machine.pendingRequest (machine.replayPrefix input t i)).length < fuel :=
        lt_of_le_of_lt ((machine.length_pendingRequest_replayPrefix_le input t i).trans
          (Nat.min_le_left _ _)) hlt
      have hbit : t[i]'(by omega) = t'[i]'(by omega) := by
        rw [← List.getD_eq_getElem t false, ← List.getD_eq_getElem t' false,
          machine.getD_oracleReplies g fuel input i hlt,
          machine.getD_oracleReplies g' fuel input i hlt]
        dsimp only
        rw [← hcfg, h _ hreq]
      rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega),
        ih, hbit]
  simpa only [List.take_of_length_le hlen.le, List.take_of_length_le hlen'.le] using
    htake fuel le_rfl

/-- Extend the transcript `answers` by one bit: replay it, and if the next instruction makes a
query, reply whether its request is in the list `ℓ`; otherwise pad with `false`. -/
def listReplyStep (p : List Bool × List (List Bool)) (answers : List Bool) : List Bool :=
  let cfg := machine.replayConfig p.1 answers
  answers ++ [if (machine.pendingQuery cfg).isSome then decide (machine.pendingRequest cfg ∈ p.2)
    else false]

/-- A canonical transcript one instruction longer extends the shorter one by the reply at its
last instruction. -/
theorem oracleReplies_succ (g : List Bool → Bool) (fuel : ℕ) (input : List Bool) :
    machine.oracleReplies g (fuel + 1) input = machine.oracleReplies g fuel input ++
      [let cfg := machine.replayConfig input (machine.oracleReplies g fuel input)
       if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false] := by
  have hlen := machine.length_oracleReplies g (fuel + 1) input
  have htake : (machine.oracleReplies g (fuel + 1) input).take fuel =
      machine.oracleReplies g fuel input := by
    unfold oracleReplies
    rw [take_oracleRepliesFrom, Nat.min_eq_left (Nat.le_succ fuel)]
  have hbit := machine.getD_oracleReplies g (fuel + 1) input fuel (Nat.lt_succ_self fuel)
  rw [List.getD_eq_getElem _ _ (by omega), replayPrefix, htake] at hbit
  rw [← List.take_of_length_le (l := machine.oracleReplies g (fuel + 1) input) hlen.le,
    List.take_succ_eq_append_getElem (by omega), htake, hbit]

/-- **Iterating the step builds the transcript** of the list oracle. -/
theorem iterate_listReplyStep (input : List Bool) (ℓ : List (List Bool)) (fuel : ℕ) :
    (machine.listReplyStep (input, ℓ))^[fuel] [] =
      machine.oracleReplies (fun w => decide (w ∈ ℓ)) fuel input := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply', ih, oracleReplies_succ]
    rfl

section PolyTime

variable [Finite Control] [Finite Operation]

/-- The step is polynomial-time, jointly in the input, the list and the transcript. -/
theorem computableInPolyTime_listReplyStep :
    ComputableInPolyTime (fun x : (List Bool × List (List Bool)) × List Bool =>
      machine.listReplyStep x.1 x.2) (encProd (encProd encBits (encList encBits)) encBits)
      encBits := by
  let _ := Fintype.ofFinite Operation
  have _ := machine.pendingQuery_pt
  have _ := machine.pendingRequest_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Operation × Control)) (encFinite _) encBool :=
    .of_finite _
  polytime [listReplyStep]

/-- **The canonical transcript against a polynomial-time oracle is polynomial-time computable**,
uniformly in a parameter `a` the oracle `g a` and the clock `T a` may depend on. -/
theorem computableInPolyTime_oracleReplies {α : Type} {enc : α ↪ List Bool}
    {g : α → List Bool → Bool} {T : α → ℕ} {input : α → List Bool}
    (hg : ComputableInPolyTime (fun p : α × List Bool => g p.1 p.2) (encProd enc encBits) encBool)
    (hin : ComputableInPolyTime input enc encBits) (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun a => machine.oracleReplies (g a) (T a) (input a)) enc encBits := by
  let _ := Fintype.ofFinite Operation
  have _ := machine.pendingQuery_pt
  have _ := machine.pendingRequest_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Operation × Control)) (encFinite _) encBool :=
    .of_finite _
  have hstep : ComputableInPolyTime
      (fun p : α × List Bool => p.2 ++ [if (machine.pendingQuery
          (machine.replayConfig (input p.1) p.2)).isSome then
        g p.1 (machine.pendingRequest (machine.replayConfig (input p.1) p.2)) else false])
      (encProd enc encBits) encBits := by
    have := hg
    have := hin
    polytime
  have hit := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := fun a s => s ++ [if (machine.pendingQuery (machine.replayConfig (input a) s)).isSome
      then g a (machine.pendingRequest (machine.replayConfig (input a) s)) else false]) hT
    (ComputableInPolyTime.const []) hstep (growth := fun _ => 1)
    ⟨PolyBounded.of_forall_le 1 0 fun _ => by simp, fun a s => by simp⟩
  have heq : ∀ a (n : ℕ),
      (fun s : List Bool => s ++ [if (machine.pendingQuery
          (machine.replayConfig (input a) s)).isSome then
        g a (machine.pendingRequest (machine.replayConfig (input a) s)) else false])^[n] [] =
        machine.oracleReplies (g a) n (input a) := by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, machine.oracleReplies_succ]
  simpa only [heq] using hit

end PolyTime

end Turing.MultiTapePTM
