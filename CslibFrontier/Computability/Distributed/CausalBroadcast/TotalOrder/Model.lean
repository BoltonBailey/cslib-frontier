/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Data.Set.Card

/-!
# One-Shot Asynchronous Crash-Fault Total-Order Broadcast Model

This module defines the deterministic event-driven one-shot asynchronous broadcast model
`TotalOrderBroadcastAlg` over finite process sets `P`, with labelled transition system
(`TotalOrderBroadcastAlg.lts`), schedule fairness (`BcastProcFaulty`, `BcastProcFair`,
`BcastFairRun`), crash count (`bcastNumProcFaulty`), and the broadcast specifications
`Validity`, `Integrity`, `Agreement`, `SolvesReliableBroadcast`, `TotalOrder`,
`UniformTotalOrder`, and `SolvesTotalOrderBroadcast` (after [HadzilacosToueg1994], §§3.1, 3.4,
3.8; [ChandraToueg1996], §§4, 7).

It is independent of `Cslib.FLP` and `CausalBroadcast.Causal`, allowing both the `0`-fault
fixed sequencer (`TotalOrder.Sequencer`) and the `Cslib.FLP` consensus reduction
(`TotalOrder.FLPReduction`) to build on the same model in parallel.

## Main definitions

* `Cslib.Distributed.CausalBroadcast.BcastMsg`,
  `Cslib.Distributed.CausalBroadcast.NetEnvelope`,
  `Cslib.Distributed.CausalBroadcast.BcastEvent`,
  `Cslib.Distributed.CausalBroadcast.BcastProcState`,
  `Cslib.Distributed.CausalBroadcast.BcastState`: message, envelope, event, and state structures.
* `Cslib.Distributed.CausalBroadcast.TotalOrderBroadcastAlg`: deterministic one-shot asynchronous
  broadcast algorithm and its `lts`, `AdmissibleRun`, `Validity`, `Integrity`, `Agreement`,
  `TotalOrder`, `UniformTotalOrder`, `SolvesReliableBroadcast`, and `SolvesTotalOrderBroadcast`
  predicates.

## Main results

* `Cslib.Distributed.CausalBroadcast.TotalOrderBroadcastAlg.mTr_delivered_prefix`: delivery logs
  grow monotonically by appending along finite executions.

## References

* [T. D. Chandra, S. Toueg, *Unreliable failure detectors for reliable distributed
  systems*][ChandraToueg1996]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib Cslib.ωSequence

/-! ### Messages, events, states, and algorithm specification -/

/-- A broadcast message `(sender, payload)` initiated by `sender` with body `payload`. -/
@[ext]
structure BcastMsg (P V : Type*) where
  /-- Originating broadcaster process. -/
  sender : P
  /-- Broadcast message payload. -/
  payload : V
  deriving @[expose] DecidableEq

/-- An outgoing network message addressed to `dest` carrying protocol payload `body`. -/
@[ext]
structure NetEnvelope (P M : Type*) where
  /-- Recipient process identity. -/
  dest : P
  /-- Protocol message content. -/
  body : M
  deriving @[expose] DecidableEq

/-- An event delivered to `dest` in a `TotalOrderBroadcastAlg`: `Sum.inl v` delivers `dest`'s
initial broadcast input `v : V`, and `Sum.inr m` delivers an in-flight protocol message `m : M`. -/
@[ext]
structure BcastEvent (P M V : Type*) where
  /-- Recipient process identity. -/
  dest : P
  /-- Either initial broadcast value `Sum.inl v` or protocol message `Sum.inr m`. -/
  evt : V ⊕ M
  deriving @[expose] DecidableEq

/-- Per-process configuration in a `TotalOrderBroadcastAlg`, pairing internal protocol state `state`
with the append-only chronological list `delivered` of A-delivered broadcast messages. -/
@[ext]
structure BcastProcState (P S V : Type*) where
  /-- Internal protocol state of the process. -/
  state : S
  /-- Chronological sequence of broadcast messages delivered at this process so far. -/
  delivered : List (BcastMsg P V)
  deriving @[expose] DecidableEq

/-- Global network configuration of a `TotalOrderBroadcastAlg`: unordered multiset `msgs` of pending
events/messages in transit and per-process local states `proc`. -/
structure BcastState (P M S V : Type*) where
  /-- Unordered multiset of pending input triggers and in-flight network messages. -/
  msgs : Multiset (BcastEvent P M V)
  /-- Local state of each process. -/
  proc : P → BcastProcState P S V

/-- Specification of a deterministic asynchronous message-passing broadcast algorithm over process
set `P`, network message type `M`, local state type `S`, and broadcast payload type `V`.

Mirrors `Cslib.FLP.Algorithm`: protocol transitions depend only on the incoming `BcastEvent` and
the recipient's internal `state : S`, never on the specification log `delivered`. -/
structure TotalOrderBroadcastAlg (P M S V : Type*) where
  /-- Initial internal state of each process `p : P`. -/
  init : P → S
  /-- Updated internal state of `e.dest` upon receiving event `e`. -/
  next : BcastEvent P M V → S → S
  /-- Network messages emitted by `e.dest` upon receiving event `e`. -/
  send : BcastEvent P M V → S → Multiset (NetEnvelope P M)
  /-- Broadcast messages newly delivered to `e.dest` upon receiving event `e`. -/
  deliver : BcastEvent P M V → S → List (BcastMsg P V)

/-- Action label of `TotalOrderBroadcastAlg.lts`: `some e` processes event `e`, and `none` is a
stuttering step (matching `Cslib.FLP.Action`). -/
abbrev BcastAction (P M V : Type*) := Option (BcastEvent P M V)

namespace TotalOrderBroadcastAlg

section Model

variable {P M S V : Type*}

/-- Initial global configuration for input assignment `inp : P → V`: one initial trigger
`⟨p, Sum.inl (inp p)⟩` per process `p : P` and empty delivery logs. -/
@[expose]
def start [Fintype P] (π : TotalOrderBroadcastAlg P M S V) (inp : P → V) : BcastState P M S V where
  msgs := Multiset.map (fun p => ⟨p, Sum.inl (inp p)⟩) Finset.univ.val
  proc := fun p => ⟨π.init p, []⟩

/-- Global state transition when `e.dest` receives `e` in state `s`. -/
@[expose]
def recvEvent [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (e : BcastEvent P M V) (s : BcastState P M S V) :
    BcastState P M S V :=
  let p := e.dest
  let st := (s.proc p).state
  { msgs := s.msgs.erase e + (π.send e st).map (fun env => ⟨env.dest, Sum.inr env.body⟩)
    proc := fun q =>
      if q = p then ⟨π.next e st, (s.proc p).delivered ++ π.deliver e st⟩
      else s.proc q }

/-- Labelled transition system of `π`, with stuttering step `none` matching
`Cslib.FLP.Algorithm`. -/
@[expose]
def lts [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) : LTS (BcastState P M S V) (BcastAction P M V) where
  Tr s act s' := match act with
    | some e => e ∈ s.msgs ∧ s' = π.recvEvent e s
    | none => s' = s

/-- Reachability from `π.start inp`. -/
@[expose]
def Reachable [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (inp : P → V) (s : BcastState P M S V) : Prop :=
  π.lts.CanReach (π.start inp) s

/-- Process `p` crashes (`BcastProcFaulty`) in `(ss, xs)` iff from some time `k` onward there is an
undelivered event addressed to `p` while `p` never processes another event (matching
`Cslib.FLP.ProcFaulty`). -/
@[expose]
def BcastProcFaulty (p : P) (ss : ωSequence (BcastState P M S V))
    (xs : ωSequence (BcastAction P M V)) : Prop :=
  ∃ k, (∃ e ∈ (ss k).msgs, e.dest = p) ∧ ∀ j, k ≤ j → ∀ e', xs j = some e' → e'.dest ≠ p

/-- Process `p` is fair/correct (`BcastProcFair`) in `(ss, xs)` iff every event in `msgs` addressed
to `p` is eventually processed by `p` (matching `Cslib.FLP.ProcFair`). -/
@[expose]
def BcastProcFair (p : P) (ss : ωSequence (BcastState P M S V))
    (xs : ωSequence (BcastAction P M V)) : Prop :=
  ∀ e, e.dest = p → ∀ k, e ∈ (ss k).msgs → ∃ j, k ≤ j ∧ xs j = some e

/-- An infinite run is fair iff every process is either crash-faulty or fair
(matching `Cslib.FLP.FairRun`). -/
@[expose]
def BcastFairRun (ss : ωSequence (BcastState P M S V))
    (xs : ωSequence (BcastAction P M V)) : Prop :=
  ∀ p, BcastProcFaulty p ss xs ∨ BcastProcFair p ss xs

/-- Number of crash-faulty processes in `(ss, xs)` over a finite process set `P` (matching
`Cslib.FLP.numProcFaulty`, with `[Fintype P]` guarding `Set.ncard`). -/
-- Finiteness restricts the public domain; `Set.ncard` itself does not require it.
@[expose, nolint unusedArguments]
noncomputable def bcastNumProcFaulty [Fintype P] (ss : ωSequence (BcastState P M S V))
    (xs : ωSequence (BcastAction P M V)) : ℕ :=
  {p | BcastProcFaulty p ss xs}.ncard

/-- An infinite execution `(ss, xs)` of `π` on input `inp` is `f`-admissible iff it starts at
`π.start inp`, follows `π.lts`, is fair, and has at most `f` crash-faulty processes
(matching `Cslib.FLP.Algorithm.AdmissibleRun`). -/
@[expose]
def AdmissibleRun [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (inp : P → V) (f : ℕ)
    (ss : ωSequence (BcastState P M S V)) (xs : ωSequence (BcastAction P M V)) : Prop :=
  ss 0 = π.start inp ∧ π.lts.OmegaExecution ss xs ∧
    BcastFairRun ss xs ∧ bcastNumProcFaulty ss xs ≤ f

/-- One-shot broadcast validity on `TotalOrderBroadcastAlg` (after [HadzilacosToueg1994], §3.1,
p. 10; [ChandraToueg1996], §4, p. 238): in every `f`-admissible run, every correct (`BcastProcFair`)
process `p` eventually delivers its own initial broadcast `⟨p, inp p⟩`. -/
@[expose]
def Validity [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  ∀ inp ss xs, π.AdmissibleRun inp f ss xs →
    ∀ p, BcastProcFair p ss xs → ∃ k, ⟨p, inp p⟩ ∈ ((ss k).proc p).delivered

/-- One-shot broadcast integrity on `TotalOrderBroadcastAlg` (after [HadzilacosToueg1994], §3.1,
p. 10; [ChandraToueg1996], §4, p. 238): in every `f`-admissible run, every correct process delivers
each message at most once (`Nodup`), and every delivered message `m` equals the initial broadcast
`⟨m.sender, inp m.sender⟩` of its sender. -/
@[expose]
def Integrity [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  ∀ inp ss xs, π.AdmissibleRun inp f ss xs →
    ∀ p, BcastProcFair p ss xs → ∀ k,
      ((ss k).proc p).delivered.Nodup ∧
        ∀ m ∈ ((ss k).proc p).delivered, m = ⟨m.sender, inp m.sender⟩

/-- One-shot broadcast agreement on `TotalOrderBroadcastAlg` (after [HadzilacosToueg1994], §3.1,
p. 10; [ChandraToueg1996], §4, p. 238): in every `f`-admissible run, if a correct process `p`
delivers `m`, then every correct process `q` eventually delivers `m`. -/
@[expose]
def Agreement [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  ∀ inp ss xs, π.AdmissibleRun inp f ss xs →
    ∀ p q, BcastProcFair p ss xs → BcastProcFair q ss xs →
      ∀ m k, m ∈ ((ss k).proc p).delivered → ∃ k', m ∈ ((ss k').proc q).delivered

/-- Non-uniform total-order delivery on one-shot `TotalOrderBroadcastAlg` (after
[HadzilacosToueg1994], §3.4, p. 13; [ChandraToueg1996], §7, p. 248): in every `f`-admissible run, if
two correct processes `p` and `q` both deliver `m₁` and `m₂`, then `p` delivers `m₁` before `m₂` iff
`q` delivers `m₁` before `m₂`. -/
@[expose]
def TotalOrder [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  ∀ inp ss xs, π.AdmissibleRun inp f ss xs →
    ∀ p q, BcastProcFair p ss xs → BcastProcFair q ss xs →
      ∀ m₁ m₂ k₁ k₂,
        m₁ ∈ ((ss k₁).proc p).delivered → m₂ ∈ ((ss k₁).proc p).delivered →
        m₁ ∈ ((ss k₂).proc q).delivered → m₂ ∈ ((ss k₂).proc q).delivered →
        (((ss k₁).proc p).delivered.idxOf m₁ < ((ss k₁).proc p).delivered.idxOf m₂ ↔
          ((ss k₂).proc q).delivered.idxOf m₁ < ((ss k₂).proc q).delivered.idxOf m₂)

/-- Uniform total-order delivery on one-shot `TotalOrderBroadcastAlg` (after [HadzilacosToueg1994],
§3.8, p. 15): in every reachable global configuration `s`, for any two processes `p` and `q`
(faulty or correct) that have both delivered `m₁` and `m₂`, `p` delivered `m₁` before `m₂` iff `q`
delivered `m₁` before `m₂`. -/
@[expose]
def UniformTotalOrder [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) : Prop :=
  ∀ inp s, π.Reachable inp s →
    ∀ p q m₁ m₂,
      m₁ ∈ (s.proc p).delivered → m₂ ∈ (s.proc p).delivered →
      m₁ ∈ (s.proc q).delivered → m₂ ∈ (s.proc q).delivered →
      ((s.proc p).delivered.idxOf m₁ < (s.proc p).delivered.idxOf m₂ ↔
        (s.proc q).delivered.idxOf m₁ < (s.proc q).delivered.idxOf m₂)

/-- One-shot `f`-resilient reliable broadcast specification on `TotalOrderBroadcastAlg` (after
[HadzilacosToueg1994], §3.1). -/
@[expose]
def SolvesReliableBroadcast [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  π.Validity f ∧ π.Integrity f ∧ π.Agreement f

/-- One-shot `f`-resilient total-order (atomic) broadcast specification on `TotalOrderBroadcastAlg`
(after [HadzilacosToueg1994], §3.4; [ChandraToueg1996], §7). -/
@[expose]
def SolvesTotalOrderBroadcast [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) (f : ℕ) : Prop :=
  π.SolvesReliableBroadcast f ∧ π.TotalOrder f

/-- Single transitions only append to each process's `delivered` log. -/
private theorem tr_delivered_prefix [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) {s s' : BcastState P M S V} {act : BcastAction P M V}
    (htr : π.lts.Tr s act s') (p : P) :
    (s.proc p).delivered <+: (s'.proc p).delivered := by
  cases act with
  | none =>
    simp only [lts] at htr
    rw [htr]
  | some e =>
    rcases htr with ⟨_, rfl⟩
    simp only [recvEvent]
    by_cases hp : p = e.dest
    · subst hp
      simp [List.prefix_append]
    · simp [hp]

/-- Finite executions only append to each process's `delivered` log. -/
theorem mTr_delivered_prefix [DecidableEq P] [DecidableEq M] [DecidableEq V]
    (π : TotalOrderBroadcastAlg P M S V) {s s' : BcastState P M S V}
    {xl : List (BcastAction P M V)} (hmtr : π.lts.MTr s xl s') (p : P) :
    (s.proc p).delivered <+: (s'.proc p).delivered := by
  induction hmtr with
  | refl => exact List.prefix_refl _
  | stepL htr _ ih => exact (π.tr_delivered_prefix htr p).trans ih

end Model

end TotalOrderBroadcastAlg

end Cslib.Distributed.CausalBroadcast
