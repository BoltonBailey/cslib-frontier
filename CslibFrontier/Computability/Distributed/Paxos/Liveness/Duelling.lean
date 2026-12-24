/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Paxos.Defs
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Order.Fin.Basic
import CslibFrontier.Computability.Distributed.Paxos.Liveness.SoleLeaderInvariants
import CslibFrontier.Computability.Distributed.Paxos.Liveness.SoleLeaderSweep
import CslibFrontier.Computability.Distributed.Paxos.Liveness.StepFacts

/-!
# Crash-free duelling-proposers livelock on `Fin 3`

Constructs `exists_duelling_proposers_livelock` after the two-proposer scenario of [Lamport2001]
§2.4 and [Lamport1998] §2.4 in the crash-stop Single-Decree Synod model, with explicit
crash-freedom, drop-freedom, stutter-freedom, and at-least-once eventual delivery (`∃ j`, unlike
the repeated delivery of `LiveAndLossless`) of every emitted `Phase1a`/`Phase2a` packet to all
three acceptors, every `Phase1b` packet to its owning proposer `b.proposer`, and (vacuously, as
none are emitted) every `Phase2b` packet to every learner.

## Main definitions

* `Cslib.Distributed.Paxos.majorityQuorumsFin3`: strict-majority quorum system on `Fin 3` (`t = 1`).

## Main results

* `Cslib.Distributed.Paxos.exists_duelling_proposers_livelock`: explicit crash-free, drop-free,
  stutter-free, at-least-once-delivered non-terminating duelling-proposers execution on `Fin 3`
  acceptors and `Fin 2` proposers with distinct inputs.
-/

public section

namespace Cslib.Distributed.Paxos

open Cslib Cslib.ωSequence

/-! ### Part 1: Duelling-proposers livelock on `Fin 3` -/

/-- Strict-majority quorum system on `Fin 3` tolerating `t = 1` acceptor crash (quorums of size at
least `2`). -/
@[expose] def majorityQuorumsFin3 : QuorumSystem (Fin 3) :=
  majorityQuorums (P := Fin 3) (t := 1) (by decide)

private def duellingInputs {V : Type*} (v₀ v₁ : V) : Fin 2 → V
  | 0 => v₀
  | 1 => v₁

private def duellingPrev2a {Learner V : Type*} (v₁ : V) :
    ℕ → List (SynodAction (Fin 2) (Fin 3) Learner V)
  | 0 => []
  | k' + 1 =>
    [ .recvPhase2a 0 ⟨k', 1⟩ v₁
    , .recvPhase2a 1 ⟨k', 1⟩ v₁
    , .recvPhase2a 2 ⟨k', 1⟩ v₁ ]

private def duellingHalf {Learner V : Type*} (p : Fin 2) (k : ℕ)
    (mid : List (SynodAction (Fin 2) (Fin 3) Learner V)) :
    List (SynodAction (Fin 2) (Fin 3) Learner V) :=
  [.prepare p k, .recvPhase1a 0 ⟨k, p⟩, .recvPhase1a 1 ⟨k, p⟩, .recvPhase1a 2 ⟨k, p⟩] ++
  mid ++
  [.recvPhase1b p 0 ⟨k, p⟩ none, .recvPhase1b p 1 ⟨k, p⟩ none, .recvPhase1b p 2 ⟨k, p⟩ none]

private def duellingCycle {Learner V : Type*} (v₀ v₁ : V) (k : ℕ) :
    List (SynodAction (Fin 2) (Fin 3) Learner V) :=
  duellingHalf 0 k (duellingPrev2a v₁ k) ++
  duellingHalf 1 k [.recvPhase2a 0 ⟨k, 0⟩ v₀, .recvPhase2a 1 ⟨k, 0⟩ v₀, .recvPhase2a 2 ⟨k, 0⟩ v₀]

private lemma fin3_singleton_zero_not_quorum :
    decide (∃ Q ∈ majorityQuorumsFin3.prepareQuorums, Q ⊆ ({0} : Finset (Fin 3))) = false := by
  decide

private lemma fin3_pair_zero_one_has_quorum :
    decide (∃ Q ∈ majorityQuorumsFin3.prepareQuorums, Q ⊆ ({0, 1} : Finset (Fin 3))) = true := by
  decide

private def DuellingMsgOk {V : Type*} (v₀ v₁ : V) (k : ℕ) (m : Msg (Fin 2) (Fin 3) V) : Prop :=
  ∃ r < k,
    m = .phase1a ⟨r, 0⟩ ∨
    m = .phase1a ⟨r, 1⟩ ∨
    (∃ a : Fin 3, m = .phase1b a ⟨r, 0⟩ none) ∨
    (∃ a : Fin 3, m = .phase1b a ⟨r, 1⟩ none) ∨
    m = .phase2a ⟨r, 0⟩ v₀ ∨
    m = .phase2a ⟨r, 1⟩ v₁

private structure DuellingBoundary {Learner V : Type*} (v₀ v₁ : V) (k : ℕ)
    (s : SynodState (Fin 2) (Fin 3) Learner V) : Prop where
  p0_in : (s.proposers 0).input = v₀
  p0_live : (s.proposers 0).crashed = false
  p0_round : match (s.proposers 0).round with | none => True | some r => r < k
  p1_in : (s.proposers 1).input = v₁
  p1_live : (s.proposers 1).crashed = false
  p1_round : match (s.proposers 1).round with | none => True | some r => r < k
  acc_live : ∀ a : Fin 3, (s.acceptors a).crashed = false
  acc_vote : ∀ a : Fin 3, (s.acceptors a).maxVoted = none
  acc_bal : ∀ a : Fin 3, aboveMaxBal (s.acceptors a).maxBal ⟨k, 0⟩ = true
  learners_live : ∀ l, (s.learners l).crashed = false
  learners_empty : ∀ l, (s.learners l).learned = none
  prev_2a1 : ∀ k', k = k' + 1 → Msg.phase2a ⟨k', 1⟩ v₁ ∈ s.msgs
  msgs_ok : ∀ m ∈ s.msgs, DuellingMsgOk v₀ v₁ k m

private lemma duellingBoundary_init {Learner V : Type*} (v₀ v₁ : V) :
    DuellingBoundary v₀ v₁ 0 (initState (Learner := Learner) (duellingInputs v₀ v₁)) where
  p0_in := rfl
  p0_live := rfl
  p0_round := trivial
  p1_in := rfl
  p1_live := rfl
  p1_round := trivial
  acc_live _ := rfl
  acc_vote _ := rfl
  acc_bal _ := rfl
  learners_live _ := rfl
  learners_empty _ := rfl
  prev_2a1 _ h := nomatch h
  msgs_ok _ hm := absurd hm (Finset.notMem_empty _)

private lemma duelling_recvPhase1a_step {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (a : Fin 3) (b : Ballot (Fin 2)) (u : SynodState (Fin 2) (Fin 3) Learner V)
    (ha_live : (u.acceptors a).crashed = false)
    (ha_vote : (u.acceptors a).maxVoted = none)
    (ha_bal : aboveMaxBal (u.acceptors a).maxBal b = true)
    (h1a : Msg.phase1a b ∈ u.msgs) :
    let u' := synodStep majorityQuorumsFin3 u (.recvPhase1a a b)
    (synodLts majorityQuorumsFin3).Tr u (.recvPhase1a a b) u' ∧
      u' = { u with
        msgs := insert (.phase1b a b none) u.msgs
        acceptors := fun q => if q = a then
          { maxBal := some b, maxVoted := none, crashed := false } else u.acceptors q } := by
  refine ⟨⟨⟨ha_live, h1a⟩, rfl⟩, ?_⟩
  dsimp only [synodStep, synodStepCore, AcceptorState.recvPhase1aStep]
  rw [ite_eq_left ha_bal, ha_vote]
  refine SynodState.ext rfl rfl (funext fun q => ?_) rfl
  by_cases hqa : q = a <;> simp only [hqa, ↓reduceIte, ha_live]

private lemma duelling_prep_and_1a {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (p : Fin 2) (val : V) (k : ℕ) (u : SynodState (Fin 2) (Fin 3) Learner V)
    (hp_in : (u.proposers p).input = val)
    (hp_live : (u.proposers p).crashed = false)
    (hp_round : match (u.proposers p).round with | none => True | some r => r < k)
    (hacc_live : ∀ a : Fin 3, (u.acceptors a).crashed = false)
    (hacc_vote : ∀ a : Fin 3, (u.acceptors a).maxVoted = none)
    (hacc_bal : ∀ a : Fin 3, aboveMaxBal (u.acceptors a).maxBal ⟨k, p⟩ = true) :
    let acts : List (SynodAction (Fin 2) (Fin 3) Learner V) :=
      [.prepare p k, .recvPhase1a 0 ⟨k, p⟩, .recvPhase1a 1 ⟨k, p⟩, .recvPhase1a 2 ⟨k, p⟩]
    let u' := acts.foldl (synodStep majorityQuorumsFin3) u
    (synodLts majorityQuorumsFin3).MTr u acts u' ∧
      u'.proposers p =
        { input := val, round := some k, proposed := false, promised := ∅,
          maxVote := none, crashed := false } ∧
      (∀ q, q ≠ p → u'.proposers q = u.proposers q) ∧
      (∀ a : Fin 3, u'.acceptors a =
        { maxBal := some ⟨k, p⟩, maxVoted := none, crashed := false }) ∧
      u'.learners = u.learners ∧
      u'.msgs = insert (.phase1b 2 ⟨k, p⟩ none) (insert (.phase1b 1 ⟨k, p⟩ none)
        (insert (.phase1b 0 ⟨k, p⟩ none) (insert (.phase1a ⟨k, p⟩) u.msgs))) := by
  intro acts u'
  let b : Ballot (Fin 2) := ⟨k, p⟩
  set u1 := synodStep majorityQuorumsFin3 u (.prepare p k)
  have hu1_def : u1 =
      { u with
        msgs := insert (.phase1a b) u.msgs
        proposers := fun q => if q = p then
          { input := val, round := some k, proposed := false, promised := ∅,
            maxVote := none, crashed := false } else u.proposers q } := by
    dsimp only [u1, synodStep, synodStepCore, ProposerState.prepareStep]
    refine SynodState.ext rfl (funext fun q => ?_) rfl rfl
    by_cases hqp : q = p <;> simp only [hqp, ↓reduceIte, hp_in, hp_live]
  have tr1 : (synodLts majorityQuorumsFin3).Tr u (.prepare p k) u1 := ⟨⟨hp_live, hp_round⟩, rfl⟩
  obtain ⟨tr2, hu2_def⟩ := duelling_recvPhase1a_step 0 b u1 (hacc_live 0) (hacc_vote 0)
    (hacc_bal 0) (by simp [hu1_def])
  set u2 := synodStep majorityQuorumsFin3 u1 (.recvPhase1a 0 b)
  have hu2_a1 : u2.acceptors 1 = u.acceptors 1 := by simp [hu2_def, hu1_def]
  obtain ⟨tr3, hu3_def⟩ := duelling_recvPhase1a_step 1 b u2 (hu2_a1 ▸ hacc_live 1)
    (hu2_a1 ▸ hacc_vote 1) (hu2_a1 ▸ hacc_bal 1) (by simp [hu2_def, hu1_def])
  set u3 := synodStep majorityQuorumsFin3 u2 (.recvPhase1a 1 b)
  have hu3_a2 : u3.acceptors 2 = u.acceptors 2 := by simp [hu3_def, hu2_def, hu1_def]
  obtain ⟨tr4, hu4_def⟩ := duelling_recvPhase1a_step 2 b u3 (hu3_a2 ▸ hacc_live 2)
    (hu3_a2 ▸ hacc_vote 2) (hu3_a2 ▸ hacc_bal 2) (by simp [hu3_def, hu2_def, hu1_def])
  set u4 := synodStep majorityQuorumsFin3 u3 (.recvPhase1a 2 b)
  refine ⟨LTS.MTr.stepL tr1 (LTS.MTr.stepL tr2 (LTS.MTr.stepL tr3 (LTS.MTr.stepL tr4 .refl))), ?_⟩
  rw [show u' = u4 from rfl, hu4_def, hu3_def, hu2_def, hu1_def]
  exact ⟨ite_eq_left rfl, fun q hqp => ite_eq_right hqp, fun a => by
    match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl, rfl, rfl⟩

private lemma duelling_reject_2a_one {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (a : Fin 3) (b : Ballot (Fin 2)) (val : V) (u : SynodState (Fin 2) (Fin 3) Learner V)
    (ha_live : (u.acceptors a).crashed = false)
    (ha_rej : allowsVote (u.acceptors a).maxBal b = false)
    (h2a : Msg.phase2a b val ∈ u.msgs) :
    (synodLts majorityQuorumsFin3).Tr u (.recvPhase2a a b val) u ∧
      synodStep majorityQuorumsFin3 u (.recvPhase2a a b val) = u := by
  have heq : synodStep majorityQuorumsFin3 u (.recvPhase2a a b val) = u := by
    dsimp only [synodStep, synodStepCore, AcceptorState.recvPhase2aStep]
    rw [ha_rej]
    refine SynodState.ext rfl rfl (funext fun q => ?_) rfl
    by_cases hqa : q = a <;> simp only [hqa, Bool.false_eq_true, ↓reduceIte]
  exact ⟨⟨⟨ha_live, h2a⟩, heq.symm⟩, heq⟩

private lemma duelling_reject_2a {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (b : Ballot (Fin 2)) (val : V) (u : SynodState (Fin 2) (Fin 3) Learner V)
    (hacc_live : ∀ a : Fin 3, (u.acceptors a).crashed = false)
    (hacc_rej : ∀ a : Fin 3, allowsVote (u.acceptors a).maxBal b = false)
    (h2a : Msg.phase2a b val ∈ u.msgs) :
    let acts : List (SynodAction (Fin 2) (Fin 3) Learner V) :=
      [.recvPhase2a 0 b val, .recvPhase2a 1 b val, .recvPhase2a 2 b val]
    (synodLts majorityQuorumsFin3).MTr u acts u ∧
      acts.foldl (synodStep majorityQuorumsFin3) u = u := by
  obtain ⟨tr0, eq0⟩ := duelling_reject_2a_one 0 b val u (hacc_live 0) (hacc_rej 0) h2a
  obtain ⟨tr1, eq1⟩ := duelling_reject_2a_one 1 b val u (hacc_live 1) (hacc_rej 1) h2a
  obtain ⟨tr2, eq2⟩ := duelling_reject_2a_one 2 b val u (hacc_live 2) (hacc_rej 2) h2a
  refine ⟨LTS.MTr.stepL tr0 (LTS.MTr.stepL tr1 (LTS.MTr.stepL tr2 .refl)), ?_⟩
  simp only [List.foldl_cons, List.foldl_nil, eq0, eq1, eq2]

private lemma duelling_recvPhase1b_step {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (p : Fin 2) (a : Fin 3) (val : V) (k : ℕ) (prop : Bool) (prom : Finset (Fin 3))
    (u : SynodState (Fin 2) (Fin 3) Learner V)
    (hp : u.proposers p =
      { input := val, round := some k, proposed := prop, promised := prom,
        maxVote := none, crashed := false })
    (ha : a ∉ prom) (h1b : Msg.phase1b a ⟨k, p⟩ none ∈ u.msgs) :
    (synodLts majorityQuorumsFin3).Tr u (.recvPhase1b p a ⟨k, p⟩ none)
        (synodStep majorityQuorumsFin3 u (.recvPhase1b p a ⟨k, p⟩ none)) ∧
      synodStep majorityQuorumsFin3 u (.recvPhase1b p a ⟨k, p⟩ none) =
        { u with
          msgs :=
            if !prop &&
                decide (∃ Q ∈ majorityQuorumsFin3.prepareQuorums, Q ⊆ insert a prom) then
              insert (.phase2a ⟨k, p⟩ val) u.msgs
            else u.msgs
          proposers := fun q => if q = p then
            { input := val, round := some k,
              proposed := prop || (!prop &&
                decide (∃ Q ∈ majorityQuorumsFin3.prepareQuorums, Q ⊆ insert a prom)),
              promised := insert a prom, maxVote := none, crashed := false }
            else u.proposers q } := by
  refine ⟨⟨⟨by rw [hp], h1b⟩, rfl⟩, ?_⟩
  dsimp only [synodStep, synodStepCore, ProposerState.recvPhase1bStep]
  rw [hp]
  dsimp only [mergeVote]
  rw [ite_eq_left ⟨rfl, ha⟩]
  by_cases hemit :
      (!prop && decide (∃ Q ∈ majorityQuorumsFin3.prepareQuorums, Q ⊆ insert a prom)) = true
  · simp only [hemit, ↓reduceIte, Bool.or_true, Option.elim_some, Option.elim_none]
  · simp only [Bool.not_eq_true] at hemit
    simp only [hemit, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Option.elim_none]

private lemma duelling_recv_three_1b {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (p : Fin 2) (val : V) (k : ℕ) (u : SynodState (Fin 2) (Fin 3) Learner V)
    (hp : u.proposers p =
      { input := val, round := some k, proposed := false, promised := ∅,
        maxVote := none, crashed := false })
    (h1b : ∀ a : Fin 3, Msg.phase1b a ⟨k, p⟩ none ∈ u.msgs) :
    let acts : List (SynodAction (Fin 2) (Fin 3) Learner V) :=
      [.recvPhase1b p 0 ⟨k, p⟩ none, .recvPhase1b p 1 ⟨k, p⟩ none, .recvPhase1b p 2 ⟨k, p⟩ none]
    let u' := acts.foldl (synodStep majorityQuorumsFin3) u
    (synodLts majorityQuorumsFin3).MTr u acts u' ∧
      ((u'.proposers p).input = val ∧ (u'.proposers p).crashed = false ∧
        (u'.proposers p).round = some k) ∧
      (∀ q, q ≠ p → u'.proposers q = u.proposers q) ∧
      u'.acceptors = u.acceptors ∧
      u'.learners = u.learners ∧
      u'.msgs = insert (.phase2a ⟨k, p⟩ val) u.msgs := by
  intro acts u'
  let b : Ballot (Fin 2) := ⟨k, p⟩
  have hins01 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
  obtain ⟨tr1, hu1_def⟩ :=
    duelling_recvPhase1b_step p 0 val k false ∅ u hp (Finset.notMem_empty 0) (h1b 0)
  set u1 := synodStep majorityQuorumsFin3 u (.recvPhase1b p 0 b none)
  have hu1_p : u1.proposers p =
      { input := val, round := some k, proposed := false, promised := {0},
        maxVote := none, crashed := false } := by
    rw [hu1_def, Finset.insert_empty, fin3_singleton_zero_not_quorum]
    simp
  obtain ⟨tr2, hu2_def⟩ :=
    duelling_recvPhase1b_step p 1 val k false {0} u1 hu1_p (by decide)
      (by
        rw [hu1_def, Finset.insert_empty, fin3_singleton_zero_not_quorum]
        exact h1b 1)
  set u2 := synodStep majorityQuorumsFin3 u1 (.recvPhase1b p 1 b none)
  have hu2_p : u2.proposers p =
      { input := val, round := some k, proposed := true, promised := {0, 1},
        maxVote := none, crashed := false } := by
    rw [hu2_def, hins01, fin3_pair_zero_one_has_quorum]
    simp
  obtain ⟨tr3, hu3_def⟩ :=
    duelling_recvPhase1b_step p 2 val k true {0, 1} u2 hu2_p (by decide)
      (by
        rw [hu2_def, hins01, fin3_pair_zero_one_has_quorum, hu1_def, Finset.insert_empty,
          fin3_singleton_zero_not_quorum]
        exact Finset.mem_insert_of_mem (h1b 2))
  set u3 := synodStep majorityQuorumsFin3 u2 (.recvPhase1b p 2 b none)
  refine ⟨LTS.MTr.stepL tr1 (LTS.MTr.stepL tr2 (LTS.MTr.stepL tr3 .refl)), ?_⟩
  rw [show u' = u3 from rfl, hu3_def, hu2_def, hu1_def, Finset.insert_empty, hins01,
    fin3_singleton_zero_not_quorum, fin3_pair_zero_one_has_quorum]
  exact ⟨by simp, fun q hqp => by simp [hqp], rfl, rfl, by simp⟩

private lemma duellingMsgOk_step {V : Type*} [DecidableEq V] (v₀ v₁ : V) (k : ℕ)
    {S : Finset (Msg (Fin 2) (Fin 3) V)} (hS : ∀ m ∈ S, DuellingMsgOk v₀ v₁ k m)
    (m : Msg (Fin 2) (Fin 3) V)
    (hm : m ∈ insert (.phase2a ⟨k, 1⟩ v₁) (insert (.phase1b 2 ⟨k, 1⟩ none)
      (insert (.phase1b 1 ⟨k, 1⟩ none) (insert (.phase1b 0 ⟨k, 1⟩ none)
        (insert (.phase1a ⟨k, 1⟩) (insert (.phase2a ⟨k, 0⟩ v₀)
          (insert (.phase1b 2 ⟨k, 0⟩ none) (insert (.phase1b 1 ⟨k, 0⟩ none)
            (insert (.phase1b 0 ⟨k, 0⟩ none) (insert (.phase1a ⟨k, 0⟩) S)))))))))) :
    DuellingMsgOk v₀ v₁ (k + 1) m := by
  simp only [Finset.mem_insert] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hmS
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Or.inl ⟨2, rfl⟩)))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Or.inl ⟨1, rfl⟩)))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inl rfl)⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inl ⟨2, rfl⟩))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inr (Or.inr (Or.inl ⟨0, rfl⟩))⟩
  · exact ⟨k, Nat.lt_succ_self k, Or.inl rfl⟩
  · obtain ⟨r, hr, hok⟩ := hS m hmS
    exact ⟨r, Nat.lt_succ_of_lt hr, hok⟩

private lemma duelling_half_step {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (p : Fin 2) (val : V) (k : ℕ) (mid : List (SynodAction (Fin 2) (Fin 3) Learner V))
    (s : SynodState (Fin 2) (Fin 3) Learner V)
    (hp_in : (s.proposers p).input = val) (hp_live : (s.proposers p).crashed = false)
    (hp_round : match (s.proposers p).round with | none => True | some r => r < k)
    (hacc_live : ∀ a : Fin 3, (s.acceptors a).crashed = false)
    (hacc_vote : ∀ a : Fin 3, (s.acceptors a).maxVoted = none)
    (hacc_bal : ∀ a : Fin 3, aboveMaxBal (s.acceptors a).maxBal ⟨k, p⟩ = true)
    (hmid : ∀ s1 : SynodState (Fin 2) (Fin 3) Learner V,
      (∀ a : Fin 3, s1.acceptors a =
        { maxBal := some ⟨k, p⟩, maxVoted := none, crashed := false }) →
      s1.msgs = insert (.phase1b 2 ⟨k, p⟩ none) (insert (.phase1b 1 ⟨k, p⟩ none)
        (insert (.phase1b 0 ⟨k, p⟩ none) (insert (.phase1a ⟨k, p⟩) s.msgs))) →
      (synodLts majorityQuorumsFin3).MTr s1 mid s1 ∧
        mid.foldl (synodStep majorityQuorumsFin3) s1 = s1) :
    let s' := (duellingHalf p k mid).foldl (synodStep majorityQuorumsFin3) s
    (synodLts majorityQuorumsFin3).MTr s (duellingHalf p k mid) s' ∧
      ((s'.proposers p).input = val ∧ (s'.proposers p).crashed = false ∧
        (s'.proposers p).round = some k) ∧
      (∀ q, q ≠ p → s'.proposers q = s.proposers q) ∧
      (∀ a : Fin 3, s'.acceptors a =
        { maxBal := some ⟨k, p⟩, maxVoted := none, crashed := false }) ∧
      s'.learners = s.learners ∧
      s'.msgs = insert (.phase2a ⟨k, p⟩ val) (insert (.phase1b 2 ⟨k, p⟩ none)
        (insert (.phase1b 1 ⟨k, p⟩ none) (insert (.phase1b 0 ⟨k, p⟩ none)
          (insert (.phase1a ⟨k, p⟩) s.msgs)))) := by
  intro s'
  let b : Ballot (Fin 2) := ⟨k, p⟩
  obtain ⟨mtr1, hs1_p, hs1_po, hs1_acc, hs1_l, hs1_m⟩ :=
    duelling_prep_and_1a p val k s hp_in hp_live hp_round hacc_live hacc_vote hacc_bal
  set s1 := ([SynodAction.prepare p k, .recvPhase1a 0 b, .recvPhase1a 1 b,
    .recvPhase1a 2 b] : List (SynodAction (Fin 2) (Fin 3) Learner V)).foldl
    (synodStep majorityQuorumsFin3) s
  obtain ⟨mtr2, hs2_eq⟩ := hmid s1 hs1_acc hs1_m
  obtain ⟨mtr3, hs3_p, hs3_po, hs3_acc, hs3_l, hs3_m⟩ :=
    duelling_recv_three_1b p val k s1 hs1_p (fun a => by
      rw [hs1_m]
      match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp)
  have hfold : s' = ([SynodAction.recvPhase1b p 0 b none, .recvPhase1b p 1 b none,
      .recvPhase1b p 2 b none] : List (SynodAction (Fin 2) (Fin 3) Learner V)).foldl
      (synodStep majorityQuorumsFin3) s1 := by
    dsimp only [s', duellingHalf]
    simp only [List.foldl_append]
    have h1 : ([SynodAction.prepare p k, .recvPhase1a 0 b, .recvPhase1a 1 b,
        .recvPhase1a 2 b] : List (SynodAction (Fin 2) (Fin 3) Learner V)).foldl
        (synodStep majorityQuorumsFin3) s = s1 := rfl
    rw [h1, hs2_eq]
  rw [hfold]
  exact ⟨(mtr1.comp _ mtr2).comp _ mtr3, hs3_p, fun q hq => (hs3_po q hq).trans (hs1_po q hq),
    fun a => by rw [hs3_acc, hs1_acc a], hs3_l.trans hs1_l, by rw [hs3_m, hs1_m]⟩

private lemma duellingCycle_step {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (v₀ v₁ : V) (k : ℕ) (s : SynodState (Fin 2) (Fin 3) Learner V)
    (hb : DuellingBoundary v₀ v₁ k s) :
    let s' := (duellingCycle (Learner := Learner) v₀ v₁ k).foldl
      (synodStep majorityQuorumsFin3) s
    (synodLts majorityQuorumsFin3).MTr s (duellingCycle v₀ v₁ k) s' ∧
      DuellingBoundary v₀ v₁ (k + 1) s' ∧
      Msg.phase1a ⟨k, 0⟩ ∈ s'.msgs ∧
      Msg.phase1a ⟨k, 1⟩ ∈ s'.msgs ∧
      Msg.phase2a ⟨k, 0⟩ v₀ ∈ s'.msgs ∧
      Msg.phase2a ⟨k, 1⟩ v₁ ∈ s'.msgs := by
  obtain ⟨mtr0, h0_p0, h0_po, h0_acc, h0_l, h0_m⟩ :=
    duelling_half_step 0 v₀ k (duellingPrev2a v₁ k) s
      hb.p0_in hb.p0_live hb.p0_round hb.acc_live hb.acc_vote hb.acc_bal (fun s1 hs1_acc hs1_m => by
        cases k with
        | zero => exact ⟨.refl, rfl⟩
        | succ k' =>
          refine duelling_reject_2a ⟨k', 1⟩ v₁ s1 (fun a => by rw [hs1_acc a])
            (fun a => by simp [hs1_acc a, allowsVote, Ballot.le_iff]) ?_
          rw [hs1_m]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hb.prev_2a1 k' rfl)))))
  set sMid := (duellingHalf 0 k (duellingPrev2a v₁ k)).foldl (synodStep majorityQuorumsFin3) s
  have hsMid_p1 : sMid.proposers 1 = s.proposers 1 := h0_po 1 (by decide)
  obtain ⟨mtr1, h1_p1, h1_po, h1_acc, h1_l, h1_m⟩ :=
    duelling_half_step 1 v₁ k [.recvPhase2a 0 ⟨k, 0⟩ v₀, .recvPhase2a 1 ⟨k, 0⟩ v₀,
      .recvPhase2a 2 ⟨k, 0⟩ v₀] sMid
      (hsMid_p1 ▸ hb.p1_in) (hsMid_p1 ▸ hb.p1_live) (hsMid_p1 ▸ hb.p1_round)
      (fun a => by rw [h0_acc a]) (fun a => by rw [h0_acc a])
      (fun a => by simp [h0_acc a, aboveMaxBal, Ballot.lt_iff])
      (fun s1 hs1_acc hs1_m => duelling_reject_2a ⟨k, 0⟩ v₀ s1 (fun a => by rw [hs1_acc a])
        (fun a => by simp [hs1_acc a, allowsVote, Ballot.le_iff])
        (by simp [hs1_m, h0_m]))
  have hs'_p0 := h1_po 0 (by decide)
  have hs'_msgs : _ = insert (.phase2a ⟨k, 1⟩ v₁) (insert (.phase1b 2 ⟨k, 1⟩ none)
      (insert (.phase1b 1 ⟨k, 1⟩ none) (insert (.phase1b 0 ⟨k, 1⟩ none)
        (insert (.phase1a ⟨k, 1⟩) (insert (.phase2a ⟨k, 0⟩ v₀)
          (insert (.phase1b 2 ⟨k, 0⟩ none) (insert (.phase1b 1 ⟨k, 0⟩ none)
            (insert (.phase1b 0 ⟨k, 0⟩ none) (insert (.phase1a ⟨k, 0⟩) s.msgs))))))))) :=
    h1_m.trans (by rw [h0_m])
  dsimp only [duellingCycle]
  rw [List.foldl_append]
  refine ⟨mtr0.comp _ mtr1, ?_, hs'_msgs.symm ▸ by simp, hs'_msgs.symm ▸ by simp,
    hs'_msgs.symm ▸ by simp, hs'_msgs.symm ▸ by simp⟩
  exact
    { p0_in := (congrArg ProposerState.input hs'_p0).trans h0_p0.1
      p0_live := (congrArg ProposerState.crashed hs'_p0).trans h0_p0.2.1
      p0_round := by
        rw [hs'_p0, h0_p0.2.2]
        exact Nat.lt_succ_self k
      p1_in := h1_p1.1
      p1_live := h1_p1.2.1
      p1_round := by
        rw [h1_p1.2.2]
        exact Nat.lt_succ_self k
      acc_live := fun a => by rw [h1_acc a]
      acc_vote := fun a => by rw [h1_acc a]
      acc_bal := fun a => by
        rw [h1_acc a]
        simp [aboveMaxBal, Ballot.lt_iff]
      learners_live := fun l => (congrFun (h1_l.trans h0_l) l) ▸ hb.learners_live l
      learners_empty := fun l => (congrFun (h1_l.trans h0_l) l) ▸ hb.learners_empty l
      prev_2a1 := by
        rintro _ ⟨⟩
        exact hs'_msgs.symm ▸ by simp
      msgs_ok := fun m hm => duellingMsgOk_step v₀ v₁ k hb.msgs_ok m (hs'_msgs ▸ hm) }

private def duellingStateSeq {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (v₀ v₁ : V) : ℕ → SynodState (Fin 2) (Fin 3) Learner V
  | 0 => initState (duellingInputs v₀ v₁)
  | k + 1 => (duellingCycle v₀ v₁ k).foldl
      (synodStep majorityQuorumsFin3) (duellingStateSeq v₀ v₁ k)

private lemma duellingStateSeq_inv {Learner V : Type*} [DecidableEq Learner] [DecidableEq V]
    (v₀ v₁ : V) (k : ℕ) :
    DuellingBoundary v₀ v₁ k (duellingStateSeq (Learner := Learner) v₀ v₁ k) := by
  induction k with
  | zero => exact duellingBoundary_init v₀ v₁
  | succ k ih => exact (duellingCycle_step v₀ v₁ k _ ih).2.1

private lemma duellingCycle_action_clean {Learner V : Type*} (v₀ v₁ : V) (k : ℕ)
    (act : SynodAction (Fin 2) (Fin 3) Learner V) (hact : act ∈ duellingCycle v₀ v₁ k) :
    act ≠ .stutter ∧ (∀ m, act ≠ .drop m) ∧ (∀ p, act ≠ .crashProposer p) ∧
      (∀ a, act ≠ .crashAcceptor a) ∧ (∀ l, act ≠ .crashLearner l) := by
  have hprev : ∀ x ∈ duellingPrev2a (Learner := Learner) v₁ k,
      x ≠ .stutter ∧ (∀ m, x ≠ .drop m) ∧ (∀ p, x ≠ .crashProposer p) ∧
        (∀ a, x ≠ .crashAcceptor a) ∧ (∀ l, x ≠ .crashLearner l) := by
    cases k with
    | zero => rintro _ ⟨⟩
    | succ k' =>
      intro x hx
      simp only [duellingPrev2a, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact ⟨nofun, nofun, nofun, nofun, nofun⟩
  simp only [duellingCycle, duellingHalf, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hact
  rcases hact with (((rfl | rfl | rfl | rfl) | hp) | (rfl | rfl | rfl)) |
      (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl))
  all_goals first | exact hprev _ hp | exact ⟨nofun, nofun, nofun, nofun, nofun⟩

/-- Crash-free livelock witness after the two-proposer scenario of [Lamport2001] §2.4 and
[Lamport1998] §2.4 in the crash-stop Single-Decree Synod model (not a cited theorem endpoint): over
any nontrivial value domain `[Nontrivial V]`, `synodLts` on `Fin 3` acceptors
(`majorityQuorumsFin3`) and `Fin 2` proposers admits an explicit crash-free, drop-free,
stutter-free infinite execution with distinct proposer inputs (`inputs 0 ≠ inputs 1`) in which
every emitted packet is delivered at least once (`∃ j`, unlike the repeated delivery of
`LiveAndLossless`: `Phase1a`/`Phase2a` to all three acceptors, `Phase1b` to its owning proposer
`b.proposer`, and vacuously `Phase2b` to every learner), both proposers prepare and propose in
every round `k : ℕ`, yet alternating `Phase1a` prepares perpetually preempt `Phase2a` so every
`Phase2a` is rejected, no acceptor ever votes, and no learner ever decides. -/
theorem exists_duelling_proposers_livelock {Learner V : Type*}
    [DecidableEq Learner] [DecidableEq V] [Nontrivial V] :
    ∃ (inputs : Fin 2 → V) (ss : ωSequence (SynodState (Fin 2) (Fin 3) Learner V))
      (xs : ωSequence (SynodAction (Fin 2) (Fin 3) Learner V)),
      inputs 0 ≠ inputs 1 ∧
      ss 0 = initState inputs ∧
      (synodLts majorityQuorumsFin3).OmegaExecution ss xs ∧
      (∀ n, xs n ≠ .stutter ∧ (∀ m, xs n ≠ .drop m) ∧
        (∀ p, xs n ≠ .crashProposer p) ∧ (∀ a, xs n ≠ .crashAcceptor a) ∧
        (∀ l, xs n ≠ .crashLearner l)) ∧
      ((∀ n p, ((ss n).proposers p).crashed = false) ∧
        (∀ n a, ((ss n).acceptors a).crashed = false) ∧
        (∀ n l, ((ss n).learners l).crashed = false)) ∧
      (∀ k, ∃ n, Msg.phase1a ⟨k, 0⟩ ∈ (ss n).msgs ∧
        Msg.phase1a ⟨k, 1⟩ ∈ (ss n).msgs ∧
        Msg.phase2a ⟨k, 0⟩ (inputs 0) ∈ (ss n).msgs ∧
        Msg.phase2a ⟨k, 1⟩ (inputs 1) ∈ (ss n).msgs) ∧
      ((∀ n b, Msg.phase1a b ∈ (ss n).msgs → ∀ a : Fin 3, ∃ j, xs j = .recvPhase1a a b) ∧
        (∀ n a b mv, Msg.phase1b a b mv ∈ (ss n).msgs →
          ∃ j, xs j = .recvPhase1b b.proposer a b mv) ∧
        (∀ n b v, Msg.phase2a b v ∈ (ss n).msgs →
          ∀ a : Fin 3, ∃ j, xs j = .recvPhase2a a b v) ∧
        (∀ n a b v, Msg.phase2b a b v ∈ (ss n).msgs →
          ∀ l : Learner, ∃ j, xs j = .recvPhase2b l a b v)) ∧
      (∀ n a, ((ss n).acceptors a).maxVoted = none) ∧
      (∀ n l, ((ss n).learners l).learned = none) := by
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  let inputs := duellingInputs v₀ v₁
  let ts : ωSequence _ := ωSequence.mk (duellingStateSeq (Learner := Learner) v₀ v₁)
  let xls : ωSequence _ := ωSequence.mk (duellingCycle (Learner := Learner) v₀ v₁)
  have hstep k :=
    duellingCycle_step (Learner := Learner) v₀ v₁ k (ts k) (duellingStateSeq_inv _ _ k)
  have hpos k : 0 < (xls k).length := by simp [xls, duellingCycle, duellingHalf]
  have : Inhabited (SynodAction (Fin 2) (Fin 3) Learner V) := ⟨.stutter⟩
  obtain ⟨ss, hexec, hts⟩ := LTS.OmegaExecution.flatten_mTr (fun k => (hstep k).1) hpos
  have hinit : ss 0 = initState inputs := by
    simpa only [cumLen_zero, ts, get_fun, duellingStateSeq, inputs] using hts 0
  have hclean : ∀ n, xls.flatten n ≠ .stutter ∧ (∀ m, xls.flatten n ≠ .drop m) ∧
      (∀ p, xls.flatten n ≠ .crashProposer p) ∧ (∀ a, xls.flatten n ≠ .crashAcceptor a) ∧
      (∀ l, xls.flatten n ≠ .crashLearner l) :=
    (forall_flatten_iff hpos _).mpr fun k =>
      List.forall_iff_forall_mem.mpr fun act => duellingCycle_action_clean v₀ v₁ k act
  have hlive : ∀ n, (∀ p, ((ss n).proposers p).crashed = false) ∧
      (∀ a, ((ss n).acceptors a).crashed = false) ∧
      (∀ l, ((ss n).learners l).crashed = false) := fun n => by
    induction n with
    | zero => exact ⟨fun _ => hinit ▸ rfl, fun _ => hinit ▸ rfl, fun _ => hinit ▸ rfl⟩
    | succ n ih =>
      obtain ⟨_, h1, h2, h3, h4⟩ := hclean n
      obtain ⟨_, hp, ha, hl⟩ := synodStep_preserve_of_delivery majorityQuorumsFin3 h1 h2 h3 h4
      rw [(hexec n).2]
      exact ⟨fun p => (hp p).trans (ih.1 p), fun a => (ha a).trans (ih.2.1 a),
        fun l => (hl l).trans (ih.2.2 l)⟩
  have hflat k act (hact : act ∈ duellingCycle (Learner := Learner) v₀ v₁ k) :
      ∃ j, xls.flatten j = act := by
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (show act ∈ xls k from hact)
    exact ⟨xls.cumLen k + i, (xls.flatten_get_add hi hpos).trans hget⟩
  have hok n m (hm : m ∈ (ss n).msgs) : DuellingMsgOk v₀ v₁ n m :=
    (duellingStateSeq_inv v₀ v₁ n).msgs_ok m (hts n ▸
      msg_persist_of_no_drop majorityQuorumsFin3 hexec (fun k => (hclean k).2.1 m)
        ((cumLen_strictMono hpos).id_le n) hm)
  have hmtr n := hexec.extract_mTr ((cumLen_strictMono hpos).id_le n)
  refine ⟨inputs, ss, xls.flatten, hne, hinit, hexec, hclean,
    ⟨fun n => (hlive n).1, fun n => (hlive n).2.1, fun n => (hlive n).2.2⟩,
    fun k => ⟨xls.cumLen (k + 1), (hts (k + 1)).symm ▸ (hstep k).2.2⟩,
    ⟨fun n b hm a => ?_, fun n a b mv hm => ?_, fun n b v hm a => ?_, fun n a b v hm _ => ?_⟩,
    fun n a => maxVoted_none_of_mTr (hmtr n)
      ((hts n).symm ▸ (duellingStateSeq_inv v₀ v₁ n).acc_vote a),
    fun n l => learned_none_of_mTr (hmtr n)
      (hts n ▸ (duellingStateSeq_inv v₀ v₁ n).learners_empty l)⟩
  · obtain ⟨r, _, h | h | ⟨_, h⟩ | ⟨_, h⟩ | h | h⟩ := hok n _ hm <;> cases h <;>
      exact hflat r _ (by match a with | 0 | 1 | 2 => simp [duellingCycle, duellingHalf])
  · obtain ⟨r, _, h | h | ⟨_, h⟩ | ⟨_, h⟩ | h | h⟩ := hok n _ hm <;> cases h <;>
      exact hflat r _ (by match a with | 0 | 1 | 2 => simp [duellingCycle, duellingHalf])
  · obtain ⟨r, _, h | h | ⟨_, h⟩ | ⟨_, h⟩ | h | h⟩ := hok n _ hm <;> cases h
    · exact hflat r _ (by match a with | 0 | 1 | 2 => simp [duellingCycle, duellingHalf])
    · exact hflat (r + 1) _ (by
        match a with | 0 | 1 | 2 => simp [duellingCycle, duellingHalf, duellingPrev2a])
  · obtain ⟨_, _, h | h | ⟨_, h⟩ | ⟨_, h⟩ | h | h⟩ := hok n _ hm <;> cases h

end Cslib.Distributed.Paxos
