/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.Paxos.Liveness

/-! Crash-stop Single-Decree Synod and Flexible Paxos protocol checks: strict-majority quorum
checks on `Fin 3` (`t = 1`), computable `decide`-checked execution traces for (a) single-ballot
consensus with packet loss, duplicate redelivery, and an acceptor crash, (b) mid-flight ballot
preemption `b₁ < b₂` where quorum intersection forces proposer `1` to carry proposer `0`'s chosen
value forward into `b₂`, (c) a 2-round (37-step) finite prefix of duelling proposers, and (d)
Flexible Paxos on `Fin 4` with separate prepare/accept quorums (`fourQuorums` with disjoint accept
quorums surviving two acceptor crashes, `gridQuorums`, and `exists_thresholdQuorums_iff`
impossibility for `qPrepare = qAccept = 2`), alongside crash-stop safety checks
(`paxos_agreement_crashStop`, `paxos_validity_crashStop`, `phase2a_unique_of_ballot_crashStop`,
`chosenAt_implies_higher_phase2a_eq_crashStop`). -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Paxos

open Cslib Cslib.Distributed.Paxos

/-! ### Computable trace checker for `synodLts` -/

/-- Computable Boolean checker verifying that every action in `xl` is enabled along `synodStep`. -/
@[expose] public def validTrace {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (s : SynodState Proposer Acceptor Learner V) :
    List (SynodAction Proposer Acceptor Learner V) → Bool
  | [] => true
  | act :: rest => decide (synodEnabled s act) && validTrace qs (synodStep qs s act) rest

/-- Run a finite list of Synod actions from `s`. -/
@[expose] public def runTrace {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (s : SynodState Proposer Acceptor Learner V)
    (xl : List (SynodAction Proposer Acceptor Learner V)) :
    SynodState Proposer Acceptor Learner V :=
  xl.foldl (synodStep qs) s

public theorem mTr_of_validTrace {Proposer Acceptor Learner V : Type*}
    [LinearOrder Proposer] [DecidableEq Acceptor] [DecidableEq Learner] [DecidableEq V]
    (qs : QuorumSystem Acceptor) (s : SynodState Proposer Acceptor Learner V)
    (xl : List (SynodAction Proposer Acceptor Learner V))
    (hv : validTrace qs s xl = true) :
    (synodLts qs).MTr s xl (runTrace qs s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [validTrace, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact LTS.MTr.stepL ⟨hv.1, rfl⟩ (ih (synodStep qs s act) hv.2)

/-! ### Quorum checks on `Fin 3` (`t = 1`) -/

example : ({0, 1} : Finset (Fin 3)) ∈ majorityQuorumsFin3.prepareQuorums := by decide
example : ({1, 2} : Finset (Fin 3)) ∈ majorityQuorumsFin3.prepareQuorums := by decide
example : ({0, 2} : Finset (Fin 3)) ∈ majorityQuorumsFin3.prepareQuorums := by decide
example : ({0} : Finset (Fin 3)) ∉ majorityQuorumsFin3.prepareQuorums := by decide

example (Q : Finset (Fin 3)) (hQ : Q ∈ majorityQuorumsFin3.prepareQuorums) : Q.Nonempty :=
  majorityQuorumsFin3.prepareQuorum_nonempty hQ

/-! ### Trace (a): Clean 1-ballot consensus with crash, drop, and duplicate delivery -/

def trace1Inputs : Fin 2 → ℕ
  | 0 => 42
  | 1 => 99

def trace1Actions : List (SynodAction (Fin 2) (Fin 3) (Fin 2) ℕ) :=
  [ .crashAcceptor 2
  , .prepare 0 0
  , .recvPhase1a 0 ⟨0, 0⟩
  , .recvPhase1a 1 ⟨0, 0⟩
  , .recvPhase1b 0 0 ⟨0, 0⟩ none
  , .recvPhase1b 0 0 ⟨0, 0⟩ none  -- duplicate promise redelivery (idempotent)
  , .recvPhase1b 0 1 ⟨0, 0⟩ none  -- completes quorum `{0, 1}` → emits `Phase2a(⟨0, 0⟩, 42)`
  , .drop (.phase1a ⟨0, 0⟩)       -- network drops prepare packet
  , .recvPhase2a 0 ⟨0, 0⟩ 42
  , .recvPhase2a 1 ⟨0, 0⟩ 42
  , .recvPhase2b 0 0 ⟨0, 0⟩ 42
  , .recvPhase2b 0 1 ⟨0, 0⟩ 42
  , .recvPhase2b 1 1 ⟨0, 0⟩ 42
  , .recvPhase2b 1 0 ⟨0, 0⟩ 42 ]

def trace1End : SynodState (Fin 2) (Fin 3) (Fin 2) ℕ :=
  runTrace majorityQuorumsFin3 (initState trace1Inputs) trace1Actions

theorem trace1_valid :
    validTrace majorityQuorumsFin3
      (initState (Learner := Fin 2) trace1Inputs) trace1Actions = true := by
  decide

theorem trace1_learners_decide :
    (trace1End.learners 0).learned = some 42 ∧
      (trace1End.learners 1).learned = some 42 ∧
      (trace1End.acceptors 2).crashed = true ∧
      (trace1End.acceptors 2).maxVoted = none ∧
      Msg.phase1a ⟨0, 0⟩ ∉ trace1End.msgs := by
  decide

theorem trace1_reachable : Reachable majorityQuorumsFin3 trace1Inputs trace1End :=
  ⟨trace1Actions, mTr_of_validTrace _ _ _ trace1_valid⟩

example : ∃ p : Fin 2, trace1Inputs p = 42 :=
  paxos_validity_crashStop majorityQuorumsFin3 trace1_reachable trace1_learners_decide.1

/-! ### Trace (b): Preempted mid-flight ballot `b₁ < b₂` with quorum-intersection carry-over -/

def preemptInputs : Fin 2 → Bool
  | 0 => true
  | 1 => false

/-- Proposer `0` (`input = true`) gets `(b₁ = ⟨0, 0⟩, true)` accepted on `{0, 1}` and learned at
learner `0`. Before learner `1` hears `b₁`'s votes (which are dropped from `msgs`), proposer `1`
(`input = false`) prepares `b₂ = ⟨0, 1⟩ > b₁` on quorum `{1, 2}`: overlapping acceptor `1` reports
`some ⟨b₁, true⟩`, forcing proposer `1` to propose `(b₂, true)` instead of `false`, and learner `1`
learns `some true` at `b₂`. -/
def preemptActions : List (SynodAction (Fin 2) (Fin 3) (Fin 2) Bool) :=
  let b₁ : Ballot (Fin 2) := ⟨0, 0⟩
  let b₂ : Ballot (Fin 2) := ⟨0, 1⟩
  [ -- Ballot `b₁`: proposer `0` (`input = true`) reaches `ChosenAt` on `{0, 1}`
    .prepare 0 0
  , .recvPhase1a 0 b₁
  , .recvPhase1a 1 b₁
  , .recvPhase1b 0 0 b₁ none
  , .recvPhase1b 0 1 b₁ none
  , .recvPhase2a 0 b₁ true
  , .recvPhase2a 1 b₁ true
  , .recvPhase2b 0 0 b₁ true
  , .recvPhase2b 0 1 b₁ true
  -- Network drops `b₁`'s `Phase2b` packets before learner `1` receives them
  , .drop (.phase2b 0 b₁ true)
  , .drop (.phase2b 1 b₁ true)
  -- Ballot `b₂ > b₁`: proposer `1` (`input = false`) prepares across quorum `{1, 2}`
  , .prepare 1 0
  , .recvPhase1a 2 b₂
  , .recvPhase1a 1 b₂
  , .recvPhase1b 1 2 b₂ none
  , .recvPhase1b 1 1 b₂ (some ⟨b₁, true⟩)
  -- Stale `Phase2a(b₁, true)` arriving at acceptor `1` is rejected since `maxBal = some b₂ > b₁`
  , .recvPhase2a 1 b₁ true
  -- Quorum `{1, 2}` accepts `(b₂, true)` and learner `1` learns `true` at `b₂`
  , .recvPhase2a 1 b₂ true
  , .recvPhase2a 2 b₂ true
  , .recvPhase2b 1 1 b₂ true
  , .recvPhase2b 1 2 b₂ true ]

def preemptEnd : SynodState (Fin 2) (Fin 3) (Fin 2) Bool :=
  runTrace majorityQuorumsFin3 (initState preemptInputs) preemptActions

theorem preempt_valid :
    validTrace majorityQuorumsFin3
      (initState (Learner := Fin 2) preemptInputs) preemptActions = true := by
  decide

theorem preempt_carry_over_props :
    Msg.phase2a ⟨0, 1⟩ true ∈ preemptEnd.msgs ∧
      Msg.phase2a ⟨0, 1⟩ false ∉ preemptEnd.msgs ∧
      (preemptEnd.proposers 1).maxVote = some ⟨⟨0, 0⟩, true⟩ ∧
      (preemptEnd.learners 0).learned = some true ∧
      (preemptEnd.learners 1).learned = some true := by
  decide

theorem preempt_mtr :
    (synodLts majorityQuorumsFin3).MTr
      (initState preemptInputs) preemptActions preemptEnd :=
  mTr_of_validTrace _ _ _ preempt_valid

theorem preempt_reachable : Reachable majorityQuorumsFin3 preemptInputs preemptEnd :=
  ⟨preemptActions, preempt_mtr⟩

theorem preempt_b1_votes_emitted :
    Msg.phase2b 0 ⟨0, 0⟩ true ∈
      traceMsgs majorityQuorumsFin3 (initState (Learner := Fin 2) preemptInputs)
        preemptActions ∧
    Msg.phase2b 1 ⟨0, 0⟩ true ∈
      traceMsgs majorityQuorumsFin3 (initState (Learner := Fin 2) preemptInputs)
        preemptActions := by
  decide

/-- Exercise `phase2a_unique_of_ballot_crashStop`, `chosenAt_implies_higher_phase2a_eq_crashStop`,
and `paxos_agreement_crashStop` on the preempted trace. -/
example (v : Bool)
    (hm : Msg.phase2a ⟨0, 1⟩ v ∈
      traceMsgs majorityQuorumsFin3 (initState (Learner := Fin 2) preemptInputs) preemptActions) :
    v = true := by
  have hchosen : ChosenAt majorityQuorumsFin3
      (traceMsgs majorityQuorumsFin3 (initState (Learner := Fin 2) preemptInputs) preemptActions)
      ⟨0, 0⟩ true := by
    refine ⟨{0, 1}, by decide, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · exact preempt_b1_votes_emitted.1
    · rw [Finset.mem_singleton.mp ha1]
      exact preempt_b1_votes_emitted.2
  have hle : (⟨0, 0⟩ : Ballot (Fin 2)) ≤ ⟨0, 1⟩ := by decide
  have heq :=
    chosenAt_implies_higher_phase2a_eq_crashStop majorityQuorumsFin3 preempt_mtr hchosen hm hle
  have h2a_mem := mem_traceMsgs_of_mem_msgs majorityQuorumsFin3 preempt_mtr
    preempt_carry_over_props.1
  have _ : v = true := phase2a_unique_of_ballot_crashStop majorityQuorumsFin3 preempt_mtr hm h2a_mem
  exact heq

example :
    preemptEnd.LearnedAt majorityQuorumsFin3 0 ⟨0, 0⟩ true ∧
      preemptEnd.LearnedAt majorityQuorumsFin3 1 ⟨0, 1⟩ true := by
  refine ⟨⟨{0, 1}, by decide, fun a ha => ?_⟩, ⟨{1, 2}, by decide, fun a ha => ?_⟩⟩
  · rcases Finset.mem_insert.mp ha with rfl | ha1
    · decide
    · rw [Finset.mem_singleton.mp ha1]; decide
  · rcases Finset.mem_insert.mp ha with rfl | ha2
    · decide
    · rw [Finset.mem_singleton.mp ha2]; decide

/-! ### Trace (c): Finite 2-round prefix of duelling proposers and livelock regression checks -/

def testDuellingCycle (k : ℕ) : List (SynodAction (Fin 2) (Fin 3) Unit Bool) :=
  let b₀ : Ballot (Fin 2) := ⟨k, 0⟩
  let b₁ : Ballot (Fin 2) := ⟨k, 1⟩
  let prev2a : List (SynodAction (Fin 2) (Fin 3) Unit Bool) :=
    match k with
    | 0 => []
    | k' + 1 =>
      [ .recvPhase2a 0 ⟨k', 1⟩ false
      , .recvPhase2a 1 ⟨k', 1⟩ false
      , .recvPhase2a 2 ⟨k', 1⟩ false ]
  [ .prepare 0 k
  , .recvPhase1a 0 b₀
  , .recvPhase1a 1 b₀
  , .recvPhase1a 2 b₀ ] ++
  prev2a ++
  [ .recvPhase1b 0 0 b₀ none
  , .recvPhase1b 0 1 b₀ none
  , .recvPhase1b 0 2 b₀ none
  , .prepare 1 k
  , .recvPhase1a 0 b₁
  , .recvPhase1a 1 b₁
  , .recvPhase1a 2 b₁
  , .recvPhase2a 0 b₀ true
  , .recvPhase2a 1 b₀ true
  , .recvPhase2a 2 b₀ true
  , .recvPhase1b 1 0 b₁ none
  , .recvPhase1b 1 1 b₁ none
  , .recvPhase1b 1 2 b₁ none ]

def duellingPrefixActions : List (SynodAction (Fin 2) (Fin 3) Unit Bool) :=
  testDuellingCycle 0 ++ testDuellingCycle 1

def duellingPrefixEnd : SynodState (Fin 2) (Fin 3) Unit Bool :=
  runTrace majorityQuorumsFin3 (initState preemptInputs) duellingPrefixActions

theorem duellingPrefix_valid :
    validTrace majorityQuorumsFin3
      (initState (Learner := Unit) preemptInputs) duellingPrefixActions = true := by
  decide

theorem duellingPrefix_no_decision :
    duellingPrefixActions.length = 37 ∧
      Msg.phase2a ⟨0, 0⟩ true ∈ duellingPrefixEnd.msgs ∧
      Msg.phase2a ⟨0, 1⟩ false ∈ duellingPrefixEnd.msgs ∧
      Msg.phase2a ⟨1, 0⟩ true ∈ duellingPrefixEnd.msgs ∧
      Msg.phase2a ⟨1, 1⟩ false ∈ duellingPrefixEnd.msgs ∧
      (duellingPrefixEnd.acceptors 0).maxBal = some ⟨1, 1⟩ ∧
      (duellingPrefixEnd.acceptors 0).maxVoted = none ∧
      (duellingPrefixEnd.acceptors 1).maxBal = some ⟨1, 1⟩ ∧
      (duellingPrefixEnd.acceptors 1).maxVoted = none ∧
      (duellingPrefixEnd.acceptors 2).maxBal = some ⟨1, 1⟩ ∧
      (duellingPrefixEnd.acceptors 2).maxVoted = none ∧
      (duellingPrefixEnd.learners ()).learned = none := by
  decide

/-- Positive client check extracting crash-freedom (action- and state-level across proposers,
acceptors, and learners) and at-least-once delivery for every emitted
`Phase1a`/`Phase1b`/`Phase2a`/`Phase2b` packet from `exists_duelling_proposers_livelock`. -/
theorem duelling_livelock_crashFree_and_delivered :
    ∃ (ss : Cslib.ωSequence (SynodState (Fin 2) (Fin 3) Unit Bool))
      (xs : Cslib.ωSequence (SynodAction (Fin 2) (Fin 3) Unit Bool)),
      (∀ n, (∀ p, xs n ≠ .crashProposer p) ∧ (∀ a, xs n ≠ .crashAcceptor a) ∧
        (∀ l, xs n ≠ .crashLearner l)) ∧
      ((∀ n p, ((ss n).proposers p).crashed = false) ∧
        (∀ n a, ((ss n).acceptors a).crashed = false) ∧
        (∀ n l, ((ss n).learners l).crashed = false)) ∧
      ((∀ n b, Msg.phase1a b ∈ (ss n).msgs → ∀ a : Fin 3, ∃ j, xs j = .recvPhase1a a b) ∧
        (∀ n a b mv, Msg.phase1b a b mv ∈ (ss n).msgs →
          ∃ j, xs j = .recvPhase1b b.proposer a b mv) ∧
        (∀ n b v, Msg.phase2a b v ∈ (ss n).msgs →
          ∀ a : Fin 3, ∃ j, xs j = .recvPhase2a a b v) ∧
        (∀ n a b v, Msg.phase2b a b v ∈ (ss n).msgs →
          ∀ l : Unit, ∃ j, xs j = .recvPhase2b l a b v)) := by
  obtain ⟨_, ss, xs, _, _, _, hclean, hlive, _, hdel, _, _⟩ :=
    exists_duelling_proposers_livelock (Learner := Unit) (V := Bool)
  exact ⟨ss, xs, fun n => (hclean n).2.2, hlive, hdel⟩

/-- 10-step `Phase2a`-starving cycle that prepares and emits `Phase2a` packets without ever
delivering them. -/
def starvingCycle0 : List (SynodAction (Fin 2) (Fin 3) Unit Bool) :=
  [ .prepare 0 0, .recvPhase1a 0 ⟨0, 0⟩, .recvPhase1a 1 ⟨0, 0⟩,
    .recvPhase1b 0 0 ⟨0, 0⟩ none, .recvPhase1b 0 1 ⟨0, 0⟩ none,
    .prepare 1 0, .recvPhase1a 0 ⟨0, 1⟩, .recvPhase1a 1 ⟨0, 1⟩,
    .recvPhase1b 1 0 ⟨0, 1⟩ none, .recvPhase1b 1 1 ⟨0, 1⟩ none ]

/-- Negative regression witness: executing `starvingCycle0` via `synodStep` is a valid trace that
emits `Msg.phase2a ⟨0, 0⟩ true` while never executing `.recvPhase2a 0 ⟨0, 0⟩ true`. -/
theorem starvingCycle0_emits_undelivered_phase2a :
    validTrace majorityQuorumsFin3 (initState (Learner := Unit) preemptInputs) starvingCycle0 =
      true ∧
    Msg.phase2a ⟨0, 0⟩ true ∈
      (runTrace majorityQuorumsFin3 (initState (Learner := Unit) preemptInputs)
        starvingCycle0).msgs ∧
    .recvPhase2a 0 ⟨0, 0⟩ true ∉ starvingCycle0 := by
  decide

/-! ### Flexible Paxos: separate prepare/accept quorums and grid quorums -/

section FlexiblePaxos

private def fourQuorums : QuorumSystem (Fin 4) :=
  thresholdQuorums (qPrepare := 3) (qAccept := 2) (by decide) (by decide) (by decide)

example : ({0, 1, 2} : Finset (Fin 4)) ∈ fourQuorums.prepareQuorums ∧
    ({0, 1} : Finset (Fin 4)) ∉ fourQuorums.prepareQuorums ∧
    ({0, 1} : Finset (Fin 4)) ∈ fourQuorums.acceptQuorums ∧
    ({2, 3} : Finset (Fin 4)) ∈ fourQuorums.acceptQuorums ∧
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by
  decide

private def flexInputs : Fin 2 → Bool
  | 0 => true
  | 1 => false

/-- The first ballot decides `true` on acceptors `{0, 1}`. The higher ballot prepares with
`{1, 2, 3}`, learns the earlier value from acceptor `1`, and decides on the disjoint pair `{2, 3}`
after both earlier voters crash. -/
private def flexActions : List (SynodAction (Fin 2) (Fin 4) (Fin 2) Bool) :=
  let b₀ : Ballot (Fin 2) := ⟨0, 0⟩
  let b₁ : Ballot (Fin 2) := ⟨0, 1⟩
  [ .prepare 0 0
  , .recvPhase1a 0 b₀
  , .recvPhase1a 1 b₀
  , .recvPhase1a 2 b₀
  , .recvPhase1b 0 0 b₀ none
  , .recvPhase1b 0 1 b₀ none
  , .recvPhase1b 0 2 b₀ none
  , .recvPhase2a 0 b₀ true
  , .recvPhase2a 1 b₀ true
  , .recvPhase2b 0 0 b₀ true
  , .recvPhase2b 0 1 b₀ true
  , .prepare 1 0
  , .recvPhase1a 1 b₁
  , .recvPhase1a 2 b₁
  , .recvPhase1a 3 b₁
  , .recvPhase1b 1 2 b₁ none
  , .recvPhase1b 1 3 b₁ none
  , .recvPhase1b 1 1 b₁ (some ⟨b₀, true⟩)
  , .crashAcceptor 0
  , .crashAcceptor 1
  , .recvPhase2a 2 b₁ true
  , .recvPhase2a 3 b₁ true
  , .recvPhase2b 1 2 b₁ true
  , .recvPhase2b 1 3 b₁ true ]

private def flexFinalState : SynodState (Fin 2) (Fin 4) (Fin 2) Bool :=
  runTrace fourQuorums (initState flexInputs) flexActions

private theorem flexActions_valid :
    validTrace fourQuorums (initState (Learner := Fin 2) flexInputs) flexActions = true := by
  decide

example :
    (flexFinalState.learners 0).learned = some true ∧
    (flexFinalState.learners 1).learned = some true ∧
    (flexFinalState.proposers 1).maxVote = some ⟨⟨0, 0⟩, true⟩ ∧
    Msg.phase2a ⟨0, 1⟩ true ∈ flexFinalState.msgs ∧
    Msg.phase2a ⟨0, 1⟩ false ∉ flexFinalState.msgs ∧
    (flexFinalState.acceptors 0).crashed = true ∧
    (flexFinalState.acceptors 1).crashed = true ∧
    (flexFinalState.acceptors 2).crashed = false ∧
    (flexFinalState.acceptors 3).crashed = false ∧
    (∀ Q ∈ fourQuorums.prepareQuorums, ∃ a ∈ Q, (flexFinalState.acceptors a).crashed = true) ∧
    (∃ Q ∈ fourQuorums.acceptQuorums, ∀ a ∈ Q, (flexFinalState.acceptors a).crashed = false) ∧
    Reachable fourQuorums flexInputs flexFinalState :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, ⟨flexActions, mTr_of_validTrace _ _ _ flexActions_valid⟩⟩

private def gridQuorums : QuorumSystem (Fin 4) where
  prepareQuorums := {{0, 1}, {2, 3}}
  acceptQuorums := {{0, 2}, {1, 3}}
  prepare_nonempty := by decide
  accept_nonempty := by decide
  inter_nonempty := by decide

example :
    ({0, 1} : Finset (Fin 4)) ∈ gridQuorums.prepareQuorums ∧
    ({2, 3} : Finset (Fin 4)) ∈ gridQuorums.prepareQuorums ∧
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
    ({0, 2} : Finset (Fin 4)) ∈ gridQuorums.acceptQuorums ∧
    ({1, 3} : Finset (Fin 4)) ∈ gridQuorums.acceptQuorums ∧
    Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} ∧
    gridQuorums.Supports {0, 1, 2} ∧ ¬ gridQuorums.Supports {0, 2} := by
  decide

example : ¬ ∃ qs : QuorumSystem (Fin 4),
    (∀ Q, Q ∈ qs.prepareQuorums ↔ 2 ≤ Q.card) ∧
    (∀ Q, Q ∈ qs.acceptQuorums ↔ 2 ≤ Q.card) := by
  rw [exists_thresholdQuorums_iff (by decide) (by decide)]
  decide

end FlexiblePaxos

end CslibFrontierTests.Distributed.Paxos
