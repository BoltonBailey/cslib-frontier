/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Internal Non-Dropping Shadow Simulation for Raft Safety

Internal ghost-extended non-dropping shadow transition system (`RaftShadow`, `shadowStep`,
`shadowLts`) and step characterization lemmas used by the Raft inductive safety proof; not
re-exported by `CslibFrontier.Computability.Distributed.Raft.Basic`.

## Main definitions

* `Cslib.Distributed.Raft.stepTermDown`, `Cslib.Distributed.Raft.rvGrantPred`: factored helper
  definitions matching `ServerState.recvRequestVoteStep` and `ServerState.recvAppendEntriesStep`.
* `Cslib.Distributed.Raft.RaftShadow`, `Cslib.Distributed.Raft.shadowInit`,
  `Cslib.Distributed.Raft.shadowStep`, `Cslib.Distributed.Raft.shadowLts`: non-dropping shadow
  execution recording historical election, leader-log, candidate-log, and voter-log snapshots.

## Main results

* `Cslib.Distributed.Raft.mTr_sim_shadow`: every finite `raftLts` trace simulates into `shadowLts`
  with identical server states and a superset of live messages matching `raftStepCore false`.
* `Cslib.Distributed.Raft.shadowStep_election_eq`,
  `Cslib.Distributed.Raft.shadowStep_leaderLog_eq`,
  `Cslib.Distributed.Raft.shadowStep_candLog_eq`,
  `Cslib.Distributed.Raft.shadowStep_vote_eq`: one-step characterizations of all six shadow
  history maps (`elected`, `leaderVotes`, `leaderLog`, `candLog`, `votedIn`, `voterLog`).
* `Cslib.Distributed.Raft.shadowStep_log_eq_or`,
  `Cslib.Distributed.Raft.shadowStep_commitIndex_eq_or`,
  `Cslib.Distributed.Raft.shadowStep_role_candidate_cases`,
  `Cslib.Distributed.Raft.shadowStep_role_leader_cases`: shared step characterizations across all
  four invariant layers.
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

section StepDown

variable {P V : Type*}

/-- Stepping a server down to a follower upon observing a strictly higher term `term`. -/
@[expose] def stepTermDown (sv : ServerState P V) (term : ℕ) : ServerState P V :=
  if sv.currentTerm < term then
    { sv with currentTerm := term, role := .follower, votedFor := none, votesGranted := ∅ }
  else sv

/-- Exact Figure-2 vote-granting predicate for `ServerState.recvRequestVoteStep`. -/
@[expose] def rvGrantPred (sv : ServerState P V) (term : ℕ) (cand : P) (idx lt : ℕ) : Prop :=
  let sv₁ := stepTermDown sv term
  term = sv₁.currentTerm ∧ (sv₁.votedFor = none ∨ sv₁.votedFor = some cand) ∧
    LogUpToDate lt idx (lastLogTerm sv₁.log) (lastLogIndex sv₁.log)

/-- Decidability of `rvGrantPred`. -/
instance instDecidableRvGrantPred [DecidableEq P] (sv : ServerState P V) (term : ℕ) (cand : P)
    (idx lt : ℕ) : Decidable (rvGrantPred sv term cand idx lt) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _) ∧ _))

/-- `stepTermDown` never changes `log`. -/
@[simp] theorem stepTermDown_log (sv : ServerState P V) (term : ℕ) :
    (stepTermDown sv term).log = sv.log := by
  dsimp only [stepTermDown]
  split_ifs <;> rfl

/-- `stepTermDown` never changes `commitIndex`. -/
@[simp] theorem stepTermDown_commitIndex (sv : ServerState P V) (term : ℕ) :
    (stepTermDown sv term).commitIndex = sv.commitIndex := by
  dsimp only [stepTermDown]
  split_ifs <;> rfl

/-- `stepTermDown` yields a term at least `max sv.currentTerm term`. -/
theorem stepTermDown_term_ge (sv : ServerState P V) (term : ℕ) :
    sv.currentTerm ≤ (stepTermDown sv term).currentTerm ∧
      term ≤ (stepTermDown sv term).currentTerm := by
  dsimp only [stepTermDown]
  split_ifs <;> simp <;> omega

/-- When `term ≤ sv.currentTerm`, `stepTermDown` is the identity. -/
theorem stepTermDown_eq_self {sv : ServerState P V} {term : ℕ} (h : ¬ sv.currentTerm < term) :
    stepTermDown sv term = sv := by
  simp [stepTermDown, h]

/-- If `(stepTermDown sv term).role ≠ .follower`, then `stepTermDown sv term = sv`. -/
private lemma stepTermDown_eq_self_of_role_ne_follower {sv : ServerState P V} {term : ℕ}
    (h : (stepTermDown sv term).role ≠ .follower) : stepTermDown sv term = sv := by
  by_cases hlt : sv.currentTerm < term
  · simp [stepTermDown, hlt] at h
  · exact stepTermDown_eq_self hlt

private lemma stepTermDown_eq_self_of_term_eq {sv : ServerState P V} {term : ℕ}
    (h : (stepTermDown sv term).currentTerm = sv.currentTerm) : stepTermDown sv term = sv :=
  stepTermDown_eq_self fun hlt => by
    simp [stepTermDown, hlt] at h
    omega

private lemma stepTermDown_votedFor_eq_some {sv : ServerState P V} {term : ℕ} {c : P}
    (h : (stepTermDown sv term).votedFor = some c) :
    stepTermDown sv term = sv ∧ sv.votedFor = some c := by
  by_cases hlt : sv.currentTerm < term
  · simp [stepTermDown, hlt] at h
  · have hsd := stepTermDown_eq_self hlt
    exact ⟨hsd, hsd ▸ h⟩

/-- If `¬ term < (stepTermDown sv term).currentTerm`, then the resulting term is `term` and
`sv.currentTerm ≤ term`. -/
theorem stepTermDown_currentTerm_of_not_lt {sv : ServerState P V} {term : ℕ}
    (h : ¬ term < (stepTermDown sv term).currentTerm) :
    (stepTermDown sv term).currentTerm = term ∧ sv.currentTerm ≤ term := by
  have hge := stepTermDown_term_ge sv term
  omega

/-- Definitional unfolding of `ServerState.recvRequestVoteStep` in terms of `stepTermDown` and
`rvGrantPred`. -/
theorem recvRequestVoteStep_def [DecidableEq P] (sv : ServerState P V) (p : P) (term : ℕ)
    (cand : P) (idx lt : ℕ) :
    sv.recvRequestVoteStep p term cand idx lt =
      if rvGrantPred sv term cand idx lt then
        ({ stepTermDown sv term with votedFor := some cand },
          .requestVoteReply (stepTermDown sv term).currentTerm p cand true)
      else
        (stepTermDown sv term,
          .requestVoteReply (stepTermDown sv term).currentTerm p cand false) := rfl

/-- Definitional unfolding of `ServerState.recvAppendEntriesStep` in terms of `stepTermDown`. -/
theorem recvAppendEntriesStep_def (sv : ServerState P V) (p : P) (term : ℕ)
    (leader : P) (prevIdx prevTerm : ℕ) (entries : List (LogEntry V)) (leaderCommit : ℕ) :
    sv.recvAppendEntriesStep p term leader prevIdx prevTerm entries leaderCommit =
      if term < (stepTermDown sv term).currentTerm then
        (stepTermDown sv term,
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader false 0)
      else if LogMatchAt (stepTermDown sv term).log prevIdx prevTerm then
        ({ stepTermDown sv term with
            role := .follower
            log := mergeLog (stepTermDown sv term).log prevIdx entries
            commitIndex :=
              max (stepTermDown sv term).commitIndex
                (min leaderCommit (prevIdx + entries.length)) },
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader true
            (prevIdx + entries.length))
      else
        ({ stepTermDown sv term with role := .follower },
          .appendEntriesReply (stepTermDown sv term).currentTerm p leader false 0) := rfl

end StepDown

section ShadowCore

variable {P V : Type*} [DecidableEq P] [DecidableEq V]

/-- Non-dropping shadow state pairing operational `RaftState` with proof-only historical maps. -/
structure RaftShadow (P V : Type*) where
  /-- Operational state evolved via non-dropping `raftStepCore false`. -/
  state : RaftState P V
  /-- Leader elected in each term, if any. -/
  elected : ℕ → Option P
  /-- Latest log of the leader elected in each term, if any. -/
  leaderLog : ℕ → Option (List (LogEntry V))
  /-- Winning quorum snapshot recorded when a leader is elected in each term. -/
  leaderVotes : ℕ → Finset P
  /-- Log snapshot of candidate `c` when it started its election in term `t`. -/
  candLog : ℕ → P → Option (List (LogEntry V))
  /-- Log snapshot of voter `v` when it first cast a vote in term `t`. -/
  voterLog : ℕ → P → Option (List (LogEntry V))
  /-- Candidate to whom voter `v` cast its vote in term `t`, if any. -/
  votedIn : ℕ → P → Option P

/-- Initial shadow state. -/
@[expose] def shadowInit : RaftShadow P V where
  state := raftInitState
  elected _ := none
  leaderLog _ := none
  leaderVotes _ := ∅
  candLog _ _ := none
  voterLog _ _ := none
  votedIn _ _ := none

/-- One non-dropping shadow transition corresponding to Raft action `act`. -/
@[expose] def shadowStep (sh : RaftShadow P V) (act : RaftAction P V) : RaftShadow P V :=
  let st' := raftStepCore false sh.state act
  match act with
  | .startElection p =>
    let t' := (sh.state.servers p).currentTerm + 1
    let log := (sh.state.servers p).log
    { sh with
      state := st'
      candLog := fun t c => if t = t' ∧ c = p then some log else sh.candLog t c
      voterLog := fun t v => if t = t' ∧ v = p then some log else sh.voterLog t v
      votedIn := fun t v => if t = t' ∧ v = p then some p else sh.votedIn t v }
  | .recvRequestVote p term cand candLastIdx candLastTerm =>
    if rvGrantPred (sh.state.servers p) term cand candLastIdx candLastTerm ∧
        sh.votedIn term p = none then
      { sh with
        state := st'
        voterLog := fun t v =>
          if t = term ∧ v = p then some (sh.state.servers p).log else sh.voterLog t v
        votedIn := fun t v => if t = term ∧ v = p then some cand else sh.votedIn t v }
    else { sh with state := st' }
  | .becomeLeader p =>
    let t := (sh.state.servers p).currentTerm
    { sh with
      state := st'
      elected := fun u => if u = t then some p else sh.elected u
      leaderLog := fun u => if u = t then some (sh.state.servers p).log else sh.leaderLog u
      leaderVotes := fun u =>
        if u = t then (sh.state.servers p).votesGranted else sh.leaderVotes u }
  | .clientRequest p cmd =>
    let t := (sh.state.servers p).currentTerm
    { sh with
      state := st'
      leaderLog := fun u =>
        if u = t then some ((sh.state.servers p).log ++ [⟨t, cmd⟩]) else sh.leaderLog u }
  | _ => { sh with state := st' }

/-- Projection of `shadowStep` onto the underlying operational `state`. -/
theorem shadowStep_state (sh : RaftShadow P V) (act : RaftAction P V) :
    (shadowStep sh act).state = raftStepCore false sh.state act := by
  cases act with
  | recvRequestVote =>
    dsimp only [shadowStep]
    split_ifs <;> rfl
  | _ => rfl

/-- One-step characterization of `(shadowStep sh act).elected t` and
`(shadowStep sh act).leaderVotes t` (which update together only on `.becomeLeader`). -/
theorem shadowStep_election_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) :
    ((shadowStep sh act).elected t = sh.elected t ∧
      (shadowStep sh act).leaderVotes t = sh.leaderVotes t) ∨
      ∃ p, act = .becomeLeader p ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).elected t = some p ∧
        (shadowStep sh act).leaderVotes t = (sh.state.servers p).votesGranted := by
  cases act with
  | becomeLeader p =>
    dsimp only [shadowStep]
    split_ifs with h
    · exact Or.inr ⟨p, rfl, h, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
  | _ => exact Or.inl ⟨rfl, rfl⟩

/-- One-step characterization of `(shadowStep sh act).leaderLog t`. -/
theorem shadowStep_leaderLog_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) :
    (shadowStep sh act).leaderLog t = sh.leaderLog t ∨
      (∃ p, act = .becomeLeader p ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).leaderLog t = some (sh.state.servers p).log) ∨
      (∃ p cmd, act = .clientRequest p cmd ∧ t = (sh.state.servers p).currentTerm ∧
        (shadowStep sh act).leaderLog t = some ((sh.state.servers p).log ++ [⟨t, cmd⟩])) := by
  cases act with
  | becomeLeader p =>
    dsimp only [shadowStep]
    split_ifs with h
    · exact Or.inr (Or.inl ⟨p, rfl, h, rfl⟩)
    · exact Or.inl rfl
  | clientRequest p cmd =>
    dsimp only [shadowStep]
    split_ifs with h
    · exact Or.inr (Or.inr ⟨p, cmd, rfl, h, by subst h; rfl⟩)
    · exact Or.inl rfl
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- One-step characterization of `(shadowStep sh act).candLog t c`. -/
theorem shadowStep_candLog_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) (c : P) :
    (shadowStep sh act).candLog t c = sh.candLog t c ∨
      (act = .startElection c ∧ t = (sh.state.servers c).currentTerm + 1 ∧
        (shadowStep sh act).candLog t c = some (sh.state.servers c).log) := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep]
    split_ifs with h
    · obtain ⟨ht, rfl⟩ := h
      exact Or.inr ⟨rfl, ht, rfl⟩
    · exact Or.inl rfl
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [shadowStep]
    split_ifs <;> exact Or.inl rfl
  | _ => exact Or.inl rfl

/-- One-step characterization of `(shadowStep sh act).votedIn t v` and
`(shadowStep sh act).voterLog t v` (which update together only on `.startElection v` or a
first-time granting `.recvRequestVote v`). -/
theorem shadowStep_vote_eq (sh : RaftShadow P V) (act : RaftAction P V) (t : ℕ) (v : P) :
    ((shadowStep sh act).votedIn t v = sh.votedIn t v ∧
      (shadowStep sh act).voterLog t v = sh.voterLog t v) ∨
      (act = .startElection v ∧ t = (sh.state.servers v).currentTerm + 1 ∧
        (shadowStep sh act).votedIn t v = some v ∧
        (shadowStep sh act).voterLog t v = some (sh.state.servers v).log) ∨
      (∃ cand idx lt, act = .recvRequestVote v t cand idx lt ∧
        rvGrantPred (sh.state.servers v) t cand idx lt ∧ sh.votedIn t v = none ∧
        (shadowStep sh act).votedIn t v = some cand ∧
        (shadowStep sh act).voterLog t v = some (sh.state.servers v).log) := by
  cases act with
  | startElection p =>
    dsimp only [shadowStep]
    split_ifs with h
    · obtain ⟨ht, rfl⟩ := h
      exact Or.inr (Or.inl ⟨rfl, ht, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
  | recvRequestVote p term cand idx lt =>
    dsimp only [shadowStep]
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr (Or.inr ⟨cand, idx, lt, rfl, h1.1, h1.2, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | _ => exact Or.inl ⟨rfl, rfl⟩

private lemma shadowStep_servers_ne (sh : RaftShadow P V) (act : RaftAction P V) {q : P}
    (hq : act.target? ≠ some q) :
    (shadowStep sh act).state.servers q = sh.state.servers q := by
  rw [shadowStep_state, raftStepCore_servers_ne false sh.state act hq]

/-- Non-dropping shadow transitions never remove messages from `state.msgs`. -/
theorem shadowStep_msgs_sub (sh : RaftShadow P V) (act : RaftAction P V) :
    sh.state.msgs ⊆ (shadowStep sh act).state.msgs := by
  rw [shadowStep_state]
  cases act <;> dsimp only [raftStepCore] <;>
    first | exact Finset.Subset.rfl | exact Finset.subset_insert _ _

/-- Every server's `currentTerm` is monotonically non-decreasing across `shadowStep`. -/
theorem shadowStep_currentTerm_le (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    (sh.state.servers q).currentTerm ≤ ((shadowStep sh act).state.servers q).currentTerm := by
  by_cases hq : act.target? = some q
  · rw [shadowStep_state]
    cases act with
    | startElection _ =>
      cases hq
      simp [raftStepCore, ServerState.startElectionStep]
    | recvRequestVote _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def]
      split_ifs <;> exact (stepTermDown_term_ge _ _).1
    | recvAppendEntries _ _ _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvAppendEntriesStep_def]
      split_ifs <;> exact (stepTermDown_term_ge _ _).1
    | recvRequestVoteReply _ _ _ _ | recvAppendEntriesReply _ _ _ _ _ =>
      cases hq
      dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
        ServerState.recvAppendEntriesReplyStep]
      simp only [↓reduceIte]
      split_ifs <;> first | (dsimp only; omega) | exact le_refl _
    | becomeLeader _ | clientRequest _ _ | advanceCommitIndex _ _ =>
      cases hq
      simp [raftStepCore, ServerState.becomeLeaderStep, ServerState.clientRequestStep]
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · rw [shadowStep_servers_ne sh act hq]

/-! ### Shared `shadowStep` field and message characterizations -/

/-- Only `.clientRequest q cmd` and an accepting `.recvAppendEntries q ...` ever alter server `q`'s
log. -/
theorem shadowStep_log_eq_or (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∨
      (∃ cmd, act = .clientRequest q cmd ∧
        ((shadowStep sh act).state.servers q).log =
          (sh.state.servers q).log ++ [⟨(sh.state.servers q).currentTerm, cmd⟩]) ∨
      (∃ term leader pi pt es lc, act = .recvAppendEntries q term leader pi pt es lc ∧
        (sh.state.servers q).currentTerm ≤ term ∧
        LogMatchAt (sh.state.servers q).log pi pt ∧
        ((shadowStep sh act).state.servers q).currentTerm = term ∧
        ((shadowStep sh act).state.servers q).log = mergeLog (sh.state.servers q).log pi es) := by
  by_cases hq : act.target? = some q
  · rw [shadowStep_state]
    cases act with
    | clientRequest _ cmd =>
      cases hq
      exact Or.inr (Or.inl ⟨cmd, rfl, by simp [raftStepCore, ServerState.clientRequestStep]⟩)
    | recvAppendEntries _ term leader pi pt es lc =>
      cases hq
      dsimp only [raftStepCore]
      simp only [↓reduceIte, recvAppendEntriesStep_def, stepTermDown_log]
      split_ifs with h1 h2
      · exact Or.inl (stepTermDown_log _ _)
      · obtain ⟨ht_eq, hle⟩ := stepTermDown_currentTerm_of_not_lt h1
        exact Or.inr (Or.inr ⟨term, leader, pi, pt, es, lc, rfl, hle, h2, ht_eq, rfl⟩)
      · exact Or.inl rfl
    | recvRequestVote _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def]
      exact Or.inl (by split_ifs <;> exact stepTermDown_log _ _)
    | recvRequestVoteReply _ _ _ _ | recvAppendEntriesReply _ _ _ _ _ =>
      cases hq
      dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
        ServerState.recvAppendEntriesReplyStep]
      simp only [↓reduceIte]
      exact Or.inl (by split_ifs <;> rfl)
    | startElection _ | becomeLeader _ | advanceCommitIndex _ _ =>
      cases hq
      exact Or.inl (by simp [raftStepCore, ServerState.startElectionStep,
        ServerState.becomeLeaderStep])
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · exact Or.inl (by rw [shadowStep_servers_ne sh act hq])

/-- Only `.advanceCommitIndex q k` and an accepting `.recvAppendEntries q ...` ever alter server
`q`'s `commitIndex`. -/
theorem shadowStep_commitIndex_eq_or (sh : RaftShadow P V) (act : RaftAction P V) (q : P) :
    ((shadowStep sh act).state.servers q).commitIndex = (sh.state.servers q).commitIndex ∨
      (∃ k, act = .advanceCommitIndex q k ∧
        ((shadowStep sh act).state.servers q).commitIndex = k) ∨
      (∃ term leader pi pt es lc, act = .recvAppendEntries q term leader pi pt es lc ∧
        (sh.state.servers q).currentTerm ≤ term ∧
        LogMatchAt (sh.state.servers q).log pi pt ∧
        ((shadowStep sh act).state.servers q).currentTerm = term ∧
        ((shadowStep sh act).state.servers q).commitIndex =
          max (sh.state.servers q).commitIndex (min lc (pi + es.length)) ∧
        ((shadowStep sh act).state.servers q).log = mergeLog (sh.state.servers q).log pi es) := by
  by_cases hq : act.target? = some q
  · rw [shadowStep_state]
    cases act with
    | advanceCommitIndex _ k =>
      cases hq
      exact Or.inr (Or.inl ⟨k, rfl, by simp [raftStepCore]⟩)
    | recvAppendEntries _ term leader pi pt es lc =>
      cases hq
      dsimp only [raftStepCore]
      simp only [↓reduceIte, recvAppendEntriesStep_def, stepTermDown_log, stepTermDown_commitIndex]
      split_ifs with h1 h2
      · exact Or.inl (stepTermDown_commitIndex _ _)
      · obtain ⟨ht_eq, hle⟩ := stepTermDown_currentTerm_of_not_lt h1
        exact Or.inr (Or.inr ⟨term, leader, pi, pt, es, lc, rfl, hle, h2, ht_eq, rfl, rfl⟩)
      · exact Or.inl rfl
    | recvRequestVote _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def]
      exact Or.inl (by split_ifs <;> exact stepTermDown_commitIndex _ _)
    | recvRequestVoteReply _ _ _ _ | recvAppendEntriesReply _ _ _ _ _ =>
      cases hq
      dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
        ServerState.recvAppendEntriesReplyStep]
      simp only [↓reduceIte]
      exact Or.inl (by split_ifs <;> rfl)
    | startElection _ | becomeLeader _ | clientRequest _ _ =>
      cases hq
      exact Or.inl (by simp [raftStepCore, ServerState.startElectionStep,
        ServerState.becomeLeaderStep, ServerState.clientRequestStep])
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · exact Or.inl (by rw [shadowStep_servers_ne sh act hq])

/-- If server `v`'s `currentTerm` did not change across `shadowStep`, then `votedFor` is unchanged
unless `v` just granted a `RequestVote` in the same term. -/
theorem shadowStep_votedFor_of_same_term {sh : RaftShadow P V} {act : RaftAction P V} {v : P}
    (hct : ((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm) :
    ((shadowStep sh act).state.servers v).votedFor = (sh.state.servers v).votedFor ∨
      ∃ term cand idx lt, act = .recvRequestVote v term cand idx lt ∧
        rvGrantPred (sh.state.servers v) term cand idx lt ∧
        stepTermDown (sh.state.servers v) term = sh.state.servers v ∧
        ((shadowStep sh act).state.servers v).votedFor = some cand := by
  by_cases hq : act.target? = some v
  · rw [shadowStep_state] at hct ⊢
    cases act with
    | startElection _ =>
      cases hq
      simp [raftStepCore, ServerState.startElectionStep] at hct
    | recvRequestVote _ term cand idx lt =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def] at hct ⊢
      have hsd := stepTermDown_eq_self_of_term_eq (by split_ifs at hct <;> exact hct)
      split_ifs with hgr
      · exact Or.inr ⟨term, cand, idx, lt, rfl, hgr, hsd, rfl⟩
      · exact Or.inl (by simp [hsd])
    | recvAppendEntries _ term _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvAppendEntriesStep_def] at hct ⊢
      have hsd := stepTermDown_eq_self_of_term_eq (by split_ifs at hct <;> exact hct)
      exact Or.inl (by split_ifs <;> simp [hsd])
    | recvRequestVoteReply _ _ _ _ | recvAppendEntriesReply _ _ _ _ _ =>
      cases hq
      dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
        ServerState.recvAppendEntriesReplyStep] at hct ⊢
      simp only [↓reduceIte] at hct ⊢
      split_ifs at hct ⊢ <;> first | (simp at hct; omega) | exact Or.inl rfl
    | becomeLeader _ | clientRequest _ _ | advanceCommitIndex _ _ =>
      cases hq
      exact Or.inl (by simp [raftStepCore, ServerState.becomeLeaderStep,
        ServerState.clientRequestStep])
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · exact Or.inl (by rw [shadowStep_servers_ne sh act hq])

/-- Characterization of `((shadowStep sh act).state.servers v).votedFor = some c`. -/
theorem shadowStep_votedFor_eq_some {sh : RaftShadow P V} {act : RaftAction P V} {v c : P}
    (h : ((shadowStep sh act).state.servers v).votedFor = some c) :
    (act = .startElection v ∧ c = v ∧
        ((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm + 1) ∨
      (∃ term idx lt, act = .recvRequestVote v term c idx lt ∧
        rvGrantPred (sh.state.servers v) term c idx lt ∧
        ((shadowStep sh act).state.servers v).currentTerm = term) ∨
      (((shadowStep sh act).state.servers v).currentTerm = (sh.state.servers v).currentTerm ∧
        (sh.state.servers v).votedFor = some c) := by
  by_cases hq : act.target? = some v
  · have hkeep : ∀ {A B : Prop}, ((raftStepCore false sh.state act).servers v).currentTerm =
        (sh.state.servers v).currentTerm → (sh.state.servers v).votedFor = some c →
        A ∨ B ∨ (((shadowStep sh act).state.servers v).currentTerm =
          (sh.state.servers v).currentTerm ∧ (sh.state.servers v).votedFor = some c) :=
      fun hct hv => Or.inr (Or.inr ⟨by rw [shadowStep_state, hct], hv⟩)
    rw [shadowStep_state] at h
    cases act with
    | startElection _ =>
      cases hq
      simp only [raftStepCore, ServerState.startElectionStep, ↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm, by
        rw [shadowStep_state]
        simp [raftStepCore, ServerState.startElectionStep]⟩
    | recvRequestVote _ term cand idx lt =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def] at h
      split_ifs at h with hgr
      · cases h
        exact Or.inr (Or.inl ⟨term, idx, lt, rfl, hgr, by
          rw [shadowStep_state]
          simp [raftStepCore, recvRequestVoteStep_def, hgr, hgr.1.symm]⟩)
      · obtain ⟨hsd, hv⟩ := stepTermDown_votedFor_eq_some h
        exact hkeep (by simp [raftStepCore, recvRequestVoteStep_def, hgr, hsd]) hv
    | recvAppendEntries _ term _ _ _ _ _ =>
      cases hq
      simp only [raftStepCore, ↓reduceIte, recvAppendEntriesStep_def] at h
      obtain ⟨hsd, hv⟩ := stepTermDown_votedFor_eq_some (by split_ifs at h <;> exact h)
      exact hkeep (by
        simp only [raftStepCore, ↓reduceIte, recvAppendEntriesStep_def, hsd]
        split_ifs <;> rfl) hv
    | recvRequestVoteReply _ _ _ _ | recvAppendEntriesReply _ _ _ _ _ =>
      cases hq
      dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
        ServerState.recvAppendEntriesReplyStep] at h
      simp only [↓reduceIte] at h
      refine hkeep ?_ ?_
      · dsimp only [raftStepCore, ServerState.recvRequestVoteReplyStep,
          ServerState.recvAppendEntriesReplyStep]
        simp only [↓reduceIte]
        split_ifs at h ⊢ <;> first | cases h | rfl
      · split_ifs at h <;> first | cases h | exact h
    | becomeLeader _ | clientRequest _ _ | advanceCommitIndex _ _ =>
      cases hq
      simp only [raftStepCore, ServerState.becomeLeaderStep, ServerState.clientRequestStep,
        ↓reduceIte] at h
      exact hkeep (by
        simp [raftStepCore, ServerState.becomeLeaderStep, ServerState.clientRequestStep]) h
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · have heq := shadowStep_servers_ne sh act hq
    exact Or.inr (Or.inr ⟨by rw [heq], heq ▸ h⟩)

/-- Characterization of `requestVote` messages present after a `shadowStep`. -/
theorem shadowStep_mem_requestVote {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {c : P} {idx lt : ℕ}
    (hm : RaftMsg.requestVote t c idx lt ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.requestVote t c idx lt ∈ sh.state.msgs ∨
      (act = .startElection c ∧ t = (sh.state.servers c).currentTerm + 1 ∧
        idx = (sh.state.servers c).log.length ∧ lt = lastLogTerm (sh.state.servers c).log) := by
  rw [shadowStep_state] at hm
  cases act with
  | startElection p =>
    dsimp only [raftStepCore, ServerState.startElectionStep] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · cases h
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inl hold
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvRequestVoteStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | sendAppendEntries _ _ _ =>
    dsimp only [raftStepCore, ServerState.makeAppendEntries] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · cases h
    · exact Or.inl hold
  | recvAppendEntries _ _ _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvAppendEntriesStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | _ => exact Or.inl hm

/-- Characterization of granting `requestVoteReply` messages present after a `shadowStep`. -/
theorem shadowStep_mem_requestVoteReply_true {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {v c : P}
    (hm : RaftMsg.requestVoteReply t v c true ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.requestVoteReply t v c true ∈ sh.state.msgs ∨
      ∃ idx lt, act = .recvRequestVote v t c idx lt ∧
        rvGrantPred (sh.state.servers v) t c idx lt := by
  rw [shadowStep_state] at hm
  cases act with
  | recvRequestVote p term cand idx lt =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvRequestVoteStep_def] at h
      split_ifs at h with hgr
      · cases h
        have ht : (stepTermDown (sh.state.servers v) term).currentTerm = term := hgr.1.symm
        rw [ht]
        exact Or.inr ⟨idx, lt, rfl, hgr⟩
      · cases h
    · exact Or.inl hold
  | startElection _ =>
    dsimp only [raftStepCore, ServerState.startElectionStep] at hm
    exact Or.inl ((Finset.mem_insert.mp hm).resolve_left (by intro h; cases h))
  | sendAppendEntries _ _ _ =>
    dsimp only [raftStepCore, ServerState.makeAppendEntries] at hm
    exact Or.inl ((Finset.mem_insert.mp hm).resolve_left (by intro h; cases h))
  | recvAppendEntries _ _ _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvAppendEntriesStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | _ => exact Or.inl hm

/-- Characterization of `appendEntries` messages present after a `shadowStep`. -/
theorem shadowStep_mem_appendEntries {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {l dst : P} {pi pt : ℕ} {es : List (LogEntry V)} {lc : ℕ}
    (hm : RaftMsg.appendEntries t l dst pi pt es lc ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.appendEntries t l dst pi pt es lc ∈ sh.state.msgs ∨
      ∃ count, act = .sendAppendEntries l dst count ∧
        t = (sh.state.servers l).currentTerm ∧
        pi = min ((sh.state.servers l).nextIndex dst - 1) (sh.state.servers l).log.length ∧
        pt = logTerm (sh.state.servers l).log pi ∧
        es = ((sh.state.servers l).log.drop pi).take count ∧
        lc = (sh.state.servers l).commitIndex := by
  rw [shadowStep_state] at hm
  cases act with
  | sendAppendEntries p dst' count =>
    dsimp only [raftStepCore, ServerState.makeAppendEntries] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · cases h
      exact Or.inr ⟨count, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact Or.inl hold
  | startElection _ =>
    dsimp only [raftStepCore, ServerState.startElectionStep] at hm
    exact Or.inl ((Finset.mem_insert.mp hm).resolve_left (by intro h; cases h))
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvRequestVoteStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | recvAppendEntries _ _ _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvAppendEntriesStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | _ => exact Or.inl hm

/-- Characterization of successful `appendEntriesReply` messages present after a `shadowStep`. -/
theorem shadowStep_mem_appendEntriesReply_true {sh : RaftShadow P V} {act : RaftAction P V}
    {t : ℕ} {f l : P} {m : ℕ}
    (hm : RaftMsg.appendEntriesReply t f l true m ∈ (shadowStep sh act).state.msgs) :
    RaftMsg.appendEntriesReply t f l true m ∈ sh.state.msgs ∨
      ∃ pi pt es lc, act = .recvAppendEntries f t l pi pt es lc ∧
        (sh.state.servers f).currentTerm ≤ t ∧
        LogMatchAt (sh.state.servers f).log pi pt ∧
        m = pi + es.length := by
  rw [shadowStep_state] at hm
  cases act with
  | recvAppendEntries p term leader pi pt es lc =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvAppendEntriesStep_def] at h
      split_ifs at h with h1 h2
      · cases h
      · cases h
        obtain ⟨ht_eq, hle⟩ := stepTermDown_currentTerm_of_not_lt h1
        rw [ht_eq]
        exact Or.inr ⟨pi, pt, es, lc, rfl, hle, stepTermDown_log _ _ ▸ h2, rfl⟩
      · cases h
    · exact Or.inl hold
  | startElection _ =>
    dsimp only [raftStepCore, ServerState.startElectionStep] at hm
    exact Or.inl ((Finset.mem_insert.mp hm).resolve_left (by intro h; cases h))
  | recvRequestVote _ _ _ _ _ =>
    dsimp only [raftStepCore] at hm
    rcases Finset.mem_insert.mp hm with h | hold
    · rw [recvRequestVoteStep_def] at h
      split_ifs at h
    · exact Or.inl hold
  | sendAppendEntries _ _ _ =>
    dsimp only [raftStepCore, ServerState.makeAppendEntries] at hm
    exact Or.inl ((Finset.mem_insert.mp hm).resolve_left (by intro h; cases h))
  | _ => exact Or.inl hm

private def NonFollowerStep (sh : RaftShadow P V) (act : RaftAction P V) (q : P) : Prop :=
  act = .startElection q ∨
    act = .becomeLeader q ∨
    (∃ cmd, act = .clientRequest q cmd ∧ (sh.state.servers q).role =
      ((shadowStep sh act).state.servers q).role) ∨
    (∃ term voter, act = .recvRequestVoteReply q term voter true ∧
      term = (sh.state.servers q).currentTerm ∧ (sh.state.servers q).role = .candidate ∧
      ((shadowStep sh act).state.servers q) =
        { sh.state.servers q with
          votesGranted := insert voter (sh.state.servers q).votesGranted }) ∨
    (∃ term f succ m, act = .recvAppendEntriesReply q term f succ m ∧
      (sh.state.servers q).role = .leader) ∨
    ((sh.state.servers q).role = ((shadowStep sh act).state.servers q).role ∧
      ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm ∧
      ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∧
      ((shadowStep sh act).state.servers q).votesGranted = (sh.state.servers q).votesGranted ∧
      ((shadowStep sh act).state.servers q).matchIndex = (sh.state.servers q).matchIndex ∧
      (((shadowStep sh act).state.servers q).votedFor = (sh.state.servers q).votedFor ∨
        ∃ term cand idx lt, act = .recvRequestVote q term cand idx lt ∧
          rvGrantPred (sh.state.servers q) term cand idx lt ∧
          stepTermDown (sh.state.servers q) term = sh.state.servers q ∧
          ((shadowStep sh act).state.servers q).votedFor = some cand))

private lemma nonFollowerStep_of_eq {sh : RaftShadow P V} {act : RaftAction P V} {q : P}
    (heq : (raftStepCore false sh.state act).servers q = sh.state.servers q) :
    NonFollowerStep sh act q := by
  have heq' : (shadowStep sh act).state.servers q = sh.state.servers q := by
    rw [shadowStep_state, heq]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨by rw [heq'], by rw [heq'], by rw [heq'], by rw [heq'], by rw [heq'],
      Or.inl (by rw [heq'])⟩))))

private lemma nonFollowerStep_recvRV {sh : RaftShadow P V} {q cand : P} {term idx lt : ℕ}
    (hne : ((shadowStep sh (.recvRequestVote q term cand idx lt)).state.servers q).role ≠
      .follower) : NonFollowerStep sh (.recvRequestVote q term cand idx lt) q := by
  rw [shadowStep_state] at hne
  simp only [raftStepCore, ↓reduceIte, recvRequestVoteStep_def] at hne
  have hsd := stepTermDown_eq_self_of_role_ne_follower (by split_ifs at hne <;> exact hne)
  by_cases hgr : rvGrantPred (sh.state.servers q) term cand idx lt
  · have hstep : (shadowStep sh (.recvRequestVote q term cand idx lt)).state.servers q =
        { sh.state.servers q with votedFor := some cand } := by
      rw [shadowStep_state]
      simp [raftStepCore, recvRequestVoteStep_def, hgr, hsd]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [hstep]
      exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ⟨term, cand, idx, lt, rfl, hgr, hsd, rfl⟩⟩)))))
  · exact nonFollowerStep_of_eq (by simp [raftStepCore, recvRequestVoteStep_def, hgr, hsd])

private lemma nonFollowerStep_recvAE {sh : RaftShadow P V} {q l : P} {term pi pt lc : ℕ}
    {es : List (LogEntry V)}
    (hne : ((shadowStep sh (.recvAppendEntries q term l pi pt es lc)).state.servers q).role ≠
      .follower) : NonFollowerStep sh (.recvAppendEntries q term l pi pt es lc) q := by
  rw [shadowStep_state] at hne
  simp only [raftStepCore, ↓reduceIte, recvAppendEntriesStep_def] at hne
  split_ifs at hne with h1 h2
  · have hsd := stepTermDown_eq_self_of_role_ne_follower hne
    rw [hsd] at h1
    exact nonFollowerStep_of_eq (by simp [raftStepCore, recvAppendEntriesStep_def, hsd, h1])
  · exact absurd rfl hne
  · exact absurd rfl hne

private lemma shadowStep_nonfollower_cases {sh : RaftShadow P V} {act : RaftAction P V} {q : P}
    (hne : ((shadowStep sh act).state.servers q).role ≠ .follower) :
    NonFollowerStep sh act q := by
  by_cases hq : act.target? = some q
  · cases act with
    | startElection _ =>
      cases hq
      exact Or.inl rfl
    | becomeLeader _ =>
      cases hq
      exact Or.inr (Or.inl rfl)
    | clientRequest _ cmd =>
      cases hq
      exact Or.inr (Or.inr (Or.inl ⟨cmd, rfl, by
        rw [shadowStep_state]
        simp [raftStepCore, ServerState.clientRequestStep]⟩))
    | recvRequestVoteReply _ term voter granted =>
      cases hq
      rw [shadowStep_state] at hne
      simp only [raftStepCore, ServerState.recvRequestVoteReplyStep, ↓reduceIte] at hne
      split_ifs at hne with h1 h2
      · exact absurd rfl hne
      · obtain ⟨h2t, h2r, h2g⟩ := h2
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨term, voter, h2g ▸ rfl, h2t, h2r, by
          rw [shadowStep_state]
          simp [raftStepCore, ServerState.recvRequestVoteReplyStep, h2t, h2r, h2g]⟩)))
      · exact nonFollowerStep_of_eq (by
          simp [raftStepCore, ServerState.recvRequestVoteReplyStep, h1, h2])
    | recvAppendEntriesReply _ term f succ m =>
      cases hq
      rw [shadowStep_state] at hne
      simp only [raftStepCore, ServerState.recvAppendEntriesReplyStep, ↓reduceIte] at hne
      split_ifs at hne with h1 h2 h3
      · exact absurd rfl hne
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨term, f, succ, m, rfl, h2.2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨term, f, succ, m, rfl, h2.2⟩))))
      · exact nonFollowerStep_of_eq (by
          simp [raftStepCore, ServerState.recvAppendEntriesReplyStep, h1, h2])
    | recvRequestVote _ _ _ _ _ =>
      cases hq
      exact nonFollowerStep_recvRV hne
    | recvAppendEntries _ _ _ _ _ _ _ =>
      cases hq
      exact nonFollowerStep_recvAE hne
    | advanceCommitIndex _ _ =>
      cases hq
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
      rw [shadowStep_state]
      simp [raftStepCore]
    | sendAppendEntries _ _ _ | drop _ | stutter => cases hq
  · exact nonFollowerStep_of_eq (raftStepCore_servers_ne false sh.state act hq)

/-- Characterization of a server `c` having role `.candidate` after an enabled `shadowStep`. -/
theorem shadowStep_role_candidate_cases [Fintype P] {sh : RaftShadow P V} {act : RaftAction P V}
    (hen : raftEnabled sh.state act) {c : P}
    (hrc : ((shadowStep sh act).state.servers c).role = .candidate) :
    act = .startElection c ∨
      (∃ term voter, act = .recvRequestVoteReply c term voter true ∧
        term = (sh.state.servers c).currentTerm ∧ (sh.state.servers c).role = .candidate ∧
        ((shadowStep sh act).state.servers c) =
          { sh.state.servers c with
            votesGranted := insert voter (sh.state.servers c).votesGranted }) ∨
      ((sh.state.servers c).role = .candidate ∧
        ((shadowStep sh act).state.servers c).currentTerm = (sh.state.servers c).currentTerm ∧
        ((shadowStep sh act).state.servers c).log = (sh.state.servers c).log ∧
        ((shadowStep sh act).state.servers c).votesGranted = (sh.state.servers c).votesGranted ∧
        (((shadowStep sh act).state.servers c).votedFor = (sh.state.servers c).votedFor ∨
          ∃ term cand idx lt, act = .recvRequestVote c term cand idx lt ∧
            rvGrantPred (sh.state.servers c) term cand idx lt ∧
            stepTermDown (sh.state.servers c) term = sh.state.servers c ∧
            ((shadowStep sh act).state.servers c).votedFor = some cand)) := by
  rcases shadowStep_nonfollower_cases (sh := sh) (act := act) (q := c) (by simp [hrc]) with
    rfl | rfl | ⟨cmd, rfl, hr0⟩ | ⟨term, voter, rfl, ht, hrc0, hsv⟩ |
      ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hr0, hct, hlog, hvg, _, hvf⟩
  · exact Or.inl rfl
  · rw [shadowStep_state] at hrc
    simp [raftStepCore, ServerState.becomeLeaderStep] at hrc
  · rw [hrc] at hr0
    exact absurd (hr0.symm.trans hen) (by decide)
  · exact Or.inr (Or.inl ⟨term, voter, rfl, ht, hrc0, hsv⟩)
  · rw [shadowStep_state] at hrc
    dsimp only [raftStepCore, ServerState.recvAppendEntriesReplyStep] at hrc
    simp only [↓reduceIte] at hrc
    split_ifs at hrc <;> exact absurd (hrl0.symm.trans hrc) (by decide)
  · exact Or.inr (Or.inr ⟨hr0.trans hrc, hct, hlog, hvg, hvf⟩)

/-- Characterization of a server `q` having role `.leader` after a `shadowStep`. -/
theorem shadowStep_role_leader_cases {sh : RaftShadow P V} {act : RaftAction P V} {q : P}
    (hrl : ((shadowStep sh act).state.servers q).role = .leader) :
    act = .becomeLeader q ∨
      (∃ cmd, act = .clientRequest q cmd ∧ (sh.state.servers q).role = .leader) ∨
      (∃ term f succ m, act = .recvAppendEntriesReply q term f succ m ∧
        (sh.state.servers q).role = .leader) ∨
      ((sh.state.servers q).role = .leader ∧
        ((shadowStep sh act).state.servers q).currentTerm = (sh.state.servers q).currentTerm ∧
        ((shadowStep sh act).state.servers q).log = (sh.state.servers q).log ∧
        ((shadowStep sh act).state.servers q).matchIndex = (sh.state.servers q).matchIndex ∧
        (((shadowStep sh act).state.servers q).votedFor = (sh.state.servers q).votedFor ∨
          ∃ term cand idx lt, act = .recvRequestVote q term cand idx lt ∧
            rvGrantPred (sh.state.servers q) term cand idx lt ∧
            stepTermDown (sh.state.servers q) term = sh.state.servers q ∧
            ((shadowStep sh act).state.servers q).votedFor = some cand)) := by
  rcases shadowStep_nonfollower_cases (sh := sh) (act := act) (q := q) (by simp [hrl]) with
    rfl | rfl | ⟨cmd, rfl, hr0⟩ | ⟨term, voter, rfl, _, hrc0, hsv⟩ |
      ⟨term, f, succ, m, rfl, hrl0⟩ | ⟨hr0, hct, hlog, _, hmi, hvf⟩
  · rw [shadowStep_state] at hrl
    simp [raftStepCore, ServerState.startElectionStep] at hrl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨cmd, rfl, hr0.trans hrl⟩)
  · rw [hsv] at hrl
    exact absurd (hrc0.symm.trans hrl) (by decide)
  · exact Or.inr (Or.inr (Or.inl ⟨term, f, succ, m, rfl, hrl0⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hr0.trans hrl, hct, hlog, hmi, hvf⟩))

end ShadowCore

section ShadowSim

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Non-dropping shadow labelled transition system. -/
@[expose] def shadowLts : LTS (RaftShadow P V) (RaftAction P V) where
  Tr sh act sh' := raftEnabled sh.state act ∧ sh' = shadowStep sh act

omit [DecidableEq P] [DecidableEq V] in
private lemma enabled_mono_msgs {s₁ s₂ : RaftState P V} {act : RaftAction P V}
    (hen : raftEnabled s₁ act) (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    raftEnabled s₂ act := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> simp only [raftEnabled, raftEnabledCore] at hen ⊢ <;>
    first | exact hen | exact hsub hen | exact ⟨hen.1, hsub hen.2⟩

omit [Fintype P] in
private lemma stepCore_sim {s₁ s₂ : RaftState P V} (act : RaftAction P V)
    (hsub : s₁.msgs ⊆ s₂.msgs) (hserv : s₁.servers = s₂.servers) :
    (raftStep s₁ act).msgs ⊆ (raftStepCore false s₂ act).msgs ∧
      (raftStep s₁ act).servers = (raftStepCore false s₂ act).servers := by
  rcases s₁, s₂ with ⟨⟨m₁, _⟩, ⟨m₂, _⟩⟩
  subst hserv
  cases act <;> dsimp only [raftStep, raftStepCore]
  case drop m => exact ⟨(Finset.erase_subset m _).trans hsub, rfl⟩
  all_goals
    refine ⟨?_, rfl⟩
    first | exact hsub | exact Finset.insert_subset_insert _ hsub

/-- Result of simulating a `raftLts` multi-step trace into `shadowLts`. -/
structure ShadowSimResult (sh₀ : RaftShadow P V) (xl : List (RaftAction P V))
    (s : RaftState P V) : Prop where
  /-- Multi-step shadow trace witness. -/
  mtr : shadowLts.MTr sh₀ xl (xl.foldl shadowStep sh₀)
  /-- Live operational messages are a subset of the non-dropping shadow messages. -/
  msgs_sub : s.msgs ⊆ (xl.foldl shadowStep sh₀).state.msgs
  /-- Server states agree identically between operational and shadow executions. -/
  servers_eq : s.servers = (xl.foldl shadowStep sh₀).state.servers
  /-- Shadow operational state equals the non-dropping fold `raftStepCore false`. -/
  state_eq : (xl.foldl shadowStep sh₀).state = xl.foldl (raftStepCore false) sh₀.state

/-- Every finite `raftLts` trace simulates into `shadowLts` with identical server states, a superset
of live messages, and underlying operational state matching `raftStepCore false`. -/
theorem mTr_sim_shadow {s₀ s : RaftState P V} {xl : List (RaftAction P V)}
    (hmtr : raftLts.MTr s₀ xl s) (sh₀ : RaftShadow P V)
    (hsub : s₀.msgs ⊆ sh₀.state.msgs) (hserv : s₀.servers = sh₀.state.servers) :
    ShadowSimResult sh₀ xl s := by
  induction hmtr generalizing sh₀ with
  | refl => exact ⟨LTS.MTr.refl, hsub, hserv, rfl⟩
  | @stepL s₁ act s₂ rest s₃ htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    obtain ⟨hsub', hserv'⟩ := stepCore_sim act hsub hserv
    have hen' : raftEnabled sh₀.state act := enabled_mono_msgs hen hsub hserv
    have hst : (shadowStep sh₀ act).state = raftStepCore false sh₀.state act :=
      shadowStep_state sh₀ act
    obtain ⟨hmtr', hs', hsv', hfold'⟩ :=
      ih (shadowStep sh₀ act) (hst ▸ hsub') (hst ▸ hserv')
    exact ⟨LTS.MTr.stepL ⟨hen', rfl⟩ hmtr', hs', hsv', by simpa [hst] using hfold'⟩

end ShadowSim

end Cslib.Distributed.Raft
