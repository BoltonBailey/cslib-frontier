/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Raft.Basic

/-!
# Raft Consensus Operational Tests

Kernel-checked `Fin 3` execution trace and concrete theorem instantiations for the fixed-cluster,
non-recovery Ongaro–Ousterhout Raft formalization
(`CslibFrontier.Computability.Distributed.Raft.Basic`):

* `Fin 3` computable `decide`-checked two-phase execution (`sMid`, `sEnd`) exercising election,
  client append, replication, packet drop, commit advancement, and heartbeat dissemination.
* Concrete zero-uninstantiated-premise applications of `raft_leaderAppendOnly`, `raft_logMatching`,
  `raft_sole_candidate_elects_and_commits`, and `raft_leaderCompleteness` in both trace orders
  (forward `s₁ ⟶* s₂` on `Fin 3`, and reverse `s₂ ⟶* s₁` on `Fin 5` where a term-2 leader appends
  a term-2 entry and steps down to term 3 before the term-1 leader finishes committing index 1).
* Reachable empty-heartbeat (`count = 0`) and 1-entry partial-batch (`count = 1`) execution on
  `Fin 3` with `matchIdx < leaderCommit` and a diverging uncommitted follower tail, verifying that
  follower `commitIndex` clamps at `matchIdx` rather than `leaderCommit`.
* Negative destination-isolation witness on `Fin 3`, verifying that after `.sendAppendEntries 0 1 1`
  the intended recipient `1` is enabled to receive the `AppendEntries` RPC while follower `2` is
  rejected (`¬ raftEnabled s (.recvAppendEntries 2 ...)`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Raft

open Cslib Cslib.Distributed.Raft

private def checkRaftStep {P : Type*} [Fintype P] [DecidableEq P]
    (p : Bool × RaftState P ℕ) (a : RaftAction P ℕ) : Bool × RaftState P ℕ :=
  (p.1 && decide (raftEnabled p.2 a), raftStep p.2 a)

private lemma checkRaftStep_false {P : Type*} [Fintype P] [DecidableEq P]
    (xl : List (RaftAction P ℕ)) (s : RaftState P ℕ) :
    (xl.foldl checkRaftStep (false, s)).1 = false := by
  induction xl generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

private lemma mTr_of_checkRaftStep {P : Type*} [Fintype P] [DecidableEq P]
    (xl : List (RaftAction P ℕ)) (s : RaftState P ℕ)
    (hv : (xl.foldl checkRaftStep (true, s)).1 = true) :
    raftLts.MTr s xl (xl.foldl raftStep s) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a r ih =>
    cases hdec : decide (raftEnabled s a)
    · simp [checkRaftStep, hdec, checkRaftStep_false] at hv
    · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, rfl⟩
        (ih (raftStep s a) (by simpa [checkRaftStep, hdec] using hv))

/-- End-to-end concrete `Fin 3` trace exercising `raft_leaderAppendOnly`, `raft_logMatching`,
`RaftReachable.trans`, `raft_sole_candidate_elects_and_commits`, `mem_raftTraceMsgs_of_mem_msgs`,
and `raft_leaderCompleteness` with every premise concretely instantiated. -/
example :
    ∃ (sMid sEnd s' : RaftState (Fin 3) ℕ),
      RaftReachable sMid ∧
      raftLts.CanReach sMid sEnd ∧
      raftLts.CanReach sEnd s' ∧
      AppliedAt sMid 0 1 ⟨1, 100⟩ ∧
      AppliedAt sMid 1 1 ⟨1, 100⟩ ∧
      AppliedAt sEnd 2 2 ⟨1, 200⟩ ∧
      (sMid.servers 0).log <+: (sEnd.servers 0).log ∧
      (sMid.servers 1).log.take 1 = (sEnd.servers 2).log.take 1 ∧
      (s'.servers 2).role = .leader ∧
      (s'.servers 2).currentTerm = 2 ∧
      logEntry? (s'.servers 2).log 1 = some ⟨1, 100⟩ ∧
      ∀ p ∈ ({0, 2} : Finset (Fin 3)), AppliedAt s' p 3 ⟨2, 300⟩ := by
  let phaseA : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1, .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0,
     .recvAppendEntriesReply 0 1 1 true 1, .drop (.appendEntries 1 0 1 0 0 [⟨1, 100⟩] 0),
     .advanceCommitIndex 0 1, .sendAppendEntries 0 1 0, .recvAppendEntries 1 1 0 1 1 [] 1,
     .drop (.appendEntries 1 0 1 1 1 [] 1)]
  let phaseB : List (RaftAction (Fin 3) ℕ) :=
    [.clientRequest 0 200, .sendAppendEntries 0 2 2,
     .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩, ⟨1, 200⟩] 1,
     .recvAppendEntriesReply 0 1 2 true 2, .advanceCommitIndex 0 2,
     .sendAppendEntries 0 2 0, .recvAppendEntries 2 1 0 2 1 [] 2]
  have hmA : raftLts.MTr raftInitState phaseA (phaseA.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep phaseA raftInitState (by decide)
  have hmB : raftLts.MTr (phaseA.foldl raftStep raftInitState) phaseB
      (phaseB.foldl raftStep (phaseA.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep phaseB (phaseA.foldl raftStep raftInitState) (by decide)
  obtain ⟨s', ⟨xl', hmtr'⟩, hrole, hterm, happ⟩ :=
    raft_sole_candidate_elects_and_commits (RaftReachable.trans ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩)
      (Q := {0, 2}) (by decide) (L := 2) (by decide) (t := 2) (by decide) (by decide) 300
  have hcomm : CommittedAt (raftTraceMsgs phaseA) (phaseA.foldl raftStep raftInitState) 1 1
      ⟨1, 100⟩ := by
    refine ⟨0, by decide, by decide, 1, le_refl 1, by decide, by decide,
      ⟨{0, 1}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hv1]
      exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hmA (by decide)⟩
  refine ⟨_, _, s', ⟨phaseA, hmA⟩, ⟨phaseB, hmB⟩, ⟨xl', hmtr'⟩, by decide, by decide, by decide,
    raft_leaderAppendOnly ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩ (t := 1) (by decide) (by decide),
    raft_logMatching ⟨phaseA, hmA⟩ ⟨phaseB, hmB⟩ (i := 1) (e₁ := ⟨1, 100⟩) (e₂ := ⟨1, 100⟩)
      (by decide) (by decide) rfl, hrole, hterm,
    raft_leaderCompleteness hmA
      (LTS.MTr.comp raftLts hmA (LTS.MTr.comp raftLts hmB hmtr'))
      (Or.inl (List.prefix_append _ _)) hcomm ⟨hrole, hterm⟩ (by decide),
    happ⟩

/-- Reverse-order (`s₂ ⟶* s₁`) `Fin 5` witness for `raft_leaderCompleteness`: server `0` is elected
in term `1`, appends `⟨1, 100⟩`, and replicates it only to server `1`; server `1` then wins term `2`
via `{1, 3, 4}` (state `s₂`), appends `⟨2, 200⟩`, and steps down to a term-`3` follower before
server `0` completes term-`1` majority replication on `{0, 1, 2}` (state `s₁`). Applying
`raft_leaderCompleteness` with `xl₂ <+: xl₁` yields `logEntry? (s₂.servers 1).log 1 = some ⟨1, 100⟩`
even though server `1` is no longer leading at `s₁`. -/
example :
    ∃ (s₂ s₁ : RaftState (Fin 5) ℕ),
      RaftReachable s₂ ∧
      raftLts.CanReach s₂ s₁ ∧
      (s₂.servers 1).role = .leader ∧
      (s₂.servers 1).currentTerm = 2 ∧
      (s₁.servers 1).role = .follower ∧
      (s₁.servers 1).currentTerm = 3 ∧
      logEntry? (s₂.servers 1).log 1 = some ⟨1, 100⟩ := by
  let trace₂ : List (RaftAction (Fin 5) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVote 2 1 0 0 0,
     .recvRequestVoteReply 0 1 1 true, .recvRequestVoteReply 0 1 2 true, .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1,
     .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0,
     .startElection 1, .recvRequestVote 3 2 1 1 1, .recvRequestVote 4 2 1 1 1,
     .recvRequestVoteReply 1 2 3 true, .recvRequestVoteReply 1 2 4 true, .becomeLeader 1]
  let trace₃ : List (RaftAction (Fin 5) ℕ) :=
    [.clientRequest 1 200, .startElection 3, .recvRequestVote 1 3 3 0 0,
     .sendAppendEntries 0 2 1, .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩] 0]
  have hm₂ : raftLts.MTr raftInitState trace₂ (trace₂.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace₂ raftInitState (by decide)
  have hm₃ : raftLts.MTr (trace₂.foldl raftStep raftInitState) trace₃
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep trace₃ (trace₂.foldl raftStep raftInitState) (by decide)
  have hm₁ : raftLts.MTr raftInitState (trace₂ ++ trace₃)
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) :=
    LTS.MTr.comp raftLts hm₂ hm₃
  have hcomm : CommittedAt (raftTraceMsgs (trace₂ ++ trace₃))
      (trace₃.foldl raftStep (trace₂.foldl raftStep raftInitState)) 1 1 ⟨1, 100⟩ := by
    refine ⟨0, by decide, by decide, 1, le_refl 1, by decide, by decide,
      ⟨{0, 1, 2}, by decide, fun v hv => ?_⟩, by decide⟩
    rcases Finset.mem_insert.mp hv with rfl | hv12
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hv12 with rfl | hv2
      · exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hm₁ (by decide)⟩
      · rw [Finset.mem_singleton.mp hv2]
        exact Or.inr ⟨1, le_refl 1, mem_raftTraceMsgs_of_mem_msgs hm₁ (by decide)⟩
  exact ⟨_, _, ⟨trace₂, hm₂⟩, ⟨trace₃, hm₃⟩, by decide, by decide, by decide, by decide,
    raft_leaderCompleteness hm₁ hm₂ (Or.inr (List.prefix_append _ _)) hcomm (t' := 2)
      ⟨by decide, by decide⟩ (by decide)⟩

/-- Reachable empty-heartbeat (`count = 0`, `matchIdx = 0 < leaderCommit = 3`) and 1-entry partial
batch (`count = 1`, `matchIdx = 1 < leaderCommit = 3`) witness on `Fin 3`: follower `1` holds a
diverging uncommitted tail `[⟨1, 10⟩, ⟨1, 99⟩]`, accepts both RPCs, keeps its tail, and clamps
`commitIndex` at `matchIdx` (`0` after the empty heartbeat, `1` after the 1-entry batch) instead of
advancing to `leaderCommit = 3` and committing `⟨1, 99⟩`. -/
example :
    ∃ (sHB sPart : RaftState (Fin 3) ℕ),
      RaftReachable sHB ∧
      raftLts.CanReach sHB sPart ∧
      RaftMsg.appendEntries 3 0 1 0 0 [] 3 ∈ sHB.msgs ∧
      RaftMsg.appendEntriesReply 3 1 0 true 0 ∈ sHB.msgs ∧
      (sHB.servers 1).log = [⟨1, 10⟩, ⟨1, 99⟩] ∧
      (sHB.servers 1).commitIndex = 0 ∧
      RaftMsg.appendEntries 3 0 1 0 0 [⟨1, 10⟩] 3 ∈ sPart.msgs ∧
      (sPart.servers 0).commitIndex = 3 ∧
      (sPart.servers 1).log = [⟨1, 10⟩, ⟨1, 99⟩] ∧
      (sPart.servers 1).commitIndex = 1 ∧
      AppliedAt sPart 1 1 ⟨1, 10⟩ ∧
      ¬ AppliedAt sPart 1 2 ⟨1, 99⟩ := by
  let traceHB : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 1, .recvRequestVote 2 1 1 0 0, .recvRequestVoteReply 1 1 2 true,
     .drop (.requestVote 1 1 0 0), .drop (.requestVoteReply 1 2 1 true), .becomeLeader 1,
     .clientRequest 1 10, .sendAppendEntries 1 0 1, .recvAppendEntries 0 1 1 0 0 [⟨1, 10⟩] 0,
     .drop (.appendEntries 1 1 0 0 0 [⟨1, 10⟩] 0), .drop (.appendEntriesReply 1 0 1 true 1),
     .clientRequest 1 99,
     .startElection 0, .recvRequestVote 2 2 0 1 1, .recvRequestVoteReply 0 2 2 true,
     .drop (.requestVote 2 0 1 1), .drop (.requestVoteReply 2 2 0 true), .becomeLeader 0,
     .clientRequest 0 20,
     .startElection 0, .recvRequestVote 2 3 0 2 2, .recvRequestVoteReply 0 3 2 true,
     .drop (.requestVote 3 0 2 2), .drop (.requestVoteReply 3 2 0 true), .becomeLeader 0,
     .clientRequest 0 30,
     .sendAppendEntries 0 2 0, .recvAppendEntries 2 3 0 2 2 [] 0,
     .recvAppendEntriesReply 0 3 2 false 0, .recvAppendEntriesReply 0 3 2 false 0,
     .drop (.appendEntries 3 0 2 2 2 [] 0), .drop (.appendEntriesReply 3 2 0 false 0),
     .sendAppendEntries 0 2 3, .recvAppendEntries 2 3 0 0 0 [⟨1, 10⟩, ⟨2, 20⟩, ⟨3, 30⟩] 0,
     .recvAppendEntriesReply 0 3 2 true 3,
     .drop (.appendEntries 3 0 2 0 0 [⟨1, 10⟩, ⟨2, 20⟩, ⟨3, 30⟩] 0),
     .drop (.appendEntriesReply 3 2 0 true 3),
     .advanceCommitIndex 0 3,
     .sendAppendEntries 0 1 0, .recvAppendEntries 1 3 0 2 2 [] 3,
     .recvAppendEntriesReply 0 3 1 false 0, .recvAppendEntriesReply 0 3 1 false 0,
     .drop (.appendEntries 3 0 1 2 2 [] 3), .drop (.appendEntriesReply 3 1 0 false 0),
     .sendAppendEntries 0 1 0, .recvAppendEntries 1 3 0 0 0 [] 3]
  let tracePart : List (RaftAction (Fin 3) ℕ) :=
    [.sendAppendEntries 0 1 1, .recvAppendEntries 1 3 0 0 0 [⟨1, 10⟩] 3]
  have hmHB : raftLts.MTr raftInitState traceHB (traceHB.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep traceHB raftInitState (by decide)
  have hmPart : raftLts.MTr (traceHB.foldl raftStep raftInitState) tracePart
      (tracePart.foldl raftStep (traceHB.foldl raftStep raftInitState)) :=
    mTr_of_checkRaftStep tracePart (traceHB.foldl raftStep raftInitState) (by decide)
  refine ⟨_, _, ⟨traceHB, hmHB⟩, ⟨tracePart, hmPart⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨_, hle, _⟩
  exact absurd hle (by decide)

/-- Destination isolation for `RaftMsg.appendEntries`: after leader `0` sends an `AppendEntries`
RPC addressed solely to follower `1` (`.sendAppendEntries 0 1 1`), follower `1` is enabled to
receive it while follower `2` is not. -/
example :
    ∃ s : RaftState (Fin 3) ℕ,
      RaftReachable s ∧
      RaftMsg.appendEntries 1 0 1 0 0 [⟨1, 100⟩] 0 ∈ s.msgs ∧
      raftEnabled s (.recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0) ∧
      ¬ raftEnabled s (.recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩] 0) := by
  let trace : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1 1]
  have hm : raftLts.MTr raftInitState trace (trace.foldl raftStep raftInitState) :=
    mTr_of_checkRaftStep trace raftInitState (by decide)
  exact ⟨_, ⟨trace, hm⟩, by decide, by decide, by decide⟩

end CslibFrontierTests.Distributed.Raft
