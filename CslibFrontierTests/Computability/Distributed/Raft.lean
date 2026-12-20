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
  `raft_sole_candidate_elects_and_commits`, and `raft_leaderCompleteness` (composing the concrete
  `sMid →* sEnd →* s'` execution into a term-2 leader).
-/

namespace CslibFrontierTests.Distributed.Raft

open Cslib Cslib.Distributed.Raft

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
  let checkStep (p : Bool × RaftState (Fin 3) ℕ) (a : RaftAction (Fin 3) ℕ) :=
    (p.1 && decide (raftEnabled p.2 a), raftStep p.2 a)
  have hfalse : ∀ (xl : List (RaftAction (Fin 3) ℕ)) s,
      (xl.foldl checkStep (false, s)).1 = false := fun xl => by
    induction xl with
    | nil => exact fun _ => rfl
    | cons _ _ ih => exact fun _ => ih _
  have hmTr : ∀ (xl : List (RaftAction (Fin 3) ℕ)) s,
      (xl.foldl checkStep (true, s)).1 = true →
      raftLts.MTr s xl (xl.foldl raftStep s) := fun xl => by
    induction xl with
    | nil => exact fun _ _ => LTS.MTr.refl
    | cons a r ih =>
      intro s hv
      cases hdec : decide (raftEnabled s a)
      · simp [checkStep, hdec, hfalse] at hv
      · exact LTS.MTr.stepL ⟨of_decide_eq_true hdec, rfl⟩
          (ih (raftStep s a) (by simpa [checkStep, hdec] using hv))
  let phaseA : List (RaftAction (Fin 3) ℕ) :=
    [.startElection 0, .recvRequestVote 1 1 0 0 0, .recvRequestVoteReply 0 1 1 true,
     .drop (.requestVote 1 0 0 0), .drop (.requestVoteReply 1 1 0 true), .becomeLeader 0,
     .clientRequest 0 100, .sendAppendEntries 0 1, .recvAppendEntries 1 1 0 0 0 [⟨1, 100⟩] 0,
     .recvAppendEntriesReply 0 1 1 true 1, .drop (.appendEntries 1 0 0 0 [⟨1, 100⟩] 0),
     .advanceCommitIndex 0 1, .sendAppendEntries 0 1, .recvAppendEntries 1 1 0 1 1 [] 1,
     .drop (.appendEntries 1 0 1 1 [] 1)]
  let phaseB : List (RaftAction (Fin 3) ℕ) :=
    [.clientRequest 0 200, .sendAppendEntries 0 2,
     .recvAppendEntries 2 1 0 0 0 [⟨1, 100⟩, ⟨1, 200⟩] 1,
     .recvAppendEntriesReply 0 1 2 true 2, .advanceCommitIndex 0 2,
     .sendAppendEntries 0 2, .recvAppendEntries 2 1 0 2 1 [] 2]
  have hmA : raftLts.MTr raftInitState phaseA (phaseA.foldl raftStep raftInitState) :=
    hmTr phaseA raftInitState (by decide)
  have hmB : raftLts.MTr (phaseA.foldl raftStep raftInitState) phaseB
      (phaseB.foldl raftStep (phaseA.foldl raftStep raftInitState)) :=
    hmTr phaseB (phaseA.foldl raftStep raftInitState) (by decide)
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
    raft_leaderCompleteness hmA (LTS.MTr.comp raftLts hmB hmtr') hcomm ⟨hrole, hterm⟩ (by decide),
    happ⟩

end CslibFrontierTests.Distributed.Raft
