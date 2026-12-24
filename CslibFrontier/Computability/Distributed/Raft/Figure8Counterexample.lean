/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs

/-!
# Raft Figure-8 Counterexample (Omitting the Current-Term Commit Rule)

Reproduces the counterexample of [OngaroOusterhout2014] (§5.4.2, Figure 8 (a)→(b)→(c)→(d),
p. 312) on `Fin 5` servers (`0..4` corresponding to `S1..S5`) within the
fixed-cluster, non-recovery Raft model toward `#18797`, demonstrating that Raft's current-term
commit guard (`logTerm st.log k = st.currentTerm`) is **necessary** for both Leader Completeness
and State Machine Safety.

**Model convention note:** As documented in `CslibFrontier.Computability.Distributed.Raft.Defs`,
`.startElection p` is enabled in every `ServerRole`, including `.leader`. The explicit witness
below fires `.startElection 0` while server `0` (`S1`) holds role `.leader` (at the start of
phases (a) and (c)) and `.startElection 4` while server `4` (`S5`) holds role `.leader` (at the
start of phase (d)), modeling a leader stepping into a fresh election term without volatile-memory
crash-recovery restarts.

## Main definitions

* `Cslib.Distributed.Raft.RaftNoCurrentTermCommit`: the exact same Raft LTS as `raftLts` except
  that `advanceCommitIndex` omits the `logTerm st.log k = st.currentTerm` guard
  (`raftEnabledCore false`).
* `Cslib.Distributed.Raft.RaftNoCurrentTermReachable`: reachability in `RaftNoCurrentTermCommit`.

## Main results

* `Cslib.Distributed.Raft.exists_raft_figure8_safety_violation`: explicit reachable execution on
  `Fin 5` servers reproducing Figure 8 (a)→(b)→(c)→(d) (p. 312) in
  `RaftNoCurrentTermCommit`, where:
  1. `S1` (`0`) replicates a term-2 entry `⟨2, 20⟩` at index `2` to a majority `{S1, S2, S3}` in
     term `4` and commits it under the buggy rule (`AppliedAt s₁ 0 2 ⟨2, 20⟩`), while the exact
     guard rejects that commit (`¬ raftEnabled sPre (.advanceCommitIndex 0 2)`);
  2. `S5` (`4`), holding term-3 entry `⟨3, 30⟩` at index `2`, wins election in term `5` from
     majority `{S2, S3, S5}`, overwrites `⟨2, 20⟩` on `S2` and `S3`, and commits `⟨3, 30⟩` at
     index `2` (`AppliedAt s₂ 4 2 ⟨3, 30⟩`), violating both Leader Completeness and State Machine
     Safety (`⟨2, 20⟩ ≠ ⟨3, 30⟩`).

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], §5.4.2, Figure 8, p. 312
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

/-! ### Buggy Raft LTS omitting the current-term commit check -/

/-- Buggy Raft transition system identical to `raftLts` except that `advanceCommitIndex` omits
the current-term check (`requireCurrentTerm = false`; [OngaroOusterhout2014], Figure 2, p. 308 /
§5.4.2, p. 312). -/
@[expose] def RaftNoCurrentTermCommit {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] :
    LTS (RaftState P V) (RaftAction P V) where
  Tr s act s' := raftEnabledCore false s act ∧ s' = raftStep s act

/-- Reachability from `raftInitState` in `RaftNoCurrentTermCommit`. -/
@[expose] def RaftNoCurrentTermReachable {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V] (s : RaftState P V) : Prop :=
  RaftNoCurrentTermCommit.CanReach raftInitState s

/-! ### Flat closure-normalizing trace checker on `Fin 5` -/

private def normServer (st : ServerState (Fin 5) ℕ) : ServerState (Fin 5) ℕ :=
  let m0 := st.matchIndex 0
  let m1 := st.matchIndex 1
  let m2 := st.matchIndex 2
  let m3 := st.matchIndex 3
  let m4 := st.matchIndex 4
  let n0 := st.nextIndex 0
  let n1 := st.nextIndex 1
  let n2 := st.nextIndex 2
  let n3 := st.nextIndex 3
  let n4 := st.nextIndex 4
  { st with
    matchIndex := fun | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4
    nextIndex := fun | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 }

private def normState (s : RaftState (Fin 5) ℕ) : RaftState (Fin 5) ℕ :=
  let s0 := normServer (s.servers 0)
  let s1 := normServer (s.servers 1)
  let s2 := normServer (s.servers 2)
  let s3 := normServer (s.servers 3)
  let s4 := normServer (s.servers 4)
  { s with servers := fun | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 }

private lemma fin5_funext {α : Type*} {f g : Fin 5 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) (h4 : f 4 = g 4) :
    f = g := by
  funext q
  rcases q with ⟨_ | _ | _ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · omega

private lemma normServer_eq (st : ServerState (Fin 5) ℕ) : normServer st = st := by
  apply ServerState.ext <;> try rfl
  · exact fin5_funext rfl rfl rfl rfl rfl
  · exact fin5_funext rfl rfl rfl rfl rfl

private lemma normState_eq (s : RaftState (Fin 5) ℕ) : normState s = s := by
  apply RaftState.ext
  · rfl
  · exact fin5_funext (normServer_eq _) (normServer_eq _) (normServer_eq _)
      (normServer_eq _) (normServer_eq _)

private def raftStepNorm (s : RaftState (Fin 5) ℕ) (act : RaftAction (Fin 5) ℕ) :
    RaftState (Fin 5) ℕ :=
  normState (raftStep s act)

private def validBuggyTrace (s : RaftState (Fin 5) ℕ) : List (RaftAction (Fin 5) ℕ) → Bool
  | [] => true
  | act :: rest => decide (raftEnabledCore false s act) && validBuggyTrace (raftStepNorm s act) rest

private def runBuggyTrace (s : RaftState (Fin 5) ℕ) (xl : List (RaftAction (Fin 5) ℕ)) :
    RaftState (Fin 5) ℕ :=
  xl.foldl raftStepNorm s

private lemma mTr_of_validBuggyTrace (s : RaftState (Fin 5) ℕ) (xl : List (RaftAction (Fin 5) ℕ))
    (hv : validBuggyTrace s xl = true) :
    RaftNoCurrentTermCommit.MTr s xl (runBuggyTrace s xl) := by
  induction xl generalizing s with
  | nil => exact LTS.MTr.refl
  | cons act rest ih =>
    simp only [validBuggyTrace, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hstep : raftStepNorm s act = raftStep s act := normState_eq _
    exact LTS.MTr.stepL ⟨hv.1, hstep⟩ (ih (raftStepNorm s act) hv.2)

/-! ### Explicit Figure-8 execution witness on `Fin 5` (`0 = S1 .. 4 = S5`) -/

private def fig8SetupActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Term 1: S1 (`0`) elected with `{0, 1, 2}`, appends `⟨1, 10⟩` at index 1, replicates to all 5
    .startElection 0
  , .recvRequestVote 1 1 0 0 0
  , .recvRequestVote 2 1 0 0 0
  , .drop (.requestVote 1 0 0 0)
  , .recvRequestVoteReply 0 1 1 true
  , .recvRequestVoteReply 0 1 2 true
  , .drop (.requestVoteReply 1 1 0 true)
  , .drop (.requestVoteReply 1 2 0 true)
  , .becomeLeader 0
  , .clientRequest 0 10
  , .sendAppendEntries 0 1 1
  , .recvAppendEntries 1 1 0 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 0 1 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 1 0 true 1)
  , .sendAppendEntries 0 2 1
  , .recvAppendEntries 2 1 0 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 0 2 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 2 0 true 1)
  , .sendAppendEntries 0 3 1
  , .recvAppendEntries 3 1 0 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 0 3 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 3 0 true 1)
  , .sendAppendEntries 0 4 1
  , .recvAppendEntries 4 1 0 0 0 [⟨1, 10⟩] 0
  , .drop (.appendEntries 1 0 4 0 0 [⟨1, 10⟩] 0)
  , .drop (.appendEntriesReply 1 4 0 true 1) ]

private def fig8PhaseAActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(a): Term 2, S1 (`0`) elected, appends `⟨2, 20⟩`, replicates only to S2 (`1`)
    .startElection 0
  , .recvRequestVote 1 2 0 1 1
  , .recvRequestVote 2 2 0 1 1
  , .drop (.requestVote 2 0 1 1)
  , .recvRequestVoteReply 0 2 1 true
  , .recvRequestVoteReply 0 2 2 true
  , .drop (.requestVoteReply 2 1 0 true)
  , .drop (.requestVoteReply 2 2 0 true)
  , .becomeLeader 0
  , .clientRequest 0 20
  , .sendAppendEntries 0 1 1
  , .recvAppendEntries 1 2 0 1 1 [⟨2, 20⟩] 0
  , .drop (.appendEntries 2 0 1 1 1 [⟨2, 20⟩] 0)
  , .drop (.appendEntriesReply 2 1 0 true 2) ]

private def fig8PhaseBActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(b): Term 3, S5 (`4`) elected with `{2, 3, 4}`, appends `⟨3, 30⟩` at index 2
    .startElection 4
  , .drop (.requestVote 2 4 1 1)
  , .startElection 4
  , .recvRequestVote 2 3 4 1 1
  , .recvRequestVote 3 3 4 1 1
  , .drop (.requestVote 3 4 1 1)
  , .recvRequestVoteReply 4 3 2 true
  , .recvRequestVoteReply 4 3 3 true
  , .drop (.requestVoteReply 3 2 4 true)
  , .drop (.requestVoteReply 3 3 4 true)
  , .becomeLeader 4
  , .clientRequest 4 30 ]

private def fig8PhaseCActions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(c): Term 4, S1 (`0`) elected with `{0, 1, 2}`, replicates `⟨2, 20⟩` to S3 (`2`)
    .startElection 0
  , .drop (.requestVote 3 0 2 2)
  , .startElection 0
  , .recvRequestVote 1 4 0 2 2
  , .recvRequestVote 2 4 0 2 2
  , .drop (.requestVote 4 0 2 2)
  , .recvRequestVoteReply 0 4 1 true
  , .recvRequestVoteReply 0 4 2 true
  , .drop (.requestVoteReply 4 1 0 true)
  , .drop (.requestVoteReply 4 2 0 true)
  , .becomeLeader 0
  , .sendAppendEntries 0 1 0
  , .recvAppendEntries 1 4 0 2 2 [] 0
  , .drop (.appendEntries 4 0 1 2 2 [] 0)
  , .recvAppendEntriesReply 0 4 1 true 2
  , .drop (.appendEntriesReply 4 1 0 true 2)
  , .sendAppendEntries 0 2 0
  , .recvAppendEntries 2 4 0 2 2 [] 0
  , .drop (.appendEntries 4 0 2 2 2 [] 0)
  , .recvAppendEntriesReply 0 4 2 false 0
  , .drop (.appendEntriesReply 4 2 0 false 0)
  , .sendAppendEntries 0 2 1
  , .recvAppendEntries 2 4 0 1 1 [⟨2, 20⟩] 0
  , .drop (.appendEntries 4 0 2 1 1 [⟨2, 20⟩] 0)
  , .recvAppendEntriesReply 0 4 2 true 2
  , .drop (.appendEntriesReply 4 2 0 true 2) ]

private def fig8PhaseD1Actions : List (RaftAction (Fin 5) ℕ) :=
  [ -- Figure 8(d): Term 5, S5 (`4`) elected with `{1, 2, 4}`, overwrites index 2 on S2 and S3
    .startElection 4
  , .drop (.requestVote 4 4 2 3)
  , .startElection 4
  , .recvRequestVote 1 5 4 2 3
  , .recvRequestVote 2 5 4 2 3
  , .drop (.requestVote 5 4 2 3)
  , .recvRequestVoteReply 4 5 1 true
  , .recvRequestVoteReply 4 5 2 true
  , .drop (.requestVoteReply 5 1 4 true)
  , .drop (.requestVoteReply 5 2 4 true)
  , .becomeLeader 4
  , .sendAppendEntries 4 1 0
  , .recvAppendEntries 1 5 4 2 3 [] 0
  , .drop (.appendEntries 5 4 1 2 3 [] 0)
  , .recvAppendEntriesReply 4 5 1 false 0
  , .drop (.appendEntriesReply 5 1 4 false 0)
  , .sendAppendEntries 4 2 0
  , .recvAppendEntries 2 5 4 2 3 [] 0
  , .drop (.appendEntries 5 4 2 2 3 [] 0)
  , .recvAppendEntriesReply 4 5 2 false 0
  , .drop (.appendEntriesReply 5 2 4 false 0) ]

private def fig8PhaseD2Actions : List (RaftAction (Fin 5) ℕ) :=
  [ .sendAppendEntries 4 1 1
  , .recvAppendEntries 1 5 4 1 1 [⟨3, 30⟩] 0
  , .drop (.appendEntries 5 4 1 1 1 [⟨3, 30⟩] 0)
  , .recvAppendEntriesReply 4 5 1 true 2
  , .drop (.appendEntriesReply 5 1 4 true 2)
  , .sendAppendEntries 4 2 1
  , .recvAppendEntries 2 5 4 1 1 [⟨3, 30⟩] 0
  , .drop (.appendEntries 5 4 2 1 1 [⟨3, 30⟩] 0)
  , .recvAppendEntriesReply 4 5 2 true 2
  , .drop (.appendEntriesReply 5 2 4 true 2)
  -- S5 (`4`) appends term-5 entry `⟨5, 50⟩`, replicates to `{1, 2, 4}`, and commits through 3
  , .clientRequest 4 50
  , .sendAppendEntries 4 1 1
  , .recvAppendEntries 1 5 4 2 3 [⟨5, 50⟩] 0
  , .drop (.appendEntries 5 4 1 2 3 [⟨5, 50⟩] 0)
  , .recvAppendEntriesReply 4 5 1 true 3
  , .drop (.appendEntriesReply 5 1 4 true 3)
  , .sendAppendEntries 4 2 1
  , .recvAppendEntries 2 5 4 2 3 [⟨5, 50⟩] 0
  , .drop (.appendEntries 5 4 2 2 3 [⟨5, 50⟩] 0)
  , .recvAppendEntriesReply 4 5 2 true 3
  , .drop (.appendEntriesReply 5 2 4 true 3)
  , .advanceCommitIndex 4 3 ]

private def fig8State0 : RaftState (Fin 5) ℕ := normState raftInitState
private def fig8State1 : RaftState (Fin 5) ℕ := runBuggyTrace fig8State0 fig8SetupActions
private def fig8StateA : RaftState (Fin 5) ℕ := runBuggyTrace fig8State1 fig8PhaseAActions
private def fig8StateB : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateA fig8PhaseBActions
private def fig8PreC : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateB fig8PhaseCActions
private def fig8StateC : RaftState (Fin 5) ℕ := raftStepNorm fig8PreC (.advanceCommitIndex 0 2)
private def fig8StateCVal : RaftState (Fin 5) ℕ where
  msgs := ∅
  servers
    | 0 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .leader,
             votesGranted := {0, 1, 2}, commitIndex := 2,
             matchIndex := fun | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 0 | 4 => 0,
             nextIndex := fun | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 3 | 4 => 3 }
    | 1 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 2 => { currentTerm := 4, votedFor := some 0, log := [⟨1, 10⟩, ⟨2, 20⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 3 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩], role := .follower,
             votesGranted := ∅, commitIndex := 0,
             matchIndex := fun _ => 0, nextIndex := fun _ => 1 }
    | 4 => { currentTerm := 3, votedFor := some 4, log := [⟨1, 10⟩, ⟨3, 30⟩], role := .leader,
             votesGranted := {2, 3, 4}, commitIndex := 0,
             matchIndex := fun | 4 => 2 | _ => 0,
             nextIndex := fun _ => 2 }

private lemma server5_eq_of_fields {a b : ServerState (Fin 5) ℕ}
    (h1 : a.currentTerm = b.currentTerm) (h2 : a.votedFor = b.votedFor)
    (h3 : a.log = b.log) (h4 : a.role = b.role) (h5 : a.votesGranted = b.votesGranted)
    (h6 : a.commitIndex = b.commitIndex)
    (hm0 : a.matchIndex 0 = b.matchIndex 0) (hm1 : a.matchIndex 1 = b.matchIndex 1)
    (hm2 : a.matchIndex 2 = b.matchIndex 2) (hm3 : a.matchIndex 3 = b.matchIndex 3)
    (hm4 : a.matchIndex 4 = b.matchIndex 4)
    (hn0 : a.nextIndex 0 = b.nextIndex 0) (hn1 : a.nextIndex 1 = b.nextIndex 1)
    (hn2 : a.nextIndex 2 = b.nextIndex 2) (hn3 : a.nextIndex 3 = b.nextIndex 3)
    (hn4 : a.nextIndex 4 = b.nextIndex 4) : a = b :=
  ServerState.ext h1 h2 h3 h4 h5 h6
    (fin5_funext hm0 hm1 hm2 hm3 hm4) (fin5_funext hn0 hn1 hn2 hn3 hn4)

private lemma fig8StateC_eq : fig8StateC = fig8StateCVal := by
  apply RaftState.ext
  · decide
  · refine fin5_funext ?_ ?_ ?_ ?_ ?_ <;>
      exact server5_eq_of_fields (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private def fig8StateD1 : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateCVal fig8PhaseD1Actions
private def fig8StateD : RaftState (Fin 5) ℕ := runBuggyTrace fig8StateD1 fig8PhaseD2Actions

private lemma fig8_valid_1 : validBuggyTrace fig8State0 fig8SetupActions = true := by decide
private lemma fig8_valid_A : validBuggyTrace fig8State1 fig8PhaseAActions = true := by decide
private lemma fig8_valid_B : validBuggyTrace fig8StateA fig8PhaseBActions = true := by decide
private lemma fig8_valid_preC : validBuggyTrace fig8StateB fig8PhaseCActions = true := by decide
private lemma fig8_valid_D1 : validBuggyTrace fig8StateCVal fig8PhaseD1Actions = true := by decide
private lemma fig8_valid_D2 : validBuggyTrace fig8StateD1 fig8PhaseD2Actions = true := by decide

/-- **Figure-8 Counterexample** ([OngaroOusterhout2014], §5.4.2, Figure 8, p. 312):
in the fixed-cluster, non-recovery model, omitting the current-term commit check
(`RaftNoCurrentTermCommit`) admits a reachable execution on `Fin 5` servers
(`raftInitState ⟶* sPre ⟶ s₁ ⟶* s₂`, using `.startElection` on `.leader` to model leader
re-election without volatile crash-recovery) in which:
* at `sPre`, `S1` (`0`) leads in term `4` and has replicated term-2 entry `⟨2, 20⟩` at index `2`
  to majority `{S1, S2, S3}`, so `RaftNoCurrentTermCommit` permits `.advanceCommitIndex 0 2`
  (`sPre ⟶ s₁`, giving `AppliedAt s₁ 0 2 ⟨2, 20⟩`), whereas exact `raftLts` rejects that
  transition (`¬ raftEnabled sPre (.advanceCommitIndex 0 2)`);
* subsequently, `S5` (`4`), holding term-3 entry `⟨3, 30⟩` at index `2`, wins election in term `5`
  from `{S2, S3, S5}`, overwrites `⟨2, 20⟩` on `S2` and `S3`, and commits `⟨3, 30⟩` at index `2`
  (`AppliedAt s₂ 4 2 ⟨3, 30⟩`), violating both Leader Completeness and State Machine Safety. -/
theorem exists_raft_figure8_safety_violation :
    ∃ (sPre s₁ s₂ : RaftState (Fin 5) ℕ) (p q : Fin 5) (i : ℕ) (e₁ e₂ : LogEntry ℕ),
      RaftNoCurrentTermReachable sPre ∧
      RaftNoCurrentTermCommit.Tr sPre (.advanceCommitIndex p i) s₁ ∧
      ¬ raftEnabled sPre (.advanceCommitIndex p i) ∧
      RaftNoCurrentTermCommit.CanReach s₁ s₂ ∧
      (s₁.servers p).role = .leader ∧
      (s₁.servers p).currentTerm = 4 ∧
      (s₂.servers q).role = .leader ∧
      (s₂.servers q).currentTerm = 5 ∧
      AppliedAt s₁ p i e₁ ∧
      AppliedAt s₂ q i e₂ ∧
      e₁ ≠ e₂ ∧
      e₁.cmd ≠ e₂.cmd := by
  have hm0 : fig8State0 = raftInitState := normState_eq _
  have hm1 : RaftNoCurrentTermCommit.MTr raftInitState fig8SetupActions fig8State1 := by
    have h := mTr_of_validBuggyTrace fig8State0 fig8SetupActions fig8_valid_1
    rwa [hm0] at h
  have hmA := mTr_of_validBuggyTrace fig8State1 fig8PhaseAActions fig8_valid_A
  have hmB := mTr_of_validBuggyTrace fig8StateA fig8PhaseBActions fig8_valid_B
  have hmC := mTr_of_validBuggyTrace fig8StateB fig8PhaseCActions fig8_valid_preC
  have hmPre := LTS.MTr.comp RaftNoCurrentTermCommit hm1
    (LTS.MTr.comp RaftNoCurrentTermCommit hmA
      (LTS.MTr.comp RaftNoCurrentTermCommit hmB hmC))
  have htrC : RaftNoCurrentTermCommit.Tr fig8PreC (.advanceCommitIndex 0 2) fig8StateCVal :=
    ⟨by decide, fig8StateC_eq.symm.trans (normState_eq _)⟩
  have hnot_safe : ¬ raftEnabled fig8PreC (.advanceCommitIndex 0 2) := by
    intro ⟨_, _, _, hct, _⟩
    exact absurd (hct rfl) (by decide)
  have hmD := LTS.MTr.comp RaftNoCurrentTermCommit
    (mTr_of_validBuggyTrace fig8StateCVal fig8PhaseD1Actions fig8_valid_D1)
    (mTr_of_validBuggyTrace fig8StateD1 fig8PhaseD2Actions fig8_valid_D2)
  refine ⟨fig8PreC, fig8StateCVal, fig8StateD, 0, 4, 2, ⟨2, 20⟩, ⟨3, 30⟩,
    ⟨_, hmPre⟩, htrC, hnot_safe, ⟨_, hmD⟩, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    by decide, by decide⟩

end Cslib.Distributed.Raft
