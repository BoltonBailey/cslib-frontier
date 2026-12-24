/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
import CslibFrontier.Computability.Distributed.Raft.Safety

/-!
# Constructive Sole-Candidate Election and Commit Reachability for Raft

Proves a **constructive finite reachability witness** (`raft_sole_candidate_elects_and_commits`):
from any reachable Raft configuration (`RaftReachable s₀`) in which a strict-majority quorum `Q`
contains a sole candidate `L ∈ Q` whose log is at least as up-to-date as every server in `Q` and
which starts a fresh term `t` strictly above all terms in `Q`, there exists an explicit finite
`raftLts` execution reaching a state `s'` where `L` wins election, appends a new client command
`v`, replicates it across `Q`, advances `commitIndex`, and delivers commit heartbeats so that
every server in `Q` commits (`AppliedAt`) the entry `⟨t, v⟩` at index
`(s₀.servers L).log.length + 1`.

**Scope and limitations (`#18797`):** This is an intermediate fixed-cluster, non-recovery progress
witness (`∃ s', raftLts.CanReach s₀ s' ∧ ...`), **not** a universal fair-execution or timed
post-GST termination theorem. Universal fair-execution / timed post-GST liveness, dynamic cluster
membership changes (§6, pp. 314-315), log compaction/snapshots (§7, p. 315),
and volatile-memory crash-recovery restarts remain open under `#18797`. As documented in
`CslibFrontier.Computability.Distributed.Raft.Defs`, `.startElection p` is enabled in every
`ServerRole` (including `.leader`), which Phase 1 uses to advance `L`'s term from
`(s₀.servers L).currentTerm` to `t`.

## Main results

* `Cslib.Distributed.Raft.raft_sole_candidate_elects_and_commits`: constructive five-phase finite
  `raftLts` reachability witness (term-raising election start, majority vote collection, leader
  transition and client append, per-follower `nextIndex` backtrack and log replication, commit
  advance and heartbeat dissemination).

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014], Figure 2 (p. 308) and §§5.2-5.3 (pp. 309-311)
-/

public section

namespace Cslib.Distributed.Raft

open Cslib

section LogMergeHelpers

variable {V : Type*}

private lemma mergeSuffix_append_singleton_getElem? (existing pref : List (LogEntry V))
    (e : LogEntry V) (hne : ∀ x ∈ existing, x.term ≠ e.term) :
    (mergeSuffix existing (pref ++ [e]))[pref.length]? = some e := by
  induction pref generalizing existing with
  | nil =>
    cases existing with
    | nil => simp
    | cons x xs =>
      have hx : x.term ≠ e.term := hne x (List.mem_cons_self ..)
      simp [mergeSuffix, hx]
  | cons n ns ih =>
    cases existing with
    | nil => simp
    | cons x xs =>
      simp only [List.cons_append, mergeSuffix]
      split_ifs
      · simpa using ih xs (fun y hy => hne y (List.mem_cons_of_mem x hy))
      · simp

private lemma logEntry?_mergeLog_fresh_tail {logP logL : List (LogEntry V)} {prevIdx : ℕ}
    {e : LogEntry V} (hprevP : prevIdx ≤ logP.length) (hprevL : prevIdx ≤ logL.length)
    (hlt : ∀ x ∈ logP, x.term < e.term) :
    logEntry? (mergeLog logP prevIdx ((logL ++ [e]).drop prevIdx)) (logL.length + 1) = some e := by
  have hdrop : (logL ++ [e]).drop prevIdx = logL.drop prevIdx ++ [e] :=
    List.drop_append_of_le_length hprevL
  have htake_len : (logP.take prevIdx).length = prevIdx := by simp [hprevP]
  have hdrop_len : (logL.drop prevIdx).length = logL.length - prevIdx := by simp
  have hne : ∀ x ∈ logP.drop prevIdx, x.term ≠ e.term := fun x hx =>
    Nat.ne_of_lt (hlt x (List.mem_of_mem_drop hx))
  rw [logEntry?_succ, mergeLog, hdrop, List.getElem?_append_right (by omega), htake_len,
    ← hdrop_len]
  exact mergeSuffix_append_singleton_getElem? (logP.drop prevIdx) (logL.drop prevIdx) e hne

end LogMergeHelpers

section ReachabilityHelpers

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

private structure LeaderReady (s : RaftState P V) (L : P) (t : ℕ) (v : V)
    (logL : List (LogEntry V)) : Prop where
  role : (s.servers L).role = .leader
  term : (s.servers L).currentTerm = t
  log : (s.servers L).log = logL ++ [⟨t, v⟩]

private structure CandReady (s : RaftState P V) (L : P) (t ci : ℕ)
    (logL : List (LogEntry V)) : Prop where
  term : (s.servers L).currentTerm = t
  role : (s.servers L).role = .candidate
  log : (s.servers L).log = logL
  commitIndex : (s.servers L).commitIndex = ci
  rvMsg : RaftMsg.requestVote t L (lastLogIndex logL) (lastLogTerm logL) ∈ s.msgs

private lemma canReach_step {s₁ : RaftState P V} (act : RaftAction P V)
    (hen : raftEnabled s₁ act) : raftLts.CanReach s₁ (raftStep s₁ act) :=
  ⟨[act], LTS.MTr.stepL ⟨hen, rfl⟩ LTS.MTr.refl⟩

omit [Fintype P] in
private lemma raftStep_servers_ne (s : RaftState P V) (act : RaftAction P V) {q : P}
    (hq : act.target? ≠ some q) :
    (raftStep s act).servers q = s.servers q :=
  raftStepCore_servers_ne true s act hq

private lemma reach_fold_followers {L : P} {ps : List P} (hnodup : ps.Nodup) (hnotL : L ∉ ps)
    {Inv : RaftState P V → Prop} {Pre Post : P → RaftState P V → Prop}
    {Link : RaftState P V → RaftState P V → Prop}
    {s : RaftState P V} (hInv : Inv s) (hPre : ∀ p ∈ ps, Pre p s)
    (hLink_refl : ∀ s, Link s s)
    (hLink_trans : ∀ {s₁ s₂ s₃}, Link s₁ s₂ → Link s₂ s₃ → Link s₁ s₃)
    (hstep : ∀ p s, p ≠ L → Inv s → Pre p s →
      ∃ s₁, raftLts.CanReach s s₁ ∧ Inv s₁ ∧ Post p s₁ ∧ Link s s₁ ∧
        (∀ q, q ≠ L → q ≠ p → s₁.servers q = s.servers q) ∧
        (∀ q, q ≠ L → q ≠ p → Pre q s → Pre q s₁) ∧
        (∀ q, q ≠ L → q ≠ p → Post q s → Post q s₁)) :
    ∃ s', raftLts.CanReach s s' ∧ Inv s' ∧ Link s s' ∧
      (∀ q, q ≠ L → q ∉ ps → s'.servers q = s.servers q) ∧
      (∀ r, r ≠ L → r ∉ ps → Post r s → Post r s') ∧
      (∀ p ∈ ps, Post p s') := by
  induction ps generalizing s with
  | nil =>
    exact ⟨s, LTS.CanReach.refl _ s, hInv, hLink_refl s, fun _ _ _ => rfl,
      fun _ _ _ h => h, by simp⟩
  | cons p rest ih =>
    obtain ⟨hp_rest, hnd_rest⟩ := List.nodup_cons.mp hnodup
    have hpL : p ≠ L := fun h => hnotL (h ▸ List.mem_cons_self ..)
    have hnotL' : L ∉ rest := fun h => hnotL (List.mem_cons_of_mem p h)
    obtain ⟨s₁, hr₁, hInv₁, hPost_p₁, hLink₁, hoth₁, hPre₁, hPost₁⟩ :=
      hstep p s hpL hInv (hPre p (List.mem_cons_self ..))
    obtain ⟨s', hr', hInv', hLink', hoth', hPost_pres', hPost'⟩ :=
      ih hnd_rest hnotL' hInv₁ fun q hq =>
        hPre₁ q (fun h => hnotL' (h ▸ hq)) (fun h => hp_rest (h ▸ hq))
          (hPre q (List.mem_cons_of_mem p hq))
    refine ⟨s', raftCanReach_trans hr₁ hr', hInv', hLink_trans hLink₁ hLink',
      fun q hqL hq => (hoth' q hqL fun h => hq (List.mem_cons_of_mem p h)).trans
        (hoth₁ q hqL fun h => hq (h ▸ List.mem_cons_self ..)),
      fun r hrL hr hPost_r => hPost_pres' r hrL (fun h => hr (List.mem_cons_of_mem p h))
        (hPost₁ r hrL (fun h => hr (h ▸ List.mem_cons_self ..)) hPost_r),
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqr
    · exact hPost_pres' q hpL hp_rest hPost_p₁
    · exact hPost' q hqr

private lemma send_recv_appendEntries_reach {s : RaftState P V} {L p : P} {t : ℕ}
    (hpL : p ≠ L) (hL_r : (s.servers L).role = .leader)
    (hL_ct : (s.servers L).currentTerm = t) :
    let pi := min ((s.servers L).nextIndex p - 1) (s.servers L).log.length
    let pt := logTerm (s.servers L).log pi
    let es := (s.servers L).log.drop pi
    let lc := (s.servers L).commitIndex
    ∃ s₂, raftLts.CanReach s s₂ ∧
      (∀ q, q ≠ p → s₂.servers q = s.servers q) ∧
      s₂.servers p = ((s.servers p).recvAppendEntriesStep p t L pi pt es lc).1 ∧
      ((s.servers p).recvAppendEntriesStep p t L pi pt es lc).2 ∈ s₂.msgs := by
  intro pi pt es lc
  let count := (s.servers L).log.length
  let s₂ := raftStep (raftStep s (.sendAppendEntries L p count))
    (.recvAppendEntries p t L pi pt es lc)
  have hae : RaftMsg.appendEntries t L p pi pt es lc ∈
      (raftStep s (.sendAppendEntries L p count)).msgs := by
    have htake : ((s.servers L).log.drop pi).take count = es :=
      List.take_of_length_le (by simp [count])
    simp [raftStep, raftStepCore, ServerState.makeAppendEntries, hL_ct, pi, pt, lc, htake]
  refine ⟨s₂, raftCanReach_trans (canReach_step (.sendAppendEntries L p count) ⟨hL_r, hpL.symm⟩)
      (canReach_step (.recvAppendEntries p t L pi pt es lc) ⟨hpL, hae⟩),
    fun q hq => raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm]),
    by simp [s₂, raftStep, raftStepCore],
    by simp [s₂, raftStep, raftStepCore]⟩

private lemma raft_startElections_reach (s : RaftState P V) (L : P) (n : ℕ) :
    ∃ s₁, raftLts.CanReach s s₁ ∧
      (∀ q, q ≠ L → s₁.servers q = s.servers q) ∧
      (s₁.servers L).currentTerm = (s.servers L).currentTerm + (n + 1) ∧
      (s₁.servers L).role = .candidate ∧
      (s₁.servers L).log = (s.servers L).log ∧
      (s₁.servers L).commitIndex = (s.servers L).commitIndex ∧
      (s₁.servers L).votesGranted = {L} ∧
      RaftMsg.requestVote ((s.servers L).currentTerm + (n + 1)) L
        (lastLogIndex (s.servers L).log) (lastLogTerm (s.servers L).log) ∈ s₁.msgs := by
  induction n with
  | zero =>
    refine ⟨raftStep s (.startElection L), canReach_step (.startElection L) trivial,
      fun q hq => raftStep_servers_ne s _ (by simp [RaftAction.target?, hq.symm]),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [raftStep, raftStepCore, ServerState.startElectionStep]
  | succ k ih =>
    obtain ⟨s', hreach, hother, hterm, _, hlog, hci, _, _⟩ := ih
    have hsucc : (s'.servers L).currentTerm + 1 = (s.servers L).currentTerm + (k + 1 + 1) := by
      omega
    refine ⟨raftStep s' (.startElection L),
      raftCanReach_trans hreach (canReach_step (.startElection L) trivial),
      fun q hq => (raftStep_servers_ne s' _ (by simp [RaftAction.target?, hq.symm])).trans
        (hother q hq), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [raftStep, raftStepCore, ServerState.startElectionStep, hsucc, hlog, hci]

private lemma collectVote_step (L : P) (t ci : ℕ) (logL : List (LogEntry V))
    {p : P} {s : RaftState P V} (hpL : p ≠ L)
    (hInv : CandReady s L t ci logL)
    (hPre : (s.servers p).currentTerm < t ∧
      LogUpToDate (lastLogTerm logL) (lastLogIndex logL)
        (lastLogTerm (s.servers p).log) (lastLogIndex (s.servers p).log) ∧
      ∀ x ∈ (s.servers p).log, x.term < t) :
    ∃ s₂, raftLts.CanReach s s₂ ∧
      CandReady s₂ L t ci logL ∧
      ((s₂.servers p).currentTerm = t ∧ (∀ x ∈ (s₂.servers p).log, x.term < t) ∧
        p ∈ (s₂.servers L).votesGranted) ∧
      (s.servers L).votesGranted ⊆ (s₂.servers L).votesGranted ∧
      (∀ q, q ≠ L → q ≠ p → s₂.servers q = s.servers q) := by
  obtain ⟨hp_lt, hp_utd, hp_log_lt⟩ := hPre
  let act₁ : RaftAction P V := .recvRequestVote p t L (lastLogIndex logL) (lastLogTerm logL)
  let s₁ := raftStep s act₁
  let s₂ := raftStep s₁ (.recvRequestVoteReply L t p true)
  have hs₁_ne : ∀ q, q ≠ p → s₁.servers q = s.servers q := fun q hq =>
    raftStep_servers_ne s act₁ (by simp [act₁, RaftAction.target?, hq.symm])
  have hs₂_ne : ∀ q, q ≠ L → s₂.servers q = s₁.servers q := fun q hq =>
    raftStep_servers_ne s₁ _ (by simp [RaftAction.target?, hq.symm])
  have hs₁_p : s₁.servers p = { s.servers p with
      currentTerm := t, role := .follower, votedFor := some L, votesGranted := ∅ } := by
    simp [s₁, act₁, raftStep, raftStepCore, ServerState.recvRequestVoteStep, hp_lt, hp_utd]
  have hs₂_L : s₂.servers L =
      { s.servers L with votesGranted := insert p (s.servers L).votesGranted } := by
    simp [s₂, raftStep, raftStepCore, hs₁_ne L hpL.symm, ServerState.recvRequestVoteReplyStep,
      hInv.term, hInv.role]
  have hreply : RaftMsg.requestVoteReply t p L true ∈ s₁.msgs := by
    simp [s₁, act₁, raftStep, raftStepCore, ServerState.recvRequestVoteStep, hp_lt, hp_utd]
  refine ⟨s₂, raftCanReach_trans (canReach_step act₁ hInv.rvMsg)
      (canReach_step (.recvRequestVoteReply L t p true) hreply),
    ⟨hs₂_L ▸ hInv.term, hs₂_L ▸ hInv.role, hs₂_L ▸ hInv.log, hs₂_L ▸ hInv.commitIndex,
      Finset.mem_insert_of_mem hInv.rvMsg⟩,
    ⟨by rw [hs₂_ne p hpL, hs₁_p], by simpa [hs₂_ne p hpL, hs₁_p] using hp_log_lt,
      by simp [hs₂_L]⟩,
    by rw [hs₂_L]; exact Finset.subset_insert p _,
    fun q hqL hqp => (hs₂_ne q hqL).trans (hs₁_ne q hqp)⟩

private lemma raft_backtrack_nextIndex_reach (L p : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (hpL : p ≠ L) (n : ℕ) :
    ∀ s : RaftState P V,
      LeaderReady s L t v logL →
      (s.servers p).currentTerm = t →
      (s.servers L).nextIndex p - 1 = n →
      n ≤ (s.servers L).log.length →
      ∃ s', raftLts.CanReach s s' ∧
        LeaderReady s' L t v logL ∧
        (∀ q, q ≠ L → q ≠ p → s'.servers q = s.servers q) ∧
        (s'.servers p).currentTerm = t ∧
        (s'.servers p).log = (s.servers p).log ∧
        (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
        (s'.servers L).matchIndex = (s.servers L).matchIndex ∧
        (∀ q, q ≠ p → (s'.servers L).nextIndex q = (s.servers L).nextIndex q) ∧
        (s'.servers L).nextIndex p - 1 ≤ n ∧
        LogMatchAt (s'.servers p).log ((s'.servers L).nextIndex p - 1)
          (logTerm (s'.servers L).log ((s'.servers L).nextIndex p - 1)) := by
  induction n with
  | zero =>
    intro s hL hp_ct hni _
    exact ⟨s, LTS.CanReach.refl _ s, hL, fun _ _ _ => rfl, hp_ct, rfl, rfl, rfl,
      fun _ _ => rfl, by omega, by simp [hni]⟩
  | succ k ih =>
    intro s hL hp_ct hni hle
    by_cases hmat : LogMatchAt (s.servers p).log ((s.servers L).nextIndex p - 1)
        (logTerm (s.servers L).log ((s.servers L).nextIndex p - 1))
    · exact ⟨s, LTS.CanReach.refl _ s, hL, fun _ _ _ => rfl, hp_ct, rfl, rfl, rfl,
        fun _ _ => rfl, by omega, hmat⟩
    · have hmin : min ((s.servers L).nextIndex p - 1) (s.servers L).log.length = k + 1 := by omega
      have hmat' : ¬ LogMatchAt (s.servers p).log (k + 1) (logTerm (s.servers L).log (k + 1)) := by
        rwa [← hni]
      obtain ⟨s₂, hr₂, hs₂_ne, hs₂_p, hrep⟩ := send_recv_appendEntries_reach hpL hL.role hL.term
      simp only [hmin, ServerState.recvAppendEntriesStep, hp_ct, lt_self_iff_false, ↓reduceIte,
        hmat'] at hs₂_p hrep
      let s₃ := raftStep s₂ (.recvAppendEntriesReply L t p false 0)
      have hs₃_L : s₃.servers L = { s.servers L with
          nextIndex := fun q =>
            if q = p then max 1 ((s.servers L).nextIndex p - 1)
            else (s.servers L).nextIndex q } := by
        simp [s₃, raftStep, raftStepCore, hs₂_ne L hpL.symm, ServerState.recvAppendEntriesReplyStep,
          hL.term, hL.role]
      have hs₃_ne : ∀ q, q ≠ L → s₃.servers q = s₂.servers q := fun q hq =>
        raftStep_servers_ne s₂ _ (by simp [RaftAction.target?, hq.symm])
      have hni₃ : (s₃.servers L).nextIndex p - 1 = k := by
        simp [hs₃_L]
        omega
      have hle₃ : k ≤ (s₃.servers L).log.length := by
        simp [hs₃_L]
        omega
      obtain ⟨s', hr', hL', hoth', hp_ct', hp_log', hL_ci', hL_mi', hL_ni_ne', hni_le',
          hmat_end⟩ :=
        ih s₃ ⟨hs₃_L ▸ hL.role, hs₃_L ▸ hL.term, hs₃_L ▸ hL.log⟩
          (by rw [hs₃_ne p hpL, hs₂_p]) hni₃ hle₃
      refine ⟨s', raftCanReach_trans (raftCanReach_trans hr₂
          (canReach_step (.recvAppendEntriesReply L t p false 0) hrep)) hr', hL',
        fun q hqL hqp => by rw [hoth' q hqL hqp, hs₃_ne q hqL, hs₂_ne q hqp],
        hp_ct', by simpa [hs₃_ne p hpL, hs₂_p] using hp_log',
        by simpa [hs₃_L] using hL_ci', by simpa [hs₃_L] using hL_mi',
        fun q hqp => by simp [hL_ni_ne' q hqp, hs₃_L, hqp], by omega, hmat_end⟩

private lemma raft_replicate_follower_reach (L p : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (hpL : p ≠ L) (s : RaftState P V) (hL : LeaderReady s L t v logL)
    (hPre : (s.servers p).currentTerm = t ∧ (∀ x ∈ (s.servers p).log, x.term < t) ∧
      (s.servers L).nextIndex p - 1 ≤ logL.length) :
    ∃ s', raftLts.CanReach s s' ∧
      LeaderReady s' L t v logL ∧
      (∀ q, q ≠ L → q ≠ p → s'.servers q = s.servers q) ∧
      ((s'.servers p).currentTerm = t ∧
        logEntry? (s'.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
        logL.length + 1 ≤ (s'.servers L).matchIndex p ∧
        logL.length + 2 ≤ (s'.servers L).nextIndex p) ∧
      (s'.servers L).commitIndex = (s.servers L).commitIndex ∧
      (∀ q, q ≠ p → (s'.servers L).matchIndex q = (s.servers L).matchIndex q ∧
        (s'.servers L).nextIndex q = (s.servers L).nextIndex q) := by
  obtain ⟨hp_ct, hp_lt, hni_le⟩ := hPre
  obtain ⟨s₁, hr₁, hL₁, hoth₁, hp_ct₁, hp_log₁, hL_ci₁, hL_mi₁, hL_ni_ne₁, hni_le₁, hmat₁⟩ :=
    raft_backtrack_nextIndex_reach L p t v logL hpL ((s.servers L).nextIndex p - 1) s hL hp_ct rfl
      (by simp [hL.log]; omega)
  set pi := (s₁.servers L).nextIndex p - 1
  have hpi_le : pi ≤ logL.length := le_trans hni_le₁ hni_le
  have hmin : min pi (s₁.servers L).log.length = pi :=
    Nat.min_eq_left (by simp [hL₁.log]; omega)
  have hmatch_eq : pi + ((s₁.servers L).log.drop pi).length = logL.length + 1 := by
    simp [hL₁.log]
    omega
  obtain ⟨s₃, hr₂₃, hs₃_ne, hs₃_p, hrep⟩ := send_recv_appendEntries_reach hpL hL₁.role hL₁.term
  simp only [show min ((s₁.servers L).nextIndex p - 1) (s₁.servers L).log.length = pi from hmin,
    ServerState.recvAppendEntriesStep, hp_ct₁, lt_self_iff_false, ↓reduceIte,
    hmat₁, hmatch_eq] at hs₃_p hrep
  let s₄ := raftStep s₃ (.recvAppendEntriesReply L t p true (logL.length + 1))
  have hs₄_L : s₄.servers L = { s₁.servers L with
      matchIndex := fun q =>
        if q = p then max ((s₁.servers L).matchIndex p) (logL.length + 1)
        else (s₁.servers L).matchIndex q
      nextIndex := fun q =>
        if q = p then max ((s₁.servers L).nextIndex p) (logL.length + 2)
        else (s₁.servers L).nextIndex q } := by
    simp [s₄, raftStep, raftStepCore, hs₃_ne L hpL.symm, ServerState.recvAppendEntriesReplyStep,
      hL₁.term, hL₁.role]
  have hs₄_ne : ∀ q, q ≠ L → s₄.servers q = s₃.servers q := fun q hq =>
    raftStep_servers_ne s₃ _ (by simp [RaftAction.target?, hq.symm])
  refine ⟨s₄, raftCanReach_trans hr₁ (raftCanReach_trans hr₂₃
      (canReach_step (.recvAppendEntriesReply L t p true (logL.length + 1)) hrep)),
    ⟨hs₄_L ▸ hL₁.role, hs₄_L ▸ hL₁.term, hs₄_L ▸ hL₁.log⟩,
    fun q hqL hqp => by rw [hs₄_ne q hqL, hs₃_ne q hqp, hoth₁ q hqL hqp],
    ⟨by rw [hs₄_ne p hpL, hs₃_p], ?_, by simp [hs₄_L], by simp [hs₄_L]⟩,
    by rw [hs₄_L, hL_ci₁], fun q hqp => by simp [hs₄_L, hqp, hL_mi₁, hL_ni_ne₁ q hqp]⟩
  rw [hs₄_ne p hpL, hs₃_p]
  simpa [hL₁.log] using logEntry?_mergeLog_fresh_tail hmat₁.1 hpi_le
    (fun x hx => hp_lt x (hp_log₁ ▸ hx))

private lemma broadcastCommit_step (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    {p : P} {s : RaftState P V} (hpL : p ≠ L)
    (hL : LeaderReady s L t v logL) (hL_ci : (s.servers L).commitIndex = logL.length + 1)
    (hPre : (s.servers p).currentTerm = t ∧
      logEntry? (s.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
      logL.length + 2 ≤ (s.servers L).nextIndex p) :
    ∃ s₂, raftLts.CanReach s s₂ ∧
      s₂.servers L = s.servers L ∧
      (∀ q, q ≠ p → s₂.servers q = s.servers q) ∧
      AppliedAt s₂ p (logL.length + 1) ⟨t, v⟩ := by
  obtain ⟨hp_ct, hp_ent, hni_p⟩ := hPre
  set idx := logL.length + 1
  have hlen_L : (s.servers L).log.length = idx := by simp [idx, hL.log]
  have hmin : min ((s.servers L).nextIndex p - 1) (s.servers L).log.length = idx := by
    rw [hlen_L]
    omega
  have hterm_L : logTerm (s.servers L).log idx = t := by
    rw [hL.log, logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last logL ⟨t, v⟩)]
  have hdrop_L : (s.servers L).log.drop idx = [] := List.drop_eq_nil_of_le (by omega)
  have hmat : LogMatchAt (s.servers p).log idx t :=
    ⟨logEntry?_some_le hp_ent, logTerm_eq_of_logEntry?_some hp_ent⟩
  obtain ⟨s₂, hr₂, hs₂_ne, hs₂_p, _⟩ := send_recv_appendEntries_reach hpL hL.role hL.term
  simp only [hmin, hterm_L, hdrop_L, hL_ci, ServerState.recvAppendEntriesStep, hp_ct,
    lt_self_iff_false, ↓reduceIte, hmat, mergeLog_nil, List.length_nil, Nat.add_zero] at hs₂_p
  exact ⟨s₂, hr₂, hs₂_ne L hpL.symm, hs₂_ne, ⟨by omega, by simp [hs₂_p], by simpa [hs₂_p]⟩⟩

private lemma phase3_becomeLeader_append (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (Q : Finset P) (hQ : Fintype.card P < 2 * Q.card)
    (s₂ : RaftState P V) (hrole₂ : (s₂.servers L).role = .candidate)
    (hct₂ : (s₂.servers L).currentTerm = t) (hlog₂ : (s₂.servers L).log = logL)
    (hsub : Q ⊆ (s₂.servers L).votesGranted) :
    let s₄ := raftStep (raftStep s₂ (.becomeLeader L)) (.clientRequest L v)
    raftLts.CanReach s₂ s₄ ∧
      LeaderReady s₄ L t v logL ∧
      (∀ q, q ≠ L → s₄.servers q = s₂.servers q) ∧
      (s₄.servers L).commitIndex = (s₂.servers L).commitIndex ∧
      (s₄.servers L).matchIndex L = logL.length + 1 ∧
      (∀ p, (s₄.servers L).nextIndex p - 1 ≤ logL.length) := by
  have hvg_maj : Fintype.card P < 2 * (s₂.servers L).votesGranted.card := by
    have := Finset.card_le_card hsub
    omega
  refine ⟨raftCanReach_trans (canReach_step (.becomeLeader L) ⟨hrole₂, hvg_maj⟩)
      (canReach_step (.clientRequest L v) (by
        simp [raftEnabled, raftEnabledCore, raftStep, raftStepCore, ServerState.becomeLeaderStep])),
    ⟨?_, ?_, ?_⟩,
    fun q hq => by
      rw [raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm]),
        raftStep_servers_ne _ _ (by simp [RaftAction.target?, hq.symm])],
    ?_, ?_, fun _ => ?_⟩
  all_goals simp [raftStep, raftStepCore, ServerState.clientRequestStep,
    ServerState.becomeLeaderStep, hct₂, hlog₂]

private lemma phase5_advanceCommit (L : P) (t : ℕ) (v : V) (logL : List (LogEntry V))
    (Q : Finset P) (hQ : Fintype.card P < 2 * Q.card) (s₅ : RaftState P V)
    (hL : LeaderReady s₅ L t v logL)
    (hL_ci : (s₅.servers L).commitIndex ≤ logL.length)
    (hmatch : ∀ q ∈ Q, logL.length + 1 ≤ (s₅.servers L).matchIndex q) :
    let s₆ := raftStep s₅ (.advanceCommitIndex L (logL.length + 1))
    raftLts.CanReach s₅ s₆ ∧
      LeaderReady s₆ L t v logL ∧
      (∀ q, q ≠ L → s₆.servers q = s₅.servers q) ∧
      (s₆.servers L).commitIndex = logL.length + 1 ∧
      (s₆.servers L).nextIndex = (s₅.servers L).nextIndex := by
  have hadv : CanAdvanceCommit (s₅.servers L) (logL.length + 1) := by
    refine ⟨hL.role, by omega, by simp [hL.log], fun _ => ?_, ?_⟩
    · rw [hL.log, hL.term,
        logTerm_eq_of_logEntry?_some (logEntry?_append_singleton_last logL ⟨t, v⟩)]
    · have hsub : Q ⊆ Finset.univ.filter
          fun q => logL.length + 1 ≤ (s₅.servers L).matchIndex q :=
        fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, hmatch q hq⟩
      have := Finset.card_le_card hsub
      omega
  refine ⟨canReach_step (.advanceCommitIndex L (logL.length + 1)) hadv, ⟨?_, ?_, ?_⟩,
    fun q hq => raftStep_servers_ne s₅ _ (by simp [RaftAction.target?, hq.symm]), ?_, ?_⟩
  all_goals simp [raftStep, raftStepCore, hL.role, hL.term, hL.log]

private lemma logEntry_term_lt_of_reachable {s₀ : RaftState P V} (hr₀ : RaftReachable s₀)
    {p : P} {t : ℕ} (ht : (s₀.servers p).currentTerm < t) {x : LogEntry V}
    (hx : x ∈ (s₀.servers p).log) : x.term < t := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hx
  exact lt_of_le_of_lt (raft_logEntry_term_le_currentTerm hr₀ p
    (by rw [logEntry?_succ, List.getElem?_eq_getElem hk, hget])) ht

private lemma raft_collectVotes_reach {L : P} {t ci : ℕ} {logL : List (LogEntry V)}
    {ps : List P} (hnodup : ps.Nodup) (hnotL : L ∉ ps) {s : RaftState P V}
    (hInv : CandReady s L t ci logL)
    (hPre : ∀ p ∈ ps, (s.servers p).currentTerm < t ∧
      LogUpToDate (lastLogTerm logL) (lastLogIndex logL)
        (lastLogTerm (s.servers p).log) (lastLogIndex (s.servers p).log) ∧
      ∀ x ∈ (s.servers p).log, x.term < t) :
    ∃ s', raftLts.CanReach s s' ∧ CandReady s' L t ci logL ∧
      (s.servers L).votesGranted ⊆ (s'.servers L).votesGranted ∧
      ∀ p ∈ ps, (s'.servers p).currentTerm = t ∧
        (∀ x ∈ (s'.servers p).log, x.term < t) ∧ p ∈ (s'.servers L).votesGranted := by
  obtain ⟨s', hr, hI, hLk, _, _, hPo⟩ := reach_fold_followers (L := L) hnodup hnotL hInv hPre
    (Link := fun a b => (a.servers L).votesGranted ⊆ (b.servers L).votesGranted)
    (fun _ => Finset.Subset.rfl) (fun h₁ h₂ => h₁.trans h₂)
    (fun p s hpL hI hP => by
      obtain ⟨s₂, hr, hI', hPo, hLk, hne⟩ := collectVote_step L t ci logL hpL hI hP
      exact ⟨s₂, hr, hI', hPo, hLk, hne, fun q hqL hqp h => hne q hqL hqp ▸ h,
        fun q hqL hqp ⟨h1, h2, h3⟩ => ⟨hne q hqL hqp ▸ h1, hne q hqL hqp ▸ h2, hLk h3⟩⟩)
  exact ⟨s', hr, hI, hLk, hPo⟩

private lemma raft_replicate_quorum_reach {L : P} {t ci : ℕ} {v : V} {logL : List (LogEntry V)}
    {ps : List P} (hnodup : ps.Nodup) (hnotL : L ∉ ps) {s : RaftState P V}
    (hInv : LeaderReady s L t v logL ∧ (s.servers L).commitIndex = ci)
    (hPre : ∀ p ∈ ps, (s.servers p).currentTerm = t ∧
      (∀ x ∈ (s.servers p).log, x.term < t) ∧ (s.servers L).nextIndex p - 1 ≤ logL.length) :
    ∃ s', raftLts.CanReach s s' ∧
      (LeaderReady s' L t v logL ∧ (s'.servers L).commitIndex = ci) ∧
      (s'.servers L).matchIndex L = (s.servers L).matchIndex L ∧
      ∀ p ∈ ps, (s'.servers p).currentTerm = t ∧
        logEntry? (s'.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
        logL.length + 1 ≤ (s'.servers L).matchIndex p ∧
        logL.length + 2 ≤ (s'.servers L).nextIndex p := by
  obtain ⟨s', hr, hI, hLk, _, _, hPo⟩ := reach_fold_followers (L := L) hnodup hnotL
    (Inv := fun s => LeaderReady s L t v logL ∧ (s.servers L).commitIndex = ci) hInv hPre
    (Link := fun a b => (b.servers L).matchIndex L = (a.servers L).matchIndex L)
    (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    (fun p s hpL ⟨hL, hci⟩ hP => by
      obtain ⟨s', hr, hL', hne, hPo, hci', hLne⟩ :=
        raft_replicate_follower_reach L p t v logL hpL s hL hP
      refine ⟨s', hr, ⟨hL', hci'.trans hci⟩, hPo, (hLne L hpL.symm).1, hne,
        fun q hqL hqp h => ?_, fun q hqL hqp h => ?_⟩
      · obtain ⟨a, b, c⟩ := h
        exact ⟨hne q hqL hqp ▸ a, hne q hqL hqp ▸ b, (hLne q hqp).2 ▸ c⟩
      · obtain ⟨a, b, c, d⟩ := h
        exact ⟨hne q hqL hqp ▸ a, hne q hqL hqp ▸ b, (hLne q hqp).1 ▸ c, (hLne q hqp).2 ▸ d⟩)
  exact ⟨s', hr, hI, hLk, hPo⟩

private lemma raft_broadcastCommit_reach {L : P} {t : ℕ} {v : V} {logL : List (LogEntry V)}
    {ps : List P} (hnodup : ps.Nodup) (hnotL : L ∉ ps) {s₀ : RaftState P V}
    (hL : LeaderReady s₀ L t v logL) (hL_ci : (s₀.servers L).commitIndex = logL.length + 1)
    (hPre : ∀ p ∈ ps, (s₀.servers p).currentTerm = t ∧
      logEntry? (s₀.servers p).log (logL.length + 1) = some ⟨t, v⟩ ∧
      logL.length + 2 ≤ (s₀.servers L).nextIndex p) :
    ∃ s', raftLts.CanReach s₀ s' ∧ s'.servers L = s₀.servers L ∧
      ∀ p ∈ ps, AppliedAt s' p (logL.length + 1) ⟨t, v⟩ := by
  obtain ⟨s', hr, hI, _, _, _, hPo⟩ := reach_fold_followers (L := L) hnodup hnotL
    (Inv := fun s => s.servers L = s₀.servers L) rfl hPre
    (Link := fun a b => b.servers L = a.servers L) (fun _ => rfl) (fun h₁ h₂ => h₂.trans h₁)
    (fun p s hpL hLs hP => by
      obtain ⟨s₂, hr, hLs', hne, hApp⟩ :=
        broadcastCommit_step L t v logL hpL ⟨hLs ▸ hL.role, hLs ▸ hL.term, hLs ▸ hL.log⟩
          (hLs ▸ hL_ci) hP
      exact ⟨s₂, hr, hLs'.trans hLs, hApp, hLs', fun q _ hqp => hne q hqp,
        fun q _ hqp ⟨a, b, c⟩ => ⟨hne q hqp ▸ a, hne q hqp ▸ b, hLs' ▸ c⟩,
        fun q _ hqp ⟨h1, h2, h3⟩ => ⟨h1, hne q hqp ▸ h2, hne q hqp ▸ h3⟩⟩)
  exact ⟨s', hr, hI, hPo⟩

end ReachabilityHelpers

/-- **Constructive Sole-Candidate Election and Commit Reachability Witness**
([OngaroOusterhout2014], Figure 2, p. 308; §§5.2-5.3, pp. 309-311): from any reachable Raft state
`s₀` in the fixed-cluster, non-recovery model where a strict-majority quorum `Q` has a sole
candidate `L ∈ Q` whose log is at least as up-to-date as every server in `Q` and which starts a
fresh term `t` strictly above every server's term in `Q`, there exists an explicit finite `raftLts`
execution reaching a state `s'` in which `L` is leader in term `t`, has appended `⟨t, v⟩` at index
`(s₀.servers L).log.length + 1`, and every server in `Q` has committed (`AppliedAt`) that entry.

Note: this proves constructive existential finite reachability, not universal fair-execution or
timed post-GST liveness (which remains open under `#18797`). -/
theorem raft_sole_candidate_elects_and_commits {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V]
    {s₀ : RaftState P V} (hr₀ : RaftReachable s₀)
    {Q : Finset P} (hQ : Fintype.card P < 2 * Q.card)
    {L : P} (hLQ : L ∈ Q)
    {t : ℕ} (ht : ∀ p ∈ Q, (s₀.servers p).currentTerm < t)
    (hutd : ∀ p ∈ Q, LogUpToDate (lastLogTerm (s₀.servers L).log) (lastLogIndex (s₀.servers L).log)
      (lastLogTerm (s₀.servers p).log) (lastLogIndex (s₀.servers p).log))
    (v : V) :
    ∃ s' : RaftState P V,
      raftLts.CanReach s₀ s' ∧
      (s'.servers L).role = .leader ∧
      (s'.servers L).currentTerm = t ∧
      ∀ p ∈ Q, AppliedAt s' p ((s₀.servers L).log.length + 1) ⟨t, v⟩ := by
  set logL := (s₀.servers L).log
  set ps := (Q.erase L).toList
  have hnd : ps.Nodup := Finset.nodup_toList _
  have hnotL : L ∉ ps := by simp [ps]
  have hL_lt := ht L hLQ
  obtain ⟨s₁, hr₁, hoth₁, hct₁, hrole₁, hlog₁, hci₁, hvg₁, hrv₁⟩ :=
    raft_startElections_reach s₀ L (t - (s₀.servers L).currentTerm - 1)
  have hct₁' : (s₁.servers L).currentTerm = t := by omega
  obtain ⟨s₂, hr₂, hC₂, hvg_sub₂, hps₂⟩ :=
    raft_collectVotes_reach hnd hnotL
      ⟨hct₁', hrole₁, hlog₁, hci₁, by simpa [hct₁.symm.trans hct₁'] using hrv₁⟩ fun p hp => by
      obtain ⟨hpL, hpQ⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hp)
      rw [hoth₁ p hpL]
      exact ⟨ht p hpQ, hutd p hpQ, fun x hx => logEntry_term_lt_of_reachable hr₀ (ht p hpQ) hx⟩
  set s₄ := raftStep (raftStep s₂ (.becomeLeader L)) (.clientRequest L v)
  obtain ⟨hr₃₄, hL₄, hs₄_ne, hs₄_ci, hs₄_mi, hs₄_ni⟩ :=
    phase3_becomeLeader_append L t v logL Q hQ s₂ hC₂.role hC₂.term hC₂.log fun p hp => by
      by_cases hpL : p = L
      · subst hpL
        exact hvg_sub₂ (hvg₁ ▸ Finset.mem_singleton_self _)
      · exact (hps₂ p (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hpL, hp⟩))).2.2
  obtain ⟨s₅, hr₅, ⟨hL₅, hL_ci₅⟩, hmiL₅, hps₅⟩ :=
    raft_replicate_quorum_reach hnd hnotL ⟨hL₄, hs₄_ci.trans hC₂.commitIndex⟩ fun p hp => by
      have hpL := (Finset.mem_erase.mp (Finset.mem_toList.mp hp)).1
      exact ⟨hs₄_ne p hpL ▸ (hps₂ p hp).1, hs₄_ne p hpL ▸ (hps₂ p hp).2.1, hs₄_ni p⟩
  set s₆ := raftStep s₅ (.advanceCommitIndex L (logL.length + 1))
  obtain ⟨hr₅₆, hL₆, hs₆_ne, hs₆_ci, hs₆_ni⟩ :=
    phase5_advanceCommit L t v logL Q hQ s₅ hL₅
      (hL_ci₅ ▸ raft_commitIndex_le_log_length hr₀ L) fun q hq => by
      by_cases hqL : q = L
      · rw [hqL, hmiL₅, hs₄_mi]
      · exact (hps₅ q (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hqL, hq⟩))).2.2.1
  obtain ⟨s₇, hr₇, hL₇, hps₇⟩ :=
    raft_broadcastCommit_reach hnd hnotL hL₆ hs₆_ci fun p hp => by
      obtain ⟨h1, h2, _, h4⟩ := hps₅ p hp
      have hpL := (Finset.mem_erase.mp (Finset.mem_toList.mp hp)).1
      exact ⟨hs₆_ne p hpL ▸ h1, hs₆_ne p hpL ▸ h2, hs₆_ni ▸ h4⟩
  refine ⟨s₇, raftCanReach_trans hr₁ (raftCanReach_trans hr₂ (raftCanReach_trans hr₃₄
    (raftCanReach_trans hr₅ (raftCanReach_trans hr₅₆ hr₇)))),
    hL₇ ▸ hL₆.role, hL₇ ▸ hL₆.term, fun p hp => ?_⟩
  by_cases hpL : p = L
  · subst hpL
    exact ⟨by omega, by rw [hL₇, hs₆_ci], by simp [hL₇, hL₆.log]⟩
  · exact hps₇ p (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hpL, hp⟩))

end Cslib.Distributed.Raft
