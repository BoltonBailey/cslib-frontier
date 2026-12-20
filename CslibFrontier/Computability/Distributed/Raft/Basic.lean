/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Raft.Defs
public import CslibFrontier.Computability.Distributed.Raft.Safety
public import CslibFrontier.Computability.Distributed.Raft.Figure8Counterexample
public import CslibFrontier.Computability.Distributed.Raft.Liveness

/-!
# Ongaro–Ousterhout Raft Consensus Algorithm

Barrel module re-exporting the fixed-cluster, non-recovery Raft formalization toward
[OngaroOusterhout2014]: the ghost-free operational Raft state machine
(`CslibFrontier.Computability.Distributed.Raft.Defs`), all five safety properties
(`CslibFrontier.Computability.Distributed.Raft.Safety`), the paired Figure-8 counterexample
(`CslibFrontier.Computability.Distributed.Raft.Figure8Counterexample`), and a constructive
sole-candidate election-and-commit finite reachability witness
(`CslibFrontier.Computability.Distributed.Raft.Liveness`), while keeping the non-dropping shadow
simulation and stratified inductive invariant (`LogLemmas`, `Shadow`, `TermInvariant`,
`LogReplInvariant`, `CoreInvariant`) internal.

**Model scope and conventions (`#18797`):** Fixed-cluster, non-recovery intermediate formalization
steps toward [OngaroOusterhout2014] (Figures 2, 3, and 8; §§5.2–5.4.3; locators not verified) over
a fixed finite cluster `P` reusing strict-majority quorum intersection directly from
`CslibFrontier.Computability.Distributed.Paxos.Quorums` (`Paxos.majorityQuorums`). The asynchronous
`Cslib.LTS` allows arbitrary message reordering, duplication, packet loss (`.drop`), and stuttering
(`.stutter`), enables `.startElection` in all roles including `.leader`, and includes an explicit
`matchIdx` field in `RaftMsg.appendEntriesReply`. Universal fair-execution / timed post-GST
liveness, dynamic cluster membership changes (§6, locator not verified), log compaction /
snapshotting (§7, locator not verified), and volatile-memory crash-recovery restarts remain open
under `#18797`.

## Main definitions

* `Cslib.Distributed.Raft.LogEntry`, `Cslib.Distributed.Raft.ServerRole`,
  `Cslib.Distributed.Raft.ServerState`, `Cslib.Distributed.Raft.RaftMsg`: Raft log entries, server
  roles, operational states, and RPC messages.
* `Cslib.Distributed.Raft.LogUpToDate`, `Cslib.Distributed.Raft.LogMatchAt`,
  `Cslib.Distributed.Raft.CanAdvanceCommit`, `Cslib.Distributed.Raft.raftLts`,
  `Cslib.Distributed.Raft.RaftReachable`, `Cslib.Distributed.Raft.CommittedAt`,
  `Cslib.Distributed.Raft.AppliedAt`: Raft guards, LTS transitions, and commitment predicates.
* `Cslib.Distributed.Raft.RaftNoCurrentTermCommit`: paired counterexample variant omitting the
  current-term guard from leader commit advancement.

## Main results

* `Cslib.Distributed.Raft.raft_electionSafety`: **Election Safety** (Figure 3, §5.2, locator not
  verified).
* `Cslib.Distributed.Raft.raft_leaderAppendOnly`: **Leader Append-Only** (Figure 3, §5.3, locator
  not verified).
* `Cslib.Distributed.Raft.raft_logMatching`: **Log Matching** (Figure 3, §5.3, locator not
  verified).
* `Cslib.Distributed.Raft.raft_leaderCompleteness`: **Leader Completeness** (Figure 3, §5.4.3,
  locator not verified).
* `Cslib.Distributed.Raft.raft_stateMachineSafety`: **State Machine Safety** (Figure 3, §5.4.3,
  locator not verified).
* `Cslib.Distributed.Raft.exists_raft_figure8_safety_violation`: explicit `Fin 5` Figure-8
  counterexample showing State Machine Safety fails without the current-term commit guard (§5.4.2,
  locator not verified).
* `Cslib.Distributed.Raft.raft_sole_candidate_elects_and_commits`: constructive sole-candidate
  election-and-commit finite reachability witness across a majority quorum (§§5.2–5.3, locator not
  verified; intermediate progress witness, not universal fair-execution or timed post-GST
  liveness, which remains open under `#18797`).

## References

* [D. Ongaro and J. Ousterhout, *In Search of an Understandable Consensus Algorithm*,
  USENIX ATC 2014][OngaroOusterhout2014] (internal section/figure locators not verified against
  primary text)
-/
