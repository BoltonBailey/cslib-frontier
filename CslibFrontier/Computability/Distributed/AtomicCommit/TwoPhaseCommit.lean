/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Defs
public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Correctness

/-!
# Distributed Atomic Commitment and Fail-Stop Two-Phase Commit Step

This module specifies the distributed **Atomic Commitment** problem (`AC1` Uniform Agreement across
all deciding processes including crashed ones, `AC2` Abort Validity on any `no` vote, and `AC3`
failure-free Commit Nontriviality) and proves an intermediate **fail-stop register-state Two-Phase
Commit (`2PC`) step** toward [Gray1978], §5.8.3.3.2 (pp. 466–469), [Skeen1981], §§1–3
(pp. 134–137), and [SkeenStonebraker1983], §§II–IV (pp. 220–223), not the cited crash-recovery
log-replay endpoint (#7289).

In this fail-stop `2PC` step, a designated coordinator `coord : P` sends vote requests to all cohort
sites `r ≠ coord` in Phase 1. Each cohort casts its initial `Vote` (`yes` moving to `.uncertain`, or
`no` unilaterally deciding `.aborted`) and replies to `coord`. In Phase 2, `coord` decides
`.committed` and broadcasts `.commit` only if `votes coord = .yes` and every cohort replied `.yes`;
if `votes coord = .no`, any cohort replied `.no`, or a site crashed (timeout), `coord` decides
`.aborted` and broadcasts `.abort`. Stable undo/redo log forces ([Gray1978], §5.8.3.3.2, p. 468)
are abstracted as persistent per-site `TwoPCLocalState` registers retained across permanent
fail-stop crashes rather than crash-recovery log-replay restarts (#7289).

Within this fail-stop model we prove two complementary step families:

1. **Fail-stop safety and fault-free completion:** Across arbitrary fail-stop crashes and message
   omissions, decisions are write-once (`twoPC_decision_stable_failStop`) and every reachable
   configuration satisfies `UniformAgreement` (`twoPC_agreement_failStop`, `AC1`) and
   `AbortValidity` (`twoPC_abort_of_vote_no_failStop`, `AC2`). When no faults occur and all
   processes vote `yes`, `2PC` reaches unanimous `.commit` (`twoPC_failureFree_commit_failStop`,
   `AC3`); when any process votes `no`, a fault-free run reaches unanimous `.abort`
   (`twoPC_failureFree_abort_failStop`).
2. **Survivor uncertainty on coordinator crash (`2 ≤ Fintype.card P`):** Whenever at least two
   processes participate, there exist two reachable crash/omission configurations `sAbort` and
   `sCommit` with the same surviving operational cohort `{q}` (`q ≠ coord`, `votes q = .yes`,
   local state `.uncertain`, empty survivor inbox) such that `coord` voted `.no` and already
   decided `.abort` in `sAbort` whereas `coord` already decided `.commit` in `sCommit`
   (`twoPC_uncertain_bivalent_failStop`; on three or more sites, cohort-vote ambiguity with
   `votes coord = .yes` also arises). Consequently, no termination rule depending only on the
   surviving processes' states, votes, and inbox can safely decide for `q` without violating
   `UniformAgreement` (`twoPC_no_safe_survivor_termination_failStop`).

## Main definitions

* `Cslib.Distributed.AtomicCommit.Vote`: initial transaction vote (`yes` or `no`).
* `Cslib.Distributed.AtomicCommit.Decision`: irreversible outcome (`commit` or `abort`).
* `Cslib.Distributed.AtomicCommit.UniformAgreement`: `AC1` agreement across all deciding sites
  (operational or crashed).
* `Cslib.Distributed.AtomicCommit.AbortValidity`: `AC2` unilateral-abort validity
  (`(∃ p, votes p = .no) → ∀ q, dec q ≠ some .commit`).
* `Cslib.Distributed.AtomicCommit.AllDecided`,
  `Cslib.Distributed.AtomicCommit.OperationalDecided`: unanimous decision predicates.
* `Cslib.Distributed.AtomicCommit.TwoPCLocalState`,
  `Cslib.Distributed.AtomicCommit.TwoPCMsg`,
  `Cslib.Distributed.AtomicCommit.TwoPCState`,
  `Cslib.Distributed.AtomicCommit.TwoPCAction`: local states, network messages, global
  configurations, and transition labels of the fail-stop `2PC` step.
* `Cslib.Distributed.AtomicCommit.twoPCStep?`,
  `Cslib.Distributed.AtomicCommit.twoPCLts`,
  `Cslib.Distributed.AtomicCommit.TwoPCReachable`: operational `Cslib.LTS` semantics of the
  fail-stop `2PC` step with crashes and message omissions.
* `Cslib.Distributed.AtomicCommit.TwoPCSurvivorView`: projection of a `2PC` global state visible to
  the surviving operational sites.

## Main results

* `Cslib.Distributed.AtomicCommit.twoPC_decision_stable_failStop`: local `2PC` decisions are
  irreversible along reachable executions in the fail-stop register-state step.
* `Cslib.Distributed.AtomicCommit.twoPC_agreement_failStop`: fail-stop `2PC` step toward
  `UniformAgreement` (`AC1`) across arbitrary fail-stop crashes and message omissions.
* `Cslib.Distributed.AtomicCommit.twoPC_coord_committed_of_committed_failStop`: in any reachable
  fail-stop `2PC` state, whenever any site has decided `.commit`, the coordinator has also decided
  `.commit`.
* `Cslib.Distributed.AtomicCommit.twoPC_abort_of_vote_no_failStop`: fail-stop `2PC` step toward
  `AbortValidity` (`AC2`) in every reachable state.
* `Cslib.Distributed.AtomicCommit.twoPC_failureFree_commit_failStop`: fault-free all-`yes`
  execution of the fail-stop `2PC` model reaches `AllDecided _ .commit` (`AC3`).
* `Cslib.Distributed.AtomicCommit.twoPC_failureFree_abort_failStop`: fault-free execution of the
  fail-stop `2PC` model with at least one `no` vote reaches `AllDecided _ .abort`.
* `Cslib.Distributed.AtomicCommit.twoPC_uncertain_bivalent_failStop`: for `2 ≤ Fintype.card P`,
  exhibits reachable `sAbort` and `sCommit` with identical `TwoPCSurvivorView` on a surviving
  `.uncertain` cohort `q` (`votes q = .yes`) where `coord` has already decided `.abort` vs
  `.commit`.
* `Cslib.Distributed.AtomicCommit.twoPC_no_safe_survivor_termination_failStop`: for
  `2 ≤ Fintype.card P`, no survivor-only termination rule for the fail-stop `2PC` model preserves
  `UniformAgreement`.

## References

* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
* [D. Skeen, *Nonblocking Commit Protocols*][Skeen1981]
* [D. Skeen, M. Stonebraker, *A Formal Model of Crash Recovery in a Distributed
  System*][SkeenStonebraker1983]
-/
