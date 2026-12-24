/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Transactions.History
public import CslibFrontier.Computability.Distributed.Transactions.AdyaDSG
public import CslibFrontier.Computability.Distributed.Transactions.Anomalies
public import CslibFrontier.Computability.Distributed.Transactions.Protocols

/-!
# Distributed Transactions, Adya Isolation Hierarchy, Dangerous-Structure Corollary, and 2PC + S2PL

This barrel module re-exports the intermediate transactional isolation and concurrency-control
formalization under `Cslib.Distributed.Transactions` ([Adya1999], Ch. 3-4: §3.1.2 pp. 35-36,
§3.1.4 pp. 40-43, §3.2 pp. 46-53, §4.1 p. 69, §4.3.1 pp. 80-82, Fig. 4-16 p. 93, and
[BerensonEtAl1995], §4.1-§4.2 pp. 6-9, Table 4 p. 10 verified; [AdyaLiskovONeil2000],
[FeketeEtAl2005], and [Gray1978] locators not verified):

* `Transactions.History`: multi-version transactional histories (`Version`, `TxnEvent`,
  `TxnHistory`), event predicates (`Committed`, `Aborted`, `WritesKey`, `ReadsVersion`,
  `FinalWriteVal`, `ReadYourOwnWritesKey`, `ReadYourOwnWrites`), real-time positions (`startPos`,
  `commitPos`, `RealTimeOrder`, `commitRank`), `TxnHistory.WellFormed`, and decidable finite-trace
  checkers (`checkTraceWF`, `checkReadYourOwnWrites`).
* `Transactions.AdyaDSG`: direct item-level DSG edges (`ImmediateNextVersion`, `WWEdge`, `WREdge`,
  `RWEdge`, `WW_WREdge`, `DSGEdge`, `StrictDSGEdge`), item-level phenomena (`HasG0`, `HasG1a`,
  `HasUncommittedRead`, `HasG1b`, `HasG1c`, `HasGSingle`, `HasG2Item`), isolation levels
  (`IsReadUncommitted`, `IsReadCommitted`, `IsSnapshotIsolation`, `IsSerializable` (item-level
  `PL-2.99` without predicate-level `G2`), `IsStrictSerializable`), and hierarchy inclusions
  (`IsStrictSerializable.toSerializable`, `IsSerializable.toReadCommitted`,
  `IsSnapshotIsolation.toReadCommitted`, `IsSnapshotIsolation.toNoGSingle`,
  `IsReadCommitted.toReadUncommitted`).
* `Transactions.Anomalies`: finite well-formed separation counterexamples across the hierarchy —
  Dirty Write (`exists_g1c_not_hasG2Item`), Lost Update
  (`exists_readCommitted_not_snapshotIsolation`), Write-Skew with disjoint write sets
  (`exists_snapshotIsolation_not_serializable_writeSkew`), Fekete's Read-Only Anomaly
  (`exists_snapshotIsolation_readOnlyAnomaly`), and non-strict item-level serializability
  (`exists_serializable_not_strictSerializable`).
* `Transactions.Protocols`: dangerous-structure theorem (`HasDangerousStructure`,
  `si_cycle_has_consecutive_rw`, `SnapshotIsolationWitness.dangerousStructure_concurrent`),
  the dangerous-structure-freedom corollary
  (`IsSnapshotIsolation.isSerializable_of_not_hasDangerousStructure`, not full SSI protocol
  correctness), Strong Strict /
  Rigorous Two-Phase Locking (`IsS2PL`, `s2pl_implies_strictSerializable`), and the
  global-commit-coupled `2PC` + per-shard `SS2PL` interface step (`LocalShardS2PL`,
  `DistributedTwoPCS2PL`, `nonempty_distributedTwoPCS2PL_iff_isS2PL`,
  `isStrictSerializable_of_globalCommitCoupledShardSS2PL`, tracking #7289; static per-transaction
  `2PC` snapshots logically equivalent to `IsS2PL` for nonempty `Shard`, not interleaved
  multi-shard composition) reusing `Cslib.Distributed.AtomicCommit.TwoPhaseCommit`.

## References

* [A. Adya, *Weak Consistency: A Generalized Theory and Optimistic Implementations for
  Distributed Transactions*][Adya1999]
* [A. Adya, B. Liskov, P. O'Neil, *Generalized Isolation Level
  Definitions*][AdyaLiskovONeil2000]
* [H. Berenson, P. Bernstein, J. Gray, J. Melton, E. O'Neil, P. O'Neil, *A Critique of ANSI SQL
  Isolation Levels*][BerensonEtAl1995]
* [M. J. Cahill, U. Röhm, A. D. Fekete, *Serializable Isolation for Snapshot
  Databases*][CahillRohmFekete2009]
* [A. Fekete, D. Liarokapis, E. O'Neil, P. O'Neil, D. Shasha, *Making Snapshot Isolation
  Serializable*][FeketeEtAl2005]
* [J. Gray, *Notes on Data Base Operating Systems*][Gray1978]
-/
