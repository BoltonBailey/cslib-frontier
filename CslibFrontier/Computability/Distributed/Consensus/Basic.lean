/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.Consensus.PartialSyncTiming
public import CslibFrontier.Computability.Distributed.Consensus.QuorumCert
public import CslibFrontier.Computability.Distributed.Consensus.SMR

/-!
# Unified Consensus Spine: Quorum Certificates, SMR Safety, and Partial-Synchrony Timing

Barrel module re-exporting the foundational Layer-A consensus infrastructure under
`Cslib.Distributed.Consensus`, built directly on top of
`Cslib.Distributed.ByzantineQuorum.QuorumSystem` ([MalkhiReiter1998]),
`Cslib.Distributed.Paxos.QuorumSystem` ([HowardMalkhiSpiegelman2017]),
`Cslib.Distributed.PartialSynchrony.IsGST` ([DworkLynchStockmeyer1988]),
`Cslib.Distributed.Envelope` (`AsyncNet`), and upstream `Cslib.FLP` ([FLP1985]; [Volzer2004]):

* `CslibFrontier.Computability.Distributed.Consensus.QuorumCert`: unified `QuorumCert` structure,
  bridges to `ByzantineQuorum.QuorumSystem` and `Paxos.QuorumSystem`, threshold Byzantine
  (`IsByzQuorum`, `3 * f < |P|`) and crash (`IsCrashQuorum`, `2 * f < |P|`) specializations,
  honest-overlap and non-equivocation uniqueness, unconditional Byzantine equivocation
  accountability (`quorumCert_fork_equivocators_card_ge`), generic lock-transfer algebra
  (`LockedAtLeast`, `HighestLocked`, `QuorumExtends`), and the `Fin 3, f = 1` split-brain
  counterexample (`exists_splitBrain_quorumCerts_fin3`).
* `CslibFrontier.Computability.Distributed.Consensus.SMR`: deterministic `SMRSpec`, log and output
  execution (`execLog`, `execOutputs`), `LogPrefixCompat`, `SMRLogAgreement`, `SMRSlotAgreement`,
  `SMRLogMonotone`, `SMRValidity`, `SMRLiveness`, the equivalence
  `smrLogAgreement_iff_slotAgreement`, state-machine safety
  (`stateMachineSafety_of_logPrefixCompat`), and the bidirectional single-slot consensus ↔
  multi-slot SMR bridge (`smrLogAgreement_of_singleSlotConsensus`,
  `smrValidity_of_singleSlotConsensus`, `slotDecision`).
* `CslibFrontier.Computability.Distributed.Consensus.PartialSyncTiming`: discrete-time
  `TimedEvent`/`TimedTrace`, `MaxDelayBounded`, `ActualDelayBounded`, `OptimisticallyResponsive`
  (`c * δ + d`, with `Δ`-paced separation), exact `IsGST` round-model bridge
  (`isGST_iff_maxDelayBounded_roundModelTrace`), and the FLP-to-SMR impossibility bridge
  (`not_exists_async_oneCrash_deterministic_smr`, for all `1 ≤ f`) via upstream
  `Cslib.FLP.Consensus.one_not_exists`.

## References

* [D. Malkhi, M. Reiter, *Byzantine quorum systems*][MalkhiReiter1998]
* [H. Howard, D. Malkhi, and A. Spiegelman, *Flexible Paxos*][HowardMalkhiSpiegelman2017]
* [L. Lamport, *Time, Clocks, and the Ordering of Events in a Distributed System*][Lamport1978]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
* [M. J. Fischer, N. A. Lynch, M. S. Paterson, *Impossibility of Distributed Consensus with One
  Faulty Process*][FLP1985]
* [H. Völzer, *A constructive proof for FLP*][Volzer2004]
-/
