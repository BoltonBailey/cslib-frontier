/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT
public import CslibFrontier.Computability.Distributed.CRDT.Emulation

/-!
# State-Based and Operation-Based Conflict-Free Replicated Data Types (`CvRDT` and `CmRDT`)

Umbrella module re-exporting foundational steps toward #7502 for **Conflict-Free Replicated Data
Types** and **Strong Eventual Consistency (`SEC`)** (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §§2.1–2.4, §3.2, Theorems 2.1–2.2 & 3.1–3.2, and
[ShapiroPreguicaBaqueroZawirski2011R], §§2.2–2.4, Propositions 2.1–2.2 & Specifications 3–4):

* `CslibFrontier.Computability.Distributed.CRDT.CvRDT`: semilattice folding (`evalHistory`,
  `foldl_sup_eq_of_mem_iff`), `CvRDT`, asynchronous gossip LTS (`CvRDT.gossipLTS`), state-based
  strong convergence (`CvRDT.strong_convergence`), and finite-wave gossip convergence over strongly
  connected digraphs (`CvRDT.converge_of_allPairsReachable`).
* `CslibFrontier.Computability.Distributed.CRDT.CmRDT`: `CmRDT`, concurrent commutativity,
  op-based strong convergence (`CmRDT.causalLinearization_eq`), causal-broadcast bridge over
  `bssLTS` (`CmRDT.bss_strong_convergence`, `CmRDT.bss_quiescent_convergence`), and
  `CmRDT.evalCausalSet` / `deliverableEvents`.
* `CslibFrontier.Computability.Distributed.CRDT.Emulation`: bidirectional `CvRDT.toCmRDT` and
  prepared-event `CmRDT.toCvRDT` emulations (including `deliverablePrepared`, source-step
  evaluation, out-of-order `toCvRDT_query_eq`, and `gossipLTS` simulation; `evalCausalSet` uses
  `Classical.choose` and garbage collection remains open under #7502).

## Model scope relative to primary sources

[ShapiroPreguicaBaqueroZawirski2011] (§5) and [ShapiroPreguicaBaqueroZawirski2011R] (§§3.2, 3.4–3.5,
4) additionally study registers, sets, graphs, sequences, and garbage collection: concrete counter
and set data types (`GCounter`, `PNCounter`, `TwoPhaseSet`, `ORSet`) are developed in
`CslibFrontier.Computability.Distributed.CRDT.DataTypes`, `LWW-Register`, `LWW-Element-Set`, and
`MV-Register` in `CslibFrontier.Computability.Distributed.CRDT.Registers`, `δ`-CRDTs in
`CslibFrontier.Computability.Distributed.CRDT.DeltaCRDT`, and `RGA` in
`CslibFrontier.Computability.Distributed.CRDT.RGA`, while graph CRDTs (`2P2P-Graph`, monotonic
DAGs), `Treedoc`, and Wuu–Bernstein vector-clock garbage collection remain open under #7502.

## Main definitions

* `Cslib.Distributed.CRDT.CvRDT`, `Cslib.Distributed.CRDT.evalHistory`,
  `Cslib.Distributed.CRDT.GossipPacket`, `Cslib.Distributed.CRDT.GossipState`,
  `Cslib.Distributed.CRDT.GossipAction`, `Cslib.Distributed.CRDT.CvRDT.gossipLTS`.
* `Cslib.Distributed.CRDT.CmRDT`, `Cslib.Distributed.CRDT.EffectsCommute`,
  `Cslib.Distributed.CRDT.ConcurrentCommute`, `Cslib.Distributed.CRDT.IsCausallyClosed`,
  `Cslib.Distributed.CRDT.IsCausalLinearization`, `Cslib.Distributed.CRDT.CmRDT.bssReplicaState`.
* `Cslib.Distributed.CRDT.CvRDT.toCmRDT`, `Cslib.Distributed.CRDT.deliverableEvents`,
  `Cslib.Distributed.CRDT.CmRDT.evalCausalSet`, `Cslib.Distributed.CRDT.PreparedEvent`,
  `Cslib.Distributed.CRDT.deliverablePrepared`, `Cslib.Distributed.CRDT.CmRDT.toCvRDT`.

## Main results

* `Cslib.Distributed.CRDT.foldl_sup_eq_of_mem_iff`,
  `Cslib.Distributed.CRDT.CvRDT.replica_eq_evalHistory`,
  `Cslib.Distributed.CRDT.CvRDT.strong_convergence`,
  `Cslib.Distributed.CRDT.CvRDT.converge_of_allPairsReachable`.
* `Cslib.Distributed.CRDT.CmRDT.causalLinearization_eq`,
  `Cslib.Distributed.CRDT.CmRDT.bss_strong_convergence`,
  `Cslib.Distributed.CRDT.CmRDT.bss_quiescent_convergence`.
* `Cslib.Distributed.CRDT.CvRDT.toCmRDT_effectsCommute`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_foldl_eq_evalHistory`,
  `Cslib.Distributed.CRDT.exists_causalLinearization`,
  `Cslib.Distributed.CRDT.CmRDT.evalCausalSet_eq_foldl`,
  `Cslib.Distributed.CRDT.CmRDT.evalCausalSet_insert_max`,
  `Cslib.Distributed.CRDT.deliverableEvents_deps_closed`,
  `Cslib.Distributed.CRDT.deliverableEvents_isCausallyClosed`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_query_eq`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_source_step`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_gossip_simulation`.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/
