/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.Linearizability
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.ABA

/-!
# Treiber's Lock-Free `CAS` Stack: Fresh-Node, ABA Counterexample, and Tagged-Pointer Fix

This module re-exports the Treiber lock-free stack development (#7501; [Treiber1986];
[Hendler, Shavit, and Yerushalmi, §§2.1–2.3 & §5, pp. 208–215][HendlerShavitYerushalmi2004];
[Moir and Shavit, §1.3, pp. 1-15–1-16][MoirShavit2007]) across three focused topic modules:

* `TreiberStack.Basic`: sequential LIFO stack specification (`StackOp`, `StackResp`, `stackStep`,
  `stackSeqSpec`), shared spine predicate (`StackSpine`, `stackSpineVals`), fine-grained fresh-node
  machine (`StackNode`, `TreiberPhase`, `TreiberFreshNodeState`, `treiberFreshNodeStep`,
  `treiberFreshNodeSystem`), lock-freedom (`treiberFreshNode_isLockFree`), and the `CAS`-contention
  witness (`treiberFreshNode_cas_fail_witnesses_intervening_cas`).
* `TreiberStack.Linearizability`: forward simulation proof of linearizability for every reachable
  fresh-node configuration (`treiberFreshNode_isLinearizable`).
* `TreiberStack.ABA`: bare-pointer reusable-address Treiber stack with explicit reachable 2-thread
  ABA non-sequential-consistency and non-linearizability counterexamples
  (`exists_treiber_reusableAddr_aba_not_sequentiallyConsistent`,
  `exists_treiber_reusableAddr_aba_not_linearizable`), and version-tagged `CAS` Treiber stack
  proved both linearizable (`treiberTagged_isLinearizable`) and lock-free
  (`treiberTagged_isLockFree`) under arbitrary free-list address reuse.

## References

* [R. K. Treiber, *Systems Programming: Coping with Parallelism*][Treiber1986]
* [D. Hendler, N. Shavit, L. Yerushalmi,
  *A Scalable Lock-Free Stack Algorithm*][HendlerShavitYerushalmi2004]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/
