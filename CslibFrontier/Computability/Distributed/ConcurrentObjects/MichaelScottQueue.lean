/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.LockFree
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Linearizability

/-!
# Michael–Scott Lock-Free Concurrent Queue (Fresh-Node Step)

This module re-exports the append-only fresh-node (ABA-free) intermediate formalization step toward
the Michael–Scott lock-free FIFO queue ([MichaelScott1996], §§2–3, Fig. 1, pp. 269–272) across
three focused topic modules:

* `MichaelScottQueue.Basic`: sequential FIFO queue specification (`QueueOp`, `QueueResp`,
  `queueStep`, `queueSeqSpec`), fine-grained operational machine (`QueueNode`, `MSPhase`,
  `MSQueueFreshNodeState`, `msQueueFreshNodeStep`, `msQueueFreshNodeSystem`; fusing `E6+E7` in
  `enqReadNext` and `D4+D5` in `deqReadNext`), linked-list reachability (`MSQueueChain`), and the
  fresh-node structural reachability & `≤ 1`-step tail-lag invariant
  (`msQueueFreshNode_tail_reachable_and_lag_le_one`).
* `MichaelScottQueue.LockFree`: fresh-node lock-freedom over finitely many processes
  (`msQueueFreshNode_isLockFree`).
* `MichaelScottQueue.Linearizability`: forward-simulation proof of fresh-node Herlihy–Wing
  linearizability for every reachable configuration (`msQueueFreshNode_isLinearizable`).

Explicit node reclamation (`free(head.ptr)` at line D19) and per-pointer modification counters
(`pointer_t = {ptr, count}`) remain open under #18802 / #7501; ABA under address reuse and its
version-tagged `CAS` fix are formalized for Treiber's stack in `TreiberStack.ABA`.

## References

* [M. M. Michael, M. L. Scott, *Simple, Fast, and Practical Non-Blocking and Blocking Concurrent
  Queue Algorithms*][MichaelScott1996]
* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/
