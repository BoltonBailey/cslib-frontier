/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic

/-!
# Michael–Scott Lock-Free Queue: Specification, Machine Model, and Tail-Lag Invariant

Sequential FIFO queue specification (`QueueOp`, `QueueResp`, `queueStep`, `queueSeqSpec`),
fine-grained operational semantics of the Michael–Scott lock-free concurrent queue
([MichaelScott1996], §2, Fig. 1, pp. 269–270) in an append-only fresh-node pool model, and the
inductive structural reachability & `≤ 1`-step tail-lag invariant
(`msQueueFreshNodeStructInv_of_reachable`, `msQueueFreshNode_tail_reachable_and_lag_le_one`;
[MichaelScott1996], §2 & §3.1, pp. 269–271).

## Model scope and deviations

This module is an append-only fresh-node (ABA-free) intermediate formalization step toward the
non-blocking queue algorithm of [MichaelScott1996] (Fig. 1, lines E1–E17 and D1–D20, p. 270). It
models the sentinel dummy node at `head`, two-step enqueue (`tail.next` CAS followed by best-effort
`tail` swing), cooperative tail-lag helping by both enqueuers (line E13) and dequeuers (line D10),
and dequeue `head` CAS (line D13). Two model simplifications relative to Fig. 1 remain:
* `msQueueFreshNodeStep` fuses lines `E6+E7` (reading `tail.next` and checking `tail == Q->Tail`)
  inside `.enqReadNext` and lines `D4+D5` (reading `head.next` and checking `head == Q->Head`)
  inside `.deqReadNext` into single atomic steps; in the append-only fresh-node pool, `.next`
  fields are write-once (`none → some _`) and `head`/`tail` advance monotonically, so each fused
  transition is trace-equivalent to the two separate reads.
* Nodes are allocated from an append-only fresh-node heap without reclamation, leaving explicit
  node reclamation (`free(head.ptr)` at line D19) and per-pointer modification counters
  (`pointer_t = {ptr, count}`) open under #18802 / #7501 (the ABA counterexample and version-tagged
  `CAS` fix are formalized for Treiber's stack in `TreiberStack.ABA`).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.QueueOp`,
  `Cslib.Distributed.ConcurrentObjects.QueueResp`,
  `Cslib.Distributed.ConcurrentObjects.queueStep`,
  `Cslib.Distributed.ConcurrentObjects.queueSeqSpec`: sequential FIFO queue specification over
  `List V`.
* `Cslib.Distributed.ConcurrentObjects.QueueNode`,
  `Cslib.Distributed.ConcurrentObjects.MSPhase`,
  `Cslib.Distributed.ConcurrentObjects.MSQueueFreshNodeState`,
  `Cslib.Distributed.ConcurrentObjects.msQueueFreshNodeInit`,
  `Cslib.Distributed.ConcurrentObjects.msQueueFreshNodeInvoke`,
  `Cslib.Distributed.ConcurrentObjects.msQueueFreshNodeStep`,
  `Cslib.Distributed.ConcurrentObjects.msQueueFreshNodeSystem`: fine-grained operational machine and
  `ProgressSystem` instance for the Michael–Scott lock-free queue.
* `Cslib.Distributed.ConcurrentObjects.MSQueueChain`,
  `Cslib.Distributed.ConcurrentObjects.MSQueueStructWitness`: linked-list reachability predicate
  and full structural witness shared by `MichaelScottQueue.LockFree` and
  `MichaelScottQueue.Linearizability`.

## Main results

* `Cslib.Distributed.ConcurrentObjects.msQueueFreshNodeStructInv_of_reachable`: every reachable
  Michael–Scott queue configuration preserves the append-only linked chain, unique unlinked-node
  ownership, per-thread pointer bounds, and `≤ 1`-step tail lag.
* `Cslib.Distributed.ConcurrentObjects.msQueueFreshNode_tail_reachable_and_lag_le_one`: in every
  reachable configuration, `head` reaches a duplicate-free linked list terminating at `none`, and
  `tail` is always either the last node or its immediate predecessor in that list
  ([MichaelScott1996], §2, p. 269 & §3.1, properties 1–5, pp. 269–271).

## References

* [M. M. Michael, M. L. Scott, *Simple, Fast, and Practical Non-Blocking and Blocking Concurrent
  Queue Algorithms*][MichaelScott1996]
* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Cslib

universe u

/-! ### Sequential FIFO queue specification -/

/-- Operations on a concurrent FIFO queue over element type `V`. -/
inductive QueueOp (V : Type u) where
  /-- Enqueue `val` at the back of the FIFO queue. -/
  | enq (val : V)
  /-- Dequeue and return the front element, or `none` if the queue is empty. -/
  | deq
  deriving @[expose] DecidableEq

/-- Responses returned by a concurrent FIFO queue over element type `V`. -/
inductive QueueResp (V : Type u) where
  /-- Acknowledge completion of `enq`. -/
  | enqAck
  /-- Return `some v` for the dequeued front element, or `none` when the queue was empty. -/
  | deqRet (val : Option V)
  deriving @[expose] DecidableEq

/-- Deterministic sequential FIFO queue transition function on `List V`. -/
@[expose]
def queueStep {V : Type u} (q : List V) : QueueOp V → List V × QueueResp V
  | .enq v => (q ++ [v], .enqAck)
  | .deq =>
    match q with
    | [] => ([], .deqRet none)
    | v :: rest => (rest, .deqRet (some v))

@[simp, scoped grind =]
theorem queueStep_enq {V : Type u} (q : List V) (v : V) :
    queueStep q (.enq v) = (q ++ [v], .enqAck) :=
  rfl

@[simp, scoped grind =]
theorem queueStep_deq_nil {V : Type u} :
    queueStep ([] : List V) .deq = ([], .deqRet none) :=
  rfl

@[simp, scoped grind =]
theorem queueStep_deq_cons {V : Type u} (v : V) (rest : List V) :
    queueStep (v :: rest) .deq = (rest, .deqRet (some v)) :=
  rfl

/-- Sequential specification of a FIFO queue over `V` initialized to `[]`. -/
@[expose]
def queueSeqSpec {P : Type u} (V : Type u) :
    SeqSpec P (fun _ : Unit => QueueOp V) (fun _ : Unit => QueueResp V) () :=
  SeqSpec.ofMachine () ([] : List V) queueStep

@[simp, scoped grind =]
theorem mem_queueSeqSpec_allowed {P : Type u} (V : Type u)
    (H : History P (fun _ : Unit => QueueOp V) (fun _ : Unit => QueueResp V)) :
    H ∈ (queueSeqSpec V).allowed ↔ SeqSpec.evalMachine () queueStep ([] : List V) H :=
  SeqSpec.mem_ofMachine_allowed (Op := fun _ => QueueOp V) (Resp := fun _ => QueueResp V)
    () ([] : List V) queueStep H

/-! ### Fine-grained Michael–Scott lock-free queue operational machine -/

/-- Linked heap node in the Michael–Scott queue: `val = none` for the initial sentinel dummy node
and `val = some v` for enqueued nodes; `next` stores the optional heap index of the successor. -/
@[ext]
structure QueueNode (V : Type u) where
  /-- Optional element value stored in the node (`none` on the initial sentinel dummy node). -/
  val : Option V
  /-- Heap index of the next node in the linked list, or `none` at the end. -/
  next : Option ℕ
  deriving @[expose] DecidableEq

/-- Fine-grained local control phase of a thread executing the Michael–Scott lock-free queue
([MichaelScott1996], Fig. 1, lines E1–E17 and D1–D20, p. 270). -/
inductive MSPhase (V : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- Invoked `enq val` (E1–E3): ready to allocate a fresh heap node `⟨some val, none⟩`. -/
  | enqAlloc (val : V)
  /-- Allocated fresh `node` (E5): ready to read `tail`. -/
  | enqReadTail (val : V) (node : ℕ)
  /-- Read `tail` (E6–E8): ready to verify `s.tail = tail` and inspect `heap[tail].next`. -/
  | enqReadNext (val : V) (node : ℕ) (tail : ℕ)
  /-- Observed `heap[tail].next = none` (E9): ready to execute `CAS(&heap[tail].next, none, node)`
  (enqueue linearization point on success). -/
  | enqCASNext (val : V) (node : ℕ) (tail : ℕ)
  /-- Observed lagging `heap[tail].next = some nxt` (E13): ready to help advance `tail` via
  `CAS(&s.tail, tail, nxt)`. -/
  | enqHelpTail (val : V) (node : ℕ) (tail : ℕ) (nxt : ℕ)
  /-- Enqueue already linearized by linking `node` after `tail` (E17): ready to attempt
  `CAS(&s.tail, tail, node)` and proceed to `.returning .enqAck`. -/
  | enqSwingTail (tail : ℕ) (node : ℕ)
  /-- Invoked `deq` (D2): ready to read `head`. -/
  | deqReadHead
  /-- Read `head` (D3): ready to read `tail`. -/
  | deqReadTail (head : ℕ)
  /-- Read `head` and `tail` (D4–D9): ready to check `s.head = head` and inspect
  `heap[head].next` (empty dequeue linearization point if `head = tail` and `next = none`). -/
  | deqReadNext (head : ℕ) (tail : ℕ)
  /-- Observed `head = tail` with `heap[head].next = some nxt` (D10): ready to help advance `tail`
  via `CAS(&s.tail, tail, nxt)`. -/
  | deqHelpTail (tail : ℕ) (nxt : ℕ)
  /-- Observed `head ≠ tail` and `heap[head].next = some nxt` (D12): ready to read
  `heap[nxt].val`. -/
  | deqReadVal (head : ℕ) (nxt : ℕ)
  /-- Read `val` from `heap[nxt]` (D13): ready to execute `CAS(&s.head, head, nxt)` (non-empty
  dequeue linearization point on success). -/
  | deqCASHead (head : ℕ) (nxt : ℕ) (val : V)
  /-- Operation has already linearized with `resp`; ready to append `.resp` to `history` and return
  to `idle`. -/
  | returning (resp : QueueResp V)
  deriving @[expose] DecidableEq

/-- Global configuration of the Michael–Scott lock-free queue in the append-only fresh-node
model. -/
@[ext]
structure MSQueueFreshNodeState (P V : Type u) where
  /-- Append-only heap of queue nodes; index `0` is the initial sentinel dummy node. -/
  heap : List (QueueNode V)
  /-- Shared pointer to the current sentinel dummy node at the front of the linked list. -/
  head : ℕ
  /-- Shared pointer to the last node (or its immediate predecessor) of the linked list. -/
  tail : ℕ
  /-- Per-process fine-grained execution phase. -/
  threads : P → MSPhase V
  /-- Recorded external concurrent invocation/response history on the queue (`Obj = Unit`). -/
  history : History P (fun _ : Unit => QueueOp V) (fun _ : Unit => QueueResp V)

/-- Initial empty configuration of the Michael–Scott queue with sentinel dummy node at index `0`
([MichaelScott1996], Fig. 1 `initialize`, p. 270). -/
@[expose]
def msQueueFreshNodeInit (P V : Type u) : MSQueueFreshNodeState P V where
  heap := [⟨none, none⟩]
  head := 0
  tail := 0
  threads := fun _ => .idle
  history := []

/-- `msQueueFreshNodeInvoke s p s'` holds when idle process `p` invokes either `enq v` or `deq`,
appending the corresponding invocation event to `s.history`. -/
@[expose]
def msQueueFreshNodeInvoke {P V : Type u} [DecidableEq P]
    (s : MSQueueFreshNodeState P V) (p : P) (s' : MSQueueFreshNodeState P V) : Prop :=
  s.threads p = .idle ∧
    ((∃ v : V,
        s' = { s with
          threads := Function.update s.threads p (.enqAlloc v)
          history := s.history ++ [.inv p () (.enq v)] }) ∨
      s' = { s with
        threads := Function.update s.threads p .deqReadHead
        history := s.history ++ [.inv p () .deq] })

/-- Execute one fine-grained step of active process `p` in the Michael–Scott lock-free queue,
returning `(nextState, completed)`. -/
@[expose]
def msQueueFreshNodeStep {P V : Type u} [DecidableEq P]
    (s : MSQueueFreshNodeState P V) (p : P) : MSQueueFreshNodeState P V × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .enqAlloc v =>
    let node := s.heap.length
    ({ s with
        heap := s.heap ++ [⟨some v, none⟩]
        threads := Function.update s.threads p (.enqReadTail v node) }, false)
  | .enqReadTail v node =>
    ({ s with threads := Function.update s.threads p (.enqReadNext v node s.tail) }, false)
  | .enqReadNext v node t =>
    if s.tail = t then
      match (s.heap[t]?).bind QueueNode.next with
      | none =>
        ({ s with threads := Function.update s.threads p (.enqCASNext v node t) }, false)
      | some m =>
        ({ s with threads := Function.update s.threads p (.enqHelpTail v node t m) }, false)
    else
      ({ s with threads := Function.update s.threads p (.enqReadTail v node) }, false)
  | .enqCASNext v node t =>
    match s.heap[t]? with
    | some nd =>
      if nd.next = none then
        ({ s with
            heap := s.heap.set t ⟨nd.val, some node⟩
            threads := Function.update s.threads p (.enqSwingTail t node) }, false)
      else
        ({ s with threads := Function.update s.threads p (.enqReadTail v node) }, false)
    | none =>
      ({ s with threads := Function.update s.threads p (.enqReadTail v node) }, false)
  | .enqHelpTail v node t m =>
    let tail' := if s.tail = t then m else s.tail
    ({ s with
        tail := tail'
        threads := Function.update s.threads p (.enqReadTail v node) }, false)
  | .enqSwingTail t node =>
    let tail' := if s.tail = t then node else s.tail
    ({ s with
        tail := tail'
        threads := Function.update s.threads p (.returning .enqAck) }, false)
  | .deqReadHead =>
    ({ s with threads := Function.update s.threads p (.deqReadTail s.head) }, false)
  | .deqReadTail h =>
    ({ s with threads := Function.update s.threads p (.deqReadNext h s.tail) }, false)
  | .deqReadNext h t =>
    if s.head = h then
      match (s.heap[h]?).bind QueueNode.next with
      | none =>
        if h = t then
          ({ s with threads := Function.update s.threads p (.returning (.deqRet none)) }, false)
        else
          ({ s with threads := Function.update s.threads p .deqReadHead }, false)
      | some m =>
        if h = t then
          ({ s with threads := Function.update s.threads p (.deqHelpTail t m) }, false)
        else
          ({ s with threads := Function.update s.threads p (.deqReadVal h m) }, false)
    else
      ({ s with threads := Function.update s.threads p .deqReadHead }, false)
  | .deqHelpTail t m =>
    let tail' := if s.tail = t then m else s.tail
    ({ s with
        tail := tail'
        threads := Function.update s.threads p .deqReadHead }, false)
  | .deqReadVal h m =>
    match (s.heap[m]?).bind QueueNode.val with
    | some v =>
      ({ s with threads := Function.update s.threads p (.deqCASHead h m v) }, false)
    | none =>
      ({ s with threads := Function.update s.threads p .deqReadHead }, false)
  | .deqCASHead h m v =>
    if s.head = h then
      ({ s with
          head := m
          threads := Function.update s.threads p (.returning (.deqRet (some v))) }, false)
    else
      ({ s with threads := Function.update s.threads p .deqReadHead }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

/-- Stepping process `p` leaves every other process `q ≠ p`'s local phase unchanged. -/
theorem msQueueFreshNodeStep_threads_of_ne {P V : Type u} [DecidableEq P]
    (s : MSQueueFreshNodeState P V) {p q : P} (hqp : q ≠ p) :
    (msQueueFreshNodeStep s p).1.threads q = s.threads q := by
  unfold msQueueFreshNodeStep
  split <;> (try split) <;> (try split) <;> (try split) <;>
    simp only [Function.update_of_ne hqp]

/-- `ProgressSystem` of the Michael–Scott lock-free queue in the append-only fresh-node model. -/
@[expose]
def msQueueFreshNodeSystem (P V : Type u) [DecidableEq P] : ProgressSystem P where
  State := MSQueueFreshNodeState P V
  init := msQueueFreshNodeInit P V
  Active s p := s.threads p ≠ .idle
  Invoke := msQueueFreshNodeInvoke
  step := msQueueFreshNodeStep
  invoke_only_idle := by
    rintro s p _ ⟨hp, _⟩ hact
    exact hact hp
  active_after_invoke := by
    rintro s p _ ⟨_, ⟨v, rfl⟩ | rfl⟩ <;>
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  invoke_frame_active := by
    rintro s p q _ ⟨_, ⟨v, rfl⟩ | rfl⟩ hqp <;>
      simp only [ne_eq, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [msQueueFreshNodeStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [msQueueFreshNodeStep, htp]
      (try split) <;> (try split) <;> (try split) <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp =>
      simp only [msQueueFreshNodeStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | _ =>
      simp only [msQueueFreshNodeStep, htp] at htrue
      (try split at htrue) <;> (try split at htrue) <;> (try split at htrue) <;>
        simp only [Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, msQueueFreshNodeStep_threads_of_ne s hqp]

/-! ### Linked-list reachability predicate `MSQueueChain` -/

/-- `MSQueueChain heap start spine` holds when traversing `.next` links in `heap` starting from
node index `start` visits the exact in-bounds node indices `spine` and terminates at `none`. -/
@[expose]
def MSQueueChain {V : Type u} (heap : List (QueueNode V)) : ℕ → List ℕ → Prop
  | start, [last] =>
    start = last ∧ last < heap.length ∧ ∃ nd, heap[last]? = some nd ∧ nd.next = none
  | start, hd :: nxt :: rest =>
    start = hd ∧ hd < heap.length ∧
      ∃ nd, heap[hd]? = some nd ∧ nd.next = some nxt ∧ MSQueueChain heap nxt (nxt :: rest)
  | _, [] => False

namespace MSQueueChain

variable {V : Type u}

/-- A valid chain is always non-empty. -/
theorem ne_nil {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) : spine ≠ [] := by
  cases spine with
  | nil => exact False.elim h
  | cons _ _ => exact List.cons_ne_nil _ _

/-- A valid chain has positive length. -/
theorem length_pos {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) : 0 < spine.length :=
  List.length_pos_iff.mpr h.ne_nil

/-- Every node index in a valid chain is in bounds of `heap`. -/
theorem mem_lt {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) : ∀ i ∈ spine, i < heap.length := by
  induction spine generalizing start with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact h.2.1
    | cons nxt rest =>
      obtain ⟨_, hlt, _, _, _, hrest⟩ := h
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact hlt
      · exact ih hrest i hi'

/-- Every non-last position `k` (`k + 1 < spine.length`) points to `spine[k + 1]`. -/
theorem getElem?_next_some {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) {k : ℕ} (hk : k + 1 < spine.length) :
    ∃ nd, heap[spine[k]]? = some nd ∧ nd.next = some spine[k + 1] := by
  induction spine generalizing start k with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.length_singleton] at hk
      omega
    | cons nxt rest =>
      obtain ⟨_, _, nd, hnd, hnx, hrest⟩ := h
      cases k with
      | zero => exact ⟨nd, hnd, hnx⟩
      | succ k' => exact ih hrest (Nat.lt_of_succ_lt_succ hk)

/-- The last position `spine.length - 1` of a valid chain has `.next = none`. -/
theorem getElem?_last_none {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) :
    ∃ nd, heap[spine[spine.length - 1]'(Nat.sub_lt h.length_pos Nat.one_pos)]? = some nd ∧
      nd.next = none := by
  induction spine generalizing start with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil => exact h.2.2
    | cons nxt rest => exact ih h.2.2.choose_spec.2.2

/-- If the starting node of a valid chain has `next = none`, the chain is `[start]`. -/
theorem eq_singleton_of_next_none {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) (hnx : (heap[start]?).bind QueueNode.next = none) :
    spine = [start] := by
  cases spine with
  | nil => exact False.elim h
  | cons hd tl =>
    cases tl with
    | nil => exact congrArg (fun x => [x]) h.1.symm
    | cons nxt rest =>
      obtain ⟨rfl, _, nd, hnd, hnd_nx, _⟩ := h
      have hnone := (Option.bind_eq_none_iff.mp hnx) nd hnd
      rw [hnd_nx] at hnone
      nomatch hnone

/-- A valid chain is uniquely determined by `heap` and `start`. -/
theorem unique {heap : List (QueueNode V)} {start : ℕ} {s₁ s₂ : List ℕ}
    (h₁ : MSQueueChain heap start s₁) (h₂ : MSQueueChain heap start s₂) : s₁ = s₂ := by
  induction s₁ generalizing start s₂ with
  | nil => exact False.elim h₁
  | cons hd₁ tl₁ ih =>
    cases tl₁ with
    | nil =>
      obtain ⟨rfl, _, nd₁, hnd₁, hnx₁⟩ := h₁
      cases s₂ with
      | nil => exact False.elim h₂
      | cons hd₂ tl₂ =>
        cases tl₂ with
        | nil => exact congrArg (fun x => [x]) h₂.1
        | cons nxt₂ rest₂ =>
          obtain ⟨rfl, _, nd₂, hnd₂, hnx₂, _⟩ := h₂
          have hnd : nd₁ = nd₂ := Option.some.inj (hnd₁.symm.trans hnd₂)
          rw [← hnd, hnx₁] at hnx₂
          nomatch hnx₂
    | cons nxt₁ rest₁ =>
      obtain ⟨rfl, _, nd₁, hnd₁, hnx₁, hrest₁⟩ := h₁
      cases s₂ with
      | nil => exact False.elim h₂
      | cons hd₂ tl₂ =>
        cases tl₂ with
        | nil =>
          obtain ⟨rfl, _, nd₂, hnd₂, hnx₂⟩ := h₂
          have hnd : nd₁ = nd₂ := Option.some.inj (hnd₁.symm.trans hnd₂)
          rw [← hnd, hnx₁] at hnx₂
          nomatch hnx₂
        | cons nxt₂ rest₂ =>
          obtain ⟨rfl, _, nd₂, hnd₂, hnx₂, hrest₂⟩ := h₂
          have hnd : nd₁ = nd₂ := Option.some.inj (hnd₁.symm.trans hnd₂)
          have hnxt : nxt₁ = nxt₂ := Option.some.inj (hnx₁.symm.trans (hnd ▸ hnx₂))
          subst hnxt
          exact congrArg (start :: ·) (ih hrest₁ hrest₂)

/-- Dropping `k < spine.length` nodes from a valid chain yields a valid chain starting at
`spine[k]`. -/
theorem drop {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) {k : ℕ} (hk : k < spine.length) :
    MSQueueChain heap spine[k] (spine.drop k) := by
  induction spine generalizing start k with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases k with
    | zero =>
      cases tl with
      | nil => exact h.1 ▸ h
      | cons _ _ => exact h.1 ▸ h
    | succ k' =>
      cases tl with
      | nil =>
        simp only [List.length_singleton] at hk
        omega
      | cons nxt rest =>
        exact ih h.2.2.choose_spec.2.2 (Nat.lt_of_succ_lt_succ hk)

/-- A valid chain is preserved by any heap update that agrees on all indices in `spine`. -/
theorem congr_heap {heap₁ heap₂ : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap₁ start spine)
    (heq : ∀ i ∈ spine, heap₂[i]? = heap₁[i]?) :
    MSQueueChain heap₂ start spine := by
  induction spine generalizing start with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      obtain ⟨rfl, _, nd, hnd, hnx⟩ := h
      have hnd₂ : heap₂[start]? = some nd := (heq start List.mem_cons_self).trans hnd
      exact ⟨rfl, (List.getElem?_eq_some_iff.mp hnd₂).1, nd, hnd₂, hnx⟩
    | cons nxt rest =>
      obtain ⟨rfl, _, nd, hnd, hnx, hrest⟩ := h
      have hnd₂ : heap₂[start]? = some nd := (heq start List.mem_cons_self).trans hnd
      exact ⟨rfl, (List.getElem?_eq_some_iff.mp hnd₂).1, nd, hnd₂, hnx,
        ih hrest fun i hi => heq i (List.mem_cons_of_mem _ hi)⟩

/-- Every valid chain is duplicate-free (repeating a node would violate suffix uniqueness). -/
theorem nodup {heap : List (QueueNode V)} {start : ℕ} {spine : List ℕ}
    (h : MSQueueChain heap start spine) : spine.Nodup :=
  List.nodup_iff_injective_getElem.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq => Fin.ext <| show i = j by
    have heq' : spine[i] = spine[j] := heq
    have hdrop := congrArg List.length ((h.drop hi).unique (heq'.symm ▸ h.drop hj))
    simp only [List.length_drop] at hdrop
    omega

/-- Linking a fresh unlinked node `node` (`node ∉ spine`, `heap[node]? = some ndNode`,
`ndNode.next = none`) onto the last node `last` of `spine` extends `MSQueueChain` to
`spine ++ [node]`. -/
theorem append_last {heap : List (QueueNode V)} {start last node : ℕ} {spine : List ℕ}
    {nd ndNode : QueueNode V}
    (h : MSQueueChain heap start spine)
    (hlast : spine[spine.length - 1]? = some last)
    (hnd : heap[last]? = some nd) (hnode_not : node ∉ spine)
    (hnode_eq : heap[node]? = some ndNode) (hnode_nx : ndNode.next = none) :
    MSQueueChain (heap.set last ⟨nd.val, some node⟩) start (spine ++ [node]) := by
  have hnode_lt : node < heap.length := (List.getElem?_eq_some_iff.mp hnode_eq).1
  induction spine generalizing start with
  | nil => exact False.elim h
  | cons hd tl ih =>
    cases tl with
    | nil =>
      obtain ⟨rfl, hlt, _, _, _⟩ := h
      have hhd_last : start = last := Option.some.inj hlast
      subst hhd_last
      have hne_node : start ≠ node := fun heq => hnode_not (heq ▸ List.mem_cons_self)
      refine ⟨rfl, by simpa using hlt, ⟨nd.val, some node⟩, List.getElem?_set_self hlt, rfl,
        rfl, by simpa using hnode_lt, ndNode,
        (List.getElem?_set_ne hne_node).trans hnode_eq, hnode_nx⟩
    | cons nxt rest =>
      have hd_notin : hd ∉ nxt :: rest := (List.nodup_cons.mp h.nodup).1
      obtain ⟨rfl, hlt, nd', hnd', hnx', hrest⟩ := h
      have hlast_tl : (nxt :: rest)[(nxt :: rest).length - 1]? = some last := by
        simpa only [List.length_cons, Nat.add_sub_cancel, List.getElem?_cons_succ] using hlast
      have hlast_mem : last ∈ nxt :: rest := List.mem_of_getElem? hlast_tl
      have hne_hd : last ≠ start := fun heq => hd_notin (heq ▸ hlast_mem)
      exact ⟨rfl, by simpa using hlt, nd', (List.getElem?_set_ne hne_hd).trans hnd', hnx',
        ih hrest hlast_tl (fun hm => hnode_not (List.mem_cons_of_mem _ hm))⟩

end MSQueueChain

/-! ### Inductive structural reachability & `≤ 1`-step tail-lag invariant -/

/-- Exclusive ownership of a freshly allocated unlinked node index `node`. -/
@[expose]
def MSPhase.OwnsNode {V : Type u} : MSPhase V → ℕ → Prop
  | .enqReadTail _ n, node => n = node
  | .enqReadNext _ n _, node => n = node
  | .enqCASNext _ n _, node => n = node
  | .enqHelpTail _ n _ _, node => n = node
  | _, _ => False

/-- Exclusive ownership of a freshly allocated unlinked node `node` carrying value `v`. -/
@[expose]
def MSPhase.OwnsVal {V : Type u} : MSPhase V → V → ℕ → Prop
  | .enqReadTail v n, w, node => v = w ∧ n = node
  | .enqReadNext v n _, w, node => v = w ∧ n = node
  | .enqCASNext v n _, w, node => v = w ∧ n = node
  | .enqHelpTail v n _ _, w, node => v = w ∧ n = node
  | _, _, _ => False

/-- Per-thread pointer validity invariant tying every cached pointer in `ph` to monotone indices in
`fullChain` bounded by `headIdx` / `tailIdx`. -/
@[expose]
def MSThreadPtrsOk {V : Type u} (heap : List (QueueNode V)) (fullChain : List ℕ)
    (headIdx tailIdx : ℕ) : MSPhase V → Prop
  | .idle | .enqAlloc _ | .enqReadTail _ _ | .deqReadHead | .returning _ => True
  | .enqReadNext _ _ t | .enqCASNext _ _ t =>
    ∃ k ≤ tailIdx, fullChain[k]? = some t
  | .enqHelpTail _ _ t m | .enqSwingTail t m | .deqHelpTail t m =>
    ∃ k ≤ tailIdx, fullChain[k]? = some t ∧ fullChain[k + 1]? = some m
  | .deqReadTail h =>
    ∃ k ≤ headIdx, fullChain[k]? = some h
  | .deqReadNext h t =>
    ∃ kh kt, kh ≤ headIdx ∧ kh ≤ kt ∧ kt ≤ tailIdx ∧
      fullChain[kh]? = some h ∧ fullChain[kt]? = some t
  | .deqReadVal h m =>
    ∃ k, k ≤ headIdx ∧ k + 1 ≤ tailIdx ∧ fullChain[k]? = some h ∧ fullChain[k + 1]? = some m
  | .deqCASHead h m v =>
    ∃ k, k ≤ headIdx ∧ k + 1 ≤ tailIdx ∧ fullChain[k]? = some h ∧ fullChain[k + 1]? = some m ∧
      ∃ nx, heap[m]? = some ⟨some v, nx⟩

/-- Full structural witness for a reachable Michael–Scott queue configuration `s`, maintaining the
monotone linked chain `fullChain` from initial dummy node `0`, indices `headIdx ≤ tailIdx`,
`≤ 1`-step tail lag (`fullChain.length ≤ tailIdx + 2`), exclusive unlinked-node ownership, and
per-thread pointer validity. -/
structure MSQueueStructWitness {P V : Type u} (s : MSQueueFreshNodeState P V)
    (fullChain : List ℕ) (headIdx tailIdx : ℕ) : Prop where
  /-- `fullChain` is the complete `.next`-chain starting at initial dummy node `0`. -/
  chain : MSQueueChain s.heap 0 fullChain
  /-- All node indices in `fullChain` are distinct (acyclic linked list). -/
  nodup : fullChain.Nodup
  /-- Every non-initial node in `fullChain` stores `some v`. -/
  nonInit_val : ∀ k, 0 < k → (hk : k < fullChain.length) →
    ∃ v nx, s.heap[fullChain[k]'hk]? = some ⟨some v, nx⟩
  /-- `head` never overtakes `tail`. -/
  head_le_tail : headIdx ≤ tailIdx
  /-- `tail` lies inside `fullChain`. -/
  tail_lt : tailIdx < fullChain.length
  /-- **`≤ 1`-step tail lag**: `tail` is either the last node or its immediate predecessor. -/
  tail_lag : fullChain.length ≤ tailIdx + 2
  /-- `s.head` sits at index `headIdx` of `fullChain`. -/
  head_eq : fullChain[headIdx]? = some s.head
  /-- `s.tail` sits at index `tailIdx` of `fullChain`. -/
  tail_eq : fullChain[tailIdx]? = some s.tail
  /-- Every thread-owned unlinked node is in bounds of `s.heap`. -/
  own_lt : ∀ p node, (s.threads p).OwnsNode node → node < s.heap.length
  /-- No thread-owned unlinked node already lies in `fullChain`. -/
  own_not_chain : ∀ p node, (s.threads p).OwnsNode node → node ∉ fullChain
  /-- Unlinked node ownership is exclusive across threads. -/
  own_uniq : ∀ p q node, (s.threads p).OwnsNode node → (s.threads q).OwnsNode node → p = q
  /-- Every thread-owned unlinked node holds `⟨some v, none⟩` in `s.heap`. -/
  own_val : ∀ p v node, (s.threads p).OwnsVal v node → s.heap[node]? = some ⟨some v, none⟩
  /-- Every thread's cached local pointers satisfy `MSThreadPtrsOk`. -/
  thread_ptrs : ∀ p, MSThreadPtrsOk s.heap fullChain headIdx tailIdx (s.threads p)

/-- Transport `w.thread_ptrs p` along a phase equation `s.threads p = ph`. -/
theorem MSQueueStructWitness.ptrs_of_eq {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti) {p : P} {ph : MSPhase V}
    (htp : s.threads p = ph) : MSThreadPtrsOk s.heap fc hi ti ph :=
  htp ▸ w.thread_ptrs p

/-- Two positions in `fullChain` holding the same node index must coincide by acyclicity. -/
theorem MSQueueStructWitness.index_unique {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti)
    {k₁ k₂ x : ℕ} (h₁ : fc[k₁]? = some x) (h₂ : fc[k₂]? = some x) : k₁ = k₂ :=
  (List.Nodup.getElem_inj_iff w.nodup).mp
    ((List.getElem?_eq_some_iff.mp h₁).2.trans (List.getElem?_eq_some_iff.mp h₂).2.symm)

/-- Adjacent entries of `fullChain` are distinct by acyclicity. -/
theorem MSQueueStructWitness.ne_of_adj {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti)
    {k a b : ℕ} (ha : fc[k]? = some a) (hb : fc[k + 1]? = some b) : b ≠ a := fun h => by
  have hk := w.index_unique hb (h ▸ ha)
  omega

/-- If `fc[idx]? = some a` and node `a` links to `some m` in `s.heap`, then `m` sits at `idx + 1`
in `fc`. -/
private theorem MSQueueStructWitness.next_index_of_some {P V : Type u}
    {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti)
    {idx a m : ℕ} (hfc : fc[idx]? = some a) (hnx : (s.heap[a]?).bind QueueNode.next = some m) :
    idx + 1 < fc.length ∧ fc[idx + 1]? = some m := by
  have hlt : idx + 1 < fc.length := by
    by_contra hge
    have hidx_last : idx = fc.length - 1 := by
      have := (List.getElem?_eq_some_iff.mp hfc).1
      omega
    obtain ⟨nd, hnd, hnd_nx⟩ := w.chain.getElem?_last_none
    have hfc_eq : fc[fc.length - 1]'(Nat.sub_lt w.chain.length_pos Nat.one_pos) = a :=
      (List.getElem?_eq_some_iff.mp (hidx_last ▸ hfc)).2
    rw [hfc_eq] at hnd
    simp [hnd, hnd_nx] at hnx
  obtain ⟨nd, hnd, hnd_nx⟩ := w.chain.getElem?_next_some hlt
  have hfc_idx : fc[idx]'(Nat.lt_of_succ_lt hlt) = a := (List.getElem?_eq_some_iff.mp hfc).2
  rw [hfc_idx] at hnd
  have hm_eq : fc[idx + 1] = m := Option.some.inj (by simpa [hnd, hnd_nx] using hnx)
  exact ⟨hlt, (List.getElem?_eq_getElem hlt).trans (congrArg some hm_eq)⟩

/-- If a thread in `.enqCASNext v node t` observes `s.heap[t]? = some nd` with `nd.next = none`,
then `t` is the last node of `fullChain` and `tail` has zero lag (`ti = fc.length - 1`). -/
theorem MSQueueStructWitness.enqCASNext_at_last {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti)
    {p : P} {v : V} {node t : ℕ} {nd : QueueNode V}
    (htp : s.threads p = .enqCASNext v node t)
    (hnd : s.heap[t]? = some nd) (hnx : nd.next = none) :
    ti = fc.length - 1 ∧ fc[fc.length - 1]? = some t := by
  obtain ⟨k, hk_le, hfc_k⟩ := w.ptrs_of_eq htp
  have hk_last : k = fc.length - 1 := by
    by_contra hne
    have hlt : k + 1 < fc.length := by have := w.tail_lt; omega
    obtain ⟨nd', hnd', hnx'⟩ := w.chain.getElem?_next_some hlt
    rw [(List.getElem?_eq_some_iff.mp hfc_k).2, hnd] at hnd'
    have hEq := Option.some.inj hnd'
    rw [← hEq, hnx] at hnx'
    nomatch hnx'
  exact ⟨by have := w.tail_lt; omega, hk_last ▸ hfc_k⟩

/-- Any valid `.next`-chain starting at `s.head` equals `fc.drop hi`. -/
theorem MSQueueStructWitness.spine_eq_drop {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti)
    {spine : List ℕ} (hch : MSQueueChain s.heap s.head spine) : spine = fc.drop hi := by
  have hhi_lt : hi < fc.length := Nat.lt_of_le_of_lt w.head_le_tail w.tail_lt
  have hhd_eq : fc[hi] = s.head := (List.getElem?_eq_some_iff.mp w.head_eq).2
  exact hch.unique (hhd_eq ▸ w.chain.drop hhi_lt)

section StructInvProof

private theorem msThreadPtrsOk_mono {V : Type u}
    {heap heap' : List (QueueNode V)} {fc fc' : List ℕ} {h h' t t' : ℕ} {ph : MSPhase V}
    (hok : MSThreadPtrsOk heap fc h t ph)
    (hpref : ∀ (k x : ℕ), fc[k]? = some x → fc'[k]? = some x)
    (hh : h ≤ h') (ht : t ≤ t')
    (hval : ∀ m v nx, m ∈ fc → heap[m]? = some ⟨some v, nx⟩ →
      ∃ nx', heap'[m]? = some ⟨some v, nx'⟩) :
    MSThreadPtrsOk heap' fc' h' t' ph := by
  cases ph with
  | idle | enqAlloc _ | enqReadTail _ _ | deqReadHead | returning _ => trivial
  | enqReadNext _ _ tl | enqCASNext _ _ tl =>
    obtain ⟨k, hk, hfc⟩ := hok
    exact ⟨k, hk.trans ht, hpref k tl hfc⟩
  | enqHelpTail _ _ tl m | enqSwingTail tl m | deqHelpTail tl m =>
    obtain ⟨k, hk, hfc, hfc1⟩ := hok
    exact ⟨k, hk.trans ht, hpref k tl hfc, hpref (k + 1) m hfc1⟩
  | deqReadTail hd =>
    obtain ⟨k, hk, hfc⟩ := hok
    exact ⟨k, hk.trans hh, hpref k hd hfc⟩
  | deqReadNext hd tl =>
    obtain ⟨kh, kt, hkh, hle, hkt, hfch, hfct⟩ := hok
    exact ⟨kh, kt, hkh.trans hh, hle, hkt.trans ht, hpref kh hd hfch, hpref kt tl hfct⟩
  | deqReadVal hd m =>
    obtain ⟨k, hk, hk1, hfc, hfc1⟩ := hok
    exact ⟨k, hk.trans hh, hk1.trans ht, hpref k hd hfc, hpref (k + 1) m hfc1⟩
  | deqCASHead hd m v =>
    obtain ⟨k, hk, hk1, hfc, hfc1, nx, hnd⟩ := hok
    exact ⟨k, hk.trans hh, hk1.trans ht, hpref k hd hfc, hpref (k + 1) m hfc1,
      hval m v nx (List.mem_of_getElem? hfc1) hnd⟩

/-- Update `head`, `tail`, `threads p`, and `history` (preserving `heap` and `fullChain`). -/
private theorem MSQueueStructWitness.update_same_heap {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {ph : MSPhase V}
    {hi' ti' : ℕ} {head' tail' : ℕ} {hist' : History P (fun _ : Unit => QueueOp V)
      (fun _ : Unit => QueueResp V)}
    (hhi : hi ≤ hi') (hti : ti ≤ ti') (hle' : hi' ≤ ti') (hlt' : ti' < fc.length)
    (hlag' : fc.length ≤ ti' + 2) (hheq' : fc[hi']? = some head') (hteq' : fc[ti']? = some tail')
    (hown : ∀ n, ph.OwnsNode n → (s.threads p).OwnsNode n)
    (hval : ∀ v n, ph.OwnsVal v n → (s.threads p).OwnsVal v n)
    (hptrs : MSThreadPtrsOk s.heap fc hi' ti' ph) :
    MSQueueStructWitness
      { s with head := head', tail := tail', threads := Function.update s.threads p ph,
               history := hist' } fc hi' ti' := by
  have hown_sub {q n} (hq : (Function.update s.threads p ph q).OwnsNode n) :
      (s.threads q).OwnsNode n := by
    by_cases hqp : q = p
    · subst hqp; exact hown n (by simpa only [Function.update_self] using hq)
    · simpa only [Function.update_of_ne hqp] using hq
  refine ⟨w.chain, w.nodup, w.nonInit_val, hle', hlt', hlag', hheq', hteq',
    fun q n hq => w.own_lt q n (hown_sub hq),
    fun q n hq => w.own_not_chain q n (hown_sub hq),
    fun q₁ q₂ n h₁ h₂ => w.own_uniq q₁ q₂ n (hown_sub h₁) (hown_sub h₂),
    fun q v n hq => ?_, fun q => ?_⟩
  · by_cases hqp : q = p
    · subst hqp; exact w.own_val q v n (hval v n (by simpa only [Function.update_self] using hq))
    · exact w.own_val q v n (by simpa only [Function.update_of_ne hqp] using hq)
  · by_cases hqp : q = p
    · subst hqp; simpa only [Function.update_self] using hptrs
    · simpa only [Function.update_of_ne hqp] using
        msThreadPtrsOk_mono (w.thread_ptrs q) (fun _ _ h => h) hhi hti fun _ _ nx _ hnd => ⟨nx, hnd⟩

/-- Update only `s.threads p := ph` (preserving `heap`, `head`, `tail`, `history`, `fc`, `hi`,
`ti`). -/
private theorem MSQueueStructWitness.update_threads {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} (ph : MSPhase V)
    (hown : ∀ n, ph.OwnsNode n → (s.threads p).OwnsNode n)
    (hval : ∀ v n, ph.OwnsVal v n → (s.threads p).OwnsVal v n)
    (hptrs : MSThreadPtrsOk s.heap fc hi ti ph) :
    MSQueueStructWitness { s with threads := Function.update s.threads p ph } fc hi ti :=
  w.update_same_heap (Nat.le_refl _) (Nat.le_refl _) w.head_le_tail w.tail_lt w.tail_lag
    w.head_eq w.tail_eq hown hval hptrs

private theorem MSPhase.ownsNode_of_ownsVal {V : Type u} {ph : MSPhase V} {v : V} {n : ℕ}
    (h : ph.OwnsVal v n) : ph.OwnsNode n := by
  cases ph <;> simp_all [MSPhase.OwnsVal, MSPhase.OwnsNode]

private theorem MSPhase.ownsNode_update {P V : Type u} [DecidableEq P]
    {f : P → MSPhase V} {p q : P} {ph : MSPhase V} {n : ℕ}
    (hq : (Function.update f p ph q).OwnsNode n) :
    (q = p ∧ ph.OwnsNode n) ∨ (q ≠ p ∧ (f q).OwnsNode n) :=
  (eq_or_ne q p).elim (fun h => Or.inl ⟨h, by simpa [h] using hq⟩)
    fun h => Or.inr ⟨h, by simpa [h] using hq⟩

/-- Shared witness constructor for heap-modifying steps (`enqAlloc` and successful `enqCASNext`)
that preserve `(head, tail, history, hi, ti)` and extend `fc` monotonically. -/
private theorem MSQueueStructWitness.lift_heap {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc fc' : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {heap' : List (QueueNode V)} {p : P} (ph : MSPhase V)
    (hch' : MSQueueChain heap' 0 fc') (hnodup' : fc'.Nodup)
    (hnonInit' : ∀ k, 0 < k → (hk : k < fc'.length) →
      ∃ v nx, heap'[fc'[k]'hk]? = some ⟨some v, nx⟩)
    (htl' : ti < fc'.length) (hlag' : fc'.length ≤ ti + 2)
    (hpref : ∀ (j x : ℕ), fc[j]? = some x → fc'[j]? = some x)
    (hown_p : ∀ n, ph.OwnsNode n → n < heap'.length ∧ n ∉ fc' ∧ ∀ q ≠ p, ¬ (s.threads q).OwnsNode n)
    (hown_ne : ∀ q ≠ p, ∀ n, (s.threads q).OwnsNode n → n < heap'.length ∧ n ∉ fc')
    (hown_val_p : ∀ wv n, ph.OwnsVal wv n → heap'[n]? = some ⟨some wv, none⟩)
    (hown_val_ne : ∀ q ≠ p, ∀ wv n, (s.threads q).OwnsVal wv n → heap'[n]? = some ⟨some wv, none⟩)
    (hptrs_p : MSThreadPtrsOk heap' fc' hi ti ph)
    (hval_pres : ∀ m v nx, m ∈ fc → s.heap[m]? = some ⟨some v, nx⟩ →
      ∃ nx', heap'[m]? = some ⟨some v, nx'⟩) :
    MSQueueStructWitness
      { s with heap := heap', threads := Function.update s.threads p ph } fc' hi ti :=
  ⟨hch', hnodup', hnonInit', w.head_le_tail, htl', hlag', hpref _ _ w.head_eq, hpref _ _ w.tail_eq,
    fun q n hq => (MSPhase.ownsNode_update hq).elim (fun h => (hown_p n h.2).1)
      fun h => (hown_ne q h.1 n h.2).1,
    fun q n hq => (MSPhase.ownsNode_update hq).elim (fun h => (hown_p n h.2).2.1)
      fun h => (hown_ne q h.1 n h.2).2,
    fun q₁ q₂ n h₁ h₂ => (MSPhase.ownsNode_update h₁).elim
      (fun ⟨rfl, hn₁⟩ => (MSPhase.ownsNode_update h₂).elim (fun ⟨rfl, _⟩ => rfl)
        fun h => absurd h.2 ((hown_p n hn₁).2.2 q₂ h.1))
      fun ⟨hq₁, h₁'⟩ => (MSPhase.ownsNode_update h₂).elim
        (fun ⟨rfl, hn₂⟩ => absurd h₁' ((hown_p n hn₂).2.2 q₁ hq₁))
        fun h => w.own_uniq q₁ q₂ n h₁' h.2,
    fun q wv n hq => (eq_or_ne q p).elim
      (fun hqp => hown_val_p wv n (by simpa [hqp] using hq))
      (fun hqp => hown_val_ne q hqp wv n (by simpa [hqp] using hq)),
    fun q => (eq_or_ne q p).elim
      (fun hqp => by simpa [hqp] using hptrs_p)
      (fun hqp => by
        simpa [hqp] using msThreadPtrsOk_mono (w.thread_ptrs q) hpref (Nat.le_refl _)
          (Nat.le_refl _) hval_pres)⟩

private theorem structWitness_alloc {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {v : V} :
    MSQueueStructWitness
      { s with
        heap := s.heap ++ [⟨some v, none⟩]
        threads := Function.update s.threads p (.enqReadTail v s.heap.length) } fc hi ti :=
  w.lift_heap (.enqReadTail v s.heap.length)
    (w.chain.congr_heap fun i hm => List.getElem?_append_left (w.chain.mem_lt i hm)) w.nodup
    (fun k hk0 hkl => let ⟨val, nx, hnd⟩ := w.nonInit_val k hk0 hkl
      ⟨val, nx, (List.getElem?_append_left (w.chain.mem_lt _ (List.getElem_mem hkl))).trans hnd⟩)
    w.tail_lt w.tail_lag (fun _ _ h => h)
    (fun _ hn => ⟨by rw [List.length_append]; exact hn ▸ Nat.lt_succ_self _,
      fun hm => Nat.ne_of_lt (w.chain.mem_lt _ hm) hn.symm,
      fun q _ hq => Nat.ne_of_lt (w.own_lt q _ hq) hn.symm⟩)
    (fun q _ n hq => ⟨by simp [Nat.lt_succ_of_lt (w.own_lt q n hq)], w.own_not_chain q n hq⟩)
    (fun _ _ ⟨hv, hn⟩ => by subst hv hn; simp)
    (fun q _ wv n hq => (List.getElem?_append_left
      (w.own_lt q n (MSPhase.ownsNode_of_ownsVal hq))).trans (w.own_val q wv n hq))
    trivial (fun m _ nx hm hnd => ⟨nx, (List.getElem?_append_left (w.chain.mem_lt m hm)).trans hnd⟩)

private theorem structWitness_enqCASNext_succ {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {v : V} {node t : ℕ} {nd : QueueNode V}
    (htp : s.threads p = .enqCASNext v node t)
    (hnd : s.heap[t]? = some nd) (hnx : nd.next = none) :
    MSQueueStructWitness
      { s with
        heap := s.heap.set t ⟨nd.val, some node⟩
        threads := Function.update s.threads p (.enqSwingTail t node) } (fc ++ [node]) hi ti := by
  have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
  have hp_val := w.own_val p v node (htp ▸ ⟨rfl, rfl⟩)
  obtain ⟨hti_last, hlast_eq⟩ := w.enqCASNext_at_last htp hnd hnx
  have hnode_not := w.own_not_chain p node hp_own
  have hpref {j x : ℕ} (hj : fc[j]? = some x) : (fc ++ [node])[j]? = some x :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1).trans hj
  have hset_val {m : ℕ} {wv : V} {nx : Option ℕ} (hm : s.heap[m]? = some ⟨some wv, nx⟩) :
      ∃ nx', (s.heap.set t ⟨nd.val, some node⟩)[m]? = some ⟨some wv, nx'⟩ :=
    (eq_or_ne t m).elim
      (fun hmt => ⟨some node, by
        subst hmt; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hnd).1,
          Option.some.inj (hnd.symm.trans hm)]⟩)
      fun hmt => ⟨nx, (List.getElem?_set_ne hmt).trans hm⟩
  exact w.lift_heap (.enqSwingTail t node)
    (w.chain.append_last hlast_eq hnd hnode_not hp_val rfl)
    (List.nodup_append.mpr ⟨w.nodup, List.nodup_singleton _, fun x hx y hy h =>
      hnode_not (List.mem_singleton.mp hy ▸ h.symm ▸ hx)⟩)
    (fun j hj0 hjl => (lt_or_ge j fc.length).elim
      (fun hj_old => let ⟨val, _, hnd_j⟩ := w.nonInit_val j hj0 hj_old
        ⟨val, by rw [List.getElem_append_left hj_old]; exact hset_val hnd_j⟩)
      (fun hge => ⟨v, none, by
        obtain rfl : j = fc.length := by simp at hjl; omega
        have hne : t ≠ node := fun h => hnode_not (h ▸ List.mem_of_getElem? hlast_eq)
        simpa [List.getElem_append_right (Nat.le_refl _)] using
          (List.getElem?_set_ne hne).trans hp_val⟩))
    (by simp; have := w.tail_lt; omega) (by simp; omega) (fun _ _ => hpref) nofun
    (fun q hqp n hq => ⟨(List.length_set ..).symm ▸ w.own_lt q n hq, fun hm =>
      (List.mem_append.mp hm).elim (w.own_not_chain q n hq)
        fun hm' => hqp (w.own_uniq q p n hq (List.mem_singleton.mp hm' ▸ hp_own))⟩) nofun
    (fun q _ wv n hq => (List.getElem?_set_ne fun (h : t = n) =>
      w.own_not_chain q n (MSPhase.ownsNode_of_ownsVal hq)
        (h ▸ List.mem_of_getElem? hlast_eq)).trans (w.own_val q wv n hq))
    ⟨ti, Nat.le_refl _, hpref (hti_last ▸ hlast_eq),
      by simp [show ti + 1 = fc.length by have := w.chain.length_pos; omega]⟩
    (fun _ _ _ _ => hset_val)

private theorem structWitness_advance_tail {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {t m : ℕ} (ph : MSPhase V)
    (hpair : ∃ k ≤ ti, fc[k]? = some t ∧ fc[k + 1]? = some m)
    (hown : ∀ n, ph.OwnsNode n → (s.threads p).OwnsNode n)
    (hval : ∀ v n, ph.OwnsVal v n → (s.threads p).OwnsVal v n)
    (hptrs : ∀ ti', ti ≤ ti' → MSThreadPtrsOk s.heap fc hi ti' ph) :
    ∃ fc' hi' ti', MSQueueStructWitness
      { s with
        tail := if s.tail = t then m else s.tail
        threads := Function.update s.threads p ph } fc' hi' ti' := by
  by_cases hst : s.tail = t
  · simp only [hst, ↓reduceIte]
    obtain ⟨k, _, hfck, hfck1⟩ := hpair
    have hkt := w.index_unique hfck (hst ▸ w.tail_eq)
    subst k
    have hlt1 : ti + 1 < fc.length := (List.getElem?_eq_some_iff.mp hfck1).1
    exact ⟨fc, hi, ti + 1, w.update_same_heap (Nat.le_refl _) (Nat.le_succ _)
      (w.head_le_tail.trans (Nat.le_succ _)) hlt1 (by have := w.tail_lag; omega) w.head_eq hfck1
      hown hval (hptrs (ti + 1) (Nat.le_succ _))⟩
  · simp only [hst, ↓reduceIte]
    exact ⟨fc, hi, ti, w.update_threads ph hown hval (hptrs ti (Nat.le_refl _))⟩

private theorem structWitness_enqReadNext {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {v : V} {node t : ℕ}
    (htp : s.threads p = .enqReadNext v node t) :
    ∃ fc' hi' ti', MSQueueStructWitness (msQueueFreshNodeStep s p).1 fc' hi' ti' := by
  simp only [msQueueFreshNodeStep, htp]
  split_ifs with hst
  · cases hnx : (s.heap[t]?).bind QueueNode.next with
    | none =>
      exact ⟨fc, hi, ti, w.update_threads (.enqCASNext v node t)
        (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h) ⟨ti, Nat.le_refl _, hst ▸ w.tail_eq⟩⟩
    | some m =>
      obtain ⟨_, hfc_ti1⟩ := w.next_index_of_some (hst ▸ w.tail_eq) hnx
      exact ⟨fc, hi, ti, w.update_threads (.enqHelpTail v node t m)
        (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h)
        ⟨ti, Nat.le_refl _, hst ▸ w.tail_eq, hfc_ti1⟩⟩
  · exact ⟨fc, hi, ti, w.update_threads (.enqReadTail v node)
      (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h) trivial⟩

/-- Update only `s.threads p := ph` when `ph` owns no nodes (returns the existential witness). -/
private theorem MSQueueStructWitness.no_own_step {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} (ph : MSPhase V)
    (hptrs : MSThreadPtrsOk s.heap fc hi ti ph)
    (hno_own : ∀ n, ¬ ph.OwnsNode n := by exact nofun)
    (hno_val : ∀ v n, ¬ ph.OwnsVal v n := by exact nofun) :
    ∃ fc' hi' ti', MSQueueStructWitness
      { s with threads := Function.update s.threads p ph } fc' hi' ti' :=
  ⟨fc, hi, ti, w.update_threads ph (fun n h => absurd h (hno_own n))
    (fun v n h => absurd h (hno_val v n)) hptrs⟩

private theorem structWitness_deqReadNext {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {h t : ℕ}
    (htp : s.threads p = .deqReadNext h t) :
    ∃ fc' hi' ti', MSQueueStructWitness (msQueueFreshNodeStep s p).1 fc' hi' ti' := by
  simp only [msQueueFreshNodeStep, htp]
  split
  · rename_i hsh
    obtain ⟨kh, kt, _, hkh_kt, hkt_ti, hfch, hfct⟩ := w.ptrs_of_eq htp
    obtain rfl : hi = kh := (w.index_unique hfch (hsh ▸ w.head_eq)).symm
    cases hnx : (s.heap[h]?).bind QueueNode.next with
    | none =>
      dsimp only
      split <;> exact w.no_own_step _ trivial
    | some m =>
      have h1 := (w.next_index_of_some (hsh ▸ w.head_eq) hnx).2
      dsimp only
      split
      · exact w.no_own_step _ ⟨hi, w.head_le_tail, ‹h = t› ▸ hsh ▸ w.head_eq, h1⟩
      · have : hi ≠ kt := fun e => ‹h ≠ t› (Option.some.inj (hfch.symm.trans (e ▸ hfct)))
        exact w.no_own_step _ ⟨hi, Nat.le_refl _, by omega, hsh ▸ w.head_eq, h1⟩
  · exact w.no_own_step .deqReadHead trivial

private theorem structWitness_deqReadVal {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {h m : ℕ}
    (htp : s.threads p = .deqReadVal h m) :
    ∃ fc' hi' ti', MSQueueStructWitness (msQueueFreshNodeStep s p).1 fc' hi' ti' := by
  simp only [msQueueFreshNodeStep, htp]
  obtain ⟨k, hk, hk1, hfch, hfcm⟩ := w.ptrs_of_eq htp
  cases hval : (s.heap[m]?).bind QueueNode.val with
  | none => exact w.no_own_step .deqReadHead trivial
  | some v =>
    obtain ⟨nd, hget, hnd_v⟩ := Option.bind_eq_some_iff.mp hval
    exact w.no_own_step (.deqCASHead h m v) ⟨k, hk, hk1, hfch, hfcm, nd.next, by rwa [← hnd_v]⟩

private theorem structWitness_exec {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} (hact : s.threads p ≠ .idle) :
    ∃ fc' hi' ti', MSQueueStructWitness (msQueueFreshNodeStep s p).1 fc' hi' ti' := by
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | enqAlloc _ => simp only [msQueueFreshNodeStep, htp]; exact ⟨fc, hi, ti, structWitness_alloc w⟩
  | enqReadTail v node =>
    simp only [msQueueFreshNodeStep, htp]
    exact ⟨fc, hi, ti, w.update_threads (.enqReadNext v node s.tail)
      (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h) ⟨ti, Nat.le_refl _, w.tail_eq⟩⟩
  | enqReadNext _ _ _ => exact structWitness_enqReadNext w htp
  | enqCASNext v node t =>
    simp only [msQueueFreshNodeStep, htp]
    cases hnd : s.heap[t]? with
    | none => exact ⟨fc, hi, ti, w.update_threads (.enqReadTail v node)
        (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h) trivial⟩
    | some _ =>
      dsimp only
      split
      · exact ⟨fc ++ [node], hi, ti, structWitness_enqCASNext_succ w htp hnd ‹_›⟩
      · exact ⟨fc, hi, ti, w.update_threads (.enqReadTail v node)
          (fun _ h => htp.symm ▸ h) (fun _ _ h => htp.symm ▸ h) trivial⟩
  | enqHelpTail v node _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    exact structWitness_advance_tail w (.enqReadTail v node) (w.ptrs_of_eq htp)
      (fun n h => (congrArg (·.OwnsNode n) htp).mpr h)
      (fun wv n h => (congrArg (·.OwnsVal wv n) htp).mpr h) (fun _ _ => trivial)
  | enqSwingTail _ _ | deqHelpTail _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    exact structWitness_advance_tail w _ (w.ptrs_of_eq htp) nofun nofun (fun _ _ => trivial)
  | deqReadHead =>
    simp only [msQueueFreshNodeStep, htp]
    exact w.no_own_step (.deqReadTail s.head) ⟨hi, Nat.le_refl _, w.head_eq⟩
  | deqReadTail h =>
    simp only [msQueueFreshNodeStep, htp]
    obtain ⟨kh, hkh, hfch⟩ := w.ptrs_of_eq htp
    exact w.no_own_step (.deqReadNext h s.tail)
      ⟨kh, ti, hkh, hkh.trans w.head_le_tail, Nat.le_refl _, hfch, w.tail_eq⟩
  | deqReadNext _ _ => exact structWitness_deqReadNext w htp
  | deqReadVal _ _ => exact structWitness_deqReadVal w htp
  | deqCASHead _ _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    split
    · rename_i hsh
      obtain ⟨k, _, hk1, hfch, hfcm, _⟩ := w.ptrs_of_eq htp
      have hk := w.index_unique hfch (hsh ▸ w.head_eq)
      subst k
      exact ⟨fc, hi + 1, ti, w.update_same_heap (Nat.le_succ _) (Nat.le_refl _) hk1
        w.tail_lt w.tail_lag hfcm w.tail_eq nofun nofun trivial⟩
    · exact w.no_own_step .deqReadHead trivial
  | returning _ =>
    simp only [msQueueFreshNodeStep, htp]
    exact ⟨fc, hi, ti, w.update_same_heap (Nat.le_refl _) (Nat.le_refl _) w.head_le_tail
      w.tail_lt w.tail_lag w.head_eq w.tail_eq nofun nofun trivial⟩

end StructInvProof

/-- Every reachable configuration of `msQueueFreshNodeSystem P V` admits a full structural witness
`MSQueueStructWitness s fullChain headIdx tailIdx`. -/
theorem msQueueFreshNodeStructInv_of_reachable {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} (hs : (msQueueFreshNodeSystem P V).Reachable s) :
    ∃ fullChain headIdx tailIdx, MSQueueStructWitness s fullChain headIdx tailIdx := by
  refine ProgressSystem.Reachable.induction
    (motive := fun st => ∃ fc hi ti, MSQueueStructWitness st fc hi ti) ?_ ?_ hs
  · exact ⟨[0], 0, 0, ⟨rfl, Nat.zero_lt_one, ⟨none, none⟩, rfl, rfl⟩, List.nodup_singleton _,
      fun k hk0 hkl => by simp at hkl; omega, Nat.le_refl _, Nat.zero_lt_one, by simp, rfl, rfl,
      nofun, nofun, nofun, nofun, fun _ => trivial⟩
  · intro s₁ lbl s₂ _ htr ⟨fc, hi, ti, w⟩
    cases lbl with
    | invoke p =>
      obtain ⟨_, ⟨v, rfl⟩ | rfl⟩ := htr <;>
        exact ⟨fc, hi, ti, w.update_same_heap (Nat.le_refl _) (Nat.le_refl _) w.head_le_tail
          w.tail_lt w.tail_lag w.head_eq w.tail_eq nofun nofun trivial⟩
    | exec p _ => exact (Prod.mk.inj htr.2).1 ▸ structWitness_exec w htr.1

/-- Fresh-node (ABA-free) intermediate formalization step toward [MichaelScott1996] (§2, p. 269 &
§3.1, properties 1–5, pp. 269–271): in every reachable configuration `s` of
`msQueueFreshNodeSystem P V` (append-only fresh-node pool, leaving node reclamation
`free(head.ptr)` at D19 and per-pointer modification counters `pointer_t = {ptr, count}` open
under #18802 / #7501), traversing `.next` links from `s.head` visits a duplicate-free linked list
`spine` terminating at `none`, and `s.tail` sits at an index `k` of `spine` that is either the last
node (`k + 1 = spine.length`) or its immediate predecessor (`k + 2 = spine.length`). -/
theorem msQueueFreshNode_tail_reachable_and_lag_le_one {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} (hs : (msQueueFreshNodeSystem P V).Reachable s) :
    ∃ spine : List ℕ,
      MSQueueChain s.heap s.head spine ∧
      spine.Nodup ∧
      ∃ k, spine[k]? = some s.tail ∧ (k + 1 = spine.length ∨ k + 2 = spine.length) := by
  obtain ⟨fc, hi, ti, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  have hhi_lt : hi < fc.length := Nat.lt_of_le_of_lt w.head_le_tail w.tail_lt
  have hhd_eq : fc[hi] = s.head := (List.getElem?_eq_some_iff.mp w.head_eq).2
  refine ⟨fc.drop hi, hhd_eq ▸ w.chain.drop hhi_lt, w.nodup.drop, ti - hi, ?_, ?_⟩
  · rw [List.getElem?_drop, Nat.add_sub_of_le w.head_le_tail]
    exact w.tail_eq
  · have hlen : (fc.drop hi).length = fc.length - hi := List.length_drop
    have := w.head_le_tail
    have := w.tail_lt
    have := w.tail_lag
    omega

end Cslib.Distributed.ConcurrentObjects
