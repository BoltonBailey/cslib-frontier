/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Treiber's Lock-Free `CAS` Stack: Machine Model and Lock-Freedom (Fresh-Node Step)

Sequential LIFO stack specification (`StackOp`, `StackResp`, `stackStep`, `stackSeqSpec`),
fine-grained multi-step fresh-node (ABA-free) Treiber stack operational semantics
(`treiberFreshNodeStep`, `treiberFreshNodeSystem`), lock-freedom (`treiberFreshNode_isLockFree`),
and the `CAS`-contention witness (`treiberFreshNode_cas_fail_witnesses_intervening_cas`; #7501;
after [Treiber1986]; [Hendler, Shavit, and Yerushalmi, §§2.1–2.3, Fig. 2–3, pp. 208–209, and §5,
Definition 5.1 & Theorem 5.17, pp. 212–215][HendlerShavitYerushalmi2004]; [Moir and Shavit, §1.3,
pp. 1-15–1-16][MoirShavit2007]).

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.StackOp`,
  `Cslib.Distributed.ConcurrentObjects.StackResp`,
  `Cslib.Distributed.ConcurrentObjects.stackStep`,
  `Cslib.Distributed.ConcurrentObjects.stackSeqSpec`: sequential LIFO stack specification over
  `List V` ([Hendler, Shavit, and Yerushalmi, §5, Definition 5.1,
  p. 212][HendlerShavitYerushalmi2004]).
* `Cslib.Distributed.ConcurrentObjects.StackNode`,
  `Cslib.Distributed.ConcurrentObjects.StackSpine`,
  `Cslib.Distributed.ConcurrentObjects.stackSpineVals`,
  `Cslib.Distributed.ConcurrentObjects.TreiberPhase`,
  `Cslib.Distributed.ConcurrentObjects.TreiberFreshNodeState`: shared heap nodes, linked-list spine
  reachability and value projection (shared with `TreiberStack.ABA`), fine-grained per-thread
  control phases, and global fresh-node Treiber stack configurations.
* `Cslib.Distributed.ConcurrentObjects.treiberFreshNodeStep`,
  `Cslib.Distributed.ConcurrentObjects.treiberFreshNodeSystem`: multi-step operational semantics and
  `ProgressSystem` instance for Treiber's stack in the fresh-node model.

## Main results

* `Cslib.Distributed.ConcurrentObjects.treiberFreshNode_isLockFree`: fresh-node step for #7501
  showing `treiberFreshNodeSystem` is lock-free over finitely many processes (`[Finite P]`, after
  [Hendler, Shavit, and Yerushalmi, §5, Theorem 5.17, p. 215][HendlerShavitYerushalmi2004]).
* `Cslib.Distributed.ConcurrentObjects.treiberFreshNode_cas_fail_witnesses_intervening_cas`:
  fresh-node contention-witness step for #7501 showing that whenever a thread reads
  `expected := head` and later fails its `CAS` because `head ≠ expected` without having modified
  `head` itself in between, another thread `q ≠ p` executed an intervening successful `CAS` on
  `head` and entered `.returning`.

## References

* [R. K. Treiber, *Systems Programming: Coping with Parallelism*][Treiber1986]
* [D. Hendler, N. Shavit, L. Yerushalmi,
  *A Scalable Lock-Free Stack Algorithm*][HendlerShavitYerushalmi2004]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Cslib

universe u

/-! ### Sequential LIFO stack specification -/

/-- Operations on a concurrent LIFO stack over element type `V`. -/
inductive StackOp (V : Type u) where
  /-- Push `val` onto the top of the stack. -/
  | push (val : V)
  /-- Pop and return the top element, or `none` if the stack is empty. -/
  | pop
  deriving @[expose] DecidableEq

/-- Responses returned by a concurrent LIFO stack over element type `V`. -/
inductive StackResp (V : Type u) where
  /-- Acknowledge completion of `push`. -/
  | pushAck
  /-- Return `some v` for the popped top element, or `none` when the stack was empty. -/
  | popRet (val : Option V)
  deriving @[expose] DecidableEq

/-- Deterministic sequential LIFO transition function on `List V`
([HendlerShavitYerushalmi2004], §5, Definition 5.1, p. 212). -/
@[expose]
def stackStep {V : Type u} (stk : List V) : StackOp V → List V × StackResp V
  | .push v => (v :: stk, .pushAck)
  | .pop =>
    match stk with
    | [] => ([], .popRet none)
    | v :: rest => (rest, .popRet (some v))

/-- Sequential specification of a LIFO stack over `V` initialized to `[]`. -/
@[expose]
def stackSeqSpec {P : Type u} (V : Type u) :
    SeqSpec P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V) () :=
  SeqSpec.ofMachine () ([] : List V) stackStep

@[simp]
theorem mem_stackSeqSpec_allowed {P : Type u} (V : Type u)
    (H : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)) :
    H ∈ (stackSeqSpec V).allowed ↔ SeqSpec.evalMachine () stackStep ([] : List V) H :=
  SeqSpec.mem_ofMachine_allowed (Op := fun _ => StackOp V) (Resp := fun _ => StackResp V)
    () ([] : List V) stackStep H

/-! ### Fine-grained multi-step Treiber stack machine (fresh-node model) -/

/-- Linked heap node in Treiber's stack holding an element `val` and next-pointer `next`. -/
@[ext]
structure StackNode (V : Type u) where
  /-- Element value stored in this node. -/
  val : V
  /-- Heap index of the next node down the stack, or `none` at the bottom. -/
  next : Option ℕ
  deriving @[expose] DecidableEq

/-- `StackSpine heap ptr spine` holds when traversing `.next` links starting from `ptr` through
`heap` visits the exact in-bounds node indices `spine : List ℕ` and ends at `none`. -/
@[expose]
def StackSpine {V : Type u} (heap : List (StackNode V)) : Option ℕ → List ℕ → Prop
  | none, [] => True
  | some idx, headIdx :: rest =>
    idx = headIdx ∧ idx < heap.length ∧
      ∃ nd : StackNode V, heap[idx]? = some nd ∧ StackSpine heap nd.next rest
  | _, _ => False

/-- Abstract LIFO stack `List V` read along `spine` in `heap`. -/
@[expose]
def stackSpineVals {V : Type u} (heap : List (StackNode V)) (spine : List ℕ) : List V :=
  spine.filterMap fun idx => (heap[idx]?).map StackNode.val

namespace StackSpine

variable {V : Type u}

/-- A spine starting at `none` is empty. -/
theorem eq_nil_of_none {heap : List (StackNode V)} {spine : List ℕ}
    (h : StackSpine heap none spine) : spine = [] :=
  match spine, h with
  | [], _ => rfl

/-- A spine starting at `some idx` decomposes into `idx :: rest` with valid head node `nd`. -/
theorem eq_cons_of_some {heap : List (StackNode V)} {idx : ℕ} {spine : List ℕ}
    (h : StackSpine heap (some idx) spine) :
    ∃ rest nd, spine = idx :: rest ∧ idx < heap.length ∧ heap[idx]? = some nd ∧
      StackSpine heap nd.next rest :=
  match spine, h with
  | _ :: rest, ⟨rfl, hlt, nd, hnd, hrest⟩ => ⟨rest, nd, rfl, hlt, hnd, hrest⟩

/-- Every node index along a valid spine lies within `heap`. -/
theorem mem_lt {heap : List (StackNode V)} {ptr : Option ℕ} {spine : List ℕ}
    (h : StackSpine heap ptr spine) : ∀ i ∈ spine, i < heap.length := by
  induction spine generalizing ptr with
  | nil => simp
  | cons hd rest ih =>
    rcases ptr with _ | idx
    · exact False.elim h
    · obtain ⟨rfl, hlt, _, _, hrest⟩ := h
      simpa only [List.mem_cons, forall_eq_or_imp, hlt, true_and] using ih hrest

/-- Any heap update agreeing on all indices in `spine` preserves both `StackSpine` and
`stackSpineVals`. -/
theorem congr_heap {heap₁ heap₂ : List (StackNode V)} {ptr : Option ℕ} {spine : List ℕ}
    (h : StackSpine heap₁ ptr spine)
    (heq : ∀ i ∈ spine, heap₂[i]? = heap₁[i]?) :
    StackSpine heap₂ ptr spine ∧ stackSpineVals heap₂ spine = stackSpineVals heap₁ spine := by
  induction spine generalizing ptr with
  | nil => cases ptr <;> simp_all [StackSpine, stackSpineVals]
  | cons hd rest ih =>
    cases ptr with
    | none => exact False.elim h
    | some idx =>
      obtain ⟨rfl, _, nd, hnd₁, hrest⟩ := h
      have hnd₂ : heap₂[idx]? = some nd := (heq idx List.mem_cons_self).trans hnd₁
      have hlt₂ : idx < heap₂.length := (List.getElem?_eq_some_iff.mp hnd₂).1
      obtain ⟨hsp₂, hvals₂⟩ := ih hrest fun i hi => heq i (List.mem_cons_of_mem _ hi)
      refine ⟨⟨rfl, hlt₂, nd, hnd₂, hsp₂⟩, ?_⟩
      dsimp only [stackSpineVals] at hvals₂ ⊢
      simp only [List.filterMap_cons, hnd₂, hnd₁, Option.map_some, hvals₂]

end StackSpine

/-- Fine-grained local execution phase of a thread in the fresh-node Treiber stack
([Hendler, Shavit, and Yerushalmi, §2.2, Fig. 3, p. 208][HendlerShavitYerushalmi2004]). -/
inductive TreiberPhase (V : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- Invoked `push val`: ready to allocate a fresh heap node initialized with `val`. -/
  | pushAlloc (val : V)
  /-- Allocated fresh heap node `node` holding `val`: ready to read `top := head` and link
  `heap[node].next := top`. -/
  | pushRead (val : V) (node : ℕ)
  /-- Linked `heap[node] = ⟨val, expected⟩`: ready to execute `CAS(&head, expected, some node)`,
  retrying from `pushRead val node` on failure. -/
  | pushCAS (val : V) (node : ℕ) (expected : Option ℕ)
  /-- Invoked `pop`: ready to read `top := head` (linearizing immediately if `head = none`). -/
  | popRead
  /-- Observed `head = some top`: ready to read `heap[top]`. -/
  | popNext (top : ℕ)
  /-- Read `heap[top] = ⟨retVal, nxt⟩`: ready to execute `CAS(&head, some top, nxt)`, retrying from
  `popRead` on failure. -/
  | popCAS (top : ℕ) (nxt : Option ℕ) (retVal : V)
  /-- Operation has already linearized with `resp`; ready to append `.resp` to `history` and return
  to `idle`. -/
  | returning (resp : StackResp V)
  deriving @[expose] DecidableEq

namespace TreiberPhase

variable {V : Type u}

/-- Whether a phase is a `.returning` phase (the operation has linearized and will finish on its
next step). -/
private def IsReturning : TreiberPhase V → Prop
  | .returning _ => True
  | _ => False

/-- Bounded solo-progress rank when `head` remains constant across non-completing steps. -/
private def rank (head : Option ℕ) : TreiberPhase V → ℕ
  | .idle => 0
  | .returning _ => 0
  | .pushCAS _ _ exp => if head = exp then 1 else 4
  | .popCAS top _ _ => if head = some top then 1 else 4
  | .popNext top => if head = some top then 2 else 5
  | .pushRead _ _ => 3
  | .popRead => 3
  | .pushAlloc _ => 4

end TreiberPhase

/-- Global configuration of Treiber's lock-free `CAS` stack in the fresh-node model:
`heap` stores allocated `StackNode`s, `head` holds the optional index of the top node, `threads`
tracks each process's fine-grained control phase, and `history` records all external invocation and
response events observed so far. -/
@[ext]
structure TreiberFreshNodeState (P V : Type u) where
  /-- Monotonically growing array of allocated stack nodes. -/
  heap : List (StackNode V)
  /-- Shared `CAS` pointer to the current top node (`none` when empty). -/
  head : Option ℕ
  /-- Per-process fine-grained execution phase. -/
  threads : P → TreiberPhase V
  /-- Recorded external concurrent invocation/response history on the stack (`Obj = Unit`). -/
  history : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)

/-- Initial empty configuration of the fresh-node Treiber stack. -/
@[expose]
def treiberFreshNodeInit (P V : Type u) : TreiberFreshNodeState P V where
  heap := []
  head := none
  threads := fun _ => .idle
  history := []

/-- `treiberFreshNodeInvoke s p s'` holds when idle process `p` invokes either `push v` or `pop`,
appending the corresponding invocation event to `s.history`. -/
@[expose]
def treiberFreshNodeInvoke {P V : Type u} [DecidableEq P]
    (s : TreiberFreshNodeState P V) (p : P) (s' : TreiberFreshNodeState P V) : Prop :=
  s.threads p = .idle ∧
    ((∃ v : V,
        s' = { s with
          threads := Function.update s.threads p (.pushAlloc v)
          history := s.history ++ [.inv p () (.push v)] }) ∨
      s' = { s with
        threads := Function.update s.threads p .popRead
        history := s.history ++ [.inv p () .pop] })

/-- Execute one fine-grained step of active process `p` in the fresh-node Treiber stack, returning
`(nextState, completed)`. -/
@[expose]
def treiberFreshNodeStep {P V : Type u} [DecidableEq P]
    (s : TreiberFreshNodeState P V) (p : P) : TreiberFreshNodeState P V × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .pushAlloc v =>
    let node := s.heap.length
    ({ s with
        heap := s.heap ++ [⟨v, none⟩]
        threads := Function.update s.threads p (.pushRead v node) }, false)
  | .pushRead v node =>
    let top := s.head
    ({ s with
        heap := s.heap.set node ⟨v, top⟩
        threads := Function.update s.threads p (.pushCAS v node top) }, false)
  | .pushCAS v node expected =>
    if s.head = expected then
      ({ s with
          head := some node
          threads := Function.update s.threads p (.returning .pushAck) }, false)
    else
      ({ s with
          threads := Function.update s.threads p (.pushRead v node) }, false)
  | .popRead =>
    match s.head with
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.popRet none)) }, false)
    | some top =>
      ({ s with threads := Function.update s.threads p (.popNext top) }, false)
  | .popNext top =>
    match s.heap[top]? with
    | some nd =>
      ({ s with threads := Function.update s.threads p (.popCAS top nd.next nd.val) }, false)
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.popRet none)) }, false)
  | .popCAS top nxt retVal =>
    if s.head = some top then
      ({ s with
          head := nxt
          threads := Function.update s.threads p (.returning (.popRet (some retVal))) }, false)
    else
      ({ s with threads := Function.update s.threads p .popRead }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

private theorem treiberFreshNodeStep_threads_of_ne {P V : Type u} [DecidableEq P]
    (s : TreiberFreshNodeState P V) {p q : P} (hqp : q ≠ p) :
    (treiberFreshNodeStep s p).1.threads q = s.threads q := by
  unfold treiberFreshNodeStep
  split <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- `ProgressSystem` of Treiber's lock-free `CAS` stack in the fresh-node model. -/
@[expose]
def treiberFreshNodeSystem (P V : Type u) [DecidableEq P] : ProgressSystem P where
  State := TreiberFreshNodeState P V
  init := treiberFreshNodeInit P V
  Active s p := s.threads p ≠ .idle
  Invoke := treiberFreshNodeInvoke
  step := treiberFreshNodeStep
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
    | returning resp => simp only [treiberFreshNodeStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [treiberFreshNodeStep, htp]
      (try split) <;> simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp =>
      simp only [treiberFreshNodeStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | pushAlloc _ | pushRead _ _ =>
      simp only [treiberFreshNodeStep, htp, Bool.false_eq_true] at htrue
    | _ =>
      simp only [treiberFreshNodeStep, htp] at htrue
      split at htrue <;> simp only [Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, treiberFreshNodeStep_threads_of_ne s hqp]

/-! ### Lock-freedom and contention witness (`CAS` failure implies intervening `CAS`) -/

private theorem treiberFreshNodeStep_head_ne {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P}
    (hne : (treiberFreshNodeStep s p).1.head ≠ s.head) :
    (treiberFreshNodeStep s p).2 = false ∧
      ∃ resp : StackResp V, (treiberFreshNodeStep s p).1.threads p = .returning resp := by
  cases htp : s.threads p with
  | pushCAS v node exp =>
    by_cases hc : s.head = exp
    · simp only [treiberFreshNodeStep, htp, hc, ↓reduceIte, Function.update_self]
      exact ⟨trivial, .pushAck, rfl⟩
    · simp only [treiberFreshNodeStep, htp, hc, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | popCAS top nxt retVal =>
    by_cases hc : s.head = some top
    · simp only [treiberFreshNodeStep, htp, hc, ↓reduceIte, Function.update_self]
      exact ⟨trivial, .popRet (some retVal), rfl⟩
    · simp only [treiberFreshNodeStep, htp, hc, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | _ =>
    simp only [treiberFreshNodeStep, htp] at hne
    (try split at hne) <;> simp only [ne_eq, not_true_eq_false] at hne

/-- Fresh-node model step for #7501 (after [Treiber1986];
[Hendler, Shavit, and Yerushalmi, §5, Theorem 5.17, p. 215][HendlerShavitYerushalmi2004]):
`treiberFreshNodeSystem` is lock-free over finitely many processes (`[Finite P]`), instantiated via
`ProgressSystem.isLockFree_of_bounded_shared_changes`. `TreiberStack.ABA` discharges the
version-tagged free-list recycling model (`treiberTagged_isLockFree`), leaving elimination-backoff
and hazard-pointer safe memory reclamation open in #7501. -/
theorem treiberFreshNode_isLockFree (P V : Type u) [DecidableEq P] [Finite P] :
    (treiberFreshNodeSystem P V).IsLockFree := by
  refine ProgressSystem.isLockFree_of_bounded_shared_changes
    (sys := treiberFreshNodeSystem P V)
    (shared := TreiberFreshNodeState.head)
    (Committed := fun s p => (s.threads p).IsReturning)
    (rank := fun s p => TreiberPhase.rank s.head (s.threads p))
    ?_ ?_ ?_ ?_ ?_
  · intro s p _ _ hsh_ne
    obtain ⟨_, resp, hret⟩ := treiberFreshNodeStep_head_ne hsh_ne
    simp [treiberFreshNodeSystem, hret, TreiberPhase.IsReturning]
  · intro s p q _ _ hqp hcomm
    simpa only [treiberFreshNodeSystem, treiberFreshNodeStep_threads_of_ne s hqp] using hcomm
  · intro s p _ hcomm
    cases htp : s.threads p <;>
      simp_all [treiberFreshNodeSystem, treiberFreshNodeStep, TreiberPhase.IsReturning]
  · intro s p hact hfalse _
    dsimp only [treiberFreshNodeSystem] at hact hfalse ⊢
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [treiberFreshNodeStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [treiberFreshNodeStep, htp]
      (try split) <;> simp only [Function.update_self, TreiberPhase.rank] <;> (try split_ifs) <;>
        omega
  · intro s p q _ _ hsh_eq hqp
    dsimp only [treiberFreshNodeSystem] at hsh_eq ⊢
    rw [hsh_eq, treiberFreshNodeStep_threads_of_ne s hqp]

/-- Fresh-node contention-witness step for #7501, not the cited endpoint (after
[Hendler, Shavit, and Yerushalmi, §5, Theorem 5.17, p. 215][HendlerShavitYerushalmi2004]): along
any finite execution segment `states 0 → ... → states k` of `treiberFreshNodeSystem`, if thread `p`
observed `(states 0).head = expected`, later encounters `(states k).head ≠ expected` (causing `p`'s
`CAS` to fail and retry), and did not itself modify `head` during `[0, k)`, then another thread
`q ≠ p` executed a successful `CAS` at an intervening step `j < k`, modifying `head` and entering
`.returning resp`. -/
theorem treiberFreshNode_cas_fail_witnesses_intervening_cas {P V : Type u} [DecidableEq P]
    {states : ℕ → TreiberFreshNodeState P V} {labels : ℕ → StepLabel P} {k : ℕ}
    {p : P} {expected : Option ℕ}
    (htr : ∀ i < k, (treiberFreshNodeSystem P V).lts.Tr (states i) (labels i) (states (i + 1)))
    (hread : (states 0).head = expected)
    (hfail : (states k).head ≠ expected)
    (hp_no_mod : ∀ i < k, (labels i).proc = p → (states (i + 1)).head = (states i).head) :
    ∃ (j : ℕ) (q : P) (resp : StackResp V),
      j < k ∧ q ≠ p ∧ labels j = .exec q false ∧
        (states (j + 1)).head ≠ (states j).head ∧
        (states (j + 1)).threads q = .returning resp := by
  obtain ⟨j, -, hj_lt, hj_eq, hj_ne⟩ :=
    Nat.exists_and_not_succ (P := fun m => (states m).head = expected) (Nat.zero_le k) hread hfail
  have hj_chg : (states (j + 1)).head ≠ (states j).head := fun h => hj_ne (h.trans hj_eq)
  have htr_j := htr j hj_lt
  cases hlbl : labels j with
  | invoke q =>
    rw [hlbl] at htr_j
    rcases htr_j.2 with ⟨v, hst⟩ | hst <;> (rw [hst] at hj_chg; exact absurd rfl hj_chg)
  | exec q done =>
    obtain ⟨_, hstep_j⟩ := hlbl ▸ htr_j
    obtain ⟨hs1, rfl⟩ := Prod.mk.inj hstep_j
    obtain ⟨hdone_f, resp, hret⟩ := treiberFreshNodeStep_head_ne (hs1.symm ▸ hj_chg)
    exact ⟨j, q, resp, hj_lt,
      fun h => hj_chg (hp_no_mod j hj_lt (h ▸ congrArg StepLabel.proc hlbl)),
      hdone_f ▸ hlbl, hj_chg, hs1 ▸ hret⟩

end Cslib.Distributed.ConcurrentObjects
