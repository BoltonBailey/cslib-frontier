/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy

/-!
# Treiber's Lock-Free Stack: ABA Counterexample and Version-Tagged `CAS` Fix

Completes the ABA memory-recycling analysis of Treiber's lock-free `CAS` stack (#7501;
[Treiber1986]; [MoirShavit2007], §1.3, pp. 1-15–1-16; [HendlerShavitYerushalmi2004], §2.2,
pp. 208–209):

1. **Reusable-address Treiber stack & explicit ABA counterexample**:
   `treiberReusableSystem` extends `TreiberStack.Basic` with a recycled node-address free list
   (`freeList : List ℕ`) while keeping bare pointer `CAS` on `head : Option ℕ`.
   `exists_treiber_reusableAddr_aba_not_linearizable` constructs an explicit reachable 2-thread
   execution (`treiberAbaActions`, `treiberAbaState`) in which thread `false` reads `head = some 1`
   (`val = 2`, `next = some 0`) and stalls before `popCAS`, thread `true` pops `2` and `1` (freeing
   addresses `1` and `0`) and pushes `3` reusing address `1` (`next = none`), thread `false`
   resumes and erroneously succeeds at `CAS(&head, some 1, some 0)` (returning a duplicate `2`,
   dropping `3`, and resurrecting freed address `0`), and thread `true` then pops resurrected `1`;
   we prove `¬ IsLinearizable (fun _ => stackSeqSpec ℕ) s.history` via value-conservation counting
   on `stackSeqSpec`.
2. **Tagged-pointer (versioned-`CAS`) ABA-safe Treiber stack**:
   `treiberTaggedSystem` pairs `head` with a monotonically increasing version tag
   `TaggedPtr = ⟨addr, ver⟩` incremented on every successful `CAS`, parameterized by an arbitrary
   deterministic free-list reuse policy `chooseFree : List ℕ → Option ℕ` (covering FIFO reuse,
   LIFO reuse, fresh-only allocation, and arbitrary index policies). We prove both full
   Herlihy–Wing linearizability (`treiberTagged_isLinearizable`) against `stackSeqSpec V` and
   lock-freedom (`treiberTagged_isLockFree`) over `[Finite P]`.

## Model scope and deviations

* In `treiberTaggedSystem`, the version counter `ver : ℕ` is unbounded (exact mathematical
  monotonicity), abstracting away fixed-width machine-word wraparound.
* Node reuse in `treiberTaggedSystem` is governed by an arbitrary deterministic free-list selector
  `chooseFree : List ℕ → Option ℕ`, so the linearizability and lock-freedom theorems hold
  uniformly across every deterministic reuse schedule without fixing FIFO or LIFO order.

## Main definitions

* `Cslib.Distributed.ConcurrentObjects.TreiberReusableState`,
  `Cslib.Distributed.ConcurrentObjects.treiberReusableStep`,
  `Cslib.Distributed.ConcurrentObjects.treiberReusableSystem`: bare-pointer Treiber stack with
  node-address recycling via `freeList`.
* `Cslib.Distributed.ConcurrentObjects.TreiberReusableAct`,
  `Cslib.Distributed.ConcurrentObjects.treiberAbaActions`,
  `Cslib.Distributed.ConcurrentObjects.treiberAbaState`: explicit 2-thread ABA counterexample
  schedule and reachable state.
* `Cslib.Distributed.ConcurrentObjects.TaggedPtr`,
  `Cslib.Distributed.ConcurrentObjects.TreiberTaggedPhase`,
  `Cslib.Distributed.ConcurrentObjects.TreiberTaggedState`,
  `Cslib.Distributed.ConcurrentObjects.treiberTaggedStep`,
  `Cslib.Distributed.ConcurrentObjects.treiberTaggedSystem`: version-tagged ABA-safe Treiber stack
  under arbitrary free-list address reuse.

## Main results

* `Cslib.Distributed.ConcurrentObjects.exists_treiber_reusableAddr_aba_not_sequentiallyConsistent`:
  explicit reachable 2-thread execution of `treiberReusableSystem Bool ℕ` whose concurrent history
  is not sequentially consistent with respect to `stackSeqSpec ℕ`.
* `Cslib.Distributed.ConcurrentObjects.exists_treiber_reusableAddr_aba_not_linearizable`:
  non-linearizability corollary via `IsLinearizable.isSequentiallyConsistent`.
* `Cslib.Distributed.ConcurrentObjects.treiberTagged_isLockFree`: `treiberTaggedSystem` is
  lock-free over finitely many processes (`[Finite P]`) for every reuse policy `chooseFree`.
* `Cslib.Distributed.ConcurrentObjects.treiberTagged_isLinearizable`: every reachable configuration
  of `treiberTaggedSystem` has a Herlihy–Wing linearizable concurrent history against
  `stackSeqSpec V` for every reuse policy `chooseFree`.

## References

* [R. K. Treiber, *Systems Programming: Coping with Parallelism*][Treiber1986]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
* [D. Hendler, N. Shavit, L. Yerushalmi,
  *A Scalable Lock-Free Stack Algorithm*][HendlerShavitYerushalmi2004]
* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

open Cslib

universe u

/-! ### Part 1: Reusable-address Treiber stack (bare pointer `CAS`) and ABA counterexample -/

/-- Global configuration of Treiber's bare-pointer `CAS` stack with a node-address recycling
`freeList` (`TreiberPhase` is reused directly from `TreiberStack.Basic`). -/
@[ext]
structure TreiberReusableState (P V : Type u) where
  /-- Pool of allocated stack nodes (slots may be overwritten after recycling via `freeList`). -/
  heap : List (StackNode V)
  /-- Queue of freed node indices available for reuse by subsequent `push` allocations. -/
  freeList : List ℕ
  /-- Shared bare (untagged) `CAS` pointer to the current top node. -/
  head : Option ℕ
  /-- Per-process fine-grained execution phase. -/
  threads : P → TreiberPhase V
  /-- Recorded external concurrent invocation/response history on the stack (`Obj = Unit`). -/
  history : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)

/-- Initial empty configuration of the bare-pointer reusable-address Treiber stack. -/
@[expose]
def treiberReusableInit (P V : Type u) : TreiberReusableState P V where
  heap := []
  freeList := []
  head := none
  threads := fun _ => .idle
  history := []

/-- Idle process `p` invokes either `push v` or `pop` on `TreiberReusableState`. -/
@[expose]
def treiberReusableInvoke {P V : Type u} [DecidableEq P]
    (s : TreiberReusableState P V) (p : P) (s' : TreiberReusableState P V) : Prop :=
  s.threads p = .idle ∧
    ((∃ v : V,
        s' = { s with
          threads := Function.update s.threads p (.pushAlloc v)
          history := s.history ++ [.inv p () (.push v)] }) ∨
      s' = { s with
        threads := Function.update s.threads p .popRead
        history := s.history ++ [.inv p () .pop] })

/-- Execute one fine-grained step of active process `p` in the bare-pointer reusable-address
Treiber stack: `pushAlloc` reuses the front address of `freeList` when nonempty (else allocates
fresh), and successful `popCAS` frees `top` onto `freeList`. -/
@[expose]
def treiberReusableStep {P V : Type u} [DecidableEq P]
    (s : TreiberReusableState P V) (p : P) : TreiberReusableState P V × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .pushAlloc v =>
    match s.freeList with
    | addr :: rest =>
      ({ s with
          heap := s.heap.set addr ⟨v, none⟩
          freeList := rest
          threads := Function.update s.threads p (.pushRead v addr) }, false)
    | [] =>
      let addr := s.heap.length
      ({ s with
          heap := s.heap ++ [⟨v, none⟩]
          threads := Function.update s.threads p (.pushRead v addr) }, false)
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
      ({ s with threads := Function.update s.threads p (.pushRead v node) }, false)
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
          freeList := s.freeList ++ [top]
          threads := Function.update s.threads p (.returning (.popRet (some retVal))) }, false)
    else
      ({ s with threads := Function.update s.threads p .popRead }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

private theorem treiberReusableStep_threads_of_ne {P V : Type u} [DecidableEq P]
    (s : TreiberReusableState P V) {p q : P} (hqp : q ≠ p) :
    (treiberReusableStep s p).1.threads q = s.threads q := by
  unfold treiberReusableStep
  split <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- `ProgressSystem` of Treiber's bare-pointer stack with reusable node addresses. -/
@[expose]
def treiberReusableSystem (P V : Type u) [DecidableEq P] : ProgressSystem P where
  State := TreiberReusableState P V
  init := treiberReusableInit P V
  Active s p := s.threads p ≠ .idle
  Invoke := treiberReusableInvoke
  step := treiberReusableStep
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
    | returning resp => simp only [treiberReusableStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [treiberReusableStep, htp]
      (try split) <;> simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp =>
      simp only [treiberReusableStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | pushRead _ _ =>
      simp only [treiberReusableStep, htp, Bool.false_eq_true] at htrue
    | _ =>
      simp only [treiberReusableStep, htp] at htrue
      split at htrue <;> simp only [Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, treiberReusableStep_threads_of_ne s hqp]

/-! ### Explicit 2-thread ABA counterexample witness -/

/-- Executable schedule action for driving `treiberReusableSystem`. -/
inductive TreiberReusableAct (P V : Type u) where
  /-- Idle process `p` invokes `push v`. -/
  | invokePush (p : P) (v : V)
  /-- Idle process `p` invokes `pop`. -/
  | invokePop (p : P)
  /-- Active process `p` executes one implementation step. -/
  | step (p : P)
  deriving @[expose] DecidableEq

/-- Apply one `TreiberReusableAct` when enabled (no-op if disabled), preserving reachability. -/
@[expose]
def applyTreiberReusableAct {P V : Type u} [DecidableEq P]
    (s : TreiberReusableState P V) : TreiberReusableAct P V → TreiberReusableState P V
  | .invokePush p v =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p (.pushAlloc v)
          history := s.history ++ [.inv p () (.push v)] }
    | _ => s
  | .invokePop p =>
    match s.threads p with
    | .idle =>
      { s with
          threads := Function.update s.threads p .popRead
          history := s.history ++ [.inv p () .pop] }
    | _ => s
  | .step p =>
    match s.threads p with
    | .idle => s
    | _ => (treiberReusableStep s p).1

/-- Run a finite schedule on `treiberReusableSystem P V` from `treiberReusableInit P V`. -/
@[expose]
def runTreiberReusable {P V : Type u} [DecidableEq P]
    (acts : List (TreiberReusableAct P V)) : TreiberReusableState P V :=
  acts.foldl applyTreiberReusableAct (treiberReusableInit P V)

private theorem applyTreiberReusableAct_reachable {P V : Type u} [DecidableEq P]
    {s : TreiberReusableState P V} (hs : (treiberReusableSystem P V).Reachable s)
    (act : TreiberReusableAct P V) :
    (treiberReusableSystem P V).Reachable (applyTreiberReusableAct s act) := by
  cases act with
  | invokePush p v =>
    cases htp : s.threads p <;> simp only [applyTreiberReusableAct, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inl ⟨v, rfl⟩⟩
  | invokePop p =>
    cases htp : s.threads p <;> simp only [applyTreiberReusableAct, htp]
    any_goals exact hs
    exact hs.step (lbl := .invoke p) ⟨htp, Or.inr rfl⟩
  | step p =>
    cases htp : s.threads p <;> simp only [applyTreiberReusableAct, htp]
    · exact hs
    all_goals
      exact hs.step (lbl := .exec p (treiberReusableStep s p).2)
        ⟨(by dsimp only [treiberReusableSystem]; rw [htp]; intro h; nomatch h), rfl⟩

/-- Every schedule executed by `runTreiberReusable` produces a reachable configuration of
`treiberReusableSystem P V`. -/
private theorem runTreiberReusable_reachable {P V : Type u} [DecidableEq P]
    (acts : List (TreiberReusableAct P V)) :
    (treiberReusableSystem P V).Reachable (runTreiberReusable acts) := by
  suffices ∀ s, (treiberReusableSystem P V).Reachable s →
      (treiberReusableSystem P V).Reachable (acts.foldl applyTreiberReusableAct s) from
    this _ (ProgressSystem.Reachable.init _)
  intro s hs
  induction acts generalizing s with
  | nil => exact hs
  | cons a rest ih => exact ih _ (applyTreiberReusableAct_reachable hs a)

/-- Explicit 2-thread ABA schedule on `treiberReusableSystem Bool ℕ`:
1. `true` pushes `1` (addr `0`) and pushes `2` (addr `1`, `next = some 0`).
2. `false` invokes `pop`, reads `head = some 1` and `heap[1] = ⟨2, some 0⟩`, and stalls at
   `.popCAS 1 (some 0) 2`.
3. `true` pops `2` (freeing addr `1`), pops `1` (freeing addr `0`), and pushes `3` reusing addr `1`
   with `next = none` (`head = some 1`).
4. `false` resumes `CAS(&head, some 1, some 0)`, which erroneously succeeds: `false` returns a
   duplicate `some 2`, drops `3`, and points `head` to freed addr `0`.
5. `true` pops again and receives the resurrected freed value `some 1`. -/
@[expose]
def treiberAbaActions : List (TreiberReusableAct Bool ℕ) :=
  [ -- `true` pushes `1` (addr 0) then `2` (addr 1, next = some 0)
    .invokePush true 1, .step true, .step true, .step true, .step true,
    .invokePush true 2, .step true, .step true, .step true, .step true,
    -- `false` starts `pop`, reads `head = some 1` and `heap[1] = ⟨2, some 0⟩`, stalls before CAS
    .invokePop false, .step false, .step false,
    -- `true` pops `2` (frees 1), pops `1` (frees 0), pushes `3` (reuses addr 1, next = none)
    .invokePop true, .step true, .step true, .step true, .step true,
    .invokePop true, .step true, .step true, .step true, .step true,
    .invokePush true 3, .step true, .step true, .step true, .step true,
    -- `false` resumes `popCAS 1 (some 0) 2`: erroneously succeeds!
    .step false, .step false,
    -- `true` pops the resurrected freed addr `0` (`some 1`), leaving `head = none` (`3` lost!)
    .invokePop true, .step true, .step true, .step true, .step true ]

/-- Reachable configuration at the end of `treiberAbaActions`. -/
@[expose]
def treiberAbaState : TreiberReusableState Bool ℕ :=
  runTreiberReusable treiberAbaActions

/-- `treiberAbaState` is reachable in `treiberReusableSystem Bool ℕ`. -/
private theorem treiberAbaState_reachable :
    (treiberReusableSystem Bool ℕ).Reachable treiberAbaState :=
  runTreiberReusable_reachable treiberAbaActions

section ABACounterexampleProof

private def isPushOf {P V : Type u} [DecidableEq V] (v : V) :
    Event P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V) → Bool
  | .inv _ () (.push w) => decide (w = v)
  | _ => false

private def isPopOf {P V : Type u} [DecidableEq V] (v : V) :
    Event P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V) → Bool
  | .resp _ () (.popRet (some w)) => decide (w = v)
  | _ => false

private theorem count_pop_le_of_evalMachine {P V : Type u} [DecidableEq V] (v : V) :
    ∀ (stk : List V) (S : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)),
      SeqSpec.evalMachine () stackStep stk S →
      (S.filter (isPopOf v)).length ≤ stk.count v + (S.filter (isPushOf v)).length
  | _, [], _ => Nat.zero_le _
  | _, [.inv _ _ _], _ => by simp [isPopOf]
  | _, [.resp _ _ _], h | _, .inv _ _ _ :: .inv _ _ _ :: _, h | _, .resp _ _ _ :: _ :: _, h =>
    False.elim h
  | stk, .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest, h => by
    obtain ⟨hx₁, hx₂, _, hres, hrest⟩ := h
    cases hx₁; cases hx₂
    have ih := count_pop_le_of_evalMachine v (stackStep stk op).1 rest hrest
    cases op with
    | push w =>
      have hresp : res = .pushAck := hres.symm
      subst hresp
      simp only [stackStep, List.count_cons, List.filter_cons, isPopOf, isPushOf,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      by_cases h : w = v <;> simp [h] at ih ⊢ <;> omega
    | pop =>
      cases stk with
      | nil =>
        have hresp : res = .popRet none := hres.symm
        subst hresp
        simp only [stackStep, List.filter_cons, isPopOf, isPushOf, Bool.false_eq_true,
          ↓reduceIte] at ih ⊢
        exact ih
      | cons w tl =>
        have hresp : res = .popRet (some w) := hres.symm
        subst hresp
        simp only [stackStep, List.count_cons, List.filter_cons, isPopOf, isPushOf,
          Bool.false_eq_true, ↓reduceIte] at ih ⊢
        by_cases h : w = v <;> simp [h] at ih ⊢ <;> omega

private theorem filter_length_bool_split {Obj : Type*} {Op Resp : Obj → Type*}
    (H : History Bool Op Resp) (pred : Event Bool Op Resp → Bool) :
    (H.filter pred).length =
      ((History.procSubhistory H false).filter pred).length +
        ((History.procSubhistory H true).filter pred).length := by
  induction H with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.filter_cons, History.procSubhistory_cons]
    cases hp : e.proc <;> cases hpr : pred e <;> simp [hpr, ih] <;> omega

end ABACounterexampleProof

/-- **Explicit ABA Counterexample on Reusable-Address Treiber Stack** ([Treiber1986];
[MoirShavit2007], §1.3, pp. 1-15–1-16): there exists a reachable 2-thread execution
(`treiberAbaState`) of `treiberReusableSystem Bool ℕ` whose recorded concurrent history is **not**
sequentially consistent with respect to `stackSeqSpec ℕ`. -/
theorem exists_treiber_reusableAddr_aba_not_sequentiallyConsistent :
    ∃ s : TreiberReusableState Bool ℕ,
      (treiberReusableSystem Bool ℕ).Reachable s ∧
      ¬ IsSequentiallyConsistent (fun _ : Unit => stackSeqSpec ℕ) s.history := by
  refine ⟨treiberAbaState, treiberAbaState_reachable, ?_⟩
  rintro ⟨H', ⟨R, hrespR, rfl, hwf'⟩, S, _, hlegS, heqS⟩
  have hwfH : History.WellFormed treiberAbaState.history := fun b => by cases b <;> decide
  have hevH : ∀ b : Bool, (History.procSubhistory treiberAbaState.history b).length % 2 = 0 :=
    fun b => by cases b <;> decide
  have hRp_nil : ∀ b : Bool, History.procSubhistory R b = [] := fun b =>
    History.isRespList_eq_nil_of_isSequential_even (hwfH b) (hevH b) (hrespR.filter _)
      (History.procSubhistory_append treiberAbaState.history R b ▸ hwf' b)
  have heqH : History.Equivalent treiberAbaState.history S := fun b => by
    have hb := heqS b
    rw [History.procSubhistory_complete, History.procSubhistory_append, hRp_nil b,
      List.append_nil] at hb
    rw [← hb]
    exact (History.complete_eq_self_of_isSequential_even (hwfH b) (hevH b)).symm
  have hleg0 := hlegS ()
  rw [History.objSubhistory_eq_self_of_forall_obj (fun _ _ => rfl),
    mem_stackSeqSpec_allowed] at hleg0
  have hbound := count_pop_le_of_evalMachine 2 [] S hleg0
  have hpop_eq :
      (S.filter (isPopOf 2)).length = (treiberAbaState.history.filter (isPopOf 2)).length := by
    rw [filter_length_bool_split S, filter_length_bool_split treiberAbaState.history,
      heqH false, heqH true]
  have hpush_eq :
      (S.filter (isPushOf 2)).length = (treiberAbaState.history.filter (isPushOf 2)).length := by
    rw [filter_length_bool_split S, filter_length_bool_split treiberAbaState.history,
      heqH false, heqH true]
  rw [hpop_eq, hpush_eq] at hbound
  have hpop2 : (treiberAbaState.history.filter (isPopOf 2)).length = 2 := by decide
  have hpush1 : (treiberAbaState.history.filter (isPushOf 2)).length = 1 := by decide
  simp only [hpop2, hpush1, List.count_nil] at hbound
  omega

/-- **Explicit ABA Non-Linearizability Witness on Reusable-Address Treiber Stack** ([Treiber1986];
[MoirShavit2007], §1.3, pp. 1-15–1-16): corollary of
`exists_treiber_reusableAddr_aba_not_sequentiallyConsistent` via
`IsLinearizable.isSequentiallyConsistent`. -/
theorem exists_treiber_reusableAddr_aba_not_linearizable :
    ∃ s : TreiberReusableState Bool ℕ,
      (treiberReusableSystem Bool ℕ).Reachable s ∧
      ¬ IsLinearizable (fun _ : Unit => stackSeqSpec ℕ) s.history :=
  let ⟨s, hr, hsc⟩ := exists_treiber_reusableAddr_aba_not_sequentiallyConsistent
  ⟨s, hr, fun hlin => hsc hlin.isSequentiallyConsistent⟩

/-! ### Part 2: Version-tagged (ABA-safe) Treiber stack under arbitrary address reuse -/

/-- Version-tagged optional heap pointer `(addr, ver)` for ABA-safe `CAS`
([Treiber1986]; [MoirShavit2007], §1.3, p. 1-16). -/
@[ext]
structure TaggedPtr where
  /-- Optional heap index of the target node (`none` when empty). -/
  addr : Option ℕ
  /-- Monotonically increasing version tag incremented on every successful `CAS`. -/
  ver : ℕ
  deriving @[expose] DecidableEq

/-- Fine-grained local execution phase of a thread in the version-tagged Treiber stack. -/
inductive TreiberTaggedPhase (V : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- Invoked `push val`: ready to allocate or reuse a node from `freeList`. -/
  | pushAlloc (val : V)
  /-- Allocated/reused node `node`: ready to read `top := head` and link `heap[node].next`. -/
  | pushRead (val : V) (node : ℕ)
  /-- Linked `heap[node] = ⟨val, expected.addr⟩`: ready for versioned
  `CAS(&head, expected, ⟨some node, expected.ver + 1⟩)`. -/
  | pushCAS (val : V) (node : ℕ) (expected : TaggedPtr)
  /-- Invoked `pop`: ready to read `head = ⟨addr, ver⟩` (linearizing if `addr = none`). -/
  | popRead
  /-- Observed `head = ⟨some top, ver⟩`: ready to read `heap[top]`. -/
  | popNext (top : ℕ) (ver : ℕ)
  /-- Read `heap[top] = ⟨retVal, nxt⟩`: ready for versioned
  `CAS(&head, ⟨some top, ver⟩, ⟨nxt, ver + 1⟩)`. -/
  | popCAS (top : ℕ) (ver : ℕ) (nxt : Option ℕ) (retVal : V)
  /-- Operation has linearized with `resp`; ready to emit `.resp` into `history`. -/
  | returning (resp : StackResp V)
  deriving @[expose] DecidableEq

/-- Global configuration of the ABA-safe version-tagged Treiber stack with arbitrary node-address
recycling via `freeList`. -/
@[ext]
structure TreiberTaggedState (P V : Type u) where
  /-- Reusable pool of stack nodes. -/
  heap : List (StackNode V)
  /-- Freed node indices available for arbitrary reuse by `pushAlloc`. -/
  freeList : List ℕ
  /-- Shared version-tagged `CAS` pointer to the current top node. -/
  head : TaggedPtr
  /-- Per-process fine-grained execution phase. -/
  threads : P → TreiberTaggedPhase V
  /-- Recorded external concurrent invocation/response history on the stack (`Obj = Unit`). -/
  history : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)

/-- Initial empty configuration of the version-tagged Treiber stack (`head = ⟨none, 0⟩`). -/
@[expose]
def treiberTaggedInit (P V : Type u) : TreiberTaggedState P V where
  heap := []
  freeList := []
  head := ⟨none, 0⟩
  threads := fun _ => .idle
  history := []

/-- Idle process `p` invokes either `push v` or `pop` on `TreiberTaggedState`. -/
@[expose]
def treiberTaggedInvoke {P V : Type u} [DecidableEq P]
    (s : TreiberTaggedState P V) (p : P) (s' : TreiberTaggedState P V) : Prop :=
  s.threads p = .idle ∧
    ((∃ v : V,
        s' = { s with
          threads := Function.update s.threads p (.pushAlloc v)
          history := s.history ++ [.inv p () (.push v)] }) ∨
      s' = { s with
        threads := Function.update s.threads p .popRead
        history := s.history ++ [.inv p () .pop] })

/-- Execute one fine-grained step of active process `p` in the version-tagged Treiber stack under
an arbitrary deterministic free-list reuse selector `chooseFree : List ℕ → Option ℕ`: when
`chooseFree s.freeList = some idx` and `s.freeList[idx]? = some addr`, `pushAlloc` reuses `addr`
and removes index `idx` from `freeList`; otherwise it allocates a fresh slot `s.heap.length`.
Every successful `CAS` increments `head.ver` by `1`. -/
@[expose]
def treiberTaggedStep {P V : Type u} [DecidableEq P] (chooseFree : List ℕ → Option ℕ)
    (s : TreiberTaggedState P V) (p : P) : TreiberTaggedState P V × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .pushAlloc v =>
    match chooseFree s.freeList with
    | some idx =>
      match s.freeList[idx]? with
      | some addr =>
        ({ s with
            heap := s.heap.set addr ⟨v, none⟩
            freeList := s.freeList.eraseIdx idx
            threads := Function.update s.threads p (.pushRead v addr) }, false)
      | none =>
        let addr := s.heap.length
        ({ s with
            heap := s.heap ++ [⟨v, none⟩]
            threads := Function.update s.threads p (.pushRead v addr) }, false)
    | none =>
      let addr := s.heap.length
      ({ s with
          heap := s.heap ++ [⟨v, none⟩]
          threads := Function.update s.threads p (.pushRead v addr) }, false)
  | .pushRead v node =>
    let top := s.head
    ({ s with
        heap := s.heap.set node ⟨v, top.addr⟩
        threads := Function.update s.threads p (.pushCAS v node top) }, false)
  | .pushCAS v node expected =>
    if s.head = expected then
      ({ s with
          head := ⟨some node, expected.ver + 1⟩
          threads := Function.update s.threads p (.returning .pushAck) }, false)
    else
      ({ s with threads := Function.update s.threads p (.pushRead v node) }, false)
  | .popRead =>
    match s.head.addr with
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.popRet none)) }, false)
    | some top =>
      ({ s with threads := Function.update s.threads p (.popNext top s.head.ver) }, false)
  | .popNext top ver =>
    match s.heap[top]? with
    | some nd =>
      ({ s with threads := Function.update s.threads p (.popCAS top ver nd.next nd.val) }, false)
    | none =>
      ({ s with threads := Function.update s.threads p (.returning (.popRet none)) }, false)
  | .popCAS top ver nxt retVal =>
    if s.head = ⟨some top, ver⟩ then
      ({ s with
          head := ⟨nxt, ver + 1⟩
          freeList := s.freeList ++ [top]
          threads := Function.update s.threads p (.returning (.popRet (some retVal))) }, false)
    else
      ({ s with threads := Function.update s.threads p .popRead }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

private theorem treiberTaggedStep_threads_of_ne {P V : Type u} [DecidableEq P]
    (chooseFree : List ℕ → Option ℕ) (s : TreiberTaggedState P V) {p q : P} (hqp : q ≠ p) :
    (treiberTaggedStep chooseFree s p).1.threads q = s.threads q := by
  unfold treiberTaggedStep
  split <;> (try split) <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- `ProgressSystem` of the version-tagged ABA-safe Treiber stack under free-list reuse policy
`chooseFree`. -/
@[expose]
def treiberTaggedSystem (P V : Type u) [DecidableEq P] (chooseFree : List ℕ → Option ℕ) :
    ProgressSystem P where
  State := TreiberTaggedState P V
  init := treiberTaggedInit P V
  Active s p := s.threads p ≠ .idle
  Invoke := treiberTaggedInvoke
  step := treiberTaggedStep chooseFree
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
    | returning resp => simp only [treiberTaggedStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [treiberTaggedStep, htp]
      (try split) <;> (try split) <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp =>
      simp only [treiberTaggedStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | pushRead _ _ =>
      simp only [treiberTaggedStep, htp, Bool.false_eq_true] at htrue
    | _ =>
      simp only [treiberTaggedStep, htp] at htrue
      split at htrue <;> (try split at htrue) <;> simp only [Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, treiberTaggedStep_threads_of_ne chooseFree s hqp]

/-! ### Lock-freedom of the version-tagged Treiber stack -/

section TaggedLockFreeProof

private def TreiberTaggedPhase.IsReturning {V : Type u} : TreiberTaggedPhase V → Prop
  | .returning _ => True
  | _ => False

private def TreiberTaggedPhase.rank {V : Type u} (head : TaggedPtr) : TreiberTaggedPhase V → ℕ
  | .idle => 0
  | .returning _ => 0
  | .pushCAS _ _ exp => if head = exp then 1 else 4
  | .popCAS top ver _ _ => if head = ⟨some top, ver⟩ then 1 else 4
  | .popNext top ver => if head = ⟨some top, ver⟩ then 2 else 5
  | .pushRead _ _ => 3
  | .popRead => 3
  | .pushAlloc _ => 4

private theorem treiberTaggedStep_head_ne {P V : Type u} [DecidableEq P]
    {chooseFree : List ℕ → Option ℕ} {s : TreiberTaggedState P V} {p : P}
    (hne : (treiberTaggedStep chooseFree s p).1.head ≠ s.head) :
    ((treiberTaggedStep chooseFree s p).1.threads p).IsReturning := by
  cases htp : s.threads p with
  | pushCAS v node exp =>
    by_cases hc : s.head = exp
    · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, Function.update_self,
        TreiberTaggedPhase.IsReturning]
    · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | popCAS top ver nxt retVal =>
    by_cases hc : s.head = ⟨some top, ver⟩
    · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, Function.update_self,
        TreiberTaggedPhase.IsReturning]
    · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | _ =>
    simp only [treiberTaggedStep, htp] at hne
    (try split at hne) <;> (try split at hne) <;> simp only [ne_eq, not_true_eq_false] at hne

end TaggedLockFreeProof

/-- **Lock-Freedom of the Version-Tagged ABA-Safe Treiber Stack** ([Treiber1986]; [MoirShavit2007],
§1.3, pp. 1-15–1-16): `treiberTaggedSystem P V chooseFree` is lock-free over finitely many processes
(`[Finite P]`) under every deterministic free-list reuse policy `chooseFree`. -/
theorem treiberTagged_isLockFree (P V : Type u) [DecidableEq P] [Finite P]
    (chooseFree : List ℕ → Option ℕ) :
    (treiberTaggedSystem P V chooseFree).IsLockFree := by
  refine ProgressSystem.isLockFree_of_bounded_shared_changes
    (sys := treiberTaggedSystem P V chooseFree)
    (shared := TreiberTaggedState.head)
    (Committed := fun s p => (s.threads p).IsReturning)
    (rank := fun s p => TreiberTaggedPhase.rank s.head (s.threads p))
    (fun _ _ hne => treiberTaggedStep_head_ne hne)
    (fun {s p q} _ _ hqp hcomm => by
      change ((treiberTaggedStep chooseFree s p).1.threads q).IsReturning
      rw [treiberTaggedStep_threads_of_ne chooseFree s hqp]
      exact hcomm)
    (fun {s p} _ hcomm => by
      cases htp : s.threads p <;>
        simp_all [treiberTaggedSystem, treiberTaggedStep, TreiberTaggedPhase.IsReturning])
    ?_ ?_
  · intro s p hact hfalse hsh
    dsimp only [treiberTaggedSystem] at hact hfalse hsh ⊢
    rw [hsh]
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [treiberTaggedStep, htp, Bool.true_eq_false] at hfalse
    | pushCAS v node exp =>
      by_cases hc : s.head = exp
      · have hv := congrArg TaggedPtr.ver hsh
        simp only [treiberTaggedStep, htp, hc, ↓reduceIte] at hv
        omega
      · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, Function.update_self,
          TreiberTaggedPhase.rank]
        omega
    | popCAS top ver nxt retVal =>
      by_cases hc : s.head = ⟨some top, ver⟩
      · have hv := congrArg TaggedPtr.ver hsh
        simp only [treiberTaggedStep, htp, hc, ↓reduceIte] at hv
        omega
      · simp only [treiberTaggedStep, htp, hc, ↓reduceIte, Function.update_self,
          TreiberTaggedPhase.rank]
        omega
    | popRead =>
      cases hh : s.head.addr with
      | none =>
        simp only [treiberTaggedStep, htp, hh, Function.update_self, TreiberTaggedPhase.rank]
        omega
      | some top =>
        have hhd : s.head = ⟨some top, s.head.ver⟩ := TaggedPtr.ext hh rfl
        simp only [treiberTaggedStep, htp, hh, Function.update_self, TreiberTaggedPhase.rank,
          ← hhd, ↓reduceIte]
        omega
    | _ =>
      simp only [treiberTaggedStep, htp]
      (try split) <;> (try split) <;> simp only [Function.update_self, TreiberTaggedPhase.rank] <;>
        (try split_ifs) <;> omega
  · intro s p q _ _ hsh hqp
    dsimp only [treiberTaggedSystem] at hsh ⊢
    rw [hsh, treiberTaggedStep_threads_of_ne chooseFree s hqp]

/-! ### Herlihy–Wing linearizability of the version-tagged Treiber stack -/

section TaggedLinearizabilityProof

private def TreiberTaggedPhase.OwnsNode {V : Type u} : TreiberTaggedPhase V → ℕ → Prop
  | .pushRead _ n, node => n = node
  | .pushCAS _ n _, node => n = node
  | _, _ => False

private def TreiberTaggedPhase.toHistPhase {V : Type u} :
    TreiberTaggedPhase V → ProcHistPhase (StackOp V) (StackResp V)
  | .idle => .idle
  | .pushAlloc v | .pushRead v _ | .pushCAS v _ _ => .pending (.push v)
  | .popRead | .popNext _ _ | .popCAS _ _ _ _ => .pending .pop
  | .returning resp => .linearized resp

/-- Full forward-simulation invariant for `TreiberTaggedState`, combining pairwise disjointness of
`(spine, freeList, ownedNodes)` with version monotonicity for `popNext`/`popCAS` and
`LinearizationSim`. -/
private structure TaggedWitness {P V : Type u} [DecidableEq P]
    (s : TreiberTaggedState P V) (spine : List ℕ) : Prop where
  validSpine : StackSpine s.heap s.head.addr spine
  spineNodup : spine.Nodup
  free_lt : ∀ i ∈ s.freeList, i < s.heap.length
  free_nodup : s.freeList.Nodup
  free_disj_spine : ∀ i ∈ s.freeList, i ∉ spine
  own_lt : ∀ p n, (s.threads p).OwnsNode n → n < s.heap.length
  own_not_spine : ∀ p n, (s.threads p).OwnsNode n → n ∉ spine
  own_not_free : ∀ p n, (s.threads p).OwnsNode n → n ∉ s.freeList
  own_uniq : ∀ p q n, (s.threads p).OwnsNode n → (s.threads q).OwnsNode n → p = q
  pushCAS_nd : ∀ p v n exp, s.threads p = .pushCAS v n exp → s.heap[n]? = some ⟨v, exp.addr⟩
  popNext_ok : ∀ p top ver, s.threads p = .popNext top ver →
    top < s.heap.length ∧ ver ≤ s.head.ver ∧ (ver = s.head.ver → s.head = ⟨some top, ver⟩)
  popCAS_ok : ∀ p top ver nxt val, s.threads p = .popCAS top ver nxt val →
    ver ≤ s.head.ver ∧
      (ver = s.head.ver → s.head = ⟨some top, ver⟩ ∧ s.heap[top]? = some ⟨val, nxt⟩)
  sim : LinearizationSim stackStep ([] : List V) s.history (stackSpineVals s.heap spine)
    (fun p => (s.threads p).toHistPhase)

private def TaggedInv {P V : Type u} [DecidableEq P] (s : TreiberTaggedState P V) : Prop :=
  ∃ spine, TaggedWitness s spine

/-- Shared helper for heap writes outside `spine` (`pushAlloc` reuse/fresh and `pushRead`),
preserving `validSpine`, `popNext_ok`, `popCAS_ok`, and `LinearizationSim`. -/
private theorem TaggedWitness.update_heap_outside_spine {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {heap' : List (StackNode V)} {freeList' : List ℕ} {p : P} (ph : TreiberTaggedPhase V)
    (hlen : s.heap.length ≤ heap'.length)
    (hsp_eq : ∀ i ∈ spine, heap'[i]? = s.heap[i]?)
    (hfree_sub : ∀ i ∈ freeList', i ∈ s.freeList)
    (hfree_nodup' : freeList'.Nodup)
    (hown_lt' : ∀ q n, (Function.update s.threads p ph q).OwnsNode n → n < heap'.length)
    (hown_not_sp' : ∀ q n, (Function.update s.threads p ph q).OwnsNode n → n ∉ spine)
    (hown_not_fr' : ∀ q n, (Function.update s.threads p ph q).OwnsNode n → n ∉ freeList')
    (hown_uniq' : ∀ q₁ q₂ n, (Function.update s.threads p ph q₁).OwnsNode n →
      (Function.update s.threads p ph q₂).OwnsNode n → q₁ = q₂)
    (hpc' : ∀ q wv n exp, Function.update s.threads p ph q = .pushCAS wv n exp →
      heap'[n]? = some ⟨wv, exp.addr⟩)
    (hph_hist : ph.toHistPhase = (s.threads p).toHistPhase)
    (hnot_pn : ∀ t ver, ph ≠ .popNext t ver := by exact nofun)
    (hnot_pc : ∀ t ver nx vl, ph ≠ .popCAS t ver nx vl := by exact nofun) :
    TaggedInv
      { s with heap := heap', freeList := freeList',
               threads := Function.update s.threads p ph } := by
  have hsp' := w.validSpine.congr_heap (heap₂ := heap') hsp_eq
  refine ⟨spine, hsp'.1, w.spineNodup,
    fun i hi => Nat.lt_of_lt_of_le (w.free_lt i (hfree_sub i hi)) hlen, hfree_nodup',
    fun i hi => w.free_disj_spine i (hfree_sub i hi),
    hown_lt', hown_not_sp', hown_not_fr', hown_uniq', hpc',
    fun q top ver hq => ?_, fun q top ver nxt val hq => ?_,
    w.sim.congr hsp'.2.symm fun q => by by_cases hqp : q = p <;> simp [hqp, hph_hist]⟩
  · have hqp : q ≠ p := fun h => hnot_pn top ver (by simpa [h] using hq)
    obtain ⟨hlt, hv, heq⟩ := w.popNext_ok q top ver (by simpa [hqp] using hq)
    exact ⟨Nat.lt_of_lt_of_le hlt hlen, hv, heq⟩
  · have hqp : q ≠ p := fun h => hnot_pc top ver nxt val (by simpa [h] using hq)
    obtain ⟨hv, heq⟩ := w.popCAS_ok q top ver nxt val (by simpa [hqp] using hq)
    refine ⟨hv, fun hveq => ?_⟩
    obtain ⟨hhead, hnd⟩ := heq hveq
    have haddr : s.head.addr = some top := congrArg TaggedPtr.addr hhead
    obtain ⟨_, _, hsp_c, _, _, _⟩ :=
      (haddr ▸ w.validSpine : StackSpine s.heap (some top) spine).eq_cons_of_some
    exact ⟨hhead, (hsp_eq top (hsp_c ▸ List.mem_cons_self)).trans hnd⟩

/-- Shared helper for version-incrementing CAS linearization points (`pushCAS` and `popCAS`),
invalidating every other thread's cached `ver ≤ s.head.ver` against `s.head.ver + 1`. -/
private theorem TaggedWitness.cas_step {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine spine' : List ℕ} (w : TaggedWitness s spine)
    {headAddr' : Option ℕ} {freeList' : List ℕ} {p : P} {op : StackOp V} {resp : StackResp V}
    (hsp' : StackSpine s.heap headAddr' spine') (hnd' : spine'.Nodup)
    (hfree_lt' : ∀ i ∈ freeList', i < s.heap.length)
    (hfree_nodup' : freeList'.Nodup)
    (hfree_disj' : ∀ i ∈ freeList', i ∉ spine')
    (hown_not_sp' : ∀ q ≠ p, ∀ n, (s.threads q).OwnsNode n → n ∉ spine')
    (hown_not_fr' : ∀ q ≠ p, ∀ n, (s.threads q).OwnsNode n → n ∉ freeList')
    (hp_hist : (s.threads p).toHistPhase = .pending op)
    (hstep_stk :
      stackStep (stackSpineVals s.heap spine) op = (stackSpineVals s.heap spine', resp)) :
    TaggedInv
      { s with
        head := ⟨headAddr', s.head.ver + 1⟩
        freeList := freeList'
        threads := Function.update s.threads p (.returning resp) } := by
  have hsub {q n} (hq : (Function.update s.threads p (.returning resp) q).OwnsNode n) :
      q ≠ p ∧ (s.threads q).OwnsNode n :=
    (eq_or_ne q p).elim (fun hqp => by simp [hqp, TreiberTaggedPhase.OwnsNode] at hq)
      fun hqp => ⟨hqp, by simpa [hqp] using hq⟩
  refine ⟨spine', hsp', hnd', hfree_lt', hfree_nodup', hfree_disj',
    fun q n hq => w.own_lt q n (hsub hq).2,
    fun q n hq => hown_not_sp' q (hsub hq).1 n (hsub hq).2,
    fun q n hq => hown_not_fr' q (hsub hq).1 n (hsub hq).2,
    fun q₁ q₂ n h₁ h₂ => w.own_uniq q₁ q₂ n (hsub h₁).2 (hsub h₂).2,
    fun q wv n e hq =>
      have hqp : q ≠ p := fun h => by simp [h] at hq
      w.pushCAS_nd q wv n e (by simpa [hqp] using hq),
    fun q t' v' hq =>
      have hqp : q ≠ p := fun h => by simp [h] at hq
      have ⟨hlt, hv, _⟩ := w.popNext_ok q t' v' (by simpa [hqp] using hq)
      ⟨hlt, by dsimp only; omega, fun heq => by dsimp only at heq; omega⟩,
    fun q t' v' nx' vl' hq =>
      have hqp : q ≠ p := fun h => by simp [h] at hq
      have ⟨hv, _⟩ := w.popCAS_ok q t' v' nx' vl' (by simpa [hqp] using hq)
      ⟨by dsimp only; omega, fun heq => by dsimp only at heq; omega⟩,
    (w.sim.linearize hp_hist hstep_stk).congr rfl fun q => by
      by_cases hqp : q = p <;> simp [hqp, TreiberTaggedPhase.toHistPhase]⟩

/-- Shared ownership helper for both node-allocation branches (`pushAlloc` reuse and fresh append),
where `p` transitions from `.pushAlloc v` to `.pushRead v addr` with a newly exclusively owned slot
`addr` disjoint from `spine`, `freeList'`, and every other thread's owned nodes. -/
private theorem TaggedWitness.alloc_node {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {heap' : List (StackNode V)} {freeList' : List ℕ} {p : P} {v : V} {addr : ℕ}
    (htp : s.threads p = .pushAlloc v) (hlen : s.heap.length ≤ heap'.length)
    (hsp_eq : ∀ i ∈ spine, heap'[i]? = s.heap[i]?)
    (hfree_sub : ∀ i ∈ freeList', i ∈ s.freeList) (hfree_nodup' : freeList'.Nodup)
    (haddr_lt : addr < heap'.length) (haddr_not_sp : addr ∉ spine)
    (haddr_not_fr : addr ∉ freeList')
    (haddr_not_own : ∀ q, ¬ (s.threads q).OwnsNode addr)
    (hown_heap : ∀ q n, (s.threads q).OwnsNode n → heap'[n]? = s.heap[n]?) :
    TaggedInv
      { s with heap := heap', freeList := freeList',
               threads := Function.update s.threads p (.pushRead v addr) } := by
  have hown {q n} (hq : (Function.update s.threads p (.pushRead v addr) q).OwnsNode n) :
      (q = p ∧ n = addr) ∨ (q ≠ p ∧ (s.threads q).OwnsNode n) :=
    (eq_or_ne q p).elim
      (fun hqp => Or.inl ⟨hqp,
        (by simpa [hqp, TreiberTaggedPhase.OwnsNode] using hq : addr = n).symm⟩)
      fun hqp => Or.inr ⟨hqp, by simpa [hqp] using hq⟩
  exact w.update_heap_outside_spine (.pushRead v addr) hlen hsp_eq hfree_sub hfree_nodup'
    (fun q n hq => (hown hq).elim (fun h => h.2 ▸ haddr_lt)
      fun h => Nat.lt_of_lt_of_le (w.own_lt q n h.2) hlen)
    (fun q n hq => (hown hq).elim (fun h => h.2 ▸ haddr_not_sp) fun h => w.own_not_spine q n h.2)
    (fun q n hq hm => (hown hq).elim (fun h => haddr_not_fr (h.2 ▸ hm))
      fun h => w.own_not_free q n h.2 (hfree_sub n hm))
    (fun q₁ q₂ n h₁ h₂ => (hown h₁).elim
      (fun ⟨rfl, hn₁⟩ => (hown h₂).elim (fun ⟨rfl, _⟩ => rfl)
        fun h => absurd (hn₁ ▸ h.2) (haddr_not_own q₂))
      fun ⟨_, h₁'⟩ => (hown h₂).elim (fun ⟨_, hn₂⟩ => absurd (hn₂ ▸ h₁') (haddr_not_own q₁))
        fun h => w.own_uniq q₁ q₂ n h₁' h.2)
    (fun q wv n exp hq =>
      have hqp : q ≠ p := fun h => by simp [h] at hq
      have hq' : s.threads q = .pushCAS wv n exp := by simpa [hqp] using hq
      (hown_heap q n (hq' ▸ rfl)).trans (w.pushCAS_nd q wv n exp hq'))
    (htp ▸ rfl)

private theorem taggedWitness_alloc_reuse {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} {v : V} {idx addr : ℕ} (htp : s.threads p = .pushAlloc v)
    (hget : s.freeList[idx]? = some addr) :
    TaggedInv
      { s with
        heap := s.heap.set addr ⟨v, none⟩
        freeList := s.freeList.eraseIdx idx
        threads := Function.update s.threads p (.pushRead v addr) } :=
  have hmem := List.mem_of_getElem? hget
  have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
  w.alloc_node htp (by rw [List.length_set])
    (fun i hi => List.getElem?_set_ne fun (h : addr = i) => w.free_disj_spine addr hmem (h ▸ hi))
    (fun _ => List.mem_of_mem_eraseIdx) (w.free_nodup.eraseIdx _)
    ((List.length_set ..).symm ▸ w.free_lt addr hmem) (w.free_disj_spine addr hmem)
    (heq ▸ (List.nodup_cons.mp ((List.getElem_cons_eraseIdx_perm hlt).nodup_iff.mpr
      w.free_nodup)).1)
    (fun q hq => w.own_not_free q addr hq hmem)
    (fun q n hq => List.getElem?_set_ne fun (h : addr = n) => w.own_not_free q n hq (h ▸ hmem))

private theorem taggedWitness_alloc_fresh {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} {v : V} (htp : s.threads p = .pushAlloc v) :
    TaggedInv
      { s with
        heap := s.heap ++ [⟨v, none⟩]
        threads := Function.update s.threads p (.pushRead v s.heap.length) } :=
  have hlen : (s.heap ++ [(⟨v, none⟩ : StackNode V)]).length = s.heap.length + 1 :=
    List.length_append ..
  w.alloc_node htp (hlen ▸ Nat.le_succ _)
    (fun i hi => List.getElem?_append_left (w.validSpine.mem_lt i hi))
    (fun _ h => h) w.free_nodup (hlen ▸ Nat.lt_succ_self _)
    (fun hm => Nat.ne_of_lt (w.validSpine.mem_lt _ hm) rfl)
    (fun hm => Nat.ne_of_lt (w.free_lt _ hm) rfl)
    (fun q hq => Nat.ne_of_lt (w.own_lt q _ hq) rfl)
    (fun q n hq => List.getElem?_append_left (w.own_lt q n hq))

private theorem TreiberTaggedPhase.ownsNode_update {P V : Type u} [DecidableEq P]
    {f : P → TreiberTaggedPhase V} {p q : P} {ph : TreiberTaggedPhase V} {n : ℕ}
    (hq : (Function.update f p ph q).OwnsNode n) :
    (q = p ∧ ph.OwnsNode n) ∨ (q ≠ p ∧ (f q).OwnsNode n) :=
  (eq_or_ne q p).elim (fun h => Or.inl ⟨h, by simpa [h] using hq⟩)
    fun h => Or.inr ⟨h, by simpa [h] using hq⟩

private theorem taggedWitness_pushRead {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} {v : V} {node : ℕ} (htp : s.threads p = .pushRead v node) :
    TaggedInv
      { s with
        heap := s.heap.set node ⟨v, s.head.addr⟩
        threads := Function.update s.threads p (.pushCAS v node s.head) } :=
  have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
  have hown {q n} (hq : (Function.update s.threads p (.pushCAS v node s.head) q).OwnsNode n) :=
    (TreiberTaggedPhase.ownsNode_update hq).elim (fun ⟨rfl, hn⟩ => htp.symm ▸ hn) (·.2)
  w.update_heap_outside_spine (.pushCAS v node s.head) (by rw [List.length_set])
    (fun i hi => List.getElem?_set_ne fun (h : node = i) => w.own_not_spine p node hp_own (h ▸ hi))
    (fun _ h => h) w.free_nodup (fun q n hq => (List.length_set ..).symm ▸ w.own_lt q n (hown hq))
    (fun q n hq => w.own_not_spine q n (hown hq)) (fun q n hq => w.own_not_free q n (hown hq))
    (fun q₁ q₂ n h₁ h₂ => w.own_uniq q₁ q₂ n (hown h₁) (hown h₂))
    (fun q wv n exp hq => (eq_or_ne q p).elim
      (fun hqp => by
        obtain ⟨rfl, rfl, rfl⟩ := TreiberTaggedPhase.pushCAS.inj (by simpa [hqp] using hq)
        exact List.getElem?_set_self (w.own_lt p node hp_own))
      fun hqp => have hq' : s.threads q = .pushCAS wv n exp := by simpa [hqp] using hq
        (List.getElem?_set_ne fun (h : node = n) =>
          hqp (w.own_uniq q p n (hq' ▸ rfl) (h ▸ hp_own))).trans (w.pushCAS_nd q wv n exp hq'))
    (htp ▸ rfl)

private theorem taggedWitness_pushCAS_succ {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} {v : V} {node : ℕ} {exp : TaggedPtr}
    (htp : s.threads p = .pushCAS v node exp) (hc : s.head = exp) :
    TaggedInv
      { s with
        head := ⟨some node, exp.ver + 1⟩
        threads := Function.update s.threads p (.returning .pushAck) } := by
  have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
  have hnd_eq := w.pushCAS_nd p v node exp htp
  rw [← congrArg TaggedPtr.ver hc]
  exact w.cas_step (spine' := node :: spine) (op := .push v) (resp := .pushAck)
    ⟨rfl, w.own_lt p node hp_own, ⟨v, exp.addr⟩, hnd_eq,
      (congrArg TaggedPtr.addr hc) ▸ w.validSpine⟩
    (List.nodup_cons.mpr ⟨w.own_not_spine p node hp_own, w.spineNodup⟩)
    w.free_lt w.free_nodup
    (fun i hi hm => (List.mem_cons.mp hm).elim
      (fun h => w.own_not_free p node hp_own (h ▸ hi)) (w.free_disj_spine i hi))
    (fun q hqp n hq hm => (List.mem_cons.mp hm).elim
      (fun h => hqp (w.own_uniq q p n hq (h ▸ hp_own))) (w.own_not_spine q n hq))
    (fun q _ n hq => w.own_not_free q n hq) (htp ▸ rfl)
    (by simp only [stackStep, stackSpineVals, List.filterMap_cons, hnd_eq, Option.map_some])

private theorem taggedWitness_popCAS_succ {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} {top ver : ℕ} {nxt : Option ℕ} {retVal : V}
    (htp : s.threads p = .popCAS top ver nxt retVal) (hc : s.head = ⟨some top, ver⟩) :
    TaggedInv
      { s with
        head := ⟨nxt, ver + 1⟩
        freeList := s.freeList ++ [top]
        threads := Function.update s.threads p (.returning (.popRet (some retVal))) } := by
  have hnd_top := ((w.popCAS_ok p top ver nxt retVal htp).2 (congrArg TaggedPtr.ver hc.symm)).2
  obtain ⟨rest, _, rfl, htop_lt, hnd', hsp_rest⟩ :=
    ((show s.head.addr = some top from congrArg TaggedPtr.addr hc) ▸ w.validSpine :
      StackSpine s.heap (some top) spine).eq_cons_of_some
  cases hnd_top.symm.trans hnd'
  rw [show ver = s.head.ver from congrArg TaggedPtr.ver hc.symm]
  exact w.cas_step (spine' := rest) (op := .pop) (resp := .popRet (some retVal))
    hsp_rest (List.nodup_cons.mp w.spineNodup).2
    (fun i hi => (List.mem_append.mp hi).elim (w.free_lt i)
      fun h => List.mem_singleton.mp h ▸ htop_lt)
    (List.nodup_append.mpr ⟨w.free_nodup, List.nodup_singleton _, fun x hx y hy h =>
      w.free_disj_spine x hx (h ▸ List.mem_singleton.mp hy ▸ List.mem_cons_self)⟩)
    (fun i hi => (List.mem_append.mp hi).elim
      (fun hm hr => w.free_disj_spine i hm (List.mem_cons_of_mem _ hr))
      fun h => List.mem_singleton.mp h ▸ (List.nodup_cons.mp w.spineNodup).1)
    (fun q _ n hq hm => w.own_not_spine q n hq (List.mem_cons_of_mem _ hm))
    (fun q _ n hq hm => (List.mem_append.mp hm).elim (w.own_not_free q n hq)
      fun h => w.own_not_spine q n hq (List.mem_singleton.mp h ▸ List.mem_cons_self))
    (htp ▸ rfl)
    (by simp only [stackSpineVals, List.filterMap_cons, hnd_top, Option.map_some, stackStep])

private theorem taggedWitness_update_threads_same_own {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} (ph : TreiberTaggedPhase V)
    {hist' : History P (fun _ : Unit => StackOp V) (fun _ : Unit => StackResp V)}
    (hown : ∀ n, ph.OwnsNode n → (s.threads p).OwnsNode n)
    (hpc : ∀ wv n e, ph = .pushCAS wv n e → s.heap[n]? = some ⟨wv, e.addr⟩ := by exact nofun)
    (hpn : ∀ t ver, ph = .popNext t ver →
      t < s.heap.length ∧ ver ≤ s.head.ver ∧ (ver = s.head.ver → s.head = ⟨some t, ver⟩) := by
      exact nofun)
    (hpopc : ∀ t ver nx vl, ph = .popCAS t ver nx vl →
      ver ≤ s.head.ver ∧ (ver = s.head.ver → s.head = ⟨some t, ver⟩ ∧ s.heap[t]? = some ⟨vl, nx⟩) :=
      by exact nofun)
    (hsim' : LinearizationSim stackStep ([] : List V) hist' (stackSpineVals s.heap spine)
      (fun q => (Function.update s.threads p ph q).toHistPhase)) :
    TaggedInv { s with threads := Function.update s.threads p ph, history := hist' } := by
  have hsub {q n} (hq : (Function.update s.threads p ph q).OwnsNode n) :
      (s.threads q).OwnsNode n :=
    (TreiberTaggedPhase.ownsNode_update hq).elim (fun ⟨rfl, hn⟩ => hown n hn) (·.2)
  refine ⟨spine, w.validSpine, w.spineNodup, w.free_lt, w.free_nodup, w.free_disj_spine,
    fun q n hq => w.own_lt q n (hsub hq), fun q n hq => w.own_not_spine q n (hsub hq),
    fun q n hq => w.own_not_free q n (hsub hq),
    fun q₁ q₂ n h₁ h₂ => w.own_uniq q₁ q₂ n (hsub h₁) (hsub h₂),
    fun q wv n e hq => (eq_or_ne q p).elim
      (fun hqp => hpc wv n e (by simpa [hqp] using hq))
      (fun hqp => w.pushCAS_nd q wv n e (by simpa [hqp] using hq)),
    fun q t ver hq => (eq_or_ne q p).elim
      (fun hqp => hpn t ver (by simpa [hqp] using hq))
      (fun hqp => w.popNext_ok q t ver (by simpa [hqp] using hq)),
    fun q t ver nx vl hq => (eq_or_ne q p).elim
      (fun hqp => hpopc t ver nx vl (by simpa [hqp] using hq))
      (fun hqp => w.popCAS_ok q t ver nx vl (by simpa [hqp] using hq)),
    hsim'⟩

private theorem TaggedWitness.silent_threads {P V : Type u} [DecidableEq P]
    {s : TreiberTaggedState P V} {spine : List ℕ} (w : TaggedWitness s spine)
    {p : P} (ph : TreiberTaggedPhase V)
    (hown : ∀ n, ph.OwnsNode n → (s.threads p).OwnsNode n)
    (hph_hist : ph.toHistPhase = (s.threads p).toHistPhase)
    (hpc : ∀ wv n e, ph = .pushCAS wv n e → s.heap[n]? = some ⟨wv, e.addr⟩ := by exact nofun)
    (hpn : ∀ t ver, ph = .popNext t ver →
      t < s.heap.length ∧ ver ≤ s.head.ver ∧ (ver = s.head.ver → s.head = ⟨some t, ver⟩) := by
      exact nofun)
    (hpopc : ∀ t ver nx vl, ph = .popCAS t ver nx vl →
      ver ≤ s.head.ver ∧ (ver = s.head.ver → s.head = ⟨some t, ver⟩ ∧ s.heap[t]? = some ⟨vl, nx⟩) :=
      by exact nofun) :
    TaggedInv { s with threads := Function.update s.threads p ph } :=
  taggedWitness_update_threads_same_own w ph hown (hpc := hpc) (hpn := hpn) (hpopc := hpopc)
    (hsim' := w.sim.congr rfl fun q => by by_cases hqp : q = p <;> simp [hqp, hph_hist])

private theorem taggedInv_exec {P V : Type u} [DecidableEq P]
    {chooseFree : List ℕ → Option ℕ} {s : TreiberTaggedState P V} {p : P}
    (hinv : TaggedInv s) (hact : s.threads p ≠ .idle) :
    TaggedInv (treiberTaggedStep chooseFree s p).1 := by
  obtain ⟨spine, w⟩ := hinv
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | pushAlloc v =>
    simp only [treiberTaggedStep, htp]
    cases chooseFree s.freeList with
    | none => exact taggedWitness_alloc_fresh w htp
    | some idx =>
      dsimp only
      cases hget : s.freeList[idx]? with
      | none => exact taggedWitness_alloc_fresh w htp
      | some _ => exact taggedWitness_alloc_reuse w htp hget
  | pushRead _ _ =>
    simp only [treiberTaggedStep, htp]
    exact taggedWitness_pushRead w htp
  | pushCAS v node _ =>
    simp only [treiberTaggedStep, htp]
    split
    · exact taggedWitness_pushCAS_succ w htp ‹_›
    · exact w.silent_threads (.pushRead v node) (fun _ h => htp.symm ▸ h) (htp ▸ rfl)
  | popRead =>
    simp only [treiberTaggedStep, htp]
    cases hh : s.head.addr with
    | none =>
      obtain rfl := (hh ▸ w.validSpine : StackSpine s.heap none spine).eq_nil_of_none
      exact taggedWitness_update_threads_same_own w (.returning (.popRet none)) nofun
        (hsim' := (w.sim.linearize (p := p) (op := .pop) (resp := .popRet none)
          (htp ▸ rfl) rfl).congr rfl fun q => by
          by_cases hqp : q = p <;> simp [hqp, TreiberTaggedPhase.toHistPhase])
    | some top =>
      obtain ⟨_, _, _, hlt, _, _⟩ :=
        (hh ▸ w.validSpine : StackSpine s.heap (some top) spine).eq_cons_of_some
      exact w.silent_threads (.popNext top s.head.ver) nofun (htp ▸ rfl)
        (hpn := fun _ _ hq => by
          obtain ⟨rfl, rfl⟩ := TreiberTaggedPhase.popNext.inj hq
          exact ⟨hlt, Nat.le_refl _, fun _ => TaggedPtr.ext hh rfl⟩)
  | popNext top ver =>
    obtain ⟨hlt, hv, heq⟩ := w.popNext_ok p top ver htp
    have hget : s.heap[top]? = some s.heap[top] := List.getElem?_eq_getElem hlt
    simp only [treiberTaggedStep, htp, hget]
    exact w.silent_threads (.popCAS top ver s.heap[top].next s.heap[top].val) nofun
      ((congrArg TreiberTaggedPhase.toHistPhase htp).symm)
      (hpopc := fun _ _ _ _ hq => by
        obtain ⟨rfl, rfl, rfl, rfl⟩ := TreiberTaggedPhase.popCAS.inj hq
        exact ⟨hv, fun hveq => ⟨heq hveq, hget⟩⟩)
  | popCAS _ _ _ _ =>
    simp only [treiberTaggedStep, htp]
    split
    · exact taggedWitness_popCAS_succ w htp ‹_›
    · exact w.silent_threads .popRead nofun (htp ▸ rfl)
  | returning _ =>
    simp only [treiberTaggedStep, htp]
    exact taggedWitness_update_threads_same_own w .idle nofun
      (hsim' := (w.sim.flush (htp ▸ rfl)).congr rfl fun q => by
        by_cases hqp : q = p <;> simp [hqp, TreiberTaggedPhase.toHistPhase])

private theorem taggedInv_of_reachable {P V : Type u} [DecidableEq P]
    {chooseFree : List ℕ → Option ℕ} {s : TreiberTaggedState P V}
    (hs : (treiberTaggedSystem P V chooseFree).Reachable s) : TaggedInv s :=
  ProgressSystem.Reachable.induction (motive := TaggedInv)
    ⟨[], trivial, List.nodup_nil, nofun, List.nodup_nil, nofun, nofun, nofun, nofun, nofun, nofun,
      nofun, nofun, LinearizationSim.init stackStep []⟩
    (fun {_ lbl _} _ htr ⟨spine, w⟩ => by
      cases lbl with
      | invoke p =>
        obtain ⟨hp_idle, ⟨v, rfl⟩ | rfl⟩ := htr <;>
          exact taggedWitness_update_threads_same_own w _ nofun
            (hsim' := (w.sim.invoke _ (hp_idle ▸ rfl)).congr rfl fun q => by
              by_cases hqp : q = p <;> simp [hqp, TreiberTaggedPhase.toHistPhase])
      | exec p _ => exact (Prod.mk.inj htr.2).1 ▸ taggedInv_exec ⟨spine, w⟩ htr.1) hs

end TaggedLinearizabilityProof

/-- **Herlihy–Wing Linearizability of the Version-Tagged ABA-Safe Treiber Stack** ([Treiber1986];
[MoirShavit2007], §1.3, pp. 1-15–1-16; [HerlihyWing1990], §2.2, p. 469): for every deterministic
free-list reuse policy `chooseFree` and every reachable configuration `s` of
`treiberTaggedSystem P V chooseFree`, the recorded concurrent history `s.history` is linearizable
with respect to `stackSeqSpec V`. -/
theorem treiberTagged_isLinearizable {P V : Type u} [DecidableEq P]
    {chooseFree : List ℕ → Option ℕ} {s : TreiberTaggedState P V}
    (hs : (treiberTaggedSystem P V chooseFree).Reachable s) :
    IsLinearizable (fun _ : Unit => stackSeqSpec V) s.history :=
  let ⟨_, w⟩ := taggedInv_of_reachable hs
  w.sim.isLinearizable

end Cslib.Distributed.ConcurrentObjects
