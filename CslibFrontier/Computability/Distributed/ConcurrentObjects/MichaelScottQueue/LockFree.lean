/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Hierarchy

/-!
# Lock-Freedom of the Michael–Scott Queue (Fresh-Node Step)

Fresh-node (ABA-free) intermediate formalization step toward [MichaelScott1996] (§3.3, pp. 271–272)
showing that `msQueueFreshNodeSystem P V` satisfies `ProgressSystem.IsLockFree` over finitely many
processes (`msQueueFreshNode_isLockFree`), leaving explicit node reclamation (`free(head.ptr)` at
D19) and per-pointer modification counters (`pointer_t = {ptr, count}`) open under #18802 / #7501.

The proof instantiates `ProgressSystem.isLockFree_of_eventually_frozen_shared` in two stages:
1. Every step changing `head` (successful dequeue `CAS`, line D13) or increasing the count of
   linked nodes (`next.isSome`, successful enqueue `CAS`, line E9) commits the stepping process
   into `.enqSwingTail` / `.returning`, from which it cannot change either component again without
   completing; hence `(head, linkedCount)` eventually freezes by
   `ProgressSystem.eventually_frozen_of_committed`.
2. Once `(head, linkedCount)` is frozen, the `≤ 1`-step tail-lag invariant
   (`msQueueFreshNodeStructInv_of_reachable`) implies `tail` can advance at most once before
   landing on the last node (`next = none`), where no further `tail` `CAS` can succeed; once
   `(head, tail, linkedCount)` is frozen, every active process strictly decreases a bounded
   natural-number phase rank on each non-completing step.

## Main results

* `Cslib.Distributed.ConcurrentObjects.msQueueFreshNode_isLockFree`: `msQueueFreshNodeSystem P V`
  is lock-free over finitely many processes (`[Finite P]`).

## References

* [M. M. Michael, M. L. Scott, *Simple, Fast, and Practical Non-Blocking and Blocking Concurrent
  Queue Algorithms*][MichaelScott1996]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

universe u

section LockFreeProof

/-- Number of heap nodes whose `.next` link has been populated (`none → some _`). -/
private def linkedCount {V : Type u} (heap : List (QueueNode V)) : ℕ :=
  (heap.filter fun nd => nd.next.isSome).length

private theorem linkedCount_append_none {V : Type u} (heap : List (QueueNode V)) (v : V) :
    linkedCount (heap ++ [⟨some v, none⟩]) = linkedCount heap := by
  simp only [linkedCount, List.filter_append, List.filter_cons, List.filter_nil,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem linkedCount_set_some {V : Type u} {heap : List (QueueNode V)} {t node : ℕ}
    {nd : QueueNode V} (hnd : heap[t]? = some nd) (hnx : nd.next = none) :
    linkedCount (heap.set t ⟨nd.val, some node⟩) = linkedCount heap + 1 := by
  induction heap generalizing t with
  | nil => simp at hnd
  | cons x xs ih =>
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hnd
      subst hnd
      simp only [linkedCount, List.set_cons_zero, List.filter_cons, hnx, Option.isSome_some,
        Option.isSome_none, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    | succ t' =>
      simp only [List.getElem?_cons_succ] at hnd
      have hih := ih hnd
      simp only [linkedCount, List.set_cons_succ, List.filter_cons] at hih ⊢
      cases x.next.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Primary shared progress projection `(head, linkedCount)` frozen in Stage 1. -/
@[ext]
private structure MSPrimaryProj where
  head : ℕ
  linked : ℕ
  deriving DecidableEq

/-- Full shared progress projection `(head, tail, linkedCount)` frozen in Stage 2. -/
@[ext]
private structure MSSharedProj where
  head : ℕ
  tail : ℕ
  linked : ℕ
  deriving DecidableEq

private def msPrimary {P V : Type u} (s : MSQueueFreshNodeState P V) : MSPrimaryProj :=
  ⟨s.head, linkedCount s.heap⟩

private def msShared {P V : Type u} (s : MSQueueFreshNodeState P V) : MSSharedProj :=
  ⟨s.head, s.tail, linkedCount s.heap⟩

/-- Process `p` has already linearized its current enqueue or dequeue and cannot execute another
`head` or `tail.next` `CAS` before completing. -/
private def MSPhase.IsCommitted {V : Type u} : MSPhase V → Prop
  | .enqSwingTail _ _ | .returning _ => True
  | _ => False

/-- Bounded solo-progress rank of a phase when `(s.head, s.tail, linkedCount s.heap)` is frozen. -/
private def MSPhase.rank {V : Type u} (sHead sTail : ℕ) (tailNext : Option ℕ) : MSPhase V → ℕ
  | .idle => 0
  | .returning _ => 0
  | .enqSwingTail _ _ => 1
  | .enqCASNext _ _ t => if t = sTail ∧ tailNext = none then 1 else 6
  | .enqHelpTail _ _ t _ => if t = sTail then 1 else 6
  | .enqReadNext _ _ t => if t = sTail then 2 else 7
  | .enqReadTail _ _ => 5
  | .enqAlloc _ => 6
  | .deqCASHead h _ _ => if h = sHead then 1 else 6
  | .deqReadVal h _ => if h = sHead then 2 else 7
  | .deqHelpTail t _ => if t = sTail then 1 else 6
  | .deqReadNext h t => if h = sHead ∧ t = sTail then 3 else 8
  | .deqReadTail h => if h = sHead then 4 else 9
  | .deqReadHead => 5

private theorem msQueueStep_committed_of_primary_ne {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P}
    (hne : msPrimary (msQueueFreshNodeStep s p).1 ≠ msPrimary s) :
    ((msQueueFreshNodeStep s p).1.threads p).IsCommitted := by
  cases htp : s.threads p with
  | enqCASNext _ _ t =>
    simp only [msQueueFreshNodeStep, htp, msPrimary] at hne ⊢
    cases hnd : s.heap[t]? <;> simp only [hnd] at hne ⊢
    · exact absurd rfl hne
    · split at hne <;> simp_all [Function.update_self, MSPhase.IsCommitted]
  | deqCASHead h _ _ =>
    simp only [msQueueFreshNodeStep, htp, msPrimary] at hne ⊢
    split at hne <;> simp_all [Function.update_self, MSPhase.IsCommitted]
  | _ =>
    simp only [msQueueFreshNodeStep, htp, msPrimary, linkedCount_append_none] at hne
    (try split at hne) <;> (try split at hne) <;> (try split at hne) <;> exact absurd rfl hne

private theorem msQueueStep_committed_preserves {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hfalse : (msQueueFreshNodeStep s p).2 = false)
    (hcomm : (s.threads p).IsCommitted) :
    ((msQueueFreshNodeStep s p).1.threads p).IsCommitted ∧
      msPrimary (msQueueFreshNodeStep s p).1 = msPrimary s := by
  cases htp : s.threads p with
  | enqSwingTail t node =>
    simp only [msQueueFreshNodeStep, htp, Function.update_self, MSPhase.IsCommitted, msPrimary,
      and_self]
  | returning resp => simp only [msQueueFreshNodeStep, htp, Bool.true_eq_false] at hfalse
  | _ => simp only [htp, MSPhase.IsCommitted] at hcomm

private theorem msQueueStep_getElem?_of_primary_eq {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} {idx : ℕ}
    (hprim : msPrimary (msQueueFreshNodeStep s p).1 = msPrimary s) (hlt : idx < s.heap.length) :
    (msQueueFreshNodeStep s p).1.heap[idx]? = s.heap[idx]? := by
  cases htp : s.threads p with
  | enqAlloc v =>
    simp only [msQueueFreshNodeStep, htp]
    exact List.getElem?_append_left hlt
  | enqCASNext v node t =>
    cases hnd : s.heap[t]? with
    | none => simp only [msQueueFreshNodeStep, htp, hnd]
    | some nd =>
      by_cases hnx : nd.next = none
      · have hlc := congrArg MSPrimaryProj.linked hprim
        simp only [msQueueFreshNodeStep, htp, hnd, hnx, ↓reduceIte, msPrimary,
          linkedCount_set_some hnd hnx] at hlc
        omega
      · simp only [msQueueFreshNodeStep, htp, hnd, hnx, ↓reduceIte]
  | enqReadNext _ _ _ | deqReadNext _ _ | deqReadVal _ _ | deqCASHead _ _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    split <;> (try split) <;> (try split) <;> rfl
  | _ => simp only [msQueueFreshNodeStep, htp]

/-- If `(t, m)` is an adjacent pair in `fullChain` with `s.tail = t`, then `s.tail` has a non-`none`
next pointer (`some m`) and `m` is the last node with `next = none`. -/
private theorem MSQueueStructWitness.tail_adj_info {P V : Type u} {s : MSQueueFreshNodeState P V}
    {fc : List ℕ} {hi ti : ℕ} (w : MSQueueStructWitness s fc hi ti) {t m : ℕ}
    (hpair : ∃ k ≤ ti, fc[k]? = some t ∧ fc[k + 1]? = some m) (hst : s.tail = t) :
    (∃ nd, s.heap[m]? = some nd ∧ nd.next = none) ∧
      (∃ nd', s.heap[s.tail]? = some nd' ∧ nd'.next = some m) := by
  obtain ⟨k, _, hfck, hfck1⟩ := hpair
  have hk_ti : k = ti := w.index_unique hfck (hst ▸ w.tail_eq)
  subst k
  have hlt1 : ti + 1 < fc.length := (List.getElem?_eq_some_iff.mp hfck1).1
  have hlast : ti + 1 = fc.length - 1 := by have := w.tail_lag; omega
  obtain ⟨nd, hnd, hnx⟩ := w.chain.getElem?_last_none
  have hfc_m : fc[fc.length - 1]'(Nat.sub_lt w.chain.length_pos Nat.one_pos) = m :=
    (List.getElem?_eq_some_iff.mp (hlast ▸ hfck1)).2
  obtain ⟨nd', hnd', hnx'⟩ := w.chain.getElem?_next_some hlt1
  have hfct : fc[ti]'w.tail_lt = s.tail := (List.getElem?_eq_some_iff.mp w.tail_eq).2
  have hm' : fc[ti + 1]'hlt1 = m := (List.getElem?_eq_some_iff.mp hfck1).2
  exact ⟨⟨nd, hfc_m ▸ hnd, hnx⟩, ⟨nd', hfct ▸ hnd', hm' ▸ hnx'⟩⟩

private theorem msQueueStep_tail_change_last_none {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hs : (msQueueFreshNodeSystem P V).Reachable s)
    (hne : (msQueueFreshNodeStep s p).1.tail ≠ s.tail) :
    ∃ nd, (msQueueFreshNodeStep s p).1.heap[(msQueueFreshNodeStep s p).1.tail]? = some nd ∧
      nd.next = none := by
  obtain ⟨_, _, _, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  cases htp : s.threads p with
  | enqHelpTail _ _ t m | enqSwingTail t m | deqHelpTail t m =>
    by_cases hst : s.tail = t
    · simp only [msQueueFreshNodeStep, htp, hst, ↓reduceIte]
      exact (w.tail_adj_info (w.ptrs_of_eq htp) hst).1
    · simp only [msQueueFreshNodeStep, htp, hst, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | _ =>
    simp only [msQueueFreshNodeStep, htp] at hne
    (try split at hne) <;> (try split at hne) <;> (try split at hne) <;>
      simp only [ne_eq, not_true_eq_false] at hne

private theorem msQueueStep_tail_eq_of_last_none {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hs : (msQueueFreshNodeSystem P V).Reachable s)
    {nd : QueueNode V}
    (hnd : s.heap[s.tail]? = some nd) (hnx : nd.next = none) :
    (msQueueFreshNodeStep s p).1.tail = s.tail := by
  obtain ⟨_, _, _, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  cases htp : s.threads p with
  | enqHelpTail _ _ t m | enqSwingTail t m | deqHelpTail t m =>
    by_cases hst : s.tail = t
    · obtain ⟨nd', hnd', hnx'⟩ := (w.tail_adj_info (w.ptrs_of_eq htp) hst).2
      rw [← Option.some.inj (hnd.symm.trans hnd'), hnx] at hnx'
      nomatch hnx'
    · simp only [msQueueFreshNodeStep, htp, hst, ↓reduceIte]
  | enqReadNext _ _ _ | enqCASNext _ _ _ | deqReadNext _ _ | deqReadVal _ _ | deqCASHead _ _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    split <;> (try split) <;> (try split) <;> rfl
  | _ => simp only [msQueueFreshNodeStep, htp]

private theorem msQueue_shared_eventually_frozen {P V : Type u} [DecidableEq P] [Finite P]
    (exec : (msQueueFreshNodeSystem P V).InfiniteExec) (N₁ : ℕ)
    (honly : ∀ n ≥ N₁, (exec.labels n).isExec = true ∧ (exec.labels n).isCompleted = false) :
    ∃ N₃ ≥ N₁, ∀ n ≥ N₃, msShared (exec.states (n + 1)) = msShared (exec.states n) := by
  obtain ⟨N₂, hN₂, hprim⟩ := ProgressSystem.eventually_frozen_of_committed exec honly msPrimary
    (fun s p => (s.threads p).IsCommitted)
    (fun _ _ _ hne => msQueueStep_committed_of_primary_ne hne)
    (fun {s p q} _ _ _ hqp hcomm => by
      change ((msQueueFreshNodeStep s p).1.threads q).IsCommitted
      rwa [msQueueFreshNodeStep_threads_of_ne s hqp])
    (fun _ _ hfalse hcomm => msQueueStep_committed_preserves hfalse hcomm)
  have hstep_at (n : ℕ) (hn : n ≥ N₂) :
      ∃ p, (msQueueFreshNodeStep (exec.states n) p).1 = exec.states (n + 1) := by
    have htr := exec.valid n
    cases hlbl : exec.labels n with
    | invoke _ => have := (honly n (hN₂.trans hn)).1; simp [hlbl] at this
    | exec p _ => rw [hlbl] at htr; exact ⟨p, congrArg Prod.fst htr.2⟩
  by_cases htail_all : ∀ n ≥ N₂, (exec.states (n + 1)).tail = (exec.states n).tail
  · exact ⟨N₂, hN₂, fun n hn => MSSharedProj.ext (congrArg MSPrimaryProj.head (hprim n hn))
      (htail_all n hn) (congrArg MSPrimaryProj.linked (hprim n hn))⟩
  · push Not at htail_all
    obtain ⟨m, hm_ge, hm_ne⟩ := htail_all
    obtain ⟨pm, hpm⟩ := hstep_at m hm_ge
    obtain ⟨nd₀, hnd₀, hnx₀⟩ :=
      msQueueStep_tail_change_last_none (exec.reachable m) (hpm.symm ▸ hm_ne)
    have hstay : ∀ k ≥ m + 1, (exec.states k).tail = (exec.states (m + 1)).tail ∧
        (exec.states k).heap[(exec.states (m + 1)).tail]? = some nd₀ := fun k hk =>
      Nat.le_induction ⟨rfl, hpm ▸ hnd₀⟩ (fun j hj ih =>
        let ⟨pj, hpj⟩ := hstep_at j (by omega)
        ⟨(hpj ▸ msQueueStep_tail_eq_of_last_none (exec.reachable j)
            (ih.1 ▸ ih.2) hnx₀).trans ih.1,
          (hpj ▸ msQueueStep_getElem?_of_primary_eq (hpj.symm ▸ hprim j (by omega))
            (List.getElem?_eq_some_iff.mp ih.2).1).trans ih.2⟩) k hk
    exact ⟨m + 1, by omega, fun n hn => MSSharedProj.ext
      (congrArg MSPrimaryProj.head (hprim n (by omega)))
      ((hstay (n + 1) (by omega)).1.trans (hstay n hn).1.symm)
      (congrArg MSPrimaryProj.linked (hprim n (by omega)))⟩

private theorem msQueueStep_shared_eq_tailNext {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hs : (msQueueFreshNodeSystem P V).Reachable s)
    (hsh : msShared (msQueueFreshNodeStep s p).1 = msShared s) :
    (msQueueFreshNodeStep s p).1.head = s.head ∧ (msQueueFreshNodeStep s p).1.tail = s.tail ∧
      (msQueueFreshNodeStep s p).1.heap[(msQueueFreshNodeStep s p).1.tail]? = s.heap[s.tail]? := by
  obtain ⟨_, _, _, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  have hprim : msPrimary (msQueueFreshNodeStep s p).1 = msPrimary s :=
    MSPrimaryProj.ext (congrArg MSSharedProj.head hsh) (congrArg MSSharedProj.linked hsh)
  have htl : (msQueueFreshNodeStep s p).1.tail = s.tail := congrArg MSSharedProj.tail hsh
  exact ⟨congrArg MSSharedProj.head hsh, htl, by
    rw [htl]
    exact msQueueStep_getElem?_of_primary_eq hprim
      (w.chain.mem_lt s.tail (List.mem_of_getElem? w.tail_eq))⟩

private theorem msQueueStep_rank_lt_deqReadNext {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) {p : P} {h t : ℕ}
    (htp : s.threads p = .deqReadNext h t) :
    MSPhase.rank s.head s.tail ((s.heap[s.tail]?).bind QueueNode.next)
        ((msQueueFreshNodeStep s p).1.threads p) <
      MSPhase.rank s.head s.tail ((s.heap[s.tail]?).bind QueueNode.next) (s.threads p) := by
  simp only [msQueueFreshNodeStep, htp]
  split
  · rename_i hsh_eq
    cases hnx : (s.heap[h]?).bind QueueNode.next with
    | none =>
      dsimp only
      split
      · simp only [Function.update_self, MSPhase.rank]
        split_ifs <;> omega
      · obtain ⟨kh, kt, _, hkh_kt, hkt_ti, hfch, hfct⟩ := w.ptrs_of_eq htp
        obtain rfl : hi = kh := (w.index_unique hfch (hsh_eq ▸ w.head_eq)).symm
        have : hi ≠ kt := fun e => ‹h ≠ t› (Option.some.inj (hfch.symm.trans (e ▸ hfct)))
        obtain ⟨_, hnd, hnx'⟩ := w.chain.getElem?_next_some (k := hi) (by have := w.tail_lt; omega)
        simp [(List.getElem?_eq_some_iff.mp hfch).2 ▸ hnd, hnx'] at hnx
    | some _ =>
      dsimp only
      split <;>
      · simp only [Function.update_self, MSPhase.rank, hsh_eq]
        split_ifs <;> omega
  · simp [MSPhase.rank, Ne.symm ‹s.head ≠ h›]

private theorem msQueueStep_rank_lt {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hs : (msQueueFreshNodeSystem P V).Reachable s)
    (hact : s.threads p ≠ .idle) (hfalse : (msQueueFreshNodeStep s p).2 = false)
    (hsh : msShared (msQueueFreshNodeStep s p).1 = msShared s) :
    MSPhase.rank (msQueueFreshNodeStep s p).1.head (msQueueFreshNodeStep s p).1.tail
        (((msQueueFreshNodeStep s p).1.heap[(msQueueFreshNodeStep s p).1.tail]?).bind
          QueueNode.next)
        ((msQueueFreshNodeStep s p).1.threads p) <
      MSPhase.rank s.head s.tail ((s.heap[s.tail]?).bind QueueNode.next) (s.threads p) := by
  obtain ⟨fc, hi, ti, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  obtain ⟨hhd_eq, htl_eq, hget_eq⟩ := msQueueStep_shared_eq_tailNext hs hsh
  rw [hget_eq, hhd_eq, htl_eq]
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | returning _ => simp only [msQueueFreshNodeStep, htp, Bool.true_eq_false] at hfalse
  | enqAlloc _ | enqReadTail _ _ | enqSwingTail _ _ | deqReadHead | deqReadTail _ =>
    simp only [msQueueFreshNodeStep, htp, Function.update_self, MSPhase.rank, and_true]
    (try split_ifs) <;> omega
  | enqReadNext _ _ t =>
    simp only [msQueueFreshNodeStep, htp]
    by_cases hst : s.tail = t
    · simp only [hst, ↓reduceIte]
      cases (s.heap[t]?).bind QueueNode.next <;>
      · simp only [Function.update_self, MSPhase.rank, and_self, ↓reduceIte]
        omega
    · simp only [hst, ↓reduceIte, Function.update_self, MSPhase.rank, Ne.symm hst]
      omega
  | enqCASNext _ _ t =>
    have hlc : linkedCount (msQueueFreshNodeStep s p).1.heap = linkedCount s.heap :=
      congrArg MSSharedProj.linked hsh
    simp only [msQueueFreshNodeStep, htp] at hlc ⊢
    cases hnd : s.heap[t]? with
    | none =>
      let ⟨_, _, hfck⟩ := w.ptrs_of_eq htp
      exact absurd hnd (by simp [w.chain.mem_lt t (List.mem_of_getElem? hfck)])
    | some nd =>
      by_cases hnx : nd.next = none
      · simp only [hnd, hnx, ↓reduceIte, linkedCount_set_some hnd hnx] at hlc
        omega
      · simp only [hnx, ↓reduceIte, Function.update_self, MSPhase.rank]
        split_ifs with hcond
        · exact absurd ((Option.bind_eq_none_iff.mp hcond.2) nd (hcond.1 ▸ hnd)) hnx
        · omega
  | enqHelpTail _ _ t _ | deqHelpTail t _ =>
    by_cases hst : s.tail = t
    · obtain ⟨_, _, hfck, hfck1⟩ := w.ptrs_of_eq htp
      exact absurd (by simpa [msQueueFreshNodeStep, htp, hst] using htl_eq) (w.ne_of_adj hfck hfck1)
    · simp only [msQueueFreshNodeStep, htp, Function.update_self, MSPhase.rank, Ne.symm hst,
        ↓reduceIte]
      omega
  | deqReadNext _ _ => exact htp ▸ msQueueStep_rank_lt_deqReadNext w htp
  | deqReadVal _ m =>
    obtain ⟨k, _, hk1, _, hfcm⟩ := w.ptrs_of_eq htp
    obtain ⟨_, _, hnd_v⟩ := w.nonInit_val (k + 1) (Nat.succ_pos k) (by have := w.tail_lt; omega)
    rw [(List.getElem?_eq_some_iff.mp hfcm).2] at hnd_v
    simp only [msQueueFreshNodeStep, htp, hnd_v, Option.bind_some, Function.update_self,
      MSPhase.rank]
    split_ifs <;> omega
  | deqCASHead h _ _ =>
    by_cases hsh_eq : s.head = h
    · obtain ⟨_, _, _, hfch, hfcm, _⟩ := w.ptrs_of_eq htp
      exact absurd (by simpa [msQueueFreshNodeStep, htp, hsh_eq] using hhd_eq)
        (w.ne_of_adj hfch hfcm)
    · simp only [msQueueFreshNodeStep, htp, hsh_eq, ↓reduceIte, Function.update_self, MSPhase.rank,
        Ne.symm hsh_eq]
      omega

end LockFreeProof

/-- Fresh-node (ABA-free) intermediate formalization step toward [MichaelScott1996] (§3.3,
pp. 271–272): `msQueueFreshNodeSystem P V` is lock-free over finitely many processes (`[Finite P]`),
leaving explicit node reclamation (`free(head.ptr)` at D19) and per-pointer modification counters
(`pointer_t = {ptr, count}`) open under #18802 / #7501. -/
theorem msQueueFreshNode_isLockFree (P V : Type u) [DecidableEq P] [Finite P] :
    (msQueueFreshNodeSystem P V).IsLockFree :=
  ProgressSystem.isLockFree_of_eventually_frozen_shared (sys := msQueueFreshNodeSystem P V)
    (shared := msShared)
    (rank := fun s p =>
      MSPhase.rank s.head s.tail ((s.heap[s.tail]?).bind QueueNode.next) (s.threads p))
    msQueue_shared_eventually_frozen (fun hs hact hf hsh => msQueueStep_rank_lt hs hact hf hsh)
    fun {s p q} hs _ _ hsh hqp => by
      obtain ⟨hhd, htl, hget⟩ := msQueueStep_shared_eq_tailNext hs hsh
      dsimp only [msQueueFreshNodeSystem]
      rw [hget, hhd, htl, msQueueFreshNodeStep_threads_of_ne s hqp]

end Cslib.Distributed.ConcurrentObjects
