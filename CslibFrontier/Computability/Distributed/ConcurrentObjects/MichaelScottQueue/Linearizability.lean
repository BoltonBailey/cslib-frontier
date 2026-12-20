/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.MichaelScottQueue.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Linearizability of the Michael–Scott Lock-Free Queue (Fresh-Node Step)

Fresh-node (ABA-free) intermediate formalization step toward [MichaelScott1996] (§3.2, p. 271;
[HerlihyWing1990], §2.2, p. 469): forward-simulation proof showing every reachable configuration of
`msQueueFreshNodeSystem P V` (leaving explicit node reclamation `free(head.ptr)` at D19 and
per-pointer modification counters `pointer_t = {ptr, count}` open under #18802 / #7501) has a
Herlihy–Wing linearizable concurrent history with respect to `queueSeqSpec V`
(`msQueueFreshNode_isLinearizable`), with linearization points at:
* successful `enqCASNext` (line E9, linking the allocated node to the last node),
* empty `deqReadNext` (lines D6–D8, observing `head = tail` and `head.next = none`), and
* successful `deqCASHead` (line D13, swinging `head` past the sentinel dummy node to `nxt`).

## Main results

* `Cslib.Distributed.ConcurrentObjects.msQueueFreshNode_isLinearizable`: every reachable
  configuration of `msQueueFreshNodeSystem P V` has a linearizable concurrent history against
  `queueSeqSpec V`.

## References

* [M. M. Michael, M. L. Scott, *Simple, Fast, and Practical Non-Blocking and Blocking Concurrent
  Queue Algorithms*][MichaelScott1996]
* [M. P. Herlihy, J. M. Wing, *Linearizability: A Correctness Condition for Concurrent
  Objects*][HerlihyWing1990]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

universe u

section LinearizabilityProof

/-- Coarse history phase of a Michael–Scott queue thread for `LinearizationSim`. Note that
`.enqSwingTail` has already linearized at line E9 and shares `.linearized .enqAck` with
`.returning .enqAck`. -/
private def MSPhase.toHistPhase {V : Type u} :
    MSPhase V → ProcHistPhase (QueueOp V) (QueueResp V)
  | .idle => .idle
  | .enqAlloc v | .enqReadTail v _ | .enqReadNext v _ _ | .enqCASNext v _ _
  | .enqHelpTail v _ _ _ => .pending (.enq v)
  | .enqSwingTail _ _ => .linearized .enqAck
  | .deqReadHead | .deqReadTail _ | .deqReadNext _ _ | .deqHelpTail _ _
  | .deqReadVal _ _ | .deqCASHead _ _ _ => .pending .deq
  | .returning resp => .linearized resp

/-- Abstract FIFO queue values read along the active linked list `spine` starting at `head`,
skipping the leading sentinel dummy node `spine[0]`. -/
private def msQueueVals {V : Type u} (heap : List (QueueNode V)) (spine : List ℕ) : List V :=
  (spine.drop 1).filterMap fun idx => (heap[idx]?).bind QueueNode.val

private theorem msQueueVals_congr_heap {V : Type u} {heap₁ heap₂ : List (QueueNode V)}
    {spine : List ℕ} (heq : ∀ i ∈ spine.drop 1, (heap₂[i]?).bind QueueNode.val =
      (heap₁[i]?).bind QueueNode.val) :
    msQueueVals heap₂ spine = msQueueVals heap₁ spine :=
  List.filterMap_congr rfl heq

private theorem msQueueVals_append_last {V : Type u} {heap : List (QueueNode V)}
    {spine : List ℕ} {t node : ℕ} {nd : QueueNode V} {v : V}
    (hne : spine ≠ []) (hnd : heap[t]? = some nd)
    (hnode_eq : heap[node]? = some ⟨some v, none⟩) (hne_tn : t ≠ node) :
    msQueueVals (heap.set t ⟨nd.val, some node⟩) (spine ++ [node]) =
      msQueueVals heap spine ++ [v] := by
  cases spine with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    simp only [msQueueVals, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      List.getElem?_set_ne hne_tn, hnode_eq, Option.bind_some]
    refine congrArg (· ++ [v]) (List.filterMap_congr rfl fun i _ => ?_)
    by_cases hit : t = i
    · subst hit
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hnd).1, hnd]
      rfl
    · rw [List.getElem?_set_ne hit]

/-- Forward-simulation linearizability invariant for `MSQueueFreshNodeState`: pairs the active
linked-list chain from `s.head` with `LinearizationSim` for `queueStep`. -/
private def MSQueueLinInv {P V : Type u} [DecidableEq P] (s : MSQueueFreshNodeState P V) : Prop :=
  ∃ spine, MSQueueChain s.heap s.head spine ∧
    LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun p => (s.threads p).toHistPhase)

private theorem msQueueLinInv_silent {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {spine : List ℕ} {p : P} (ph : MSPhase V) {tail' : ℕ}
    (hch : MSQueueChain s.heap s.head spine)
    (hsim : LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun q => (s.threads q).toHistPhase))
    (hph : ph.toHistPhase = (s.threads p).toHistPhase) :
    MSQueueLinInv { s with tail := tail', threads := Function.update s.threads p ph } :=
  ⟨spine, hch, hsim.congr rfl fun q => by by_cases hqp : q = p <;> simp [hqp, hph]⟩

private theorem msQueueLinInv_linearize {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {spine spine' : List ℕ}
    {heap' : List (QueueNode V)} {head' : ℕ} {p : P} (ph : MSPhase V)
    {op : QueueOp V} {resp : QueueResp V}
    (hch' : MSQueueChain heap' head' spine')
    (hsim : LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun q => (s.threads q).toHistPhase))
    (hp_hist : (s.threads p).toHistPhase = .pending op)
    (hph : ph.toHistPhase = .linearized resp)
    (hstep : queueStep (msQueueVals s.heap spine) op = (msQueueVals heap' spine', resp)) :
    MSQueueLinInv
      { s with heap := heap', head := head', threads := Function.update s.threads p ph } :=
  ⟨spine', hch', (hsim.linearize hp_hist hstep).congr rfl fun q => by
    by_cases hqp : q = p <;> simp [hqp, hph]⟩

private theorem msQueueLinInv_enqCASNext_succ {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc spine : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) (hch : MSQueueChain s.heap s.head spine)
    (hsim : LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun q => (s.threads q).toHistPhase))
    {p : P} {v : V} {node t : ℕ} {nd : QueueNode V}
    (htp : s.threads p = .enqCASNext v node t)
    (hnd : s.heap[t]? = some nd) (hnx : nd.next = none) :
    MSQueueLinInv
      { s with
        heap := s.heap.set t ⟨nd.val, some node⟩
        threads := Function.update s.threads p (.enqSwingTail t node) } := by
  have hsp_eq := w.spine_eq_drop hch
  obtain ⟨_, hlast_fc⟩ := w.enqCASNext_at_last htp hnd hnx
  have hlast_sp : spine[spine.length - 1]? = some t := by
    have hidx : hi + (fc.length - hi - 1) = fc.length - 1 := by
      have := w.head_le_tail
      have := w.tail_lt
      omega
    rw [hsp_eq, List.getElem?_drop, List.length_drop, hidx]
    exact hlast_fc
  have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
  have hp_val : s.heap[node]? = some ⟨some v, none⟩ := w.own_val p v node (htp ▸ ⟨rfl, rfl⟩)
  have hnode_not : node ∉ spine := fun hm =>
    w.own_not_chain p node hp_own (List.mem_of_mem_drop (hsp_eq ▸ hm))
  exact msQueueLinInv_linearize (.enqSwingTail t node) (op := .enq v) (resp := .enqAck)
    (hch.append_last hlast_sp hnd hnode_not hp_val rfl)
    hsim (htp ▸ rfl) rfl (by simp only [queueStep_enq, msQueueVals_append_last hch.ne_nil hnd hp_val
      (fun h => hnode_not (h ▸ List.mem_of_getElem? hlast_sp))])

private theorem msQueueLinInv_deqCASHead_succ {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {fc spine : List ℕ} {hi ti : ℕ}
    (w : MSQueueStructWitness s fc hi ti) (hch : MSQueueChain s.heap s.head spine)
    (hsim : LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun q => (s.threads q).toHistPhase))
    {p : P} {h m : ℕ} {v : V}
    (htp : s.threads p = .deqCASHead h m v) (hsh : s.head = h) :
    MSQueueLinInv
      { s with
        head := m
        threads := Function.update s.threads p (.returning (.deqRet (some v))) } := by
  obtain ⟨k, _, hk1, hfch, hfcm, _, hnd_m⟩ := w.ptrs_of_eq htp
  have hk_hi := w.index_unique hfch (hsh ▸ w.head_eq)
  subst k
  have hhi1_lt : hi + 1 < fc.length := Nat.lt_of_le_of_lt hk1 w.tail_lt
  have hm_eq : fc[hi + 1] = m := (List.getElem?_eq_some_iff.mp hfcm).2
  have hsp_cons : spine = s.head :: m :: fc.drop (hi + 2) := by
    rw [w.spine_eq_drop hch, List.drop_eq_getElem_cons (by omega),
      List.drop_eq_getElem_cons hhi1_lt, (List.getElem?_eq_some_iff.mp w.head_eq).2, hm_eq]
  have hdrop := hm_eq ▸ w.chain.drop hhi1_lt
  rw [List.drop_eq_getElem_cons hhi1_lt, hm_eq] at hdrop
  exact msQueueLinInv_linearize (.returning (.deqRet (some v)))
    (op := .deq) (resp := .deqRet (some v)) hdrop hsim (htp ▸ rfl) rfl
    (by simp only [hsp_cons, msQueueVals, List.drop_succ_cons, List.drop_zero, List.filterMap_cons,
      hnd_m, Option.bind_some, queueStep_deq_cons])

private theorem msQueueLinInv_deqReadNext {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {spine : List ℕ}
    (hch : MSQueueChain s.heap s.head spine)
    (hsim : LinearizationSim queueStep ([] : List V) s.history (msQueueVals s.heap spine)
      (fun q => (s.threads q).toHistPhase))
    {p : P} {h t : ℕ} (htp : s.threads p = .deqReadNext h t) :
    MSQueueLinInv (msQueueFreshNodeStep s p).1 := by
  simp only [msQueueFreshNodeStep, htp]
  split
  · rename_i hsh
    cases hnx : (s.heap[h]?).bind QueueNode.next with
    | none =>
      dsimp only
      split
      · exact msQueueLinInv_linearize (.returning (.deqRet none))
          (op := .deq) (resp := .deqRet none) hch hsim (htp ▸ rfl) rfl
          (by simp only [hch.eq_singleton_of_next_none (hsh ▸ hnx), msQueueVals,
            List.drop_succ_cons, List.drop_zero, List.filterMap_nil, queueStep_deq_nil])
      · exact msQueueLinInv_silent .deqReadHead hch hsim (htp ▸ rfl)
    | some _ =>
      dsimp only
      split <;> exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  · exact msQueueLinInv_silent .deqReadHead hch hsim (htp ▸ rfl)

private theorem msQueueLinInv_exec {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} {p : P} (hs : (msQueueFreshNodeSystem P V).Reachable s)
    (hinv : MSQueueLinInv s) (hact : s.threads p ≠ .idle) :
    MSQueueLinInv (msQueueFreshNodeStep s p).1 := by
  obtain ⟨spine, hch, hsim⟩ := hinv
  obtain ⟨fc, hi, ti, w⟩ := msQueueFreshNodeStructInv_of_reachable hs
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | enqAlloc v =>
    simp only [msQueueFreshNodeStep, htp]
    have hlt := hch.mem_lt
    refine ⟨spine, hch.congr_heap fun i hi_m => List.getElem?_append_left (hlt i hi_m),
      hsim.congr (msQueueVals_congr_heap fun i hi_m => by
        rw [List.getElem?_append_left (hlt i (List.mem_of_mem_drop hi_m))]).symm fun q => by
          by_cases hqp : q = p <;> simp [hqp, htp, MSPhase.toHistPhase]⟩
  | enqReadTail _ _ | enqHelpTail _ _ _ _ | enqSwingTail _ _
  | deqReadHead | deqReadTail _ | deqHelpTail _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  | enqReadNext _ _ t =>
    simp only [msQueueFreshNodeStep, htp]
    split
    · cases (s.heap[t]?).bind QueueNode.next <;> exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
    · exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  | enqCASNext _ _ t =>
    simp only [msQueueFreshNodeStep, htp]
    cases hnd : s.heap[t]? with
    | none => exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
    | some nd =>
      dsimp only
      split
      · rename_i hnx
        exact msQueueLinInv_enqCASNext_succ w hch hsim htp hnd hnx
      · exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  | deqReadNext _ _ => exact msQueueLinInv_deqReadNext hch hsim htp
  | deqReadVal _ m =>
    simp only [msQueueFreshNodeStep, htp]
    cases (s.heap[m]?).bind QueueNode.val <;> exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  | deqCASHead _ _ _ =>
    simp only [msQueueFreshNodeStep, htp]
    split
    · rename_i hsh
      exact msQueueLinInv_deqCASHead_succ w hch hsim htp hsh
    · exact msQueueLinInv_silent _ hch hsim (htp ▸ rfl)
  | returning _ =>
    simp only [msQueueFreshNodeStep, htp]
    exact ⟨spine, hch, (hsim.flush (htp ▸ rfl)).congr rfl fun q => by
      by_cases hqp : q = p <;> simp [hqp, MSPhase.toHistPhase]⟩

private theorem msQueueLinInv_of_reachable {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} (hs : (msQueueFreshNodeSystem P V).Reachable s) :
    MSQueueLinInv s := by
  refine ProgressSystem.Reachable.induction ?_ ?_ hs
  · exact ⟨[0], ⟨rfl, Nat.zero_lt_one, ⟨none, none⟩, rfl, rfl⟩, LinearizationSim.init queueStep []⟩
  · intro s₁ lbl s₂ hr₁ htr hinv
    cases lbl with
    | invoke p =>
      obtain ⟨spine, hch, hsim⟩ := hinv
      obtain ⟨hp_idle, ⟨v, rfl⟩ | rfl⟩ := htr
      · exact ⟨spine, hch, (hsim.invoke (.enq v) (hp_idle ▸ rfl)).congr rfl fun q => by
          by_cases hqp : q = p <;> simp [hqp, MSPhase.toHistPhase]⟩
      · exact ⟨spine, hch, (hsim.invoke .deq (hp_idle ▸ rfl)).congr rfl fun q => by
          by_cases hqp : q = p <;> simp [hqp, MSPhase.toHistPhase]⟩
    | exec p done =>
      dsimp only [msQueueFreshNodeSystem] at htr
      exact (Prod.mk.inj htr.2).1 ▸ msQueueLinInv_exec hr₁ hinv htr.1

end LinearizabilityProof

/-- Fresh-node (ABA-free) intermediate formalization step toward [MichaelScott1996] (§3.2, p. 271;
[HerlihyWing1990], §2.2, p. 469): for every reachable configuration `s` of
`msQueueFreshNodeSystem P V` (append-only fresh-node pool, leaving node reclamation
`free(head.ptr)` at D19 and per-pointer modification counters `pointer_t = {ptr, count}` open
under #18802 / #7501), the recorded concurrent history `s.history` is linearizable with respect to
the sequential FIFO queue specification `queueSeqSpec V`. -/
theorem msQueueFreshNode_isLinearizable {P V : Type u} [DecidableEq P]
    {s : MSQueueFreshNodeState P V} (hs : (msQueueFreshNodeSystem P V).Reachable s) :
    IsLinearizable (fun _ : Unit => queueSeqSpec V) s.history :=
  let ⟨_, _, hsim⟩ := msQueueLinInv_of_reachable hs
  hsim.isLinearizable

end Cslib.Distributed.ConcurrentObjects
