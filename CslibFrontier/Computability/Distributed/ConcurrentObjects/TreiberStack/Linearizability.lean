/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.TreiberStack.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Linearizability of Treiber's Fresh-Node Lock-Free `CAS` Stack

Forward simulation proof showing every reachable configuration of `treiberFreshNodeSystem` has a
linearizable concurrent history with respect to `stackSeqSpec` (`treiberFreshNode_isLinearizable`,
fresh-node step for #7501; after [Treiber1986]; [Hendler, Shavit, and Yerushalmi, §5, Lemma 5.13,
p. 214][HendlerShavitYerushalmi2004]), with linearization points at successful `pushCAS`, empty
`popRead`, and successful `popCAS`.

## Main results

* `Cslib.Distributed.ConcurrentObjects.treiberFreshNode_isLinearizable`: fresh-node step for #7501
  showing every reachable fresh-node Treiber stack configuration has a linearizable concurrent
  history with respect to `stackSeqSpec`.

## References

* [R. K. Treiber, *Systems Programming: Coping with Parallelism*][Treiber1986]
* [D. Hendler, N. Shavit, L. Yerushalmi,
  *A Scalable Lock-Free Stack Algorithm*][HendlerShavitYerushalmi2004]
* [M. Moir, N. Shavit, *Concurrent Data Structures*][MoirShavit2007]
-/

public section

namespace Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Spine representation and forward inductive invariant for linearizability -/

section LinearizabilityProof

/-- Exclusive ownership of an unlinked newly allocated node index `node`. -/
private def TreiberPhase.OwnsNode {V : Type u} : TreiberPhase V → ℕ → Prop
  | .pushRead _ n, node => n = node
  | .pushCAS _ n _, node => n = node
  | _, _ => False

/-- Coarse history phase of a fresh-node Treiber thread for `LinearizationSim`. -/
private def TreiberPhase.toHistPhase {V : Type u} :
    TreiberPhase V → ProcHistPhase (StackOp V) (StackResp V)
  | .idle => .idle
  | .pushAlloc v | .pushRead v _ | .pushCAS v _ _ => .pending (.push v)
  | .popRead | .popNext _ | .popCAS _ _ _ => .pending .pop
  | .returning resp => .linearized resp

/-- Heap and fresh-node ownership invariant relating `heap`, `spine`, and `threads`. -/
private structure NodeOwnershipInv {P V : Type u}
    (heap : List (StackNode V)) (spine : List ℕ) (threads : P → TreiberPhase V) : Prop where
  own_lt : ∀ p node, (threads p).OwnsNode node → node < heap.length
  own_not_spine : ∀ p node, (threads p).OwnsNode node → node ∉ spine
  own_uniq : ∀ p q node, (threads p).OwnsNode node → (threads q).OwnsNode node → p = q
  pushCAS_nd : ∀ p v node exp, threads p = .pushCAS v node exp → heap[node]? = some ⟨v, exp⟩
  popNext_ok : ∀ p top, threads p = .popNext top →
    top < heap.length ∧ ∀ q, ¬ (threads q).OwnsNode top
  popCAS_ok : ∀ p top nxt val, threads p = .popCAS top nxt val →
    top < heap.length ∧ (∀ q, ¬ (threads q).OwnsNode top) ∧ heap[top]? = some ⟨val, nxt⟩

/-- After updating `threads p` to `ph`, a thread owning `n` is either `p`, with `ph` owning `n`, or
another thread that already owned `n`. -/
private theorem ownsNode_update {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p q : P} {ph : TreiberPhase V} {n : ℕ}
    (hq : (Function.update threads p ph q).OwnsNode n) :
    (q = p ∧ ph.OwnsNode n) ∨ (q ≠ p ∧ (threads q).OwnsNode n) := by
  by_cases hqp : q = p <;> simp_all

/-- After updating `threads p` to `ph ≠ x`, a thread in phase `x` is not `p` and was already in
phase `x`. -/
private theorem update_eq_of_ne {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p q : P} {ph x : TreiberPhase V}
    (hq : Function.update threads p ph q = x) (hne : ph ≠ x) : q ≠ p ∧ threads q = x := by
  by_cases hqp : q = p <;> simp_all

/-- Updating `threads p` to a phase `ph` that owns no node and is not a `pushCAS`, `popNext`, or
`popCAS` phase preserves `NodeOwnershipInv`, for any `spine'` avoiding the nodes owned by the other
threads. -/
private theorem NodeOwnershipInv.update_no_own {P V : Type u} [DecidableEq P]
    {heap : List (StackNode V)} {spine spine' : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {ph : TreiberPhase V} (hn : NodeOwnershipInv heap spine threads)
    (hsp : ∀ q n, q ≠ p → (threads q).OwnsNode n → n ∉ spine')
    (hph : ∀ n, ¬ ph.OwnsNode n := by exact nofun)
    (hpc : ∀ w n e, ph ≠ .pushCAS w n e := by exact nofun)
    (hpn : ∀ t, ph ≠ .popNext t := by exact nofun)
    (hpcas : ∀ t nx vl, ph ≠ .popCAS t nx vl := by exact nofun) :
    NodeOwnershipInv heap spine' (Function.update threads p ph) :=
  have hsub {q n} (hq : (Function.update threads p ph q).OwnsNode n) :
      q ≠ p ∧ (threads q).OwnsNode n :=
    (ownsNode_update hq).resolve_left fun h => hph n h.2
  { own_lt := fun q n hq => hn.own_lt q n (hsub hq).2
    own_not_spine := fun q n hq => hsp q n (hsub hq).1 (hsub hq).2
    own_uniq := fun q₁ q₂ n h₁ h₂ => hn.own_uniq q₁ q₂ n (hsub h₁).2 (hsub h₂).2
    pushCAS_nd := fun q w n e hq => hn.pushCAS_nd q w n e (update_eq_of_ne hq (hpc w n e)).2
    popNext_ok := fun q t hq =>
      have ⟨hlt, hno⟩ := hn.popNext_ok q t (update_eq_of_ne hq (hpn t)).2
      ⟨hlt, fun r hr => hno r (hsub hr).2⟩
    popCAS_ok := fun q t nx vl hq =>
      have ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q t nx vl (update_eq_of_ne hq (hpcas t nx vl)).2
      ⟨hlt, fun r hr => hno r (hsub hr).2, hnd⟩ }

/-- Updating `threads p` to a phase owning the same nodes preserves every thread's ownership. -/
private theorem ownsNode_update_iff {P V : Type u} [DecidableEq P]
    {threads : P → TreiberPhase V} {p : P} {ph : TreiberPhase V}
    (hph : ∀ n, ph.OwnsNode n ↔ (threads p).OwnsNode n) (q : P) (n : ℕ) :
    (Function.update threads p ph q).OwnsNode n ↔ (threads q).OwnsNode n := by
  by_cases hqp : q = p <;> simp_all

/-- Updating `threads p` to a phase `ph` owning the same nodes, over a heap of the same length that
changes only at nodes owned by `p`, preserves `NodeOwnershipInv` given the facts it requires of a
`pushCAS`, `popNext`, or `popCAS` phase `ph`. -/
private theorem NodeOwnershipInv.update_owns_iff {P V : Type u} [DecidableEq P]
    {heap heap' : List (StackNode V)} {spine : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {ph : TreiberPhase V} (hn : NodeOwnershipInv heap spine threads)
    (hown : ∀ n, ph.OwnsNode n ↔ (threads p).OwnsNode n)
    (hlen : heap'.length = heap.length := by exact rfl)
    (hheap : ∀ n, ¬ (threads p).OwnsNode n → heap'[n]? = heap[n]? := by exact fun _ _ => rfl)
    (hpc : ∀ w n e, ph = .pushCAS w n e → heap'[n]? = some ⟨w, e⟩ := by exact nofun)
    (hpn : ∀ t, ph = .popNext t → t < heap.length ∧ ∀ q, ¬ (threads q).OwnsNode t := by
      exact nofun)
    (hpcas : ∀ t nx vl, ph = .popCAS t nx vl →
      t < heap.length ∧ (∀ q, ¬ (threads q).OwnsNode t) ∧ heap'[t]? = some ⟨vl, nx⟩ := by
      exact nofun) :
    NodeOwnershipInv heap' spine (Function.update threads p ph) where
  own_lt q n hq := hlen ▸ hn.own_lt q n ((ownsNode_update_iff hown q n).mp hq)
  own_not_spine q n hq := hn.own_not_spine q n ((ownsNode_update_iff hown q n).mp hq)
  own_uniq q₁ q₂ n h₁ h₂ := hn.own_uniq q₁ q₂ n ((ownsNode_update_iff hown q₁ n).mp h₁)
    ((ownsNode_update_iff hown q₂ n).mp h₂)
  pushCAS_nd q w n exp hq := (eq_or_ne q p).elim
    (fun hqp => hpc w n exp (by simpa [hqp] using hq))
    fun hqp =>
      have hq' : threads q = .pushCAS w n exp := by simpa [hqp] using hq
      (hheap n fun hp => hqp (hn.own_uniq q p n (hq' ▸ rfl) hp)).trans
        (hn.pushCAS_nd q w n exp hq')
  popNext_ok q top hq := by
    obtain ⟨hlt, hno⟩ := (eq_or_ne q p).elim
      (fun hqp => hpn top (by simpa [hqp] using hq))
      (fun hqp => hn.popNext_ok q top (by simpa [hqp] using hq))
    exact ⟨hlen ▸ hlt, fun r hr => hno r ((ownsNode_update_iff hown r top).mp hr)⟩
  popCAS_ok q top nxt val hq := by
    obtain ⟨hlt, hno, hnd⟩ := (eq_or_ne q p).elim
      (fun hqp => hpcas top nxt val (by simpa [hqp] using hq))
      (fun hqp =>
        have ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q top nxt val (by simpa [hqp] using hq)
        ⟨hlt, hno, (hheap top (hno p)).trans hnd⟩)
    exact ⟨hlen ▸ hlt, fun r hr => hno r ((ownsNode_update_iff hown r top).mp hr), hnd⟩

/-- Appending a fresh node `[⟨v, none⟩]` at `heap.length` while transitioning `p` into
`.pushRead v heap.length` preserves `NodeOwnershipInv` whenever `spine` lies inside `heap`. -/
private theorem NodeOwnershipInv.alloc {P V : Type u} [DecidableEq P]
    {heap : List (StackNode V)} {spine : List ℕ} {threads : P → TreiberPhase V}
    {p : P} {v : V} (hn : NodeOwnershipInv heap spine threads)
    (hsp_lt : ∀ i ∈ spine, i < heap.length) :
    NodeOwnershipInv (heap ++ [⟨v, none⟩]) spine
      (Function.update threads p (.pushRead v heap.length)) :=
  have hlen : (heap ++ [(⟨v, none⟩ : StackNode V)]).length = heap.length + 1 :=
    List.length_append ..
  have hown {q n} (hq : (Function.update threads p (.pushRead v heap.length) q).OwnsNode n) :
      (q = p ∧ n = heap.length) ∨ (q ≠ p ∧ (threads q).OwnsNode n ∧ n < heap.length) :=
    (ownsNode_update hq).imp (fun h => ⟨h.1, h.2.symm⟩) fun h => ⟨h.1, h.2, hn.own_lt q n h.2⟩
  have hno' {t} (hlt : t < heap.length) (hno : ∀ r, ¬ (threads r).OwnsNode t) r hr :=
    (hown hr).elim (fun h => Nat.ne_of_lt hlt h.2) fun h => hno r h.2.1
  { own_lt := fun _ _ hq => hlen ▸ (hown hq).elim (fun h => h.2 ▸ Nat.lt_succ_self _)
      fun h => Nat.lt_succ_of_lt h.2.2
    own_not_spine := fun q n hq hm =>
      hno' (hsp_lt n hm) (fun r hr => hn.own_not_spine r n hr hm) q hq
    own_uniq := fun q₁ q₂ n h₁ h₂ => (hown h₁).elim
      (fun ⟨rfl, hn₁⟩ => (hown h₂).elim (fun ⟨rfl, _⟩ => rfl) fun h =>
        absurd hn₁ (Nat.ne_of_lt h.2.2))
      fun ⟨_, h₁, hl₁⟩ => (hown h₂).elim (fun ⟨_, hn₂⟩ => absurd hn₂ (Nat.ne_of_lt hl₁))
        fun h => hn.own_uniq q₁ q₂ n h₁ h.2.1
    pushCAS_nd := fun q w n e hq =>
      have hq' := (update_eq_of_ne hq nofun).2
      (List.getElem?_append_left (hn.own_lt q n (hq' ▸ rfl))).trans (hn.pushCAS_nd q w n e hq')
    popNext_ok := fun q t hq =>
      have ⟨hlt, hno⟩ := hn.popNext_ok q t (update_eq_of_ne hq nofun).2
      ⟨hlen ▸ Nat.lt_succ_of_lt hlt, hno' hlt hno⟩
    popCAS_ok := fun q t nx vl hq =>
      have ⟨hlt, hno, hnd⟩ := hn.popCAS_ok q t nx vl (update_eq_of_ne hq nofun).2
      ⟨hlen ▸ Nat.lt_succ_of_lt hlt, hno' hlt hno, (List.getElem?_append_left hlt).trans hnd⟩ }

/-- Witness bundle for the forward inductive invariant of `TreiberFreshNodeState`. -/
private structure TreiberWitness {P V : Type u} [DecidableEq P]
    (s : TreiberFreshNodeState P V) (spine : List ℕ) : Prop where
  validSpine : StackSpine s.heap s.head spine
  nodeOwn : NodeOwnershipInv s.heap spine s.threads
  sim : LinearizationSim stackStep ([] : List V) s.history (stackSpineVals s.heap spine)
    (fun p => (s.threads p).toHistPhase)

/-- Forward inductive invariant of `TreiberFreshNodeState` maintaining the heap spine, fresh-node
ownership disjointness, and `LinearizationSim` forward-simulation witness. -/
private def TreiberInv {P V : Type u} [DecidableEq P] (s : TreiberFreshNodeState P V) : Prop :=
  ∃ spine, TreiberWitness s spine

private theorem treiberInv_init (P V : Type u) [DecidableEq P] :
    TreiberInv (treiberFreshNodeInit P V) :=
  ⟨[], ⟨trivial, ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩, LinearizationSim.init stackStep []⟩⟩

private theorem treiberInv_invoke_op {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P} (op : StackOp V) (ph : TreiberPhase V)
    (hinv : TreiberInv s) (hp_idle : s.threads p = .idle) (hph_hist : ph.toHistPhase = .pending op)
    (hph_no_own : ∀ n, ¬ ph.OwnsNode n := by exact nofun)
    (hph_not_pc : ∀ w n e, ph ≠ .pushCAS w n e := by exact nofun)
    (hph_not_pn : ∀ t, ph ≠ .popNext t := by exact nofun)
    (hph_not_popc : ∀ t nx vl, ph ≠ .popCAS t nx vl := by exact nofun) :
    TreiberInv
      { s with
        threads := Function.update s.threads p ph
        history := s.history ++ [.inv p () op] } := by
  obtain ⟨spine, w⟩ := hinv
  refine ⟨spine,
    { w with
      nodeOwn := w.nodeOwn.update_no_own (fun q n _ => w.nodeOwn.own_not_spine q n)
        hph_no_own hph_not_pc hph_not_pn hph_not_popc
      sim := (w.sim.invoke op (hp_idle ▸ rfl)).congr rfl fun q => by
        by_cases hqp : q = p <;> simp [hqp, hph_hist] }⟩

private theorem treiberInv_invoke {P V : Type u} [DecidableEq P]
    {s s' : TreiberFreshNodeState P V} {p : P}
    (hinv : TreiberInv s) (htr : treiberFreshNodeInvoke s p s') :
    TreiberInv s' := by
  obtain ⟨hp_idle, ⟨v, rfl⟩ | rfl⟩ := htr
  · exact treiberInv_invoke_op (.push v) (.pushAlloc v) hinv hp_idle rfl
  · exact treiberInv_invoke_op .pop .popRead hinv hp_idle rfl

/-- Shared helper for the 6 non-linearizing internal phases that preserve `(s.head, s.history)`
and keep `(spine, LinearizationSim)` unchanged while updating `s.heap` and `s.threads p`. -/
private theorem TreiberWitness.silent {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {spine : List ℕ} (w : TreiberWitness s spine)
    {heap' : List (StackNode V)} {p : P} {ph : TreiberPhase V}
    (hsp : StackSpine heap' s.head spine ∧
      stackSpineVals heap' spine = stackSpineVals s.heap spine)
    (hnode' : NodeOwnershipInv heap' spine (Function.update s.threads p ph))
    (hph_hist : ph.toHistPhase = (s.threads p).toHistPhase) :
    TreiberInv { s with heap := heap', threads := Function.update s.threads p ph } :=
  ⟨spine,
    { validSpine := hsp.1
      nodeOwn := hnode'
      sim := w.sim.congr hsp.2.symm fun q => by
        by_cases hqp : q = p <;> simp [hqp, hph_hist] }⟩

/-- Shared helper updating `LinearizationSim` at the 3 linearization points (successful `pushCAS`,
empty `popRead`, and successful `popCAS`). -/
private theorem TreiberWitness.linearize {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {spine spine' : List ℕ} (w : TreiberWitness s spine)
    {head' : Option ℕ} {p : P} {op : StackOp V} {resp : StackResp V}
    (hsp' : StackSpine s.heap head' spine')
    (hnode' : NodeOwnershipInv s.heap spine' (Function.update s.threads p (.returning resp)))
    (hp_hist : (s.threads p).toHistPhase = .pending op)
    (hstep_stk :
      stackStep (stackSpineVals s.heap spine) op = (stackSpineVals s.heap spine', resp)) :
    TreiberInv
      { s with head := head', threads := Function.update s.threads p (.returning resp) } :=
  ⟨spine',
    { validSpine := hsp'
      nodeOwn := hnode'
      sim := (w.sim.linearize hp_hist hstep_stk).congr rfl fun q => by
        by_cases hqp : q = p <;> simp [hqp, TreiberPhase.toHistPhase] }⟩

private theorem treiberInv_exec {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} {p : P}
    (hinv : TreiberInv s) (hact : s.threads p ≠ .idle) :
    TreiberInv (treiberFreshNodeStep s p).1 := by
  obtain ⟨spine, w⟩ := hinv
  unfold treiberFreshNodeStep
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | pushAlloc v =>
    have hsp_lt := w.validSpine.mem_lt
    exact w.silent (w.validSpine.congr_heap (heap₂ := s.heap ++ [⟨v, none⟩]) fun i hi =>
      List.getElem?_append_left (hsp_lt i hi))
      (w.nodeOwn.alloc hsp_lt) (htp ▸ rfl)
  | pushRead v node =>
    have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
    exact w.silent (w.validSpine.congr_heap (heap₂ := s.heap.set node ⟨v, s.head⟩) fun i hi =>
      List.getElem?_set_ne fun (h : node = i) => w.nodeOwn.own_not_spine p node hp_own (h ▸ hi))
      (w.nodeOwn.update_owns_iff (fun _ => htp ▸ Iff.rfl) (List.length_set ..)
        (fun n hn => List.getElem?_set_ne fun (h : node = n) => hn (h ▸ hp_own))
        (hpc := fun _ _ _ hq => match hq with
          | rfl => List.getElem?_set_self (w.nodeOwn.own_lt p node hp_own)))
      (htp ▸ rfl)
  | pushCAS v node exp =>
    dsimp only
    split
    · rename_i hc
      have hp_own : (s.threads p).OwnsNode node := htp ▸ rfl
      have hnd_eq := w.nodeOwn.pushCAS_nd p v node exp htp
      exact w.linearize (spine' := node :: spine) (op := .push v) (resp := .pushAck)
        ⟨rfl, w.nodeOwn.own_lt p node hp_own, ⟨v, exp⟩, hnd_eq, hc ▸ w.validSpine⟩
        (w.nodeOwn.update_no_own fun q n hqp hq hm =>
          (List.mem_cons.mp hm).elim (fun h => hqp (w.nodeOwn.own_uniq q p n hq (h ▸ hp_own)))
            (w.nodeOwn.own_not_spine q n hq))
        (htp ▸ rfl) (by simp only [stackStep, stackSpineVals, List.filterMap_cons, hnd_eq,
          Option.map_some])
    · exact w.silent ⟨w.validSpine, rfl⟩
        (w.nodeOwn.update_owns_iff (fun _ => htp ▸ Iff.rfl)) (htp ▸ rfl)
  | popRead =>
    cases hh : s.head with
    | none =>
      obtain rfl := (hh ▸ w.validSpine : StackSpine s.heap none spine).eq_nil_of_none
      exact w.linearize (spine' := []) (op := .pop) (resp := .popRet none) trivial
        (w.nodeOwn.update_no_own nofun) (htp ▸ rfl) rfl
    | some top =>
      obtain ⟨_, _, rfl, hlt, _⟩ :=
        (hh ▸ w.validSpine : StackSpine s.heap (some top) spine).eq_cons_of_some
      dsimp only
      rw [← hh]
      exact w.silent ⟨w.validSpine, rfl⟩ (w.nodeOwn.update_owns_iff (fun _ => htp ▸ Iff.rfl)
        (hpn := fun _ hq => (TreiberPhase.popNext.inj hq) ▸
          ⟨hlt, fun r hr => w.nodeOwn.own_not_spine r top hr List.mem_cons_self⟩)) (htp ▸ rfl)
  | popNext top =>
    obtain ⟨htop_lt, htop_no⟩ := w.nodeOwn.popNext_ok p top htp
    have hget : s.heap[top]? = some s.heap[top] := List.getElem?_eq_getElem htop_lt
    dsimp only
    rw [hget]
    exact w.silent ⟨w.validSpine, rfl⟩ (w.nodeOwn.update_owns_iff (fun _ => htp ▸ Iff.rfl)
      (hpcas := fun _ _ _ hq => match hq with | rfl => ⟨htop_lt, htop_no, hget⟩)) (htp ▸ rfl)
  | popCAS top nxt retVal =>
    dsimp only
    split
    · rename_i hc
      obtain ⟨_, _, hnd_top⟩ := w.nodeOwn.popCAS_ok p top nxt retVal htp
      obtain ⟨rest, nd, rfl, _, hnd', hsp_rest⟩ :=
        (hc ▸ w.validSpine : StackSpine s.heap (some top) spine).eq_cons_of_some
      cases hnd_top.symm.trans hnd'
      exact w.linearize (op := .pop) (resp := .popRet (some retVal)) hsp_rest
        (w.nodeOwn.update_no_own fun q n _ hq hm =>
          w.nodeOwn.own_not_spine q n hq (List.mem_cons_of_mem _ hm))
        (htp ▸ rfl)
        (by simp only [stackSpineVals, List.filterMap_cons, hnd_top, Option.map_some, stackStep])
    · exact w.silent ⟨w.validSpine, rfl⟩
        (w.nodeOwn.update_no_own fun q n _ => w.nodeOwn.own_not_spine q n) (htp ▸ rfl)
  | returning resp =>
    refine ⟨spine,
      { w with
        nodeOwn := w.nodeOwn.update_no_own fun q n _ => w.nodeOwn.own_not_spine q n
        sim := (w.sim.flush (htp ▸ rfl)).congr rfl fun q => by
          by_cases hqp : q = p <;> simp [hqp, TreiberPhase.toHistPhase] }⟩

private theorem treiberInv_of_reachable {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} (hs : (treiberFreshNodeSystem P V).Reachable s) :
    TreiberInv s := by
  refine ProgressSystem.Reachable.induction (treiberInv_init P V) ?_ hs
  intro s₁ lbl s₂ _ htr hinv
  cases lbl with
  | invoke p => exact treiberInv_invoke hinv htr
  | exec p done =>
    dsimp only [treiberFreshNodeSystem] at htr
    exact (Prod.mk.inj htr.2).1 ▸ treiberInv_exec hinv htr.1

end LinearizabilityProof

/-- Fresh-node model step for #7501 (after [Treiber1986];
[Hendler, Shavit, and Yerushalmi, §5, Lemma 5.13, p. 214][HendlerShavitYerushalmi2004]): for every
reachable configuration `s` of `treiberFreshNodeSystem P V`, the recorded concurrent history
`s.history` is linearizable with respect to the sequential LIFO stack specification
`stackSeqSpec V`. `TreiberStack.ABA` discharges the version-tagged free-list recycling model
(`treiberTagged_isLinearizable`), leaving elimination-backoff and hazard-pointer safe memory
reclamation open in #7501. -/
theorem treiberFreshNode_isLinearizable {P V : Type u} [DecidableEq P]
    {s : TreiberFreshNodeState P V} (hs : (treiberFreshNodeSystem P V).Reachable s) :
    IsLinearizable (fun _ : Unit => stackSeqSpec V) s.history :=
  let ⟨_, w⟩ := treiberInv_of_reachable hs
  w.sim.isLinearizable

end Cslib.Distributed.ConcurrentObjects
