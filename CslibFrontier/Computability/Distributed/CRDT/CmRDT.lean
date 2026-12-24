/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CausalBroadcast.Causal
import CslibFrontier.Foundations.Relation.TopologicalOrder
import Mathlib.Data.Fintype.Prod

/-!
# Operation-Based Commutative Replicated Data Types (`CmRDT`) and Causal Broadcast

This module formalizes operation-based Commutative Replicated Data Types (`CmRDT`), causal
linearizations, the bridge to Birman–Schiper–Stephenson causal broadcast (`bssLTS`), and causal
evaluation / deliverability operators as foundational steps toward #7502 (after Shapiro, Preguiça,
Baquero, and Zawirski [ShapiroPreguicaBaqueroZawirski2011], §§2.4 & 3.2.2, Theorems 2.2 & 3.2,
and [ShapiroPreguicaBaqueroZawirski2011R], §§2.2.2, 2.3.2 & 2.4.2, Proposition 2.2 & Specification
4).

## Main definitions

* `Cslib.Distributed.CRDT.CmRDT`: operation-based replicated data type with `prepare` and
  downstream `effect`.
* `Cslib.Distributed.CRDT.EffectsCommute`, `Cslib.Distributed.CRDT.ConcurrentCommute`,
  `Cslib.Distributed.CRDT.IsCausallyClosed`, `Cslib.Distributed.CRDT.IsCausalLinearization`:
  unconditional vs. concurrent downstream commutativity, causal closure, and duplicate-free causal
  linearizations.
* `Cslib.Distributed.CRDT.CmRDT.bssReplicaState`: `CmRDT` replica state induced by the `delivered`
  log of `Cslib.Distributed.CausalBroadcast.BSSState`.
* `Cslib.Distributed.CRDT.CmRDT.evalCausalSet`, `Cslib.Distributed.CRDT.deliverableIter`,
  `Cslib.Distributed.CRDT.deliverableEvents`: causal-set evaluation and least causal-readiness
  fixpoint computation.

## Main results

* `Cslib.Distributed.CRDT.CmRDT.causalLinearization_eq`: op-based `SEC` step showing any two causal
  linearizations of a finite event set with commuting concurrent effects evaluate to the exact same
  state.
* `Cslib.Distributed.CRDT.CmRDT.bss_strong_convergence`,
  `Cslib.Distributed.CRDT.CmRDT.bss_quiescent_convergence`: causal-broadcast bridge steps over
  `CausalBroadcast.bssLTS F` for arbitrary crash-fault sets `F : Set P`.
* `Cslib.Distributed.CRDT.exists_causalLinearization`,
  `Cslib.Distributed.CRDT.CmRDT.evalCausalSet_eq_foldl`,
  `Cslib.Distributed.CRDT.CmRDT.evalCausalSet_insert_max`,
  `Cslib.Distributed.CRDT.deliverableEvents_subset`,
  `Cslib.Distributed.CRDT.deliverableEvents_mono`,
  `Cslib.Distributed.CRDT.deliverableEvents_deps_closed`,
  `Cslib.Distributed.CRDT.deliverableEvents_isCausallyClosed`,
  `Cslib.Distributed.CRDT.deliverableEvents_eq_self_of_closed`,
  `Cslib.Distributed.CRDT.deliverableEvents_insert_fresh`: causal evaluation and deliverability
  characterizations.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

open Cslib Cslib.ωSequence Cslib.Distributed.CausalBroadcast
open Cslib.ForMathlib.Relation.Acyclic (of_trans_irrefl exists_topological_list
  exists_minimal_mem)

/-! ### Operation-based Commutative Replicated Data Types (`CmRDT`) -/

/-- An operation-based **Commutative Replicated Data Type (`CmRDT`)** (after
[ShapiroPreguicaBaqueroZawirski2011], §2.4, pp. 7–8;
[ShapiroPreguicaBaqueroZawirski2011R], §2.2.2 & §2.3.2, pp. 8–11): local updates execute a
side-effect-free `prepare : Op → S → Eff` at the originating replica to produce a downstream
effect payload `Eff`, which is then applied via `effect : Eff → S → S` at all replicas in causal
order. -/
structure CmRDT (S Op Eff Q : Type*) where
  /-- Initial state `s⁰` of every replica. -/
  init : S
  /-- Side-effect-free local query `q : S → Q`. -/
  query : S → Q
  /-- Source-local phase computing the downstream effect payload from `(op, sourceState)`. -/
  prepare : Op → S → Eff
  /-- Downstream state transformer applied at every replica upon delivery. -/
  effect : Eff → S → S

/-- Unconditional downstream commutativity: all effect payloads commute on every state `s`. -/
@[expose]
def EffectsCommute {S Eff : Type*} (effect : Eff → S → S) : Prop :=
  ∀ d₁ d₂ s, effect d₁ (effect d₂ s) = effect d₂ (effect d₁ s)

/-- Concurrent downstream commutativity over an event set `H` with causal precedence `prec`
([ShapiroPreguicaBaqueroZawirski2011], §2.4 Definition 2.6 & Theorem 2.2, p. 8): any two distinct
concurrent events `e₁, e₂ ∈ H` (`¬ prec e₁ e₂` and `¬ prec e₂ e₁`) have commuting downstream
effects. -/
@[expose]
def ConcurrentCommute {S Ev Eff : Type*} (effect : Eff → S → S)
    (prec : Ev → Ev → Prop) (effOf : Ev → Eff) (H : Set Ev) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → ¬ prec e₁ e₂ → ¬ prec e₂ e₁ →
    ∀ s, effect (effOf e₁) (effect (effOf e₂) s) = effect (effOf e₂) (effect (effOf e₁) s)

theorem EffectsCommute.concurrentCommute {S Ev Eff : Type*} {effect : Eff → S → S}
    (hcomm : EffectsCommute effect) (prec : Ev → Ev → Prop) (effOf : Ev → Eff) (H : Set Ev) :
    ConcurrentCommute effect prec effOf H :=
  fun _ _ _ _ _ _ _ s => hcomm _ _ s

/-- Set `H` is causally closed (downward closed) with respect to causal precedence `prec`. -/
@[expose]
def IsCausallyClosed {Ev : Type*} (prec : Ev → Ev → Prop) (H : Finset Ev) : Prop :=
  ∀ e ∈ H, ∀ e', prec e' e → e' ∈ H

theorem isCausallyClosed_empty {Ev : Type*} (prec : Ev → Ev → Prop) :
    IsCausallyClosed prec (∅ : Finset Ev) :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem IsCausallyClosed.union {Ev : Type*} [DecidableEq Ev] {prec : Ev → Ev → Prop}
    {H₁ H₂ : Finset Ev} (h₁ : IsCausallyClosed prec H₁) (h₂ : IsCausallyClosed prec H₂) :
    IsCausallyClosed prec (H₁ ∪ H₂) :=
  fun e he e' hprec => (Finset.mem_union.mp he).elim
    (fun he₁ => Finset.mem_union_left H₂ (h₁ e he₁ e' hprec))
    (fun he₂ => Finset.mem_union_right H₁ (h₂ e he₂ e' hprec))

/-- List `l` is a duplicate-free causal linearization of finite event set `H` with respect to
`prec`: `l.Nodup`, `l` has the same elements as `H`, and `prec e₁ e₂` implies `e₁` appears strictly
before `e₂` in `l` (`l.idxOf e₁ < l.idxOf e₂`). -/
@[expose]
def IsCausalLinearization {Ev : Type*} [DecidableEq Ev]
    (prec : Ev → Ev → Prop) (H : Finset Ev) (l : List Ev) : Prop :=
  l.Nodup ∧ (∀ e, e ∈ l ↔ e ∈ H) ∧
    ∀ e₁ ∈ l, ∀ e₂ ∈ l, prec e₁ e₂ → l.idxOf e₁ < l.idxOf e₂

/-- Peeling the final element `e` from a causal linearization `l ++ [e]` of `H`: `e ∈ H` is
`prec`-maximal in `H` and `l` is a causal linearization of `H.erase e`. -/
theorem IsCausalLinearization.of_append_singleton {Ev : Type*} [DecidableEq Ev]
    {prec : Ev → Ev → Prop} {H : Finset Ev} {l : List Ev} {e : Ev}
    (hl : IsCausalLinearization prec H (l ++ [e])) :
    e ∈ H ∧ (∀ y ∈ H, ¬ prec e y) ∧ IsCausalLinearization prec (H.erase e) l := by
  have he_mem_l : e ∈ l ++ [e] := List.mem_append_right l List.mem_cons_self
  obtain ⟨hnodup_l, _, hdisj⟩ := List.nodup_append.mp hl.1
  have he_not_l : e ∉ l := fun h => hdisj e h e List.mem_cons_self rfl
  refine ⟨(hl.2.1 e).mp he_mem_l, fun y hyH hprec => ?_, hnodup_l, fun u => ?_,
    fun u₁ hu₁ u₂ hu₂ hprec => ?_⟩
  · have hy_l : y ∈ l ++ [e] := (hl.2.1 y).mpr hyH
    have hidx_lt := hl.2.2 e he_mem_l y hy_l hprec
    have hidx_y := List.idxOf_lt_length_of_mem hy_l
    simp only [List.idxOf_append_of_notMem he_not_l, List.idxOf_cons_self, Nat.add_zero,
      List.length_append, List.length_singleton] at hidx_lt hidx_y
    omega
  · simp only [Finset.mem_erase, ← hl.2.1 u, List.mem_append, List.mem_singleton]
    exact ⟨fun h => ⟨fun h' => he_not_l (h' ▸ h), Or.inl h⟩, fun ⟨hne, h⟩ => h.resolve_right hne⟩
  · have hlt := hl.2.2 u₁ (List.mem_append_left _ hu₁) u₂ (List.mem_append_left _ hu₂) hprec
    rwa [List.idxOf_append_of_mem hu₁, List.idxOf_append_of_mem hu₂] at hlt

private theorem pairwise_not_prec_of_idxOf_lt {Ev : Type*} [DecidableEq Ev]
    {prec : Ev → Ev → Prop} {l : List Ev} (hnodup : l.Nodup)
    (hord : ∀ e₁ ∈ l, ∀ e₂ ∈ l, prec e₁ e₂ → l.idxOf e₁ < l.idxOf e₂) :
    l.Pairwise (fun a b => ¬ prec b a) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij hprec
  have hlt := hord l[j] (List.getElem_mem hj) l[i] (List.getElem_mem hi) hprec
  rw [hnodup.idxOf_getElem j hj, hnodup.idxOf_getElem i hi] at hlt
  omega

private theorem idxOf_lt_of_pairwise_not_prec {Ev : Type*} [DecidableEq Ev]
    {prec : Ev → Ev → Prop} [Std.Irrefl prec] {l : List Ev}
    (hpw : l.Pairwise (fun a b => ¬ prec b a)) :
    ∀ e₁ ∈ l, ∀ e₂ ∈ l, prec e₁ e₂ → l.idxOf e₁ < l.idxOf e₂ := by
  intro e₁ he₁ e₂ he₂ hprec
  have hi : l.idxOf e₁ < l.length := List.idxOf_lt_length_of_mem he₁
  have hj : l.idxOf e₂ < l.length := List.idxOf_lt_length_of_mem he₂
  rcases lt_trichotomy (l.idxOf e₁) (l.idxOf e₂) with hlt | heq | hgt
  · exact hlt
  · exact absurd ((List.idxOf_inj he₁).mp heq ▸ hprec) (irrefl e₂)
  · exact absurd hprec (by
      simpa [List.getElem_idxOf hi, List.getElem_idxOf hj] using
        hpw.rel_getElem_of_lt hj hi hgt)

private theorem foldl_comm_prefix {S Ev Eff : Type*} (effect : Eff → S → S) (effOf : Ev → Eff)
    (a : Ev) (pre : List Ev)
    (hcomm : ∀ x ∈ pre, ∀ s,
      effect (effOf a) (effect (effOf x) s) = effect (effOf x) (effect (effOf a) s))
    (s₀ : S) :
    effect (effOf a) (pre.foldl (fun s e => effect (effOf e) s) s₀) =
      pre.foldl (fun s e => effect (effOf e) s) (effect (effOf a) s₀) := by
  induction pre generalizing s₀ with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [← hcomm x List.mem_cons_self s₀]
    exact ih (fun y hy => hcomm y (List.mem_cons_of_mem x hy)) (effect (effOf x) s₀)

private theorem foldl_eq_of_perm_pairwise {S Ev Eff : Type*}
    (effect : Eff → S → S) (prec : Ev → Ev → Prop) (effOf : Ev → Eff) (H : Set Ev)
    (hcomm : ConcurrentCommute effect prec effOf H) :
    ∀ {l₁ l₂ : List Ev},
      l₁.Perm l₂ →
      l₁.Nodup →
      (∀ e ∈ l₁, e ∈ H) →
      l₁.Pairwise (fun a b => ¬ prec b a) →
      l₂.Pairwise (fun a b => ¬ prec b a) →
      ∀ s₀, l₁.foldl (fun s e => effect (effOf e) s) s₀ =
        l₂.foldl (fun s e => effect (effOf e) s) s₀
  | [], l₂, hperm, _, _, _, _, _ => by
      rw [hperm.nil_eq]
  | a :: t₁, l₂, hperm, hnodup₁, hsub₁, hpw₁, hpw₂, s₀ => by
      have hnodup₂ : l₂.Nodup := hperm.nodup_iff.mp hnodup₁
      have ha_mem₂ : a ∈ l₂ := hperm.subset List.mem_cons_self
      obtain ⟨pre, suf, rfl⟩ := List.append_of_mem ha_mem₂
      obtain ⟨ha_not_t₁, hnodup_t₁⟩ := List.nodup_cons.mp hnodup₁
      obtain ⟨hpw_a_t₁, hpw_t₁⟩ := List.pairwise_cons.mp hpw₁
      have hperm_rem : t₁.Perm (pre ++ suf) :=
        (hperm.trans List.perm_middle).cons_inv
      have ha_not_pre : a ∉ pre := fun hmem =>
        (List.nodup_append.mp hnodup₂).2.2 a hmem a List.mem_cons_self rfl
      have hcomm_pre : ∀ x ∈ pre, ∀ s,
          effect (effOf a) (effect (effOf x) s) = effect (effOf x) (effect (effOf a) s) := by
        intro x hx s
        have hx_t₁ : x ∈ t₁ := hperm_rem.symm.subset (List.mem_append_left suf hx)
        have hne : a ≠ x := fun heq => ha_not_pre (heq ▸ hx)
        exact hcomm a (hsub₁ a List.mem_cons_self) x (hsub₁ x (List.mem_cons_of_mem a hx_t₁))
          hne ((List.pairwise_append.mp hpw₂).2.2 x hx a List.mem_cons_self) (hpw_a_t₁ x hx_t₁) s
      have hpw_rem : (pre ++ suf).Pairwise (fun u v => ¬ prec v u) :=
        hpw₂.sublist (List.Sublist.append (List.Sublist.refl pre) (List.sublist_cons_self a suf))
      simp only [List.foldl_cons, List.foldl_append]
      rw [foldl_comm_prefix effect effOf a pre hcomm_pre s₀, ← List.foldl_append]
      exact foldl_eq_of_perm_pairwise effect prec effOf H hcomm hperm_rem hnodup_t₁
        (fun e he => hsub₁ e (List.mem_cons_of_mem a he)) hpw_t₁ hpw_rem (effect (effOf a) s₀)

/-- Op-based Strong Eventual Consistency (`SEC`) strong-convergence step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §2.4 Theorem 2.2, p. 8;
[ShapiroPreguicaBaqueroZawirski2011R], §2.3.2 Proposition 2.2, p. 11): for any finite event set
`H : Finset Ev` whose concurrent events commute under `C.effect`, any two causal linearizations
`l₁` and `l₂` of `H` evaluate from `C.init` to the exact same state. -/
theorem CmRDT.causalLinearization_eq {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) {prec : Ev → Ev → Prop} {effOf : Ev → Eff}
    {H : Finset Ev} {l₁ l₂ : List Ev}
    (hcomm : ConcurrentCommute C.effect prec effOf (H : Set Ev))
    (hl₁ : IsCausalLinearization prec H l₁)
    (hl₂ : IsCausalLinearization prec H l₂) :
    l₁.foldl (fun s e => C.effect (effOf e) s) C.init =
      l₂.foldl (fun s e => C.effect (effOf e) s) C.init := by
  have hperm : l₁.Perm l₂ :=
    (List.perm_ext_iff_of_nodup hl₁.1 hl₂.1).mpr fun e => (hl₁.2.1 e).trans (hl₂.2.1 e).symm
  exact foldl_eq_of_perm_pairwise C.effect prec effOf (H : Set Ev) hcomm hperm hl₁.1
    (fun e he => (hl₁.2.1 e).mp he)
    (pairwise_not_prec_of_idxOf_lt hl₁.1 hl₁.2.2)
    (pairwise_not_prec_of_idxOf_lt hl₂.1 hl₂.2.2)
    C.init

/-! ### Bridge to `Cslib.Distributed.CausalBroadcast` (`CBCAST`) -/

section CausalBroadcastBridge

variable {P S Op Eff Q : Type*} [Fintype P] [DecidableEq P] [DecidableEq Eff]

/-- Replica state of `C : CmRDT S Op Eff Q` at process `q : P` induced by applying `C.effect`
along `q`'s causally delivered packet log `(s.proc q).delivered` in
`Cslib.Distributed.CausalBroadcast.BSSState P Eff`. -/
@[expose]
def CmRDT.bssReplicaState (C : CmRDT S Op Eff Q) (s : BSSState P Eff) (q : P) : S :=
  ((s.proc q).delivered).foldl (fun st pkt => C.effect pkt.payload st) C.init

/-- Every process's `delivered` log in `bssLTS F` forms a causally closed, duplicate-free
`IsCausalLinearization` of `(s.proc q).delivered.toFinset` under `CausalPrec xl`. -/
theorem bss_delivered_isCausalLinearization {F : Set P}
    {xl : List (BSSAction P Eff)} {s : BSSState P Eff}
    (hmtr : (bssLTS F).MTr (bssInit P Eff) xl s) (q : P) :
    IsCausallyClosed (CausalPrec xl) (s.proc q).delivered.toFinset ∧
      IsCausalLinearization (CausalPrec xl) (s.proc q).delivered.toFinset (s.proc q).delivered := by
  refine ⟨?_, bss_no_duplicates hmtr q, fun _ => List.mem_toFinset.symm, ?_⟩
  · intro b₂ hb₂ b₁ hprec
    have hb₂_del : b₂ ∈ (s.proc q).delivered := List.mem_toFinset.mp hb₂
    refine List.mem_toFinset.mpr
      (bss_causal_delivery hmtr ?_ (bss_integrity hmtr q hb₂_del) hprec q hb₂_del).1
    clear hb₂ hb₂_del
    induction hprec with
    | single hstep => exact hstep.elim (fun ⟨i, _, hi, _, _, hbi, _, _⟩ => ⟨i, hi, hbi⟩) And.left
    | tail _ _ ih => exact ih
  · exact fun b₁ hb₁ b₂ hb₂ hprec =>
      (bss_causal_delivery hmtr (bss_integrity hmtr q hb₁) (bss_integrity hmtr q hb₂) hprec q hb₂).2

/-- Causal-broadcast to `CmRDT` strong-convergence bridge step (toward #7502, connecting
`Cslib.Distributed.CausalBroadcast.bssLTS` of [BirmanSchiperStephenson1991], §5.1, directly to
[ShapiroPreguicaBaqueroZawirski2011], §2.4 Theorem 2.2, p. 8): for any static crash-fault set
`F : Set P`, in any finite execution of `bssLTS F`, if concurrent broadcasts in `BroadcastIn xl`
have commuting downstream effects under `C.effect`, then any two processes `p` and `q` (faulty or
correct) that have delivered the same set of packets have identical `CmRDT` states and query
outputs. -/
theorem CmRDT.bss_strong_convergence (C : CmRDT S Op Eff Q) {F : Set P}
    {xl : List (BSSAction P Eff)} {s : BSSState P Eff}
    (hmtr : (bssLTS F).MTr (bssInit P Eff) xl s)
    (hcomm : ConcurrentCommute C.effect (CausalPrec xl) Packet.payload (BroadcastIn xl))
    {p q : P} (hsame : ∀ pkt, pkt ∈ (s.proc p).delivered ↔ pkt ∈ (s.proc q).delivered) :
    C.bssReplicaState s p = C.bssReplicaState s q ∧
      C.query (C.bssReplicaState s p) = C.query (C.bssReplicaState s q) := by
  have hfin_eq : (s.proc p).delivered.toFinset = (s.proc q).delivered.toFinset :=
    Finset.ext fun pkt => by simp [hsame pkt]
  have hcomm_sub : ConcurrentCommute C.effect (CausalPrec xl) Packet.payload
      ((s.proc p).delivered.toFinset : Set (Packet P Eff)) :=
    fun b₁ hb₁ b₂ hb₂ => hcomm b₁ (bss_integrity hmtr p (List.mem_toFinset.mp hb₁))
      b₂ (bss_integrity hmtr p (List.mem_toFinset.mp hb₂))
  have hstate_eq : C.bssReplicaState s p = C.bssReplicaState s q :=
    C.causalLinearization_eq hcomm_sub (bss_delivered_isCausalLinearization hmtr p).2
      (hfin_eq ▸ (bss_delivered_isCausalLinearization hmtr q).2)
  exact ⟨hstate_eq, congrArg C.query hstate_eq⟩

/-- Causal-broadcast to `CmRDT` quiescent eventual-convergence bridge step (toward #7502,
combining `bss_live_of_atomic_multicast` and `CmRDT.bss_strong_convergence`): in any fair infinite
execution `(ss, xs)` of `bssLTS F` with atomic multicast steps (`∀ k, IsAtomicMulticastAction
(xs k)`), if no new broadcasts occur from step `K` onward (`∀ k ≥ K, emittedPacket (ss k) (xs k) =
none`) and concurrent broadcasts commute under `C.effect`, then there exists a convergence step
`M ≥ K` after which all non-crashed replicas `p ∉ F`, `q ∉ F` permanently share identical `CmRDT`
states (`∀ k ≥ M, C.bssReplicaState (ss k) p = C.bssReplicaState (ss k) q`). -/
theorem CmRDT.bss_quiescent_convergence (C : CmRDT S Op Eff Q) {F : Set P}
    {ss : ωSequence (BSSState P Eff)} {xs : ωSequence (BSSAction P Eff)}
    (hinit : ss 0 = bssInit P Eff) (he : (bssLTS F).OmegaExecution ss xs)
    (hfair : BSSFair F ss xs) (hatomic : ∀ k, IsAtomicMulticastAction (xs k))
    {K : ℕ} (hquiesce : ∀ k, K ≤ k → emittedPacket (ss k) (xs k) = none)
    (hcomm : ∀ k, ConcurrentCommute C.effect (CausalPrec (xs.extract 0 k))
      Packet.payload (BroadcastIn (xs.extract 0 k))) :
    ∃ M, K ≤ M ∧ ∀ k, M ≤ k → ∀ p ∉ F, ∀ q ∉ F,
      C.bssReplicaState (ss k) p = C.bssReplicaState (ss k) q := by
  have hlive_pair : ∀ (idx : Fin K × P), ∃ m : ℕ,
      idx.2 ∉ F → ∀ b, emittedPacket (ss idx.1.val) (xs idx.1.val) = some b →
        b ∈ ((ss m).proc idx.2).delivered := by
    rintro ⟨⟨i, _⟩, q⟩
    by_cases hq : q ∈ F
    · exact ⟨0, fun hq' => absurd hq hq'⟩
    cases hem : emittedPacket (ss i) (xs i) with
    | none => exact ⟨0, fun _ _ h => by cases h⟩
    | some b =>
      obtain ⟨m, hm⟩ := bss_live_of_atomic_multicast hinit he hfair hatomic hq hem
      exact ⟨m, fun _ b' hb' => Option.some.inj hb' ▸ hm⟩
  choose mFn hmFn using hlive_pair
  let M := max K ((Finset.univ : Finset (Fin K × P)).sup mFn)
  refine ⟨M, Nat.le_max_left _ _, fun k hkM p hp q hq => ?_⟩
  have hmtr (n : ℕ) : (bssLTS F).MTr (bssInit P Eff) (xs.extract 0 n) (ss n) :=
    hinit ▸ he.extract_mTr (Nat.zero_le n)
  have hall_deliv : ∀ r : P, r ∉ F → ∀ pkt,
      pkt ∈ ((ss k).proc r).delivered ↔ pkt ∈ BroadcastIn (xs.extract 0 k) := by
    intro r hr pkt
    constructor
    · exact bss_integrity (hmtr k) r
    · rintro ⟨i, hi_len, hbi⟩
      have hi_lt_k : i < k := by
        simpa [ωSequence.length_extract] using hi_len
      have htake : (xs.extract 0 k).take i = xs.extract 0 i := by
        rw [← ωSequence.append_extract_extract (Nat.zero_le i) hi_lt_k.le,
          List.take_left' (by simp [ωSequence.length_extract])]
      have hget : (xs.extract 0 k)[i] = xs i := by
        rw [ωSequence.get_extract (by omega), Nat.zero_add]
      obtain ⟨_, hrun_i⟩ := (bssLTS_mTr_iff F (bssInit P Eff) (xs.extract 0 i) (ss i)).mp (hmtr i)
      have hem_i : emittedPacket (ss i) (xs i) = some pkt := by
        simpa [bssStateAt, htake, ← hrun_i, hget] using hbi
      have hi_lt_K : i < K := not_le.mp fun hge => by simp [hquiesce i hge] at hem_i
      exact bss_omega_delivered_mono he
        ((Finset.le_sup (f := mFn) (Finset.mem_univ (⟨i, hi_lt_K⟩, r))).trans
          ((Nat.le_max_right K _).trans hkM))
        (hmFn (⟨i, hi_lt_K⟩, r) hr pkt hem_i)
  exact (C.bss_strong_convergence (hmtr k) (hcomm k) fun pkt =>
    (hall_deliv p hp pkt).trans (hall_deliv q hq pkt).symm).1

end CausalBroadcastBridge

/-! ### Causal-set evaluation and deliverability -/

section CausalEval

/-- Every finite event set `H : Finset Ev` equipped with a strict partial order `prec` admits a
causal linearization `l : List Ev` (`IsCausalLinearization prec H l`). -/
theorem exists_causalLinearization {Ev : Type*} [DecidableEq Ev]
    (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec] (H : Finset Ev) :
    ∃ l : List Ev, IsCausalLinearization prec H l := by
  obtain ⟨l, hnd, hmem, hpw⟩ :=
    exists_topological_list (of_trans_irrefl (r := prec)) H
  exact ⟨l, hnd, hmem, idxOf_lt_of_pairwise_not_prec (hpw.imp fun h hba => h (.single hba))⟩

/-- Evaluate `C : CmRDT S Op Eff Q` on a finite event set `H : Finset Ev` ordered by strict
partial order `prec` via causal linearization ([ShapiroPreguicaBaqueroZawirski2011], §3.2.2
Theorem 3.2, pp. 9–10). Under `ConcurrentCommute`, `CmRDT.evalCausalSet_eq_foldl` proves this value
is independent of the chosen causal linearization. -/
@[expose]
noncomputable def CmRDT.evalCausalSet {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (effOf : Ev → Eff) (H : Finset Ev) : S :=
  (Classical.choose (exists_causalLinearization prec H)).foldl
    (fun s e => C.effect (effOf e) s) C.init

/-- Under `ConcurrentCommute`, `C.evalCausalSet prec effOf H` agrees with folding `C.effect` over
any causal linearization `l` of `H`. -/
theorem CmRDT.evalCausalSet_eq_foldl {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (effOf : Ev → Eff) {H : Finset Ev} {l : List Ev}
    (hcomm : ConcurrentCommute C.effect prec effOf (H : Set Ev))
    (hl : IsCausalLinearization prec H l) :
    C.evalCausalSet prec effOf H = l.foldl (fun s e => C.effect (effOf e) s) C.init :=
  C.causalLinearization_eq hcomm (Classical.choose_spec (exists_causalLinearization prec H)) hl

@[simp]
theorem CmRDT.evalCausalSet_empty {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (effOf : Ev → Eff) :
    C.evalCausalSet prec effOf (∅ : Finset Ev) = C.init :=
  C.evalCausalSet_eq_foldl prec effOf (fun _ h => by simp at h)
    ⟨List.nodup_nil, by simp, by simp⟩

/-- Adding a fresh causally maximal event `e ∉ H` (`∀ x ∈ H, ¬ prec e x`) advances
`C.evalCausalSet` by applying `C.effect (effOf e)` directly to `C.evalCausalSet prec effOf H`. -/
theorem CmRDT.evalCausalSet_insert_max {S Op Eff Q Ev : Type*} [DecidableEq Ev]
    (C : CmRDT S Op Eff Q) (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (effOf : Ev → Eff) {H : Finset Ev} {e : Ev} (he_not : e ∉ H)
    (hmax : ∀ x ∈ H, ¬ prec e x)
    (hcomm : ConcurrentCommute C.effect prec effOf ((insert e H : Finset Ev) : Set Ev)) :
    C.evalCausalSet prec effOf (insert e H) =
      C.effect (effOf e) (C.evalCausalSet prec effOf H) := by
  obtain ⟨l, hl⟩ := exists_causalLinearization prec H
  have he_not_l : e ∉ l := fun h => he_not ((hl.2.1 e).mp h)
  have hnodup_app : (l ++ [e]).Nodup :=
    List.nodup_append.mpr ⟨hl.1, List.nodup_singleton e,
      fun _ hx _ hy hxy => he_not_l (List.mem_singleton.mp hy ▸ (hxy ▸ hx))⟩
  have hpw_app : (l ++ [e]).Pairwise (fun a b => ¬ prec b a) :=
    List.pairwise_append.mpr ⟨pairwise_not_prec_of_idxOf_lt hl.1 hl.2.2,
      List.pairwise_singleton _ e,
      fun x hx _ hy => List.mem_singleton.mp hy ▸ hmax x ((hl.2.1 x).mp hx)⟩
  have hlin_app : IsCausalLinearization prec (insert e H) (l ++ [e]) := by
    refine ⟨hnodup_app, fun x => ?_, idxOf_lt_of_pairwise_not_prec hpw_app⟩
    rw [List.mem_append, List.mem_singleton, hl.2.1 x, Finset.mem_insert]
    exact or_comm
  have hcomm_H : ConcurrentCommute C.effect prec effOf (H : Set Ev) :=
    fun x hx y hy => hcomm x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
  rw [C.evalCausalSet_eq_foldl prec effOf hcomm hlin_app, List.foldl_append, List.foldl_cons,
    List.foldl_nil, ← C.evalCausalSet_eq_foldl prec effOf hcomm_H hl]

/-- Iterated causal-readiness step starting from `∅`: after `n` rounds against known-event pool
`M`, key projection `key : Ev → K`, and explicit dependency map `deps : Ev → Finset K`, returns the
subset of events in `M` whose transitive `deps` chains of depth `< n` are all satisfied inside
`M.image key` ([ShapiroPreguicaBaqueroZawirski2011], §3.2.2 Theorem 3.2, pp. 9–10;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13). -/
@[expose]
def deliverableIter {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) : ℕ → Finset Ev
  | 0 => ∅
  | n + 1 =>
      let D := deliverableIter key deps M n
      D ∪ M.filter (fun e => deps e ⊆ D.image key)

/-- Least causal-readiness fixpoint of a known-event pool `M` under key projection `key` and
dependency map `deps`, computed in `M.card` iterations of `deliverableIter` (strictly smaller than
`M` when `M` contains self- or cyclic dependencies; e.g. `∅` on `{e}` with `key e ∈ deps e`). -/
@[expose]
def deliverableEvents {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) : Finset Ev :=
  deliverableIter key deps M M.card

private theorem deliverableIter_subset {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) :
    ∀ n, deliverableIter key deps M n ⊆ M
  | 0 => Finset.empty_subset M
  | n + 1 => Finset.union_subset (deliverableIter_subset key deps M n) (Finset.filter_subset _ M)

private theorem deliverableIter_step_mono {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) (n : ℕ) :
    deliverableIter key deps M n ⊆ deliverableIter key deps M (n + 1) :=
  Finset.subset_union_left

private theorem deliverableIter_mono_nat {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) {m n : ℕ} (hmn : m ≤ n) :
    deliverableIter key deps M m ⊆ deliverableIter key deps M n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    exact Finset.Subset.trans (ih (Nat.le_add_right m k))
      (deliverableIter_step_mono key deps M (m + k))

private theorem deliverableIter_mono_pool {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) {M₁ M₂ : Finset Ev} (hM : M₁ ⊆ M₂) :
    ∀ n, deliverableIter key deps M₁ n ⊆ deliverableIter key deps M₂ n
  | 0 => Finset.Subset.refl _
  | n + 1 => Finset.union_subset_union (deliverableIter_mono_pool key deps hM n) fun _ he =>
    Finset.mem_filter.mpr ⟨hM (Finset.mem_filter.mp he).1,
      (Finset.mem_filter.mp he).2.trans
        (Finset.image_subset_image (deliverableIter_mono_pool key deps hM n))⟩

private theorem deliverableIter_deps_closed {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) :
    ∀ n e, e ∈ deliverableIter key deps M n →
      deps e ⊆ (deliverableIter key deps M n).image key
  | 0, _, he => absurd he (Finset.notMem_empty _)
  | n + 1, e, he => by
      simp only [deliverableIter, Finset.mem_union, Finset.mem_filter] at he ⊢
      rcases he with hD | ⟨_, hdeps⟩
      · exact (deliverableIter_deps_closed key deps M n e hD).trans
          (Finset.image_subset_image Finset.subset_union_left)
      · exact hdeps.trans (Finset.image_subset_image Finset.subset_union_left)

private theorem deliverableIter_fixpoint {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) :
    deliverableIter key deps M (M.card + 1) = deliverableEvents key deps M := by
  have hstab : ∀ k, deliverableIter key deps M (k + 1) = deliverableIter key deps M k →
      ∀ j, deliverableIter key deps M (k + j) = deliverableIter key deps M k := by
    intro k hk j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc, deliverableIter, ih, ← deliverableIter, hk]
  by_cases hfp : ∃ k ≤ M.card, deliverableIter key deps M (k + 1) = deliverableIter key deps M k
  · obtain ⟨k, hk_le, hk_eq⟩ := hfp
    have h1 := hstab k hk_eq (M.card + 1 - k)
    have h2 := hstab k hk_eq (M.card - k)
    rw [show k + (M.card + 1 - k) = M.card + 1 by omega] at h1
    rw [show k + (M.card - k) = M.card by omega] at h2
    exact h1.trans h2.symm
  · exfalso
    have hlt : ∀ k ≤ M.card + 1, k ≤ (deliverableIter key deps M k).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hne : deliverableIter key deps M (k + 1) ≠ deliverableIter key deps M k :=
          fun heq => hfp ⟨k, by omega, heq⟩
        have hss : deliverableIter key deps M k ⊂ deliverableIter key deps M (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hne.symm⟩
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Finset.card_lt_card hss))
    exact Nat.not_succ_le_self M.card
      ((hlt (M.card + 1) le_rfl).trans
        (Finset.card_le_card (deliverableIter_subset key deps M (M.card + 1))))

/-- Every causally deliverable event belongs to the known-event pool `M`. -/
theorem deliverableEvents_subset {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) :
    deliverableEvents key deps M ⊆ M :=
  deliverableIter_subset key deps M M.card

/-- Monotonicity of `deliverableEvents`: growing the known-event pool `M₁ ⊆ M₂` monotonically
grows the causally deliverable subset. -/
theorem deliverableEvents_mono {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) {M₁ M₂ : Finset Ev} (hM : M₁ ⊆ M₂) :
    deliverableEvents key deps M₁ ⊆ deliverableEvents key deps M₂ :=
  Finset.Subset.trans
    (deliverableIter_mono_pool key deps hM M₁.card)
    (deliverableIter_mono_nat key deps M₂ (Finset.card_le_card hM))

/-- On any (possibly out-of-order) known-event pool `M`, every event in
`deliverableEvents key deps M` has all of its `deps` satisfied inside
`(deliverableEvents key deps M).image key`. -/
theorem deliverableEvents_deps_closed {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) (M : Finset Ev) :
    ∀ e ∈ deliverableEvents key deps M, deps e ⊆ (deliverableEvents key deps M).image key :=
  deliverableIter_deps_closed key deps M M.card

/-- Under `deps` completeness (`prec x e → Relation.TransGen (fun a b => a ∈ deps b) x e`),
`deliverableEvents id deps M` is causally closed with respect to `prec` on every (including
out-of-order) known-event pool `M`. -/
theorem deliverableEvents_isCausallyClosed {Ev : Type*} [DecidableEq Ev]
    (prec : Ev → Ev → Prop) (deps : Ev → Finset Ev)
    (hcomplete : ∀ x e, prec x e → Relation.TransGen (fun a b => a ∈ deps b) x e)
    (M : Finset Ev) :
    IsCausallyClosed prec (deliverableEvents id deps M) := by
  intro e he x hprec
  have hstep : ∀ {a b}, Relation.TransGen (fun u v => u ∈ deps v) a b →
      b ∈ deliverableEvents id deps M → a ∈ deliverableEvents id deps M := by
    intro a b htr
    induction htr with
    | single hab =>
      exact fun hb => by
        simpa only [Finset.image_id] using deliverableEvents_deps_closed id deps M _ hb hab
    | tail _ hbc ih =>
      exact fun hc => ih (by
        simpa only [Finset.image_id] using deliverableEvents_deps_closed id deps M _ hc hbc)
  exact hstep (hcomplete x e hprec) he

/-- When `M` is already closed under `deps` (`∀ e ∈ M, deps e ⊆ M.image key`) and `prec` is a
strict partial order satisfying `key e₁ ∈ deps e₂ → prec e₁ e₂` on `M`, every event in `M` becomes
causally deliverable within `M.card` steps (`deliverableEvents key deps M = M`). -/
theorem deliverableEvents_eq_self_of_closed {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (prec : Ev → Ev → Prop) [IsStrictOrder Ev prec]
    (key : Ev → K) (deps : Ev → Finset K) {M : Finset Ev}
    (hclosed : ∀ e ∈ M, deps e ⊆ M.image key)
    (hdeps_prec : ∀ e₁ ∈ M, ∀ e₂ ∈ M, key e₁ ∈ deps e₂ → prec e₁ e₂) :
    deliverableEvents key deps M = M := by
  apply Finset.Subset.antisymm (deliverableEvents_subset key deps M)
  by_contra hnot_sub
  have hcard_ge : ∀ k ≤ M.card, k ≤ (deliverableIter key deps M k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      set D := deliverableIter key deps M k
      have hnot_D : ¬ M ⊆ D := fun hsub =>
        hnot_sub (Finset.Subset.trans hsub
          (deliverableIter_mono_nat key deps M (Nat.le_of_succ_le hk)))
      obtain ⟨m, hm_sdiff, hm_min⟩ :=
        exists_minimal_mem (of_trans_irrefl (r := prec))
          (Finset.sdiff_nonempty.mpr hnot_D)
      obtain ⟨hmM, hmNotD⟩ := Finset.mem_sdiff.mp hm_sdiff
      have hm_in_next : m ∈ deliverableIter key deps M (k + 1) :=
        Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmM, fun u hu => by
          obtain ⟨y, hyM, rfl⟩ := Finset.mem_image.mp (hclosed m hmM hu)
          refine Finset.mem_image.mpr ⟨y, ?_, rfl⟩
          by_contra hyNotD
          exact hm_min y (Finset.mem_sdiff.mpr ⟨hyM, hyNotD⟩)
            (.single (hdeps_prec y hyM m hmM hu))⟩)
      exact Nat.succ_le_of_lt ((ih (Nat.le_of_succ_le hk)).trans_lt (Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (deliverableIter_step_mono key deps M k)).mpr
          ⟨m, hm_in_next, hmNotD⟩)))
  have hge_full : M.card ≤ (deliverableEvents key deps M).card := hcard_ge M.card le_rfl
  exact hnot_sub
    (Finset.eq_of_subset_of_card_le (deliverableEvents_subset key deps M) hge_full).ge

/-- Inserting an event `e` whose `deps` are already satisfied inside
`(deliverableEvents key deps M).image key` and whose key `key e` does not appear in `deps x` for
any `x ∈ M` delivers `e` immediately without unlocking any other previously held-back event. -/
theorem deliverableEvents_insert_fresh {Ev K : Type*} [DecidableEq Ev] [DecidableEq K]
    (key : Ev → K) (deps : Ev → Finset K) {M : Finset Ev} {e : Ev}
    (he_deps : deps e ⊆ (deliverableEvents key deps M).image key)
    (hfresh : ∀ x ∈ M, key e ∉ deps x) :
    deliverableEvents key deps (insert e M) = insert e (deliverableEvents key deps M) := by
  by_cases heM : e ∈ M
  · rw [Finset.insert_eq_of_mem heM]
    symm
    apply Finset.insert_eq_of_mem
    rw [← deliverableIter_fixpoint key deps M, deliverableIter]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heM, he_deps⟩)
  · have hcard : (insert e M).card = M.card + 1 := Finset.card_insert_of_notMem heM
    apply Finset.Subset.antisymm
    · have hiter : ∀ n, deliverableIter key deps (insert e M) n ⊆
          insert e (deliverableIter key deps M n) := by
        intro n
        induction n with
        | zero => exact Finset.empty_subset _
        | succ n ih =>
          intro x hx
          simp only [deliverableIter, Finset.mem_union, Finset.mem_filter] at hx
          rcases hx with hprev | ⟨hx_ins, hx_deps⟩
          · rcases Finset.mem_insert.mp (ih hprev) with rfl | hx_M
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx_M)
          · rcases Finset.mem_insert.mp hx_ins with rfl | hx_M
            · exact Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨hx_M, fun u hu => ?_⟩))
              have hu' := Finset.image_subset_image ih (hx_deps hu)
              rw [Finset.image_insert] at hu'
              exact (Finset.mem_insert.mp hu').resolve_left (fun h => hfresh x hx_M (h ▸ hu))
      simpa only [deliverableEvents, hcard, deliverableIter_fixpoint] using hiter (M.card + 1)
    · refine Finset.insert_subset ?_ (deliverableEvents_mono key deps (Finset.subset_insert e M))
      rw [deliverableEvents, hcard, deliverableIter]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, ?_⟩)
      exact he_deps.trans (Finset.image_subset_image
        (deliverableIter_mono_pool key deps (Finset.subset_insert e M) M.card))

end CausalEval

end Cslib.Distributed.CRDT
