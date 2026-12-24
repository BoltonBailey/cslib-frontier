/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT

/-!
# Mutual Emulation Between `CvRDT` and `CmRDT`

This module formalizes bidirectional state-based / operation-based CRDT emulations as foundational
steps toward #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §3.2, Theorems 3.1–3.2, and
[ShapiroPreguicaBaqueroZawirski2011R], §2.4, Specifications 3–4):

* `CvRDT.toCmRDT`: emulates any state-based `CvRDT` as an unconditionally commutative `CmRDT` by
  broadcasting post-update states and merging downstream via `(· ⊔ ·)`.
* `CmRDT.toCvRDT`: emulates any operation-based `CmRDT` as a state-based `CvRDT` over finite sets
  of `PreparedEvent UId Eff` records ordered by `(⊆)` with merge `(· ∪ ·)`. Local updates take
  `(uid, op)`, evaluate `C.prepare op` on the replica's current causally delivered state
  (`deliverablePrepared M`), record the delivered IDs as `deps`, and insert the prepared record;
  queries evaluate `C.evalCausalSet` over `deliverablePrepared M` (noncomputably via
  `Classical.choose`). Garbage collection of delivered records remains open under #7502.

## Main definitions

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT`: op-based emulation of a `CvRDT`.
* `Cslib.Distributed.CRDT.PreparedEvent`, `Cslib.Distributed.CRDT.PreparedEvent.prec`,
  `Cslib.Distributed.CRDT.deliverablePrepared`, `Cslib.Distributed.CRDT.CmRDT.toCvRDT`:
  prepared-event state-based emulation of a `CmRDT` evaluating `C.prepare` on the local causally
  delivered state.

## Main results

* `Cslib.Distributed.CRDT.CvRDT.toCmRDT_effectsCommute`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_source_step`,
  `Cslib.Distributed.CRDT.CvRDT.toCmRDT_foldl_eq_evalHistory`: op-based emulation of any `CvRDT`.
* `Cslib.Distributed.CRDT.deliverablePrepared_subset`,
  `Cslib.Distributed.CRDT.deliverablePrepared_mono`,
  `Cslib.Distributed.CRDT.deliverablePrepared_deps_closed`,
  `Cslib.Distributed.CRDT.deliverablePrepared_eq_self_of_closed`,
  `Cslib.Distributed.CRDT.deliverablePrepared_insert_fresh`: causal readiness and source-insertion
  properties for prepared-event pools.
* `Cslib.Distributed.CRDT.CmRDT.toCvRDT_query_eq`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_source_step`,
  `Cslib.Distributed.CRDT.CmRDT.toCvRDT_gossip_simulation`: out-of-order query evaluation,
  source-replica `prepare`+`effect` step, and `CvRDT.gossipLTS` causal-delivery simulation for
  `CmRDT.toCvRDT`.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### `CvRDT` ↔ `CmRDT` Emulation Steps -/

/-- Operation-based emulation of a state-based `CvRDT` (step toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.1 Theorem 3.1, p. 9;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.1 Specification 3, p. 12): `prepare` computes the
post-update state `C.update op s` at the source replica, and `effect` merges received states
downstream via semilattice supremum `(· ⊔ ·)`. -/
@[expose]
def CvRDT.toCmRDT {S Op Q : Type*} [SemilatticeSup S] (C : CvRDT S Op Q) : CmRDT S Op S Q where
  init := C.init
  query := C.query
  prepare := C.update
  effect s' s := s ⊔ s'

/-- State-to-op emulation commutativity step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.1 Theorem 3.1, p. 9): the downstream merge effects of
`C.toCmRDT` commute unconditionally on every state, requiring not even causal delivery order. -/
theorem CvRDT.toCmRDT_effectsCommute {S Op Q : Type*} [SemilatticeSup S] (C : CvRDT S Op Q) :
    EffectsCommute C.toCmRDT.effect :=
  fun s₁ s₂ s => by simp only [CvRDT.toCmRDT, sup_assoc, sup_comm s₂ s₁]

/-- Executing `prepare` followed immediately by `effect` at the source replica in `C.toCmRDT`
produces the exact same local state `C.update op s` as `C` itself. -/
@[simp]
theorem CvRDT.toCmRDT_source_step {S Op Q : Type*} [SemilatticeSup S]
    (C : CvRDT S Op Q) (op : Op) (s : S) :
    C.toCmRDT.effect (C.toCmRDT.prepare op s) s = C.update op s :=
  sup_eq_right.mpr (C.update_infl op s)

/-- Evaluating `C.toCmRDT` along any event sequence `l` whose set of events is `H` yields the exact
same semilattice state `evalHistory C.init post H` as state-based `C`. -/
theorem CvRDT.toCmRDT_foldl_eq_evalHistory {S Op Q UId : Type*} [SemilatticeSup S]
    (C : CvRDT S Op Q) (post : UId → S) (l : List UId) (H : Finset UId)
    (hmem : ∀ u, u ∈ l ↔ u ∈ H) :
    l.foldl (fun s u => C.toCmRDT.effect (post u) s) C.toCmRDT.init =
      evalHistory C.init post H :=
  foldl_sup_eq_evalHistory C.init post l H hmem

/-- A prepared downstream event record `(uid, deps, eff)` stored in the state-based `CvRDT`
emulation of a `CmRDT` (step toward #7502, after [ShapiroPreguicaBaqueroZawirski2011], §3.2.2
Theorem 3.2, pp. 9–10; [ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13). -/
@[ext]
structure PreparedEvent (UId Eff : Type*) where
  /-- Unique event identifier allocated at the originating replica. -/
  uid : UId
  /-- Event identifiers already causally delivered at the source replica when `eff` was
  prepared. -/
  deps : Finset UId
  /-- Downstream effect payload computed by `CmRDT.prepare` at the source replica. -/
  eff : Eff
  deriving @[expose] DecidableEq

/-- Intrinsic causal precedence on `PreparedEvent`: `a` precedes `b` iff `a.uid ∈ b.deps` and
`a.deps ⊂ b.deps`. Unconditionally a strict partial order on `PreparedEvent UId Eff`, and
equivalent to `a.uid ∈ b.deps` on every `gossipLTS`-reachable prepared-event pool whose
`.update p uid (u', op)` actions stamp `u' = uid`. -/
@[expose]
def PreparedEvent.prec {UId Eff : Type*} (a b : PreparedEvent UId Eff) : Prop :=
  a.uid ∈ b.deps ∧ a.deps ⊂ b.deps

instance {UId Eff : Type*} : IsStrictOrder (PreparedEvent UId Eff) PreparedEvent.prec where
  irrefl a h := lt_irrefl a.deps h.2
  trans _ _ _ hab hbc := ⟨le_of_lt hbc.2 hab.1, lt_trans hab.2 hbc.2⟩

/-- Least causal-readiness fixpoint of a known prepared-event pool `M`, specializing
`deliverableEvents` to `PreparedEvent.uid` and `PreparedEvent.deps` (strictly smaller than `M` when
`M` has self- or cyclic dependencies, e.g. `∅` on `{⟨0, {0}, eff⟩}`). -/
@[expose]
def deliverablePrepared {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : Finset (PreparedEvent UId Eff) :=
  deliverableEvents PreparedEvent.uid PreparedEvent.deps M

/-- Every deliverable prepared event belongs to the known pool `M`. -/
theorem deliverablePrepared_subset {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) : deliverablePrepared M ⊆ M :=
  deliverableEvents_subset PreparedEvent.uid PreparedEvent.deps M

/-- Growing the known prepared-event pool `M₁ ⊆ M₂` monotonically grows `deliverablePrepared`. -/
theorem deliverablePrepared_mono {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {M₁ M₂ : Finset (PreparedEvent UId Eff)} (hM : M₁ ⊆ M₂) :
    deliverablePrepared M₁ ⊆ deliverablePrepared M₂ :=
  deliverableEvents_mono PreparedEvent.uid PreparedEvent.deps hM

/-- On any (possibly out-of-order) pool `M`, every event in `deliverablePrepared M` has all of its
`deps` satisfied inside `(deliverablePrepared M).image PreparedEvent.uid`. -/
theorem deliverablePrepared_deps_closed {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (M : Finset (PreparedEvent UId Eff)) :
    ∀ e ∈ deliverablePrepared M, e.deps ⊆ (deliverablePrepared M).image PreparedEvent.uid :=
  deliverableEvents_deps_closed PreparedEvent.uid PreparedEvent.deps M

/-- When `M` is `deps`-closed (`∀ e ∈ M, e.deps ⊆ M.image PreparedEvent.uid`) and acyclic under
some strict partial order `prec` satisfying `e₁.uid ∈ e₂.deps → prec e₁ e₂` on `M`, every event in
`M` is deliverable (`deliverablePrepared M = M`). -/
theorem deliverablePrepared_eq_self_of_closed {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    (prec : PreparedEvent UId Eff → PreparedEvent UId Eff → Prop)
    [IsStrictOrder (PreparedEvent UId Eff) prec]
    {M : Finset (PreparedEvent UId Eff)}
    (hclosed : ∀ e ∈ M, e.deps ⊆ M.image PreparedEvent.uid)
    (hdeps_prec : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.uid ∈ e₂.deps → prec e₁ e₂) :
    deliverablePrepared M = M :=
  deliverableEvents_eq_self_of_closed prec PreparedEvent.uid PreparedEvent.deps hclosed hdeps_prec

/-- Inserting a prepared event `e` whose `deps` are satisfied inside
`(deliverablePrepared M).image PreparedEvent.uid` and whose `uid` does not appear in `x.deps` for
any `x ∈ M` delivers `e` immediately without unlocking any other previously held-back event. -/
theorem deliverablePrepared_insert_fresh {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {M : Finset (PreparedEvent UId Eff)} {e : PreparedEvent UId Eff}
    (he_deps : e.deps ⊆ (deliverablePrepared M).image PreparedEvent.uid)
    (hfresh : ∀ x ∈ M, e.uid ∉ x.deps) :
    deliverablePrepared (insert e M) = insert e (deliverablePrepared M) :=
  deliverableEvents_insert_fresh PreparedEvent.uid PreparedEvent.deps he_deps hfresh

/-- State-based `CvRDT` emulation of an operation-based `CmRDT` (step toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011], §3.2.2 Theorem 3.2, pp. 9–10;
[ShapiroPreguicaBaqueroZawirski2011R], §2.4.2 Specification 4, p. 13; `evalCausalSet` uses
`Classical.choose`, and garbage collection of delivered records remains open): replicas maintain
known `PreparedEvent UId Eff` records ordered by `(⊆)` with merge `(· ∪ ·)`, update locally on
`(uid, op)` by evaluating `C.prepare op` against the local causally delivered state
`deliverablePrepared M` and recording the delivered IDs as `deps`, and answer queries by evaluating
`C` over `deliverablePrepared M`. -/
@[expose]
noncomputable def CmRDT.toCvRDT {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) :
    CvRDT (Finset (PreparedEvent UId Eff)) (UId × Op) Q where
  init := ∅
  query M := C.query (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff (deliverablePrepared M))
  update uo M :=
    let D := deliverablePrepared M
    let s := C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D
    insert ⟨uo.1, D.image PreparedEvent.uid, C.prepare uo.2 s⟩ M
  update_infl _ M := Finset.subset_insert _ M

/-- On any (possibly out-of-order) known prepared-event pool `M` whose causally deliverable subset
has commuting concurrent effects, `(C.toCvRDT).query M` returns the exact same query result as
applying `C.effect` along any causal linearization `l` of `deliverablePrepared M`. -/
theorem CmRDT.toCvRDT_query_eq {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) {M : Finset (PreparedEvent UId Eff)}
    {l : List (PreparedEvent UId Eff)}
    (hcomm : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared M : Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff)))
    (hl : IsCausalLinearization PreparedEvent.prec (deliverablePrepared M) l) :
    (C.toCvRDT (UId := UId)).query M =
      C.query (l.foldl (fun s e => C.effect e.eff s) C.init) :=
  congrArg C.query (C.evalCausalSet_eq_foldl PreparedEvent.prec PreparedEvent.eff hcomm hl)

/-- Source-replica step for `CmRDT.toCvRDT` (analogue of `CvRDT.toCmRDT_source_step`): applying a
local update `(uid, op)` with fresh `uid` evaluates `C.prepare op` on the local causally delivered
state `s` and immediately applies `C.effect (C.prepare op s) s`. -/
theorem CmRDT.toCvRDT_source_step {S Op Eff Q UId : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q) {M : Finset (PreparedEvent UId Eff)} {uid : UId} {op : Op}
    (hfresh : ∀ x ∈ M, uid ∉ x.deps)
    (hcomm : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared ((C.toCvRDT (UId := UId)).update (uid, op) M) :
        Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff))) :
    let D := deliverablePrepared M
    let s := C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D
    (C.toCvRDT (UId := UId)).query ((C.toCvRDT (UId := UId)).update (uid, op) M) =
      C.query (C.effect (C.prepare op s) s) := by
  intro D s
  let e : PreparedEvent UId Eff := ⟨uid, D.image PreparedEvent.uid, C.prepare op s⟩
  have hdel : deliverablePrepared (insert e M) = insert e D :=
    deliverablePrepared_insert_fresh Finset.Subset.rfl hfresh
  have he_not_D : e ∉ D := fun h =>
    hfresh e (deliverablePrepared_subset M h) (Finset.mem_image_of_mem PreparedEvent.uid h)
  have hmax : ∀ x ∈ D, ¬ PreparedEvent.prec e x :=
    fun x hx hprec => hfresh x (deliverablePrepared_subset M hx) hprec.1
  have hcomm_ins : ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((insert e D : Finset (PreparedEvent UId Eff)) : Set (PreparedEvent UId Eff)) := by
    change ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
      ((deliverablePrepared (insert e M) : Finset (PreparedEvent UId Eff)) :
        Set (PreparedEvent UId Eff)) at hcomm
    rwa [hdel] at hcomm
  change C.query (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff
      (deliverablePrepared (insert e M))) = _
  rw [hdel, C.evalCausalSet_insert_max PreparedEvent.prec PreparedEvent.eff he_not_D hmax hcomm_ins]

private def PoolSetOk {UId Eff : Type*} [DecidableEq UId]
    (pool M : Finset (PreparedEvent UId Eff)) (H : Finset UId) : Prop :=
  M ⊆ pool ∧ (∀ e ∈ M, e.deps ⊆ M.image PreparedEvent.uid) ∧ M.image PreparedEvent.uid = H

private theorem PoolSetOk.union {UId Eff : Type*} [DecidableEq UId] [DecidableEq Eff]
    {pool M₁ M₂ : Finset (PreparedEvent UId Eff)} {H₁ H₂ : Finset UId}
    (h₁ : PoolSetOk pool M₁ H₁) (h₂ : PoolSetOk pool M₂ H₂) :
    PoolSetOk pool (M₁ ∪ M₂) (H₁ ∪ H₂) :=
  ⟨Finset.union_subset h₁.1 h₂.1, fun e he => by
    rw [Finset.image_union]
    exact (Finset.mem_union.mp he).elim
      (fun h => (h₁.2.1 e h).trans Finset.subset_union_left)
      (fun h => (h₂.2.1 e h).trans Finset.subset_union_right),
    by rw [Finset.image_union, h₁.2.2, h₂.2.2]⟩

private structure EmulGossipPoolInv {P UId S Op Eff Q : Type*} [DecidableEq UId] [DecidableEq Eff]
    (C : CmRDT S Op Eff Q)
    (xl : List (GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff))))
    (s : GossipState P UId (Finset (PreparedEvent UId Eff)))
    (pool : Finset (PreparedEvent UId Eff)) : Prop where
  rep_ok : ∀ p, PoolSetOk pool (s.replica p) (s.history p)
  pkt_ok : ∀ pkt ∈ s.inFlight, PoolSetOk pool pkt.payload pkt.ghostHist
  gen_bound : ∀ e ∈ pool, e.uid ∈ s.generated ∧ e.deps ⊆ s.generated ∧ e.uid ∉ e.deps
  uniq_uid : ∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid = e₂.uid → e₁ = e₂
  deps_ssub : ∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid ∈ e₂.deps → e₁.deps ⊂ e₂.deps
  prepared_origin : ∀ e ∈ pool, ∃ (p : P) (op : Op) (D : Finset (PreparedEvent UId Eff)),
    GossipAction.update p e.uid (e.uid, op) ∈ xl ∧
    D ⊆ pool ∧ e.deps = D.image PreparedEvent.uid ∧
      e.eff = C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)

private theorem emulGossipPoolInv_update {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q)
    {xl : List (GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff)))}
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    {pool : Finset (PreparedEvent UId Eff)}
    (hinv : EmulGossipPoolInv C xl s pool) (p : P) (uid : UId) (op : Op)
    (hmem_xl : GossipAction.update p uid (uid, op) ∈ xl) (hfresh : uid ∉ s.generated) :
    ∃ pool', EmulGossipPoolInv C xl
      ((C.toCvRDT (UId := UId)).gossipStep s (.update p uid (uid, op))) pool' := by
  let D := deliverablePrepared (s.replica p)
  let e : PreparedEvent UId Eff :=
    ⟨uid, D.image PreparedEvent.uid,
      C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)⟩
  have hD_pool : D ⊆ pool := (deliverablePrepared_subset _).trans (hinv.rep_ok p).1
  have hD_gen : D.image PreparedEvent.uid ⊆ s.generated := fun _ hu =>
    let ⟨x, hxD, hx⟩ := Finset.mem_image.mp hu; hx ▸ (hinv.gen_bound x (hD_pool hxD)).1
  have hsub := Finset.subset_insert e pool
  refine ⟨insert e pool, fun q => ?_, fun pkt hp => ⟨(hinv.pkt_ok pkt hp).1.trans hsub,
      (hinv.pkt_ok pkt hp).2⟩, fun x hx => ?_, fun x₁ hx₁ x₂ hx₂ huid => ?_,
    fun x₁ hx₁ x₂ hx₂ hmem => ?_, fun x hx => ?_⟩
  · rcases eq_or_ne q p with rfl | hqp
    · simp only [PoolSetOk, CvRDT.gossipStep, CmRDT.toCvRDT, Function.update_self,
        Finset.image_insert]
      refine ⟨Finset.insert_subset_insert e (hinv.rep_ok q).1, fun x hx => ?_,
        by rw [(hinv.rep_ok q).2.2]⟩
      rcases Finset.mem_insert.mp hx with rfl | hx_rep
      · exact (Finset.image_subset_image (deliverablePrepared_subset _)).trans
          (Finset.subset_insert _ _)
      · exact ((hinv.rep_ok q).2.1 x hx_rep).trans (Finset.subset_insert _ _)
    · simp only [PoolSetOk, CvRDT.gossipStep, Function.update_of_ne hqp]
      exact ⟨(hinv.rep_ok q).1.trans hsub, (hinv.rep_ok q).2⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx_pool
    · exact ⟨Finset.mem_insert_self _ _, hD_gen.trans (Finset.subset_insert _ _),
        fun h => hfresh (hD_gen h)⟩
    · obtain ⟨hu, hd, hnd⟩ := hinv.gen_bound x hx_pool
      exact ⟨Finset.mem_insert_of_mem hu, hd.trans (Finset.subset_insert _ _), hnd⟩
  · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
    · rfl
    · exact absurd (huid.symm ▸ (hinv.gen_bound x₂ hx₂).1 : e.uid ∈ s.generated) hfresh
    · exact absurd (huid ▸ (hinv.gen_bound x₁ hx₁).1 : e.uid ∈ s.generated) hfresh
    · exact hinv.uniq_uid x₁ hx₁ x₂ hx₂ huid
  · rcases Finset.mem_insert.mp hx₁ with rfl | hx₁ <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂
    · exact absurd hmem (fun h => hfresh (hD_gen h))
    · exact absurd ((hinv.gen_bound x₂ hx₂).2.1 hmem) hfresh
    · obtain ⟨y, hyD, hy_uid⟩ := Finset.mem_image.mp hmem
      obtain rfl : x₁ = y := hinv.uniq_uid x₁ hx₁ y (hD_pool hyD) hy_uid.symm
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨deliverablePrepared_deps_closed (s.replica p) x₁ hyD,
          fun heq => (hinv.gen_bound x₁ hx₁).2.2 (heq ▸ hmem)⟩
    · exact hinv.deps_ssub x₁ hx₁ x₂ hx₂ hmem
  · rcases Finset.mem_insert.mp hx with rfl | hx_pool
    · exact ⟨p, op, D, hmem_xl, hD_pool.trans hsub, rfl, rfl⟩
    · obtain ⟨p₀, op₀, D₀, hmem₀, hD₀, hdeps, heff⟩ := hinv.prepared_origin x hx_pool
      exact ⟨p₀, op₀, D₀, hmem₀, hD₀.trans hsub, hdeps, heff⟩

private theorem emulGossipPoolInv_step {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q) {G : Digraph P}
    {xl : List (GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff)))}
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    {pool : Finset (PreparedEvent UId Eff)}
    {act : GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff))}
    (hinv : EmulGossipPoolInv C xl s pool)
    (hen : (C.toCvRDT (UId := UId)).GossipEnabled G s act)
    (hmem_xl : act ∈ xl)
    (hmatch : ∀ p uid u' op, GossipAction.update p uid (u', op) ∈ xl → u' = uid) :
    ∃ pool', EmulGossipPoolInv C xl ((C.toCvRDT (UId := UId)).gossipStep s act) pool' := by
  have hmerge pkt (hpkt : pkt ∈ s.inFlight) (q : P) :
      PoolSetOk pool (Function.update s.replica pkt.dest (s.replica pkt.dest ∪ pkt.payload) q)
        (Function.update s.history pkt.dest (s.history pkt.dest ∪ pkt.ghostHist) q) := by
    rcases eq_or_ne q pkt.dest with rfl | hq
    · simpa only [Function.update_self] using (hinv.rep_ok _).union (hinv.pkt_ok pkt hpkt)
    · simpa only [Function.update_of_ne hq] using hinv.rep_ok q
  let hmk {s' : GossipState P UId (Finset (PreparedEvent UId Eff))}
      (hg : s'.generated = s.generated) hr hp : ∃ pool', EmulGossipPoolInv C xl s' pool' :=
    ⟨pool, hr, hp, hg ▸ hinv.gen_bound, hinv.uniq_uid, hinv.deps_ssub, hinv.prepared_origin⟩
  cases act with
  | update p uid uo =>
    rcases uo with ⟨u', op⟩
    obtain rfl := hmatch p uid u' op hmem_xl
    exact emulGossipPoolInv_update C hinv p u' op hmem_xl hen
  | send src dst =>
    exact hmk rfl hinv.rep_ok fun pkt hpkt =>
      (Multiset.mem_cons.mp hpkt).elim (fun h => h ▸ hinv.rep_ok src) (hinv.pkt_ok pkt)
  | mergeConsume pkt =>
    exact hmk rfl (hmerge pkt hen) fun m hm => hinv.pkt_ok m (Multiset.mem_of_mem_erase hm)
  | mergeDuplicate pkt => exact hmk rfl (hmerge pkt hen) hinv.pkt_ok
  | drop pkt =>
    exact hmk rfl hinv.rep_ok fun m hm => hinv.pkt_ok m (Multiset.mem_of_mem_erase hm)

/-- `CvRDT.gossipLTS` simulation for `CmRDT.toCvRDT`: along any valid gossip execution where each
`.update p uid (u', op)` stamps its fresh event ID (`u' = uid`), there exists a global pool of
prepared events containing every replica's known set such that:
1. every replica's pool is already fully causally deliverable
   (`deliverablePrepared (s.replica p) = s.replica p`) and its IDs match `s.history p`;
2. distinct events in `pool` have distinct `uid`s and
   `PreparedEvent.prec e₁ e₂ ↔ e₁.uid ∈ e₂.deps`;
3. every event `e ∈ pool` originates from an actual `GossipAction.update p e.uid (e.uid, op) ∈ xl`
   and was prepared by `C.prepare op` against its source replica's delivered causal past `D ⊆ pool`;
4. at every replica `p`, `deliverablePrepared (s.replica p)` is causally closed inside `pool`; and
5. under `ConcurrentCommute` on `pool`, `(C.toCvRDT).query (s.replica p)` agrees with folding
   `C.effect` over any causal linearization of `deliverablePrepared (s.replica p)`. -/
theorem CmRDT.toCvRDT_gossip_simulation {P UId S Op Eff Q : Type*} [DecidableEq P]
    [DecidableEq UId] [DecidableEq Eff] (C : CmRDT S Op Eff Q) {G : Digraph P}
    {xl : List (GossipAction P UId (UId × Op) (Finset (PreparedEvent UId Eff)))}
    {s : GossipState P UId (Finset (PreparedEvent UId Eff))}
    (hmtr : ((C.toCvRDT (UId := UId)).gossipLTS G).MTr (C.toCvRDT (UId := UId)).gossipInit xl s)
    (hmatch : ∀ p uid u' op, GossipAction.update p uid (u', op) ∈ xl → u' = uid) :
    ∃ pool : Finset (PreparedEvent UId Eff),
      (∀ p, s.replica p ⊆ pool) ∧
      (∀ p, deliverablePrepared (s.replica p) = s.replica p) ∧
      (∀ p, (s.replica p).image PreparedEvent.uid = s.history p) ∧
      (∀ e₁ ∈ pool, ∀ e₂ ∈ pool, e₁.uid = e₂.uid → e₁ = e₂) ∧
      (∀ e₁ ∈ pool, ∀ e₂ ∈ pool, PreparedEvent.prec e₁ e₂ ↔ e₁.uid ∈ e₂.deps) ∧
      (∀ e ∈ pool, ∃ (p : P) (op : Op) (D : Finset (PreparedEvent UId Eff)),
        GossipAction.update p e.uid (e.uid, op) ∈ xl ∧
        D ⊆ pool ∧ e.deps = D.image PreparedEvent.uid ∧
          e.eff = C.prepare op (C.evalCausalSet PreparedEvent.prec PreparedEvent.eff D)) ∧
      (∀ p, ∀ e ∈ deliverablePrepared (s.replica p), ∀ x ∈ pool,
        PreparedEvent.prec x e → x ∈ deliverablePrepared (s.replica p)) ∧
      (ConcurrentCommute C.effect PreparedEvent.prec PreparedEvent.eff
          (pool : Set (PreparedEvent UId Eff)) →
        ∀ p l, IsCausalLinearization PreparedEvent.prec (deliverablePrepared (s.replica p)) l →
          (C.toCvRDT (UId := UId)).query (s.replica p) =
            C.query (l.foldl (fun st e => C.effect e.eff st) C.init)) := by
  have haux : ∀ {s₀ s₁ : GossipState P UId (Finset (PreparedEvent UId Eff))} {yl},
      ((C.toCvRDT (UId := UId)).gossipLTS G).MTr s₀ yl s₁ →
      (∀ a ∈ yl, a ∈ xl) →
      (∃ pool₀, EmulGossipPoolInv C xl s₀ pool₀) →
      ∃ pool₁, EmulGossipPoolInv C xl s₁ pool₁ := by
    intro s₀ s₁ yl hm
    induction hm with
    | refl => exact fun _ h => h
    | @stepL u a v _ w htr _ ih =>
      intro hsub ⟨pool₀, hinv₀⟩
      rcases htr with ⟨hen, rfl⟩
      exact ih (fun b hb => hsub b (List.mem_cons_of_mem a hb))
        (emulGossipPoolInv_step C hinv₀ hen (hsub a List.mem_cons_self) hmatch)
  have hinit : EmulGossipPoolInv C xl ((C.toCvRDT (UId := UId)).gossipInit :
      GossipState P UId (Finset (PreparedEvent UId Eff))) ∅ := by
    refine ⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [PoolSetOk, CvRDT.gossipInit, CmRDT.toCvRDT]
  obtain ⟨pool, hinv⟩ := haux hmtr (fun _ h => h) ⟨∅, hinit⟩
  refine ⟨pool, fun p => (hinv.rep_ok p).1,
    fun p => deliverablePrepared_eq_self_of_closed PreparedEvent.prec (hinv.rep_ok p).2.1
      (fun e₁ h₁ e₂ h₂ hmem => ⟨hmem, hinv.deps_ssub e₁ ((hinv.rep_ok p).1 h₁)
        e₂ ((hinv.rep_ok p).1 h₂) hmem⟩),
    fun p => (hinv.rep_ok p).2.2, hinv.uniq_uid,
    fun e₁ h₁ e₂ h₂ => ⟨And.left, fun hm => ⟨hm, hinv.deps_ssub e₁ h₁ e₂ h₂ hm⟩⟩,
    hinv.prepared_origin, fun p e he x hx hprec => ?_, fun hcomm p l hl =>
      C.toCvRDT_query_eq (fun a ha b hb =>
        hcomm a ((hinv.rep_ok p).1 (deliverablePrepared_subset _ ha))
          b ((hinv.rep_ok p).1 (deliverablePrepared_subset _ hb))) hl⟩
  obtain ⟨y, hyD, hy_uid⟩ :=
    Finset.mem_image.mp (deliverablePrepared_deps_closed _ e he hprec.1)
  exact (hinv.uniq_uid x hx y ((hinv.rep_ok p).1 (deliverablePrepared_subset _ hyD))
    hy_uid.symm) ▸ hyD

end Cslib.Distributed.CRDT
