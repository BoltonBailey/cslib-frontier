/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT
public import CslibFrontier.Computability.Distributed.CRDT.Counters
public import CslibFrontier.Computability.Distributed.CRDT.Sets

/-!
# Delta-State Conflict-Free Replicated Data Types (`δ`-CRDTs)

This module formalizes delta-state CRDTs (`δ`-CRDTs), delta-group / delta-interval anti-entropy
shipping over `Cslib.LTS`, causal consistency under the causal delta-merging condition (including
prefix delta-intervals), a paired non-causal single-delta counterexample, and concrete compact
`δ`-mutators for existing counter and set CRDTs (toward #18800 / #7502, after Almeida, Shoker, and
Baquero [AlmeidaShokerBaquero2018], §§4–6, Definitions 1–6, Propositions 1–2, Corollary 1, and
Algorithm 1).

## Model scope relative to primary sources

* `DeltaMutator` formalizes the delta-state decomposition equation `s ⊔ delta op s = C.update op s`
  ([AlmeidaShokerBaquero2018], §4, Definition 1 & §4.1) relative to any `C : CvRDT S Op Q`.
* `DeltaMutator.deltaGossipLTS` (`DeltaGossipState`) models Definitions 4–5 over an append-only
  per-replica delta buffer (`[a, b)` delta-interval slices) with asynchronous packet reordering,
  duplication, and drops, plus an external causal-merging guard. Algorithm 2's acknowledgment map
  `A_i`, `(ack, n)` messages, `d ⋢ X_i` send filter, Proposition 3, buffer garbage collection, and
  volatile crash-recovery (§6.1) are not modeled here.
* `CausalDeltaMergingStep` and `DeltaMutator.CausalDeltaMergingTrace` enforce ghost update-ID set
  inclusion (`deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.start ⊆ s.history pkt.dest`),
  which is a strictly stronger ghost-history sufficient condition than [AlmeidaShokerBaquero2018],
  §6, Definition 6's lattice-state inequality `X_i ⊒ X_j^a`: `IsCausallyClosed` on ghost update IDs
  depends on this stronger guard. `DeltaMutator.replica_eq_evalHistory` and
  `DeltaMutator.deltaInterval_causal_consistency` (under `IsPrefixDeltaAction`) prove ghost-history
  causal closure and concrete-state equality with `evalHistory C.init s.postState (s.history p)`
  rather than Proposition 2's existential full-state `CvRDT.gossipLTS` trace simulation verbatim.

## Main definitions

* `Cslib.Distributed.CRDT.DeltaMutator`: delta-state decomposition of a `CvRDT` with soundness law
  `sup_delta_eq_update`.
* `Cslib.Distributed.CRDT.DeltaEntry`, `Cslib.Distributed.CRDT.DeltaGroup`,
  `Cslib.Distributed.CRDT.deltaGroupJoin`, `Cslib.Distributed.CRDT.deltaInterval`,
  `Cslib.Distributed.CRDT.deltaIntervalHist`: delta-groups and half-open delta-intervals `[a, b)`.
* `Cslib.Distributed.CRDT.DeltaGossipPacket`, `Cslib.Distributed.CRDT.DeltaGossipState`,
  `Cslib.Distributed.CRDT.DeltaGossipAction`, `Cslib.Distributed.CRDT.DeltaMutator.deltaGossipLTS`:
  asynchronous delta-interval anti-entropy LTS over `Digraph P`.
* `Cslib.Distributed.CRDT.CausalDeltaMergingStep`,
  `Cslib.Distributed.CRDT.DeltaMutator.CausalDeltaMergingTrace`,
  `Cslib.Distributed.CRDT.IsPrefixDeltaAction`: causal delta-merging and prefix-interval guards.
* `Cslib.Distributed.CRDT.GCounter.deltaMutator`, `Cslib.Distributed.CRDT.PNCounter.deltaMutator`,
  `Cslib.Distributed.CRDT.gsetDeltaMutator`, `Cslib.Distributed.CRDT.ORSetCv.deltaMutator`:
  compact `δ`-mutators for existing CRDTs.

## Main results

* `Cslib.Distributed.CRDT.DeltaMutator.replica_eq_evalHistory_delta`,
  `Cslib.Distributed.CRDT.DeltaMutator.strong_convergence`: unconditional delta-state `SEC` over
  `deltaGossipLTS` under arbitrary reordering, duplication, and loss (Proposition 1).
* `Cslib.Distributed.CRDT.DeltaMutator.replica_eq_evalHistory`: under the ghost-history causal
  delta-merging guard (`CausalDeltaMergingTrace`), every replica's ghost history is causally closed
  and its state equals `evalHistory C.init s.postState (s.history p)` (a ghost-history analogue of
  Proposition 2 / Corollary 1).
* `Cslib.Distributed.CRDT.DeltaMutator.deltaInterval_causal_consistency`: contiguous prefix
  delta-interval shipping (`[0, b)`) preserves causal closure and full-state equivalence at every
  replica.
* `Cslib.Distributed.CRDT.exists_singleDelta_noncausal_state`: concrete `GSet` counterexample
  showing out-of-order single-delta shipping (`[1, 2)` without `[0, 1)`) reaches a state violating
  causal closure and differing from full-state `evalHistory`.

## References

* [P. S. Almeida, A. Shoker, C. Baquero, *Delta state replicated data
  types*][AlmeidaShokerBaquero2018]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
-/

public section

namespace Cslib.Distributed.CRDT

open Cslib

/-! ### `DeltaMutator`: Delta-State Decomposition of a `CvRDT` -/

/-- A delta-mutator decomposition of a state-based `CvRDT S Op Q` ([AlmeidaShokerBaquero2018],
§4, Definition 1 & §4.1): each operation `op` produces a compact delta-state `delta op s : S` whose
join with `s` equals the full update `C.update op s`. -/
structure DeltaMutator {S Op Q : Type*} [SemilatticeSup S] (C : CvRDT S Op Q) where
  /-- Delta-mutator `mᵟ : Op → S → S` returning a compact delta-state in `S`. -/
  delta : Op → S → S
  /-- Delta-mutator soundness (decomposition law): `s ⊔ delta op s = C.update op s`. -/
  sup_delta_eq_update : ∀ op s, s ⊔ delta op s = C.update op s

namespace DeltaMutator

variable {S Op Q : Type*} [SemilatticeSup S] {C : CvRDT S Op Q}

attribute [simp, scoped grind =] sup_delta_eq_update

/-- Every delta-mutation is bounded above by the resulting full post-update state. -/
theorem delta_le_update (D : DeltaMutator C) (op : Op) (s : S) :
    D.delta op s ≤ C.update op s :=
  le_sup_right.trans_eq (D.sup_delta_eq_update op s)

scoped grind_pattern delta_le_update => D.delta op s

/-- Every state-based `CvRDT` is a trivial delta-state decomposition of itself
([AlmeidaShokerBaquero2018], §4.1). -/
@[expose]
def ofCvRDT (C : CvRDT S Op Q) : DeltaMutator C where
  delta := C.update
  sup_delta_eq_update op s := sup_eq_right.mpr (C.update_infl op s)

end DeltaMutator

/-! ### `DeltaGroup` and Delta-Intervals `[a, b)` -/

/-- A single entry in a replica's delta buffer, pairing a joined delta payload with the ghost set
of update identifiers reflected in it. -/
@[ext]
structure DeltaEntry (UId S : Type*) where
  /-- Delta-state joined into the replica. -/
  delta : S
  /-- Ghost set of update identifiers reflected in `delta` (specification field only). -/
  ghostHist : Finset UId
  deriving @[expose] DecidableEq

/-- A delta-group (`Δ^{a, b}` in [AlmeidaShokerBaquero2018], Definitions 2 & 4) over half-open
interval `[start, stop)` of a replica's delta buffer. -/
@[ext]
structure DeltaGroup (S : Type*) where
  /-- Inclusive start index `a` of the delta-interval `[a, b)`. -/
  start : ℕ
  /-- Exclusive end index `b` of the delta-interval `[a, b)`. -/
  stop : ℕ
  /-- Finite semilattice join `⨆_{a ≤ k < b} d_k` of deltas in `[start, stop)`. -/
  payload : S
  deriving @[expose] DecidableEq

section DeltaGroupAlgebra

variable {S UId : Type*} [SemilatticeSup S] [OrderBot S]

/-- Finite join of a list of delta-states starting from `⊥` ([AlmeidaShokerBaquero2018],
Definition 2). -/
@[expose]
def deltaGroupJoin (ds : List S) : S :=
  ds.foldl (· ⊔ ·) ⊥

omit [OrderBot S] in
private theorem foldl_sup_left (a b : S) (ds : List S) :
    ds.foldl (· ⊔ ·) (a ⊔ b) = a ⊔ ds.foldl (· ⊔ ·) b := by
  induction ds generalizing b with
  | nil => rfl
  | cons d tl ih =>
    simp only [List.foldl_cons, sup_assoc]
    exact ih (b ⊔ d)

/-- Folding `(· ⊔ ·)` over `ds` from `s` equals joining `s` with `deltaGroupJoin ds`. -/
theorem foldl_sup_eq_sup_deltaGroupJoin (s : S) (ds : List S) :
    ds.foldl (· ⊔ ·) s = s ⊔ deltaGroupJoin ds := by
  simpa only [deltaGroupJoin, sup_bot_eq] using foldl_sup_left s ⊥ ds

@[simp, scoped grind =]
theorem deltaGroupJoin_nil : deltaGroupJoin ([] : List S) = ⊥ := rfl

@[simp, scoped grind =]
theorem deltaGroupJoin_cons (d : S) (ds : List S) :
    deltaGroupJoin (d :: ds) = d ⊔ deltaGroupJoin ds := by
  rw [deltaGroupJoin, List.foldl_cons, bot_sup_eq, foldl_sup_eq_sup_deltaGroupJoin]

@[simp, scoped grind =]
theorem deltaGroupJoin_append (ds₁ ds₂ : List S) :
    deltaGroupJoin (ds₁ ++ ds₂) = deltaGroupJoin ds₁ ⊔ deltaGroupJoin ds₂ := by
  rw [deltaGroupJoin, List.foldl_append, foldl_sup_eq_sup_deltaGroupJoin]
  rfl

/-- `deltaGroupJoin ds` is bounded by `u` iff every element of `ds` is bounded by `u`. -/
theorem deltaGroupJoin_le_iff {ds : List S} {u : S} :
    deltaGroupJoin ds ≤ u ↔ ∀ d ∈ ds, d ≤ u := by
  induction ds with
  | nil => simp
  | cons d tl ih => simp [ih]

/-- Extract the delta-interval `Δ^{a, b}` over half-open slice `[a, b)` of delta list `ds`
([AlmeidaShokerBaquero2018], Definition 4). -/
@[expose]
def deltaInterval (ds : List S) (a b : ℕ) : DeltaGroup S where
  start := a
  stop := b
  payload := deltaGroupJoin ((ds.drop a).take (b - a))

/-- Joining `Δ^{a, b}` onto prefix `[0, a)` yields prefix `[0, b)` whenever `a ≤ b`. -/
theorem deltaInterval_join_prefix (ds : List S) {a b : ℕ} (hab : a ≤ b) :
    deltaGroupJoin (ds.take a) ⊔ (deltaInterval ds a b).payload = deltaGroupJoin (ds.take b) := by
  have htake : ds.take a ++ (ds.drop a).take (b - a) = ds.take b := by
    rw [← List.take_add, Nat.add_sub_of_le hab]
  rw [deltaInterval, ← deltaGroupJoin_append, htake]

/-- Causal delta-merging algebraic identity ([AlmeidaShokerBaquero2018], Proposition 2): whenever
`x` already subsumes prefix `[0, a)` of `ds` and `a ≤ b`, joining `Δ^{a, b}` into `x` equals
joining prefix `[0, b)` into `x`. -/
theorem sup_deltaInterval_eq_sup_prefix (x : S) (ds : List S) {a b : ℕ} (hab : a ≤ b)
    (hle : deltaGroupJoin (ds.take a) ≤ x) :
    x ⊔ (deltaInterval ds a b).payload = x ⊔ deltaGroupJoin (ds.take b) := by
  conv_lhs => rw [← sup_eq_left.mpr hle]
  rw [sup_assoc, deltaInterval_join_prefix ds hab]

/-- Ghost union of update identifiers across half-open slice `[a, b)` of a replica's delta
buffer, defined as `deltaInterval` on `Finset UId`'s join-semilattice. -/
@[expose]
def deltaIntervalHist [DecidableEq UId] (buf : List (DeltaEntry UId S)) (a b : ℕ) : Finset UId :=
  (deltaInterval (buf.map DeltaEntry.ghostHist) a b).payload

omit [SemilatticeSup S] [OrderBot S] in
@[simp, scoped grind =]
theorem deltaIntervalHist_zero_zero [DecidableEq UId] (buf : List (DeltaEntry UId S)) :
    deltaIntervalHist buf 0 0 = ∅ := rfl

omit [SemilatticeSup S] [OrderBot S] in
private theorem deltaIntervalHist_append_of_le [DecidableEq UId]
    (buf : List (DeltaEntry UId S)) (entry : DeltaEntry UId S) {a b : ℕ}
    (hb : b ≤ buf.length) :
    deltaIntervalHist (buf ++ [entry]) a b = deltaIntervalHist buf a b := by
  have hslice : ((buf ++ [entry]).drop a).take (b - a) = (buf.drop a).take (b - a) := by
    by_cases hab : a ≤ b
    · rw [List.drop_append_of_le_length (hab.trans hb),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · have h0 : b - a = 0 := by omega
      simp [h0]
  simp only [deltaIntervalHist, deltaInterval, ← List.map_drop, ← List.map_take, hslice]

omit [SemilatticeSup S] [OrderBot S] in
private theorem deltaIntervalHist_prefix_append_full [DecidableEq UId]
    (buf : List (DeltaEntry UId S)) (entry : DeltaEntry UId S) :
    deltaIntervalHist (buf ++ [entry]) 0 (buf.length + 1) =
      deltaIntervalHist buf 0 buf.length ∪ entry.ghostHist := by
  have htake : ((buf ++ [entry]).map DeltaEntry.ghostHist).take (buf.length + 1) =
      buf.map DeltaEntry.ghostHist ++ [entry.ghostHist] := by
    rw [List.take_of_length_le (by simp), List.map_append, List.map_singleton]
  have hbuf : (buf.map DeltaEntry.ghostHist).take buf.length = buf.map DeltaEntry.ghostHist :=
    List.take_of_length_le (by simp)
  simp only [deltaIntervalHist, deltaInterval, List.drop_zero, Nat.sub_zero, htake, hbuf,
    deltaGroupJoin_append, deltaGroupJoin_cons, deltaGroupJoin_nil, sup_bot_eq]

omit [SemilatticeSup S] [OrderBot S] in
private theorem deltaIntervalHist_subset_of_forall [DecidableEq UId]
    {buf : List (DeltaEntry UId S)} {a b : ℕ} {G : Finset UId}
    (h : ∀ e ∈ buf, e.ghostHist ⊆ G) :
    deltaIntervalHist buf a b ⊆ G := by
  refine deltaGroupJoin_le_iff.mpr fun H hH => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop (List.mem_of_mem_take hH))
  exact h e he

private theorem init_sup_deltaGroupJoin_eq_evalHistory [DecidableEq UId]
    (init : S) (deltaState : UId → S) (l : List (DeltaEntry UId S))
    (hent : ∀ e ∈ l, init ⊔ e.delta = evalHistory init deltaState e.ghostHist) :
    init ⊔ deltaGroupJoin (l.map DeltaEntry.delta) =
      evalHistory init deltaState (deltaGroupJoin (l.map DeltaEntry.ghostHist)) := by
  induction l with
  | nil => simp
  | cons e tl ih =>
    have htl := ih (fun x hx => hent x (List.mem_cons_of_mem e hx))
    rw [List.map_cons, List.map_cons, deltaGroupJoin_cons, deltaGroupJoin_cons,
      evalHistory_union, ← htl, ← hent e List.mem_cons_self]
    conv_lhs => rw [← sup_idem (a := init)]
    ac_rfl

omit [OrderBot S] in
private theorem evalHistory_delta_eq_post_of_closed [DecidableEq UId]
    (init : S) (deltaState postState : UId → S) (deps : UId → Finset UId)
    {G H : Finset UId} (hsub : H ⊆ G)
    (hpost : ∀ u ∈ G, postState u = evalHistory init deltaState (insert u (deps u)))
    (hle : ∀ u ∈ G, deltaState u ≤ postState u)
    (hclosed : IsCausallyClosed (fun u v => u ∈ deps v) H) :
    evalHistory init deltaState H = evalHistory init postState H := by
  apply le_antisymm
  · rw [evalHistory_le_iff]
    exact ⟨init_le_evalHistory _ _ _,
      fun u hu => (hle u (hsub hu)).trans (mem_le_evalHistory hu)⟩
  · rw [evalHistory_le_iff]
    refine ⟨init_le_evalHistory _ _ _, fun u hu => ?_⟩
    rw [hpost u (hsub hu), evalHistory_le_iff]
    refine ⟨init_le_evalHistory _ _ _, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvdep
    · exact mem_le_evalHistory hu
    · exact mem_le_evalHistory (hclosed u hu v hvdep)

end DeltaGroupAlgebra

/-! ### Asynchronous `δ`-CRDT Anti-Entropy Gossip LTS -/

/-- An in-flight delta-group packet addressed from `src` to `dest`, carrying a `DeltaGroup S`
together with the ghost set of update identifiers reflected in it. -/
@[ext]
structure DeltaGossipPacket (P UId S : Type*) where
  /-- Originating replica identity whose delta buffer produced `group`. -/
  src : P
  /-- Recipient replica identity. -/
  dest : P
  /-- Transmitted delta-interval group `Δ^{start, stop}`. -/
  group : DeltaGroup S
  /-- Ghost set of update identifiers reflected in `group.payload`. -/
  ghostHist : Finset UId
  deriving @[expose] DecidableEq

/-- Global configuration of an asynchronous `δ`-CRDT anti-entropy gossip network modeling
[AlmeidaShokerBaquero2018], Definitions 4–5 (delta buffers and delta-intervals with an external
causal-merging guard; Algorithm 2's acknowledgment map `A_i`, `(ack, n)` messages, `d ⋢ X_i`
filter, buffer GC, and crash recovery are not modeled). -/
@[ext]
structure DeltaGossipState (P UId S : Type*) where
  /-- Current semilattice state at each replica. -/
  replica : P → S
  /-- Append-only log of deltas joined at each replica (`d^0_p, d^1_p, ...`). -/
  deltaBuf : P → List (DeltaEntry UId S)
  /-- Ghost set of update identifiers reflected at each replica. -/
  history : P → Finset UId
  /-- Unordered multiset of in-flight delta-group packets. -/
  inFlight : Multiset (DeltaGossipPacket P UId S)
  /-- Ghost set of unique update identifiers generated so far across all replicas. -/
  generated : Finset UId
  /-- Ghost causal-dependency map recording `s.history p` when `uid` executed at replica `p`. -/
  deps : UId → Finset UId
  /-- Ghost map recording each update's compact delta-mutation `D.delta op (s.replica p)`. -/
  deltaState : UId → S
  /-- Ghost map recording each update's full post-update state `C.update op (s.replica p)`. -/
  postState : UId → S

/-- Transition labels of the asynchronous `δ`-CRDT anti-entropy LTS: local `δ`-mutations,
delta-interval sends `[a, b)`, consuming and duplicate-preserving merges, and packet drops. -/
inductive DeltaGossipAction (P UId Op S : Type*) where
  /-- Replica `p` executes `op` locally with fresh `uid`, computing `δ = D.delta op (s.replica p)`
  and joining `δ` into `s.replica p` and `s.deltaBuf p`. -/
  | update (p : P) (uid : UId) (op : Op)
  /-- Replica `src` ships the delta-interval `[a, b)` of its delta buffer to neighbor `dst`. -/
  | sendInterval (src dst : P) (a b : ℕ)
  /-- Replica `pkt.dest` merges `pkt.group.payload` and consumes `pkt` from `inFlight`. -/
  | mergeConsume (pkt : DeltaGossipPacket P UId S)
  /-- Replica `pkt.dest` merges `pkt.group.payload` while keeping `pkt` in `inFlight`. -/
  | mergeDuplicate (pkt : DeltaGossipPacket P UId S)
  /-- Network drops an in-flight delta packet `pkt`. -/
  | drop (pkt : DeltaGossipPacket P UId S)
  deriving @[expose] DecidableEq

/-- Ghost-history causal delta-merging step guard (a strictly stronger ghost update-ID set
inclusion sufficient condition than [AlmeidaShokerBaquero2018], §6, Definition 6's lattice-state
inequality `X_i ⊒ X_j^a`): merging delta-interval `Δ^{a, b}` from `pkt.src` into `pkt.dest`
requires `pkt.dest`'s ghost history to contain `pkt.src`'s prefix `[0, a)`
(`deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.start ⊆ s.history pkt.dest`). -/
@[expose]
def CausalDeltaMergingStep {P UId Op S : Type*} [DecidableEq UId]
    (s : DeltaGossipState P UId S) : DeltaGossipAction P UId Op S → Prop
  | .mergeConsume pkt =>
      deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.start ⊆ s.history pkt.dest
  | .mergeDuplicate pkt =>
      deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.start ⊆ s.history pkt.dest
  | _ => True

/-- Predicate asserting that a `DeltaGossipAction` only sends contiguous prefix delta-intervals
`[0, b)` (`start = 0`). -/
@[expose]
def IsPrefixDeltaAction {P UId Op S : Type*} : DeltaGossipAction P UId Op S → Prop
  | .sendInterval _ _ a _ => a = 0
  | _ => True

section DeltaGossipLTS

variable {P UId S Op Q : Type*} [DecidableEq P] [DecidableEq UId] [DecidableEq S]
  [SemilatticeSup S] [OrderBot S] {C : CvRDT S Op Q}

/-- Initial global configuration for delta-state anti-entropy gossip: all replicas start at
`C.init` with empty delta buffers, histories, and channels. -/
@[expose]
def DeltaMutator.deltaGossipInit (_D : DeltaMutator C) : DeltaGossipState P UId S where
  replica := fun _ => C.init
  deltaBuf := fun _ => []
  history := fun _ => ∅
  inFlight := 0
  generated := ∅
  deps := fun _ => ∅
  deltaState := fun _ => ⊥
  postState := fun _ => C.init

/-- Deterministic state update for one `DeltaGossipAction` under `D : DeltaMutator C`. -/
@[expose]
def DeltaMutator.deltaGossipStep (D : DeltaMutator C) (s : DeltaGossipState P UId S) :
    DeltaGossipAction P UId Op S → DeltaGossipState P UId S
  | .update p uid op =>
      let d := D.delta op (s.replica p)
      let s' := s.replica p ⊔ d
      { replica := Function.update s.replica p s'
        deltaBuf := Function.update s.deltaBuf p (s.deltaBuf p ++ [⟨d, {uid}⟩])
        history := Function.update s.history p (insert uid (s.history p))
        inFlight := s.inFlight
        generated := insert uid s.generated
        deps := Function.update s.deps uid (s.history p)
        deltaState := Function.update s.deltaState uid d
        postState := Function.update s.postState uid s' }
  | .sendInterval src dst a b =>
      let grp := deltaInterval ((s.deltaBuf src).map DeltaEntry.delta) a b
      let gh := deltaIntervalHist (s.deltaBuf src) a b
      { s with inFlight := ⟨src, dst, grp, gh⟩ ::ₘ s.inFlight }
  | .mergeConsume pkt =>
      let q := pkt.dest
      { s with
        replica := Function.update s.replica q (s.replica q ⊔ pkt.group.payload)
        deltaBuf := Function.update s.deltaBuf q
          (s.deltaBuf q ++ [⟨pkt.group.payload, pkt.ghostHist⟩])
        history := Function.update s.history q (s.history q ∪ pkt.ghostHist)
        inFlight := s.inFlight.erase pkt }
  | .mergeDuplicate pkt =>
      let q := pkt.dest
      { s with
        replica := Function.update s.replica q (s.replica q ⊔ pkt.group.payload)
        deltaBuf := Function.update s.deltaBuf q
          (s.deltaBuf q ++ [⟨pkt.group.payload, pkt.ghostHist⟩])
        history := Function.update s.history q (s.history q ∪ pkt.ghostHist) }
  | .drop pkt =>
      { s with inFlight := s.inFlight.erase pkt }

/-- Enabledness guard for `DeltaGossipAction` over directed communication graph `G : Digraph P`. -/
@[expose]
def DeltaMutator.DeltaGossipEnabled (_D : DeltaMutator C) (G : Digraph P)
    (s : DeltaGossipState P UId S) : DeltaGossipAction P UId Op S → Prop
  | .update _ uid _ => uid ∉ s.generated
  | .sendInterval src dst a b => G.Adj src dst ∧ a ≤ b ∧ b ≤ (s.deltaBuf src).length
  | .mergeConsume pkt => pkt ∈ s.inFlight
  | .mergeDuplicate pkt => pkt ∈ s.inFlight
  | .drop pkt => pkt ∈ s.inFlight

instance (D : DeltaMutator C) (G : Digraph P) [DecidableRel G.Adj]
    (s : DeltaGossipState P UId S) :
    DecidablePred (D.DeltaGossipEnabled G s) := fun act =>
  match act with
  | .update _ _ _ => inferInstanceAs (Decidable (_ ∉ _))
  | .sendInterval _ _ _ _ => inferInstanceAs (Decidable (G.Adj _ _ ∧ _ ≤ _ ∧ _ ≤ _))
  | .mergeConsume _ => inferInstanceAs (Decidable (_ ∈ _))
  | .mergeDuplicate _ => inferInstanceAs (Decidable (_ ∈ _))
  | .drop _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Asynchronous `δ`-CRDT anti-entropy labelled transition system (`Cslib.LTS`) over communication
graph `G : Digraph P`. -/
@[expose]
def DeltaMutator.deltaGossipLTS (D : DeltaMutator C) (G : Digraph P) :
    LTS (DeltaGossipState P UId S) (DeltaGossipAction P UId Op S) where
  Tr s act s' := D.DeltaGossipEnabled G s act ∧ s' = D.deltaGossipStep s act

/-- Fold a finite list of `DeltaGossipAction`s starting from `s₀`. -/
@[expose]
def DeltaMutator.deltaGossipRun (D : DeltaMutator C) (s₀ : DeltaGossipState P UId S)
    (xl : List (DeltaGossipAction P UId Op S)) : DeltaGossipState P UId S :=
  xl.foldl D.deltaGossipStep s₀

/-- Check whether every action in `xl` is enabled from `s₀` over communication graph `G`. -/
@[expose]
def DeltaMutator.deltaGossipValidTrace (D : DeltaMutator C) (G : Digraph P) :
    DeltaGossipState P UId S → List (DeltaGossipAction P UId Op S) → Prop
  | _, [] => True
  | s, act :: xl =>
      D.DeltaGossipEnabled G s act ∧ D.deltaGossipValidTrace G (D.deltaGossipStep s act) xl

instance instDecidableDeltaGossipValidTrace (D : DeltaMutator C) (G : Digraph P)
    [DecidableRel G.Adj] (s : DeltaGossipState P UId S) :
    (xl : List (DeltaGossipAction P UId Op S)) → Decidable (D.deltaGossipValidTrace G s xl)
  | [] => isTrue trivial
  | act :: xl =>
      letI := instDecidableDeltaGossipValidTrace D G (D.deltaGossipStep s act) xl
      inferInstanceAs
        (Decidable
          (D.DeltaGossipEnabled G s act ∧ D.deltaGossipValidTrace G (D.deltaGossipStep s act) xl))

/-- Equivalence between `LTS.MTr` on `D.deltaGossipLTS G` and `deltaGossipValidTrace` +
`deltaGossipRun`. -/
theorem DeltaMutator.deltaGossipLTS_mTr_iff (D : DeltaMutator C) (G : Digraph P)
    (s₀ : DeltaGossipState P UId S) (xl : List (DeltaGossipAction P UId Op S))
    (s : DeltaGossipState P UId S) :
    (D.deltaGossipLTS G).MTr s₀ xl s ↔
      D.deltaGossipValidTrace G s₀ xl ∧ s = D.deltaGossipRun s₀ xl := by
  induction xl generalizing s₀ with
  | nil => exact ⟨fun | .refl => ⟨trivial, rfl⟩, fun ⟨_, h⟩ => h ▸ .refl⟩
  | cons act xl ih =>
    exact
      ⟨fun | .stepL htr hmtr =>
             let ⟨hv, hs⟩ := htr.2 ▸ (ih _).mp hmtr
             ⟨⟨htr.1, hv⟩, hs⟩,
       fun ⟨⟨hen, hv⟩, h⟩ => .stepL ⟨hen, rfl⟩ ((ih _).mpr ⟨hv, h⟩)⟩

/-- Trace-level predicate asserting that every merge step along `xl` starting from `s₀` obeys
the ghost-history causal delta-merging guard (`CausalDeltaMergingStep`, strictly stronger than
[AlmeidaShokerBaquero2018], §6, Definition 6's lattice-state inequality). -/
@[expose]
def DeltaMutator.CausalDeltaMergingTrace (D : DeltaMutator C) :
    DeltaGossipState P UId S → List (DeltaGossipAction P UId Op S) → Prop
  | _, [] => True
  | s, act :: xl =>
      CausalDeltaMergingStep s act ∧ D.CausalDeltaMergingTrace (D.deltaGossipStep s act) xl

private structure DeltaGossipInv (C : CvRDT S Op Q) (s : DeltaGossipState P UId S) : Prop where
  buf_sub : ∀ p, ∀ e ∈ s.deltaBuf p, e.ghostHist ⊆ s.generated
  deps_sub : ∀ u ∈ s.generated, s.deps u ⊆ s.generated
  post_eq : ∀ u ∈ s.generated, s.postState u = evalHistory C.init s.deltaState (insert u (s.deps u))
  buf_entry_eq : ∀ p, ∀ e ∈ s.deltaBuf p,
    C.init ⊔ e.delta = evalHistory C.init s.deltaState e.ghostHist
  rep_eq : ∀ p, s.replica p = evalHistory C.init s.deltaState (s.history p)
  pkt_eq : ∀ pkt ∈ s.inFlight,
    C.init ⊔ pkt.group.payload = evalHistory C.init s.deltaState pkt.ghostHist
  buf_hist_eq : ∀ p, deltaIntervalHist (s.deltaBuf p) 0 (s.deltaBuf p).length = s.history p
  pkt_bounds : ∀ pkt ∈ s.inFlight,
    pkt.group.start ≤ pkt.group.stop ∧ pkt.group.stop ≤ (s.deltaBuf pkt.src).length ∧
      pkt.ghostHist = deltaIntervalHist (s.deltaBuf pkt.src) pkt.group.start pkt.group.stop

omit [DecidableEq P] [DecidableEq S] [OrderBot S] in
private theorem DeltaGossipInv.hist_sub {s : DeltaGossipState P UId S}
    (hinv : DeltaGossipInv C s) (p : P) : s.history p ⊆ s.generated :=
  hinv.buf_hist_eq p ▸ deltaIntervalHist_subset_of_forall (hinv.buf_sub p)

omit [DecidableEq P] [DecidableEq S] [OrderBot S] in
private theorem DeltaGossipInv.pkt_sub {s : DeltaGossipState P UId S}
    (hinv : DeltaGossipInv C s) {pkt : DeltaGossipPacket P UId S} (hp : pkt ∈ s.inFlight) :
    pkt.ghostHist ⊆ s.generated := by
  obtain ⟨_, _, hgh⟩ := hinv.pkt_bounds pkt hp
  exact hgh ▸ deltaIntervalHist_subset_of_forall (hinv.buf_sub pkt.src)

omit [DecidableEq P] [DecidableEq S] [OrderBot S] in
private theorem DeltaGossipInv.delta_le_post {s : DeltaGossipState P UId S}
    (hinv : DeltaGossipInv C s) {u : UId} (hu : u ∈ s.generated) :
    s.deltaState u ≤ s.postState u := by
  rw [hinv.post_eq u hu, evalHistory_insert]
  exact le_sup_left

omit [DecidableEq P] [DecidableEq S] in
private theorem deltaGossipInv_init (D : DeltaMutator C) :
    DeltaGossipInv C (D.deltaGossipInit : DeltaGossipState P UId S) where
  buf_sub _ _ he := by simp [DeltaMutator.deltaGossipInit] at he
  deps_sub _ hu := by simp [DeltaMutator.deltaGossipInit] at hu
  post_eq _ hu := by simp [DeltaMutator.deltaGossipInit] at hu
  buf_entry_eq _ _ he := by simp [DeltaMutator.deltaGossipInit] at he
  rep_eq _ := by simp [DeltaMutator.deltaGossipInit]
  pkt_eq _ hp := by simp [DeltaMutator.deltaGossipInit] at hp
  buf_hist_eq _ := by simp [DeltaMutator.deltaGossipInit]
  pkt_bounds _ hp := by simp [DeltaMutator.deltaGossipInit] at hp

omit [DecidableEq S] [SemilatticeSup S] [OrderBot S] in
private theorem pkt_bounds_append_buf {s : DeltaGossipState P UId S}
    {p : P} {entry : DeltaEntry UId S} {pkt : DeltaGossipPacket P UId S}
    (hb : pkt.group.start ≤ pkt.group.stop ∧ pkt.group.stop ≤ (s.deltaBuf pkt.src).length ∧
      pkt.ghostHist = deltaIntervalHist (s.deltaBuf pkt.src) pkt.group.start pkt.group.stop) :
    pkt.group.start ≤ pkt.group.stop ∧
      pkt.group.stop ≤ (Function.update s.deltaBuf p (s.deltaBuf p ++ [entry]) pkt.src).length ∧
      pkt.ghostHist = deltaIntervalHist
        (Function.update s.deltaBuf p (s.deltaBuf p ++ [entry]) pkt.src)
        pkt.group.start pkt.group.stop := by
  obtain ⟨hab, hble, hgh⟩ := hb
  simp only [Function.update_apply]
  split_ifs with hsrc
  · subst hsrc
    simp only [List.length_append, List.length_singleton]
    exact ⟨hab, Nat.le_succ_of_le hble, hgh.trans (deltaIntervalHist_append_of_le _ _ hble).symm⟩
  · exact ⟨hab, hble, hgh⟩

omit [DecidableEq P] [DecidableEq UId] [DecidableEq S] [OrderBot S] in
private theorem evalHistory_singleton (init : S) (f : UId → S) (u : UId) :
    evalHistory init f {u} = f u ⊔ init :=
  Finset.fold_singleton

omit [DecidableEq UId] [DecidableEq S] [SemilatticeSup S] [OrderBot S] in
private theorem forall_mem_buf_append_update {buf : P → List (DeltaEntry UId S)}
    {Pred : DeltaEntry UId S → Prop} {p : P} {entry : DeltaEntry UId S}
    (hold : ∀ q, ∀ e ∈ buf q, Pred e) (hnew : Pred entry) (q : P) (e : DeltaEntry UId S)
    (he : e ∈ Function.update buf p (buf p ++ [entry]) q) : Pred e := by
  simp only [Function.update_apply] at he
  split_ifs at he with hqp
  · exact (List.mem_append.mp he).elim (hold p e) (fun h => List.mem_singleton.mp h ▸ hnew)
  · exact hold q e he

omit [DecidableEq S] [SemilatticeSup S] [OrderBot S] in
private theorem buf_hist_eq_append_update {s : DeltaGossipState P UId S}
    (hbuf : ∀ q, deltaIntervalHist (s.deltaBuf q) 0 (s.deltaBuf q).length = s.history q)
    (p : P) (entry : DeltaEntry UId S) (q : P) :
    deltaIntervalHist (Function.update s.deltaBuf p (s.deltaBuf p ++ [entry]) q) 0
      (Function.update s.deltaBuf p (s.deltaBuf p ++ [entry]) q).length =
      Function.update s.history p (s.history p ∪ entry.ghostHist) q := by
  simp only [Function.update_apply]
  split_ifs with hqp
  · simp only [List.length_append, List.length_singleton,
      deltaIntervalHist_prefix_append_full, hbuf p]
  · exact hbuf q

private theorem deltaGossipInv_update (D : DeltaMutator C)
    {s : DeltaGossipState P UId S} (hinv : DeltaGossipInv C s)
    {p : P} {uid : UId} {op : Op} (hfresh : uid ∉ s.generated) :
    DeltaGossipInv C (D.deltaGossipStep s (.update p uid op)) := by
  have hcongr {H : Finset UId} (hsub : H ⊆ s.generated) :
      evalHistory C.init (Function.update s.deltaState uid (D.delta op (s.replica p))) H =
        evalHistory C.init s.deltaState H :=
    evalHistory_congr C.init fun u hu =>
      Function.update_of_ne (fun heq => hfresh (heq ▸ hsub hu : uid ∈ _)) _ _
  refine ⟨forall_mem_buf_append_update
      (fun q e h => (hinv.buf_sub q e h).trans (Finset.subset_insert uid _))
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self uid _)),
    ?_, ?_,
    forall_mem_buf_append_update
      (fun q e h => (hinv.buf_entry_eq q e h).trans (hcongr (hinv.buf_sub q e h)).symm)
      (by simp only [DeltaMutator.deltaGossipStep, evalHistory_singleton, Function.update_self,
        sup_comm]),
    ?_, fun pkt hp => (hinv.pkt_eq pkt hp).trans (hcongr (hinv.pkt_sub hp)).symm,
    fun q => by
      simpa only [DeltaMutator.deltaGossipStep, Finset.union_singleton] using
        buf_hist_eq_append_update hinv.buf_hist_eq p ⟨D.delta op (s.replica p), {uid}⟩ q,
    fun pkt hp => pkt_bounds_append_buf (hinv.pkt_bounds pkt hp)⟩
  · intro u hu
    simp only [DeltaMutator.deltaGossipStep, Function.update_apply]
    split_ifs with hu'
    · exact (hinv.hist_sub p).trans (Finset.subset_insert uid _)
    · exact (hinv.deps_sub u ((Finset.mem_insert.mp hu).resolve_left hu')).trans
        (Finset.subset_insert uid _)
  · intro u hu
    simp only [DeltaMutator.deltaGossipStep, Function.update_apply]
    split_ifs with hu'
    · simp only [hu', Function.update_self, evalHistory_insert, hcongr (hinv.hist_sub p),
        ← hinv.rep_eq p, sup_comm]
    · have hu_gen := (Finset.mem_insert.mp hu).resolve_left hu'
      rw [hinv.post_eq u hu_gen, hcongr (Finset.insert_subset hu_gen (hinv.deps_sub u hu_gen))]
  · intro q
    simp only [DeltaMutator.deltaGossipStep, Function.update_apply]
    split_ifs with hqp
    · simp only [evalHistory_insert, Function.update_self, hcongr (hinv.hist_sub p),
        ← hinv.rep_eq p, sup_comm]
    · simpa only [hcongr (hinv.hist_sub q)] using hinv.rep_eq q

omit [DecidableEq S] [OrderBot S] in
private theorem deltaGossipInv_merge_core
    {s : DeltaGossipState P UId S} (hinv : DeltaGossipInv C s)
    {pkt : DeltaGossipPacket P UId S} (hpkt : pkt ∈ s.inFlight)
    (inFlight' : Multiset (DeltaGossipPacket P UId S))
    (hinF : ∀ m ∈ inFlight', m ∈ s.inFlight) :
    DeltaGossipInv C
      { s with
        replica := Function.update s.replica pkt.dest (s.replica pkt.dest ⊔ pkt.group.payload)
        deltaBuf := Function.update s.deltaBuf pkt.dest
          (s.deltaBuf pkt.dest ++ [⟨pkt.group.payload, pkt.ghostHist⟩])
        history := Function.update s.history pkt.dest (s.history pkt.dest ∪ pkt.ghostHist)
        inFlight := inFlight' } := by
  refine ⟨forall_mem_buf_append_update hinv.buf_sub (hinv.pkt_sub hpkt),
    hinv.deps_sub, hinv.post_eq,
    forall_mem_buf_append_update hinv.buf_entry_eq (hinv.pkt_eq pkt hpkt),
    ?_, fun m hm => hinv.pkt_eq m (hinF m hm),
    buf_hist_eq_append_update hinv.buf_hist_eq pkt.dest _,
    fun m hm => pkt_bounds_append_buf (hinv.pkt_bounds m (hinF m hm))⟩
  intro r
  simp only [Function.update_apply]
  split_ifs with hrd
  · have hinit : C.init ≤ s.replica pkt.dest :=
      hinv.rep_eq pkt.dest ▸ init_le_evalHistory _ _ _
    simp only [evalHistory_union, ← hinv.rep_eq pkt.dest, ← hinv.pkt_eq pkt hpkt]
    conv_lhs => rw [← sup_eq_left.mpr hinit]
    exact sup_assoc _ _ _
  · exact hinv.rep_eq r

private theorem deltaGossipInv_step (D : DeltaMutator C) {G : Digraph P}
    {s : DeltaGossipState P UId S} {act : DeltaGossipAction P UId Op S}
    (hinv : DeltaGossipInv C s) (hen : D.DeltaGossipEnabled G s act) :
    DeltaGossipInv C (D.deltaGossipStep s act) := by
  cases act with
  | update p uid op => exact deltaGossipInv_update D hinv hen
  | sendInterval src dst a b =>
    obtain ⟨_, hab, hble⟩ := hen
    refine ⟨hinv.buf_sub, hinv.deps_sub, hinv.post_eq, hinv.buf_entry_eq, hinv.rep_eq,
      fun pkt hp => ?_, hinv.buf_hist_eq,
      fun pkt hp => (Multiset.mem_cons.mp hp).elim (fun h => h ▸ ⟨hab, hble, rfl⟩)
        (hinv.pkt_bounds pkt)⟩
    refine (Multiset.mem_cons.mp hp).elim (fun h => ?_) (hinv.pkt_eq pkt)
    subst h
    simp only [deltaInterval, deltaIntervalHist, ← List.map_drop, ← List.map_take]
    exact init_sup_deltaGroupJoin_eq_evalHistory C.init s.deltaState _ fun e he =>
      hinv.buf_entry_eq src e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  | mergeConsume pkt =>
    exact deltaGossipInv_merge_core hinv hen _ fun _ => Multiset.mem_of_mem_erase
  | mergeDuplicate pkt =>
    exact deltaGossipInv_merge_core hinv hen _ fun _ => id
  | drop pkt =>
    exact ⟨hinv.buf_sub, hinv.deps_sub, hinv.post_eq, hinv.buf_entry_eq, hinv.rep_eq,
      fun m hm => hinv.pkt_eq m (Multiset.mem_of_mem_erase hm), hinv.buf_hist_eq,
      fun m hm => hinv.pkt_bounds m (Multiset.mem_of_mem_erase hm)⟩

private theorem deltaGossipInv_mTr (D : DeltaMutator C) {G : Digraph P}
    {s₀ s : DeltaGossipState P UId S} {xl : List (DeltaGossipAction P UId Op S)}
    (hinv₀ : DeltaGossipInv C s₀) (hmtr : (D.deltaGossipLTS G).MTr s₀ xl s) :
    DeltaGossipInv C s := by
  induction hmtr with
  | refl => exact hinv₀
  | stepL htr _ ih =>
    rcases htr with ⟨hen, rfl⟩
    exact ih (deltaGossipInv_step D hinv₀ hen)

/-- Unconditional delta-state history invariant ([AlmeidaShokerBaquero2018], §5, Proposition 1):
in any finite execution of `D.deltaGossipLTS G` (allowing arbitrary reordering, duplication, loss,
and non-prefix delta-intervals), every replica's state equals the semilattice join
`evalHistory C.init s.deltaState (s.history p)` of its received delta-mutations. -/
theorem DeltaMutator.replica_eq_evalHistory_delta (D : DeltaMutator C) {G : Digraph P}
    {xl : List (DeltaGossipAction P UId Op S)} {s : DeltaGossipState P UId S}
    (hmtr : (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s) (p : P) :
    s.replica p = evalHistory C.init s.deltaState (s.history p) :=
  (deltaGossipInv_mTr D (deltaGossipInv_init D) hmtr).rep_eq p

/-- Delta-state Strong Eventual Consistency (`SEC`, [AlmeidaShokerBaquero2018], §5, Proposition 1):
along any finite execution of `D.deltaGossipLTS G`, any two replicas `p` and `q` that have received
the same update identifiers (`s.history p = s.history q`) hold identical states and identical query
results. -/
theorem DeltaMutator.strong_convergence (D : DeltaMutator C) {G : Digraph P}
    {xl : List (DeltaGossipAction P UId Op S)} {s : DeltaGossipState P UId S}
    (hmtr : (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s) {p q : P}
    (hhist : s.history p = s.history q) :
    s.replica p = s.replica q ∧ C.query (s.replica p) = C.query (s.replica q) := by
  have hrep : s.replica p = s.replica q := by
    rw [D.replica_eq_evalHistory_delta hmtr p, D.replica_eq_evalHistory_delta hmtr q, hhist]
  exact ⟨hrep, congrArg C.query hrep⟩

/-! ### Causal Delta-Merging & Prefix Delta-Interval Causal Consistency -/

private def CausalPrefixClosed (s : DeltaGossipState P UId S) : Prop :=
  ∀ p k, k ≤ (s.deltaBuf p).length →
    IsCausallyClosed (fun u v => u ∈ s.deps v) (deltaIntervalHist (s.deltaBuf p) 0 k)

omit [DecidableEq P] [DecidableEq S] in
private theorem causalPrefixClosed_init (D : DeltaMutator C) :
    CausalPrefixClosed (D.deltaGossipInit : DeltaGossipState P UId S) := by
  intro p k hk
  simp only [DeltaMutator.deltaGossipInit, List.length_nil, Nat.le_zero] at hk
  subst hk
  exact isCausallyClosed_empty _

private theorem causalPrefixClosed_step (D : DeltaMutator C) {G : Digraph P}
    {s : DeltaGossipState P UId S} {act : DeltaGossipAction P UId Op S}
    (hinv : DeltaGossipInv C s) (hc : CausalPrefixClosed s)
    (hen : D.DeltaGossipEnabled G s act) (hcm : CausalDeltaMergingStep s act) :
    CausalPrefixClosed (D.deltaGossipStep s act) := by
  have hmerge : ∀ pkt ∈ s.inFlight,
      deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.start ⊆ s.history pkt.dest →
      ∀ r k, k ≤ (Function.update s.deltaBuf pkt.dest
          (s.deltaBuf pkt.dest ++ [⟨pkt.group.payload, pkt.ghostHist⟩]) r).length →
        IsCausallyClosed (fun u v => u ∈ s.deps v)
          (deltaIntervalHist (Function.update s.deltaBuf pkt.dest
            (s.deltaBuf pkt.dest ++ [⟨pkt.group.payload, pkt.ghostHist⟩]) r) 0 k) := by
    intro pkt hpkt hguard r k hk
    obtain ⟨hab, hble, hgh⟩ := hinv.pkt_bounds pkt hpkt
    simp only [Function.update_apply] at hk ⊢
    split_ifs at hk ⊢ with hrd
    · simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.le_or_eq_of_le_succ hk with hk' | rfl
      · rw [deltaIntervalHist_append_of_le _ _ hk']
        exact hc pkt.dest k hk'
      · rw [deltaIntervalHist_prefix_append_full, hinv.buf_hist_eq pkt.dest, hgh]
        rw [show s.history pkt.dest ∪ deltaIntervalHist (s.deltaBuf pkt.src)
              pkt.group.start pkt.group.stop =
            s.history pkt.dest ∪ deltaIntervalHist (s.deltaBuf pkt.src) 0 pkt.group.stop from
            sup_deltaInterval_eq_sup_prefix (s.history pkt.dest) _ hab hguard]
        exact (hinv.buf_hist_eq pkt.dest ▸ hc pkt.dest _ le_rfl).union
          (hc pkt.src pkt.group.stop hble)
    · exact hc r k hk
  cases act with
  | update p uid op =>
    intro q k hk
    have hdeps_eq : ∀ u ∈ s.generated,
        Function.update s.deps uid (s.history p) u = s.deps u := fun u hu =>
      Function.update_of_ne (fun h => hen (h ▸ hu : uid ∈ _)) _ _
    have hprev : ∀ r j, j ≤ (s.deltaBuf r).length →
        IsCausallyClosed (fun u v => u ∈ Function.update s.deps uid (s.history p) v)
          (deltaIntervalHist (s.deltaBuf r) 0 j) := by
      intro r j hj e he e' hprec
      rw [hdeps_eq e (deltaIntervalHist_subset_of_forall (hinv.buf_sub r) he)] at hprec
      exact hc r j hj e he e' hprec
    rcases eq_or_ne q p with rfl | hqp
    · simp only [DeltaMutator.deltaGossipStep, Function.update_self, List.length_append,
        List.length_singleton] at hk ⊢
      rcases Nat.le_or_eq_of_le_succ hk with hk' | rfl
      · rw [deltaIntervalHist_append_of_le _ _ hk']
        exact hprev q k hk'
      · rw [deltaIntervalHist_prefix_append_full, hinv.buf_hist_eq q, Finset.union_singleton]
        intro e he e' hprec
        rcases Finset.mem_insert.mp he with rfl | he'
        · simp only [Function.update_self] at hprec
          exact Finset.mem_insert_of_mem hprec
        · rw [hdeps_eq e (hinv.hist_sub q he')] at hprec
          exact Finset.mem_insert_of_mem ((hinv.buf_hist_eq q ▸ hc q _ le_rfl) e he' e' hprec)
    · simp only [DeltaMutator.deltaGossipStep, Function.update_of_ne hqp] at hk ⊢
      exact hprev q k hk
  | sendInterval _ _ _ _ => exact hc
  | mergeConsume pkt => exact hmerge pkt hen hcm
  | mergeDuplicate pkt => exact hmerge pkt hen hcm
  | drop _ => exact hc

private theorem causalPrefixClosed_mTr (D : DeltaMutator C) {G : Digraph P}
    {s₀ s : DeltaGossipState P UId S} {xl : List (DeltaGossipAction P UId Op S)}
    (hinv₀ : DeltaGossipInv C s₀) (hc₀ : CausalPrefixClosed s₀)
    (hmtr : (D.deltaGossipLTS G).MTr s₀ xl s) (hcm : D.CausalDeltaMergingTrace s₀ xl) :
    CausalPrefixClosed s := by
  induction hmtr with
  | refl => exact hc₀
  | stepL htr _ ih =>
    rcases htr with ⟨hen, rfl⟩
    exact ih (deltaGossipInv_step D hinv₀ hen) (causalPrefixClosed_step D hinv₀ hc₀ hen hcm.1) hcm.2

/-- Ghost-history delta-to-full-state `evalHistory` equality under `CausalDeltaMergingTrace`
(a ghost-history analogue of [AlmeidaShokerBaquero2018], §6, Proposition 2 & Corollary 1 rather
than an existential full-state `CvRDT.gossipLTS` trace simulation): whenever an execution of
`D.deltaGossipLTS G` obeys the stronger ghost-ID guard `D.CausalDeltaMergingTrace`, every
replica's ghost history is causally closed (`IsCausallyClosed`) and its concrete state equals
`evalHistory C.init s.postState (s.history p)`. -/
theorem DeltaMutator.replica_eq_evalHistory (D : DeltaMutator C) {G : Digraph P}
    {xl : List (DeltaGossipAction P UId Op S)} {s : DeltaGossipState P UId S}
    (hmtr : (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s)
    (hcm : D.CausalDeltaMergingTrace D.deltaGossipInit xl) (p : P) :
    IsCausallyClosed (fun u v => u ∈ s.deps v) (s.history p) ∧
      s.replica p = evalHistory C.init s.postState (s.history p) := by
  have hinv := deltaGossipInv_mTr D (deltaGossipInv_init D) hmtr
  have hc := causalPrefixClosed_mTr D (deltaGossipInv_init D) (causalPrefixClosed_init D) hmtr hcm
  have hclosed : IsCausallyClosed (fun u v => u ∈ s.deps v) (s.history p) :=
    hinv.buf_hist_eq p ▸ hc p (s.deltaBuf p).length le_rfl
  refine ⟨hclosed, ?_⟩
  rw [hinv.rep_eq p]
  exact evalHistory_delta_eq_post_of_closed C.init s.deltaState s.postState s.deps
    (hinv.hist_sub p) hinv.post_eq (fun _ hu => hinv.delta_le_post hu) hclosed

private theorem causalDeltaMergingTrace_of_prefix (D : DeltaMutator C) {G : Digraph P}
    {s₀ s : DeltaGossipState P UId S} {xl : List (DeltaGossipAction P UId Op S)}
    (hpkt₀ : ∀ pkt ∈ s₀.inFlight, pkt.group.start = 0)
    (hmtr : (D.deltaGossipLTS G).MTr s₀ xl s)
    (hpre : ∀ act ∈ xl, IsPrefixDeltaAction act) :
    D.CausalDeltaMergingTrace s₀ xl := by
  induction xl generalizing s₀ with
  | nil => trivial
  | cons act xl' ih =>
    obtain ⟨⟨hen, hval'⟩, hrun⟩ := (D.deltaGossipLTS_mTr_iff G s₀ (act :: xl') s).mp hmtr
    have hact : IsPrefixDeltaAction act := hpre act List.mem_cons_self
    have htl : ∀ a ∈ xl', IsPrefixDeltaAction a := fun a ha => hpre a (List.mem_cons_of_mem act ha)
    have hcm_step : CausalDeltaMergingStep s₀ act := by
      cases act with
      | mergeConsume pkt =>
        simp only [CausalDeltaMergingStep, hpkt₀ pkt hen, deltaIntervalHist_zero_zero,
          Finset.empty_subset]
      | mergeDuplicate pkt =>
        simp only [CausalDeltaMergingStep, hpkt₀ pkt hen, deltaIntervalHist_zero_zero,
          Finset.empty_subset]
      | _ => trivial
    have hpkt' : ∀ pkt ∈ (D.deltaGossipStep s₀ act).inFlight, pkt.group.start = 0 := by
      cases act with
      | update _ _ _ => exact hpkt₀
      | sendInterval src dst a b =>
        intro pkt hp
        exact (Multiset.mem_cons.mp hp).elim (fun h => h ▸ hact) (hpkt₀ pkt)
      | mergeConsume _ => exact fun pkt hp => hpkt₀ pkt (Multiset.mem_of_mem_erase hp)
      | mergeDuplicate _ => exact hpkt₀
      | drop _ => exact fun pkt hp => hpkt₀ pkt (Multiset.mem_of_mem_erase hp)
    exact ⟨hcm_step, ih hpkt'
      ((D.deltaGossipLTS_mTr_iff G (D.deltaGossipStep s₀ act) xl' s).mpr ⟨hval', hrun⟩) htl⟩

/-- Causal consistency of prefix delta-interval shipping ([AlmeidaShokerBaquero2018], §6,
Definitions 4–6 & Corollary 1): shipping only contiguous prefix delta-intervals `[0, b)`
(`∀ act ∈ xl, IsPrefixDeltaAction act`) preserves causal closure of observed operations and exact
full-state `evalHistory` equivalence at every replica. -/
theorem DeltaMutator.deltaInterval_causal_consistency (D : DeltaMutator C) {G : Digraph P}
    {xl : List (DeltaGossipAction P UId Op S)} {s : DeltaGossipState P UId S}
    (hmtr : (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s)
    (hpre : ∀ act ∈ xl, IsPrefixDeltaAction act) (p : P) :
    IsCausallyClosed (fun u v => u ∈ s.deps v) (s.history p) ∧
      s.replica p = evalHistory C.init s.postState (s.history p) :=
  D.replica_eq_evalHistory hmtr
    (causalDeltaMergingTrace_of_prefix D (by simp [DeltaMutator.deltaGossipInit]) hmtr hpre) p

end DeltaGossipLTS

/-! ### Concrete Compact `δ`-Mutators for Existing CRDTs -/

/-- Compact single-replica `δ`-mutator for `GCounter P` ([AlmeidaShokerBaquero2018], §4.2,
Figure 2): increments only slot `p` and returns `{p ↦ c.counts p + 1}` with `0` elsewhere. -/
@[expose]
def GCounter.deltaMutator (P : Type*) [Fintype P] [DecidableEq P] :
    DeltaMutator (GCounter.cvrdt P) where
  delta p c := ⟨Function.update 0 p (c.counts p + 1)⟩
  sup_delta_eq_update p c := by
    ext r
    simp only [GCounter.counts_sup, GCounter.cvrdt, GCounter.inc, Function.update_apply]
    split_ifs with hr
    · subst hr; simp
    · simp

/-- A `GCounter` delta-mutation leaves every peer slot `r ≠ p` at `0`. -/
@[simp, scoped grind =]
theorem GCounter.deltaMutator_counts_of_ne {P : Type*} [Fintype P] [DecidableEq P]
    {p r : P} (h : r ≠ p) (c : GCounter P) :
    ((GCounter.deltaMutator P).delta p c).counts r = 0 := by
  simp [GCounter.deltaMutator, Function.update_of_ne h]

/-- Compact single-slot `δ`-mutator for `PNCounter P`: increments only `pos[p]` or `neg[p]` and
sets the opposite counter component to `⊥`. -/
@[expose]
def PNCounter.deltaMutator (P : Type*) [Fintype P] [DecidableEq P] :
    DeltaMutator (PNCounter.cvrdt P) where
  delta op c :=
    match op with
    | .inc p => ⟨(GCounter.deltaMutator P).delta p c.pos, ⊥⟩
    | .dec p => ⟨⊥, (GCounter.deltaMutator P).delta p c.neg⟩
  sup_delta_eq_update op c := by
    cases op with
    | inc p =>
      exact PNCounter.ext ((GCounter.deltaMutator P).sup_delta_eq_update p c.pos) (sup_bot_eq _)
    | dec p =>
      exact PNCounter.ext (sup_bot_eq _) ((GCounter.deltaMutator P).sup_delta_eq_update p c.neg)

/-- Compact singleton `δ`-mutator for Grow-Only Set `gsetCvRDT α`: returns `{x}`. -/
@[expose]
def gsetDeltaMutator (α : Type*) [DecidableEq α] : DeltaMutator (gsetCvRDT α) where
  delta x _ := {x}
  sup_delta_eq_update x s := Finset.union_singleton x s

/-- Compact `δ`-mutator for state-based Observed-Remove Set `ORSetCv P α`: `add` emits only the
singleton tagged entry `{⟨x, p, seq⟩}` with empty tombstones, and `remove` emits empty entries with
only the currently observed tags of `x`. -/
@[expose]
def ORSetCv.deltaMutator (P α : Type*) [DecidableEq P] [DecidableEq α] :
    DeltaMutator (ORSetCv.cvrdt (P := P) (α := α)) where
  delta op s :=
    match op with
    | .add p seq x => ⟨{⟨x, p, seq⟩}, ∅⟩
    | .remove x => ⟨∅, s.entries.filter (fun t => t.elem = x)⟩
  sup_delta_eq_update op s := by
    cases op with
    | add p seq x =>
      exact ORSetCv.ext (Finset.union_singleton _ _) (Finset.union_empty _)
    | remove x =>
      exact ORSetCv.ext (Finset.union_empty _) rfl

/-! ### Non-Causal Single-Delta Counterexample -/

/-- Paired non-causal single-delta counterexample (motivating delta-intervals and causal
delta-merging in [AlmeidaShokerBaquero2018], §6): on `gsetCvRDT ℕ` with `gsetDeltaMutator ℕ` over
two replicas `Fin 2`, replica `0` performs `add 10` (`uid = 0`) followed causally by `add 20`
(`uid = 1`) and ships only the single delta `[1, 2)` (`{20}`) to replica `1`. Merging that single
delta reaches a valid `deltaGossipLTS` state where replica `1` observes `20` without its causal
predecessor `10`, violating `IsCausallyClosed` and disagreeing with full-state
`evalHistory (gsetCvRDT ℕ).init s.postState (s.history 1)`. -/
theorem exists_singleDelta_noncausal_state :
    let D := gsetDeltaMutator ℕ
    let G : Digraph (Fin 2) := ⟨fun _ _ => True⟩
    ∃ (xl : List (DeltaGossipAction (Fin 2) ℕ ℕ (Finset ℕ)))
      (s : DeltaGossipState (Fin 2) ℕ (Finset ℕ)),
      (D.deltaGossipLTS G).MTr D.deltaGossipInit xl s ∧
      20 ∈ s.replica 1 ∧ 10 ∉ s.replica 1 ∧
      ¬ IsCausallyClosed (fun u v => u ∈ s.deps v) (s.history 1) ∧
      s.replica 1 ≠ evalHistory (gsetCvRDT ℕ).init s.postState (s.history 1) := by
  let D := gsetDeltaMutator ℕ
  let G : Digraph (Fin 2) := ⟨fun _ _ => True⟩
  let pkt : DeltaGossipPacket (Fin 2) ℕ (Finset ℕ) := ⟨0, 1, ⟨1, 2, {20}⟩, {1}⟩
  let xl : List (DeltaGossipAction (Fin 2) ℕ ℕ (Finset ℕ)) :=
    [.update 0 0 10, .update 0 1 20, .sendInterval 0 1 1 2, .mergeConsume pkt]
  let s := D.deltaGossipRun D.deltaGossipInit xl
  have hval : D.deltaGossipValidTrace G D.deltaGossipInit xl := by
    simp only [D, G, xl, pkt, DeltaMutator.deltaGossipValidTrace, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, DeltaMutator.DeltaGossipEnabled, gsetDeltaMutator, gsetCvRDT,
      deltaInterval, deltaIntervalHist, deltaGroupJoin]
    decide
  have hrep : s.replica 1 = {20} := by
    simp only [s, D, xl, pkt, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, gsetDeltaMutator, gsetCvRDT, List.foldl_cons, List.foldl_nil]
    decide
  have hhist : s.history 1 = {1} := by
    simp only [s, D, xl, pkt, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, gsetDeltaMutator, gsetCvRDT, List.foldl_cons, List.foldl_nil]
    decide
  have hdep : 0 ∈ s.deps 1 := by
    simp only [s, D, xl, pkt, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, gsetDeltaMutator, gsetCvRDT, List.foldl_cons, List.foldl_nil]
    decide
  have hpost : s.postState 1 = {10, 20} := by
    simp only [s, D, xl, pkt, DeltaMutator.deltaGossipRun, DeltaMutator.deltaGossipStep,
      DeltaMutator.deltaGossipInit, gsetDeltaMutator, gsetCvRDT, List.foldl_cons, List.foldl_nil]
    decide
  refine ⟨xl, s, (D.deltaGossipLTS_mTr_iff G D.deltaGossipInit xl s).mpr ⟨hval, rfl⟩,
    by simp [hrep], by simp [hrep], ?_, ?_⟩
  · intro hclosed
    have h0 := hclosed 1 (by simp [hhist]) 0 hdep
    simp [hhist] at h0
  · simp only [hrep, hhist, gsetCvRDT, evalHistory_singleton, hpost]
    decide

end Cslib.Distributed.CRDT
