/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Logic.Relation
import CslibFrontier.Computability.Distributed.AsyncNet
import Mathlib.Data.Fintype.Prod

/-!
# Chandy–Lamport Snapshot Completion Liveness and Fair Schedulers

This module establishes snapshot completion liveness for the Chandy–Lamport global snapshot
algorithm ([ChandyLamport1985], §3.3, p. 71): under weak FIFO channel delivery fairness
(`FairChannels`) on any finite strongly connected communication graph (and in particular on the
complete network `⊤`) with at least one process recording a snapshot, every process eventually
records its local state and every incoming channel recorder reaches `.done` permanently
(`snapshot_liveness`, `snapshot_liveness_complete`). It also constructs fair infinite executions
for every input-enabled system (`System.InputEnabled.exists_fair_snapOmegaExecution`).

## Main definitions

* `Cslib.Distributed.ChandyLamport.SnapEvent.deliversOn`,
  `Cslib.Distributed.ChandyLamport.FairChannels`: weak FIFO channel delivery fairness on infinite
  executions.
* `Cslib.Distributed.ChandyLamport.StronglyConnected`: strong connectivity of a `Digraph P`.
* `Cslib.Distributed.ChandyLamport.System.InputEnabled`: non-blocking receive assumption ensuring
  fair executions exist.

## Main results

* `Cslib.Distributed.ChandyLamport.System.snapState_stable_tr`,
  `Cslib.Distributed.ChandyLamport.System.chanRec_done_stable_tr`: write-once stability of recorded
  process states and finalized channel recorders.
* `Cslib.Distributed.ChandyLamport.System.snapshot_liveness`,
  `Cslib.Distributed.ChandyLamport.System.snapshot_liveness_complete`: eventual snapshot completion
  under fair FIFO channel delivery on strongly connected (and complete) networks.
* `Cslib.Distributed.ChandyLamport.System.InputEnabled.exists_fair_snapOmegaExecution`: every
  well-formed state of an input-enabled system extends to a fair infinite execution.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib Cslib.ωSequence

/-! ### Fair FIFO channel delivery & graph connectivity -/

/-- Whether augmented event `a` delivers the head message (application payload or `.marker`) on
channel `(src, dest)`. -/
@[expose] def SnapEvent.deliversOn {P S M : Type*} (a : SnapEvent P S M) (src dest : P) : Prop :=
  match a with
  | .app (.recv u v _ _ _) => u = src ∧ v = dest
  | .recvMarker u v => u = src ∧ v = dest
  | _ => False

instance instDecidableDeliversOn {P S M : Type*} [DecidableEq P]
    (a : SnapEvent P S M) (src dest : P) : Decidable (a.deliversOn src dest) :=
  match a with
  | .app (.recv _ _ _ _ _) => inferInstanceAs (Decidable (_ ∧ _))
  | .recvMarker _ _ => inferInstanceAs (Decidable (_ ∧ _))
  | .app (.internal _ _ _) | .initiateSnapshot _ | .stutter => isFalse id

/-- Weak FIFO channel delivery fairness: whenever channel `(src, dest)` is non-empty at step `k`,
some step `j ≥ k` delivers from the head of `(src, dest)`. -/
@[expose] def FairChannels {P S M : Type*}
    (ss : ωSequence (SnapGlobalState P S M)) (xs : ωSequence (SnapEvent P S M)) : Prop :=
  ∀ src dest k, (ss k).chan src dest ≠ [] → ∃ j, k ≤ j ∧ (xs j).deliversOn src dest

/-- A directed communication graph `G` is strongly connected if every vertex `v` is reachable from
every vertex `u` by a directed path (`Relation.ReflTransGen G.Adj u v`). -/
@[expose] def StronglyConnected {P : Type*} (G : Digraph P) : Prop :=
  ∀ u v : P, Relation.ReflTransGen G.Adj u v

/-- The complete directed graph `⊤` is strongly connected. -/
theorem stronglyConnected_top (P : Type*) : StronglyConnected (⊤ : Digraph P) :=
  fun _ _ => Relation.ReflTransGen.single trivial

namespace System

variable {P S M : Type*} (sys : System P S M)

/-! #### Monotonicity of recorded process states and completed channel recorders -/

/-- Once process `p` records `snapState = some s_p`, every subsequent transition of `sys.snapLts`
preserves `snapState = some s_p` (write-once local snapshot). -/
theorem snapState_stable_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {p : P} {s_p : S}
    (htr : sys.snapLts.Tr S₁ a S₂) (hs : (S₁.proc p).snapState = some s_p) :
    (S₂.proc p).snapState = some s_p := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | stutter => exact hs
  | app e => exact (applyApp_snapState S₁ e p).trans hs
  | initiateSnapshot q => by_cases hpq : p = q <;> simp_all [stepSnap, applyInitiate, EnabledSnap]
  | recvMarker _ dest =>
    cases h : (S₁.proc dest).snapState <;> by_cases hpd : p = dest <;>
      simp_all [stepSnap, applyRecvMarker]

private theorem snapState_isSome_omega [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) {p : P} {k j : ℕ} (hkj : k ≤ j)
    (hs : ((ss k).proc p).snapState.isSome = true) :
    ((ss j).proc p).snapState.isSome = true :=
  let ⟨_, hs_p⟩ := Option.isSome_iff_exists.mp hs
  by simp [omega_persist_of_not_serves (Done := fun _ => False)
    (fun htr h _ => sys.snapState_stable_tr htr h) hexec hkj hs_p fun _ _ _ => id]

/-- Once process `p` has recorded (`snapState.isSome`) and finalized incoming recorder
`chanRec q = .done saved`, every subsequent transition of `sys.snapLts` preserves `.done saved`. -/
theorem chanRec_done_stable_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {q p : P} {saved : List M}
    (htr : sys.snapLts.Tr S₁ a S₂)
    (hs : ((S₁.proc p).snapState).isSome = true)
    (hd : (S₁.proc p).chanRec q = .done saved) :
    (S₂.proc p).chanRec q = .done saved := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | stutter => exact hd
  | app e =>
    cases e with
    | internal r _ _ => by_cases hpr : p = r <;> simp_all [stepSnap, SnapGlobalState.applyApp]
    | recv src dest _ _ _ =>
      by_cases hpd : p = dest <;> by_cases hqs : q = src <;>
        simp_all [stepSnap, SnapGlobalState.applyApp, ChannelRec.recordApp]
  | initiateSnapshot r => by_cases hpr : p = r <;> simp_all [stepSnap, applyInitiate, EnabledSnap]
  | recvMarker src dest =>
    cases h : (S₁.proc dest).snapState <;> by_cases hpd : p = dest <;>
      by_cases hqs : q = src <;> simp_all [stepSnap, applyRecvMarker, ChannelRec.msgs]

private theorem chanRec_isDone_omega [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) {q p : P} {k j : ℕ} (hkj : k ≤ j)
    (hs : ((ss k).proc p).snapState.isSome = true)
    (hd : (((ss k).proc p).chanRec q).isDone = true) :
    (((ss j).proc p).chanRec q).isDone = true := by
  obtain ⟨saved, hsaved⟩ : ∃ saved, ((ss k).proc p).chanRec q = .done saved := by
    cases h : ((ss k).proc p).chanRec q <;> simp_all [ChannelRec.isDone]
  suffices ((ss j).proc p).chanRec q = .done saved by simp [this, ChannelRec.isDone]
  induction hkj with
  | refl => exact hsaved
  | step hle ih =>
    exact sys.chanRec_done_stable_tr (hexec _) (sys.snapState_isSome_omega hexec hle hs) ih

/-! #### FIFO progress of `.marker` along a single edge -/

/-- Unified FIFO channel step equation: each step pops channel `(q, p)` iff `a.deliversOn q p`,
and appends zero or more newly sent messages at the tail. -/
private lemma chan_step_eq_append [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {q p : P}
    (htr : sys.snapLts.Tr S₁ a S₂) :
    ∃ extra, S₂.chan q p =
      (if a.deliversOn q p then (S₁.chan q p).tail else S₁.chan q p) ++ extra := by
  obtain ⟨_, rfl⟩ := htr
  cases a with
  | stutter => exact ⟨[], by simp [stepSnap, SnapEvent.deliversOn]⟩
  | initiateSnapshot r =>
    exact ⟨if q = r ∧ sys.graph.Adj r p then [.marker] else [], by
      by_cases h : q = r ∧ sys.graph.Adj r p <;>
        simp [stepSnap, applyInitiate, SnapEvent.deliversOn, h]⟩
  | recvMarker src dest =>
    have hiff : (src = q ∧ dest = p) ↔ (q = src ∧ p = dest) := by grind
    cases h : (S₁.proc dest).snapState <;>
      simp only [stepSnap, applyRecvMarker, SnapEvent.deliversOn, h, hiff]
    · exact ⟨if q = dest ∧ sys.graph.Adj dest p then [.marker] else [], by
        by_cases h₂ : q = dest ∧ sys.graph.Adj dest p <;> simp [h₂]⟩
    · exact ⟨[], by simp⟩
  | app e =>
    have hiff : e.popsFrom q p ↔ (SnapEvent.app e).deliversOn q p := by
      cases e <;> grind [Event.popsFrom, SnapEvent.deliversOn]
    exact ⟨if q = e.actor then (outgoingTo e.sent p).map WireMsg.app else [],
      by simp [stepSnap, applyApp_chan, hiff]⟩

/-- Under channel fairness, a non-empty channel is eventually delivered from, and until then it
only grows at the back. -/
private lemma exists_delivery_prefix [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} {k : ℕ} (hne : (ss k).chan q p ≠ []) :
    ∃ j extra, k ≤ j ∧ (xs j).deliversOn q p ∧ (ss j).chan q p = (ss k).chan q p ++ extra := by
  have hex := hfair q p k hne
  obtain ⟨hkj, hj⟩ := Nat.find_spec hex
  obtain ⟨extra, hextra⟩ := omega_persist_of_not_serves
    (Q := fun S => ∃ extra, S.chan q p = (ss k).chan q p ++ extra) (Done := (·.deliversOn q p))
    (fun htr ⟨e₁, he₁⟩ hnd => let ⟨e₂, he₂⟩ := sys.chan_step_eq_append (q := q) (p := p) htr
      ⟨e₁ ++ e₂, by simp_all [List.append_assoc]⟩)
    hexec hkj ⟨[], by simp⟩ fun _ hki hi hdel => Nat.find_min hex hi ⟨hki, hdel⟩
  exact ⟨_, extra, hkj, hj, hextra⟩

private lemma marker_eventually_delivered [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} (pre suf : List (WireMsg M)) (k : ℕ)
    (hch : (ss k).chan q p = pre ++ .marker :: suf) :
    ∃ j, k ≤ j ∧ ((ss j).proc p).snapState.isSome = true ∧
      (((ss j).proc p).chanRec q).isDone = true := by
  induction pre generalizing k suf with
  | nil =>
    obtain ⟨j, ex, hkj, hdel, hex⟩ :=
      sys.exists_delivery_prefix hexec hfair (q := q) (p := p) (k := k) (by simp [hch])
    obtain ⟨hen, hstep⟩ := hexec j
    rcases hxj : xs j with ⟨_ | ⟨u, v, _, _, _⟩⟩ | _ | ⟨u, v⟩ | _ <;>
      simp only [hxj, SnapEvent.deliversOn] at hdel hen hstep
    · simp [EnabledSnap, hex, hch, hdel.1, hdel.2] at hen
    · rcases hdel with ⟨rfl, rfl⟩
      exact ⟨j + 1, by omega, by
        cases h : ((ss j).proc v).snapState <;>
          simp [hstep, stepSnap, applyRecvMarker, h, ChannelRec.isDone]⟩
  | cons _ _ ih =>
    obtain ⟨j, ex₁, hkj, hdel, hex₁⟩ :=
      sys.exists_delivery_prefix hexec hfair (q := q) (p := p) (k := k) (by simp [hch])
    obtain ⟨ex₂, hex₂⟩ := sys.chan_step_eq_append (q := q) (p := p) (hexec j)
    obtain ⟨j', _, hjs, hjd⟩ := ih (suf ++ ex₁ ++ ex₂) (j + 1) (by simp_all)
    exact ⟨j', by omega, hjs, hjd⟩

private lemma edge_propagation [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {q p : P} (hadj : sys.graph.Adj q p) {k : ℕ}
    (hq : ((ss k).proc q).snapState.isSome = true) :
    ∃ j, k ≤ j ∧ ((ss j).proc p).snapState.isSome = true ∧
      (((ss j).proc p).chanRec q).isDone = true := by
  rcases (sys.snapInv_mTr hpre₀ (hexec.extract_mTr (Nat.zero_le k))).recordedSrc q p hq hadj with
    ⟨hmem, _⟩ | ⟨_, hp_some, _, hsv⟩
  · obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hmem
    exact sys.marker_eventually_delivered hexec hfair pre suf k hsplit
  · exact ⟨k, le_rfl, hp_some, by simp [hsv, ChannelRec.isDone]⟩

private lemma path_propagation [DecidableEq P] [DecidableRel sys.graph.Adj]
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs) (hfair : FairChannels ss xs)
    {p₀ p : P} (hpath : Relation.ReflTransGen sys.graph.Adj p₀ p) {k₀ : ℕ}
    (hp₀ : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ k, k₀ ≤ k ∧ ((ss k).proc p).snapState.isSome = true := by
  induction hpath with
  | refl => exact ⟨k₀, le_rfl, hp₀⟩
  | tail _ hadj ih =>
    obtain ⟨k₁, hk₀₁, hu⟩ := ih
    obtain ⟨k₂, hk₁₂, hv, _⟩ := sys.edge_propagation hpre₀ hexec hfair hadj hu
    exact ⟨k₂, hk₀₁.trans hk₁₂, hv⟩

/-- **Chandy–Lamport snapshot completion liveness ([ChandyLamport1985], §3.3, p. 71):** on any
finite strongly connected communication graph, in any infinite execution starting from a
pre-snapshot state that satisfies weak FIFO channel delivery fairness (`FairChannels`, realizing
`(L1)` while atomic marker handling discharges `(L2)`) and in which at least one process records a
snapshot (`((ss k₀).proc p₀).snapState.isSome`), there exists a step `K` from which
`IsSnapshotComplete (ss k)` holds permanently (`∀ k ≥ K`). -/
theorem snapshot_liveness [Finite P] [DecidableEq P] [DecidableRel sys.graph.Adj]
    (hsc : StronglyConnected sys.graph)
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs)
    (hfair : FairChannels ss xs)
    {p₀ : P} {k₀ : ℕ} (hinit : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ K, k₀ ≤ K ∧ ∀ k, K ≤ k → IsSnapshotComplete (ss k) := by
  cases nonempty_fintype P
  choose f_proc hf_proc using fun p => sys.path_propagation hpre₀ hexec hfair (hsc p₀ p) hinit
  let K₁ := max k₀ (Finset.univ.sup f_proc)
  have hK₁ (p : P) : ((ss K₁).proc p).snapState.isSome = true :=
    sys.snapState_isSome_omega hexec
      (le_max_of_le_right (Finset.le_sup (Finset.mem_univ p))) (hf_proc p).2
  have hinv := sys.snapInv_mTr hpre₀ (hexec.extract_mTr (Nat.zero_le K₁))
  choose f_edge hf_edge using fun qp : P × P =>
    show ∃ j, K₁ ≤ j ∧ (((ss j).proc qp.2).chanRec qp.1).isDone = true from
      if hadj : sys.graph.Adj qp.1 qp.2 then
        let ⟨j, hKj, _, hdone⟩ := sys.edge_propagation hpre₀ hexec hfair hadj (hK₁ qp.1)
        ⟨j, hKj, hdone⟩
      else ⟨K₁, le_rfl, by simp [(hinv.nonEdge qp.1 qp.2 hadj).2 (hK₁ qp.2), ChannelRec.isDone]⟩
  exact ⟨max K₁ ((Finset.univ : Finset (P × P)).sup f_edge), le_max_of_le_left (le_max_left _ _),
    fun k hk => ⟨fun p => sys.snapState_isSome_omega hexec (le_trans (le_max_left _ _) hk) (hK₁ p),
      fun q p => sys.chanRec_isDone_omega hexec
        (le_trans (le_max_of_le_right (Finset.le_sup (Finset.mem_univ (q, p)))) hk)
        (sys.snapState_isSome_omega hexec (hf_edge (q, p)).1 (hK₁ p)) (hf_edge (q, p)).2⟩⟩

/-- Specialization of `snapshot_liveness` to the complete directed network `sys.graph = ⊤`. -/
theorem snapshot_liveness_complete [Finite P] [DecidableEq P] [DecidableRel sys.graph.Adj]
    (htop : sys.graph = ⊤)
    {ss : ωSequence (SnapGlobalState P S M)} {xs : ωSequence (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot (ss 0))
    (hexec : sys.snapLts.OmegaExecution ss xs)
    (hfair : FairChannels ss xs)
    {p₀ : P} {k₀ : ℕ} (hinit : ((ss k₀).proc p₀).snapState.isSome = true) :
    ∃ K, k₀ ≤ K ∧ ∀ k, K ≤ k → IsSnapshotComplete (ss k) :=
  sys.snapshot_liveness (htop ▸ stronglyConnected_top P) hpre₀ hexec hfair hinit

/-! #### Non-vacuity: fair FIFO scheduler for input-enabled systems -/

/-- A `System` is *input-enabled* if receiving a message at the head of an incident channel is
never locally blocked: for every edge `(src, dest)`, local state `st`, and incoming message `msg`,
there exist `st'` and `sent` satisfying `sys.recv` and respecting `sys.graph`. -/
@[expose] def InputEnabled : Prop :=
  ∀ src dest, sys.graph.Adj src dest → ∀ st msg,
    ∃ st' sent, sys.recv src dest st msg st' sent ∧ ∀ rm ∈ sent, sys.graph.Adj dest rm.1

end System

/-! #### Round-robin channel-draining scheduler -/

private noncomputable def drainEdges {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) (S_aug : SnapGlobalState P S M) :
    List (P × P) → List (SnapEvent P S M) × SnapGlobalState P S M
  | [] => ([], S_aug)
  | (src, dest) :: es =>
    if hadj : sys.graph.Adj src dest then
      match S_aug.chan src dest with
      | [] => drainEdges sys hinp S_aug es
      | .marker :: _ =>
        let r := drainEdges sys hinp (sys.stepSnap S_aug (.recvMarker src dest)) es
        (.recvMarker src dest :: r.1, r.2)
      | .app msg :: _ =>
        let h := hinp src dest hadj (S_aug.proc dest).appState msg
        let a := SnapEvent.app (.recv src dest msg h.choose h.choose_spec.choose)
        let r := drainEdges sys hinp (sys.stepSnap S_aug a) es
        (a :: r.1, r.2)
    else drainEdges sys hinp S_aug es

private lemma drainEdges_spec {P S M : Type*} [DecidableEq P]
    (sys : System P S M) [DecidableRel sys.graph.Adj]
    (hinp : sys.InputEnabled) (S_aug : SnapGlobalState P S M) (es : List (P × P))
    (hwf : sys.WellFormedSnapChan S_aug) :
    let r := drainEdges sys hinp S_aug es
    sys.snapLts.MTr S_aug r.1 r.2 ∧
    sys.WellFormedSnapChan r.2 ∧
    ∀ src dest, (src, dest) ∈ es → S_aug.chan src dest ≠ [] →
      ∃ a ∈ r.1, a.deliversOn src dest := by
  induction es generalizing S_aug with
  | nil => exact ⟨.refl, hwf, by simp⟩
  | cons uv es ih =>
    rcases uv with ⟨u, v⟩
    let Q (r : List (SnapEvent P S M) × SnapGlobalState P S M) :=
      sys.snapLts.MTr S_aug r.1 r.2 ∧ sys.WellFormedSnapChan r.2 ∧
        ∀ src dest, (src, dest) ∈ (u, v) :: es → S_aug.chan src dest ≠ [] →
          ∃ a ∈ r.1, a.deliversOn src dest
    have hskip (hemp : S_aug.chan u v = []) : Q (drainEdges sys hinp S_aug es) :=
      let ⟨hmtr, hwf', hmem⟩ := ih S_aug hwf
      ⟨hmtr, hwf', fun src dest hin hne => (List.mem_cons.mp hin).elim
        (fun h => absurd ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ hemp) hne) (hmem src dest · hne)⟩
    have hstep (a : SnapEvent P S M) (hen : sys.EnabledSnap S_aug a) (hd : a.deliversOn u v) :
        let r := drainEdges sys hinp (sys.stepSnap S_aug a) es
        Q (a :: r.1, r.2) := by
      have htr : sys.snapLts.Tr S_aug a (sys.stepSnap S_aug a) := ⟨hen, rfl⟩
      obtain ⟨hmtr, hwf', hmem⟩ := ih _ (sys.wellFormedSnapChan_mTr (.single _ htr) hwf)
      refine ⟨.stepL htr hmtr, hwf', fun src dest hin hne => ?_⟩
      by_cases hda : a.deliversOn src dest
      · exact ⟨a, List.mem_cons_self, hda⟩
      · obtain ⟨_, hex⟩ := sys.chan_step_eq_append (q := src) (p := dest) htr
        exact (hmem src dest ((List.mem_cons.mp hin).resolve_left fun h =>
          hda ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2 ▸ hd)) (by simp_all)).imp
          fun _ ⟨hb, h⟩ => ⟨List.mem_cons_of_mem a hb, h⟩
    dsimp only [drainEdges]
    split_ifs with hadj
    · rcases hch : S_aug.chan u v with _ | ⟨msg | _, _⟩ <;> dsimp only
      · exact hskip hch
      · have h := (hinp u v hadj (S_aug.proc v).appState msg).choose_spec.choose_spec
        exact hstep (.app (.recv u v msg _ _)) ⟨hadj, by simp [hch], h.1, h.2⟩ ⟨rfl, rfl⟩
      · exact hstep (.recvMarker u v) ⟨hadj, by simp [hch]⟩ ⟨rfl, rfl⟩
    · exact hskip (hwf u v hadj)

/-- **Existence of fair infinite executions (non-vacuity of `FairChannels`):** if `sys` is
input-enabled, every augmented state `S₀` with well-formed channels extends to an infinite execution
`(ss, xs)` of `sys.snapLts` starting at `S₀` that satisfies `FairChannels ss xs`. -/
theorem System.InputEnabled.exists_fair_snapOmegaExecution
    {P S M : Type*} [Finite P] [DecidableEq P]
    {sys : System P S M} [DecidableRel sys.graph.Adj] (hinp : sys.InputEnabled)
    {S₀ : SnapGlobalState P S M} (hwf₀ : sys.WellFormedSnapChan S₀) :
    ∃ ss xs, ss 0 = S₀ ∧ sys.snapLts.OmegaExecution ss xs ∧ FairChannels ss xs := by
  cases nonempty_fintype P
  obtain ⟨ss, xs, h0, hexec, hfair, -⟩ := exists_fair_omegaExecution_of_phase
    (lts := sys.snapLts) (Inv := sys.WellFormedSnapChan) (ActPred := fun _ => True)
    (Pending := fun qp : P × P => fun S => S.chan qp.1 qp.2 ≠ [])
    (Serves := fun qp a => a.deliversOn qp.1 qp.2) .stutter
    (fun S => drainEdges sys hinp S (Finset.univ : Finset (P × P)).toList)
    hwf₀ (fun _ _ => ⟨trivial, rfl⟩) trivial
    (fun S hwf => let ⟨hmtr, hwf', hmem⟩ := drainEdges_spec sys hinp S _ hwf
      ⟨hmtr, hwf', fun _ _ => trivial, fun qp hne => hmem qp.1 qp.2 (by simp) hne⟩)
    (fun {_ _ _ qp} htr hne hnd =>
      let ⟨_, hex⟩ := sys.chan_step_eq_append (q := qp.1) (p := qp.2) htr
      by simp_all)
  exact ⟨ss, xs, h0, hexec, fun src dest k hne => hfair (src, dest) k hne⟩

end Cslib.Distributed.ChandyLamport
