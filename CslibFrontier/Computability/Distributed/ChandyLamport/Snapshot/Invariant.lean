/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot.Defs

/-!
# Chandy–Lamport Projection, Non-Blocking Simulation, and Single-Marker Invariant

This module establishes the forgetful projection (`snapMTr_project`), non-blocking forward
simulation (`snapTr_appInternal_of_tr`, `snapMTr_appRecv_of_tr`), channel well-formedness
(`WellFormedSnapChan`), pre-snapshot initial condition (`IsPreSnapshot`), and inductive
single-marker FIFO cut invariant (`SnapInv`, `count_marker_le_one`,
`isSnapshotComplete_no_markers`) for the Chandy–Lamport augmented LTS `System.snapLts`
([ChandyLamport1985], §3.2, p. 70).

## Main definitions

* `Cslib.Distributed.ChandyLamport.System.WellFormedSnapChan`,
  `Cslib.Distributed.ChandyLamport.System.IsPreSnapshot`,
  `Cslib.Distributed.ChandyLamport.System.SnapInv`: channel well-formedness, pre-snapshot initial
  condition, and inductive single-marker FIFO cut invariant.

## Main results

* `Cslib.Distributed.ChandyLamport.System.snapMTr_project`: erasing marker-control steps maps any
  augmented finite execution to a valid `sys.lts` execution from `project S₁` to `project S₂`.
* `Cslib.Distributed.ChandyLamport.System.snapTr_appInternal_of_tr`,
  `Cslib.Distributed.ChandyLamport.System.snapMTr_appRecv_of_tr`: non-blocking forward simulation
  of underlying `internal` and `recv` transitions in `sys.snapLts`.
* `Cslib.Distributed.ChandyLamport.System.snapInv_mTr`: `SnapInv` holds across all executions from
  any `IsPreSnapshot` state.
* `Cslib.Distributed.ChandyLamport.System.count_marker_le_one`: at most one `.marker` is ever in
  flight on any channel `(u, v)`.
* `Cslib.Distributed.ChandyLamport.System.isSnapshotComplete_no_markers`: once `IsSnapshotComplete`
  holds, zero `.marker`s remain in flight anywhere in the network.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib

namespace System

variable {P S M : Type*} (sys : System P S M)

/-! ### Projection to the underlying system & non-blocking simulation -/

theorem snapTr_project [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M}
    (htr : sys.snapLts.Tr S₁ a S₂) :
    match a.toAppEvent with
    | some e => sys.lts.Tr (project S₁) e (project S₂)
    | none => project S₂ = project S₁ := by
  obtain ⟨hen, rfl⟩ := htr
  cases a with
  | app e =>
    cases e with
    | internal p st' sent =>
      refine ⟨hen, ?_⟩
      apply GlobalState.ext <;> [funext _; funext _ _] <;>
        simp only [project, stepSnap, SnapGlobalState.applyApp, GlobalState.applyEvent,
          GlobalState.applyLocal] <;> split_ifs <;> simp
    | recv src dest msg st' sent =>
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hen.2.1
      refine ⟨⟨hen.1, by simp [project, ht], hen.2.2.1, hen.2.2.2⟩, ?_⟩
      apply GlobalState.ext
      · funext _
        simp only [project, stepSnap, SnapGlobalState.applyApp, GlobalState.applyEvent,
          GlobalState.applyLocal, GlobalState.popChan]
        split_ifs <;> rfl
      · funext u v
        simp only [project, stepSnap, SnapGlobalState.applyApp, GlobalState.applyEvent,
          GlobalState.applyLocal, GlobalState.popChan]
        rcases Decidable.em (u = src ∧ v = dest) with ⟨rfl, rfl⟩ | hp
        · simp only [and_self, ↓reduceIte, ht, List.tail_cons, unmarker_cons_app]
          split_ifs <;> simp
        · simp only [hp, ↓reduceIte]
          split_ifs <;> simp
  | initiateSnapshot p =>
    refine GlobalState.ext (funext fun r => ?_) (funext fun _ => funext fun _ => ?_)
    · by_cases hr : r = p <;> simp [project, stepSnap, applyInitiate, hr]
    · simp only [project, stepSnap, applyInitiate]
      split_ifs <;> simp
  | recvMarker src dest =>
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hen.2
    refine GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)
    · cases hsnap : (S₁.proc dest).snapState <;> by_cases hr : r = dest <;>
        simp [project, stepSnap, applyRecvMarker, hsnap, hr]
    · have hpop : (if u = src ∧ v = dest then unmarker (S₁.chan u v).tail
            else unmarker (S₁.chan u v)) = unmarker (S₁.chan u v) := by
        by_cases h₂ : u = src ∧ v = dest <;> simp [h₂, ht]
      simp only [project, stepSnap, applyRecvMarker]
      cases (S₁.proc dest).snapState <;>
        simp only [apply_ite unmarker, unmarker_append, unmarker_cons_marker, unmarker_nil,
          List.append_nil, hpop, ite_self]
  | stutter => rfl

/-- Erasing marker-control and stuttering steps maps any valid finite execution of `sys.snapLts`
to a valid finite execution of the underlying `sys.lts` from `project S₁` to `project S₂`. -/
theorem snapMTr_project [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hmtr : sys.snapLts.MTr S₁ xl S₂) :
    sys.lts.MTr (project S₁) (eraseTrace xl) (project S₂) := by
  induction hmtr with
  | refl => exact .refl
  | @stepL _ a _ _ _ htr _ ih =>
    have hstep := sys.snapTr_project htr
    cases ha : a.toAppEvent <;> simp only [ha, eraseTrace, List.filterMap_cons] at hstep ⊢
    · exact hstep ▸ ih
    · exact .stepL hstep ih

/-- Every spontaneous `internal` step enabled in `project S_aug` is immediately enabled as a single
`SnapEvent.app` step in `sys.snapLts` without blocking. -/
theorem snapTr_appInternal_of_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) {p : P} {st' : S} {sent : List (P × M)}
    {s' : GlobalState P S M}
    (htr : sys.lts.Tr (project S_aug) (.internal p st' sent) s') :
    sys.snapLts.Tr S_aug (.app (.internal p st' sent))
      (S_aug.applyApp (.internal p st' sent)) ∧
      project (S_aug.applyApp (.internal p st' sent)) = s' := by
  obtain ⟨hen, rfl⟩ := htr
  exact ⟨⟨hen, rfl⟩, (sys.snapTr_project (a := .app (.internal p st' sent)) ⟨hen, rfl⟩).2⟩

/-! ### Pre-snapshot condition and single-marker FIFO cut invariant -/

/-- An augmented state has well-formed channels if every non-edge of `sys.graph` is empty. -/
@[expose] def WellFormedSnapChan (S_aug : SnapGlobalState P S M) : Prop :=
  ∀ u v, ¬ sys.graph.Adj u v → S_aug.chan u v = []

instance instDecidableWellFormedSnapChan [Fintype P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : Decidable (sys.WellFormedSnapChan S_aug) :=
  inferInstanceAs (Decidable (∀ _ _, _))

private theorem wellFormedSnapChan_tr [DecidableEq P] [DecidableRel sys.graph.Adj] :
    sys.snapLts.TrInv sys.WellFormedSnapChan := by
  rintro S₁ a _ ⟨hen, rfl⟩ hwf u v huv
  cases a with
  | stutter => exact hwf u v huv
  | initiateSnapshot p =>
    simp only [stepSnap, applyInitiate]
    split_ifs <;> simp_all [hwf u v huv]
  | recvMarker src dest =>
    simp only [stepSnap, applyRecvMarker]
    split <;> dsimp only <;> split_ifs <;> simp_all [hwf u v huv, hen.1]
  | app e =>
    simp only [stepSnap, applyApp_chan, hwf u v huv, List.tail_nil, ite_self, List.nil_append]
    split_ifs with hu
    · have hsent : ∀ rm ∈ e.sent, sys.graph.Adj e.actor rm.1 := by
        cases e <;> [exact hen.2; exact hen.2.2.2]
      simp [outgoingTo_eq_nil_of_forall_ne fun m hm => huv (hu ▸ hsent (v, m) hm)]
    · rfl

/-- Non-edge wire channels remain empty across any finite execution of `sys.snapLts`. -/
theorem wellFormedSnapChan_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hmtr : sys.snapLts.MTr S₁ xl S₂) (hwf : sys.WellFormedSnapChan S₁) :
    sys.WellFormedSnapChan S₂ :=
  LTS.mtrInv_of_trInv sys.wellFormedSnapChan_tr S₁ xl S₂ hmtr hwf

/-- Pre-snapshot initial condition: no process has recorded yet (`snapState = none`), no `.marker`s
are in flight, and non-edge channels are empty (`WellFormedSnapChan`). -/
@[expose] def IsPreSnapshot (S_aug : SnapGlobalState P S M) : Prop :=
  (∀ p, (S_aug.proc p).snapState = none) ∧
  (∀ u v, .marker ∉ S_aug.chan u v) ∧
  sys.WellFormedSnapChan S_aug

instance instDecidableIsPreSnapshot [Fintype P] [DecidableEq M]
    [DecidableRel sys.graph.Adj] (S_aug : SnapGlobalState P S M) :
    Decidable (sys.IsPreSnapshot S_aug) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `liftState s` satisfies `IsPreSnapshot` whenever `s` has well-formed channels. -/
theorem isPreSnapshot_liftState {s : GlobalState P S M} (hwf : sys.WellFormedChan s) :
    sys.IsPreSnapshot (liftState s) :=
  ⟨fun _ => rfl,
   fun u v => marker_notMem_map_app (s.chan u v),
   fun u v huv => by simp [liftState, hwf u v huv]⟩

private lemma countP_isMarker_eq_zero_iff {M : Type*} {ws : List (WireMsg M)} :
    ws.countP WireMsg.isMarker = 0 ↔ .marker ∉ ws := by
  simp only [List.countP_eq_zero, WireMsg.isMarker_eq_true_iff]
  exact ⟨fun h hm => h _ hm rfl, fun h _ hw heq => h (heq ▸ hw)⟩

private lemma countP_isMarker_append_app {M : Type*} (ws : List (WireMsg M)) (ms : List M) :
    (ws ++ ms.map WireMsg.app).countP WireMsg.isMarker = ws.countP WireMsg.isMarker := by
  rw [List.countP_append, countP_isMarker_eq_zero_iff.mpr (marker_notMem_map_app ms), add_zero]

private lemma notMem_tail_of_head_marker_of_countP_le_one {M : Type*} {ws : List (WireMsg M)}
    (hhead : ws.head? = some .marker) (hcnt : ws.countP WireMsg.isMarker ≤ 1) :
    .marker ∉ ws.tail := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
  simp only [List.countP_cons, WireMsg.isMarker, ↓reduceIte, List.tail_cons] at hcnt ⊢
  exact countP_isMarker_eq_zero_iff.mp (by omega)

/-- Inductive invariant of the Chandy–Lamport snapshot protocol:
1. Non-edges carry empty channels and (once `v` records) `.done []` recorders.
2. Every channel holds at most one `.marker`.
3. While `u` has not recorded (`snapState = none`), `chan u v` contains no `.marker`, and if `v`
   has already recorded along edge `(u, v)`, `chanRec u` at `v` is `.recording buf`.
4. Once `u` has recorded along edge `(u, v)`, either `.marker ∈ chan u v` (and if `v` has recorded,
   `chanRec u` at `v` is `.recording buf`), or `.marker ∉ chan u v` (meaning `.marker` was already
   delivered to `v`, so `v` has recorded and `chanRec u` at `v` is `.done saved`). -/
structure SnapInv (S_aug : SnapGlobalState P S M) : Prop where
  /-- Non-edge channels stay empty and their recorders are `.done []`. -/
  nonEdge : ∀ u v, ¬ sys.graph.Adj u v →
    S_aug.chan u v = [] ∧
    ((S_aug.proc v).snapState.isSome = true → (S_aug.proc v).chanRec u = .done [])
  /-- At most one `.marker` is ever in flight on `(u, v)`. -/
  markerCount : ∀ u v, (S_aug.chan u v).countP WireMsg.isMarker ≤ 1
  /-- Unrecorded senders have emitted no `.marker`, and recorded receivers on `(u, v)` are still
  recording from `u`. -/
  unrecordedSrc : ∀ u v, (S_aug.proc u).snapState = none →
    .marker ∉ S_aug.chan u v ∧
    ((S_aug.proc v).snapState.isSome = true → sys.graph.Adj u v →
      ∃ buf, (S_aug.proc v).chanRec u = .recording buf)
  /-- Recorded senders on `(u, v)` either still have `.marker` in flight (with `v` recording if
  recorded) or have already had `.marker` delivered (with `v` recorded and `chanRec u = .done`). -/
  recordedSrc : ∀ u v, (S_aug.proc u).snapState.isSome = true → sys.graph.Adj u v →
    (.marker ∈ S_aug.chan u v ∧
      ((S_aug.proc v).snapState.isSome = true →
        ∃ buf, (S_aug.proc v).chanRec u = .recording buf)) ∨
    (.marker ∉ S_aug.chan u v ∧
      (S_aug.proc v).snapState.isSome = true ∧
      ∃ saved, (S_aug.proc v).chanRec u = .done saved)

theorem snapInv_of_isPreSnapshot {S_aug : SnapGlobalState P S M}
    (hpre : sys.IsPreSnapshot S_aug) : sys.SnapInv S_aug where
  nonEdge u v huv := ⟨hpre.2.2 u v huv, by simp [hpre.1 v]⟩
  markerCount u v := by simp [countP_isMarker_eq_zero_iff.mpr (hpre.2.1 u v)]
  unrecordedSrc u v _ := ⟨hpre.2.1 u v, by simp [hpre.1 v]⟩
  recordedSrc u _ hu := by simp [hpre.1 u] at hu

theorem enabledSnap_recvMarker_spec {S₁ : SnapGlobalState P S M} {src dest : P}
    (hinv : sys.SnapInv S₁) (hen : sys.EnabledSnap S₁ (.recvMarker src dest)) :
    sys.graph.Adj src dest ∧
    (S₁.proc src).snapState.isSome = true ∧
    ∃ t_sd, S₁.chan src dest = .marker :: t_sd ∧ .marker ∉ t_sd := by
  obtain ⟨hadj_sd, hhead_sd⟩ := hen
  obtain ⟨t_sd, ht_sd⟩ := List.head?_eq_some_iff.mp hhead_sd
  refine ⟨hadj_sd, ?_, t_sd, ht_sd, by simpa [ht_sd] using
    notMem_tail_of_head_marker_of_countP_le_one hhead_sd (hinv.markerCount src dest)⟩
  cases h : (S₁.proc src).snapState
  · exact absurd (by simp [ht_sd]) (hinv.unrecordedSrc src dest h).1
  · rfl

private def EdgeInv {S M : Type*} (adj : Prop) (su sv : Option S)
    (ch : List (WireMsg M)) (cr : ChannelRec M) : Prop :=
  (¬ adj → ch = [] ∧ (sv.isSome = true → cr = .done [])) ∧
  ch.countP WireMsg.isMarker ≤ 1 ∧
  (su = none → .marker ∉ ch ∧ (sv.isSome = true → adj → ∃ buf, cr = .recording buf)) ∧
  (su.isSome = true → adj →
    (.marker ∈ ch ∧ (sv.isSome = true → ∃ buf, cr = .recording buf)) ∨
    (.marker ∉ ch ∧ sv.isSome = true ∧ ∃ saved, cr = .done saved))

private lemma edgeInv_app {S M : Type*} {adj : Prop} {su sv : Option S}
    {ch ch' : List (WireMsg M)} {cr cr' : ChannelRec M}
    (h : EdgeInv adj su sv ch cr) (hwf : ¬ adj → ch' = [])
    (hcnt : ch'.countP WireMsg.isMarker = ch.countP WireMsg.isMarker)
    (hcr : cr' = cr ∨ ∃ m, cr' = cr.recordApp m) :
    EdgeInv adj su sv ch' cr' := by
  have hmem : .marker ∈ ch' ↔ .marker ∈ ch :=
    not_iff_not.mp (by simp only [← countP_isMarker_eq_zero_iff, hcnt])
  have hrec : ∀ b, cr = .recording b → ∃ b', cr' = .recording b' := fun b hb => by
    rcases hcr with rfl | ⟨m, rfl⟩ <;> simp [hb, ChannelRec.recordApp]
  have hdone : ∀ s, cr = .done s → cr' = .done s := fun s hs => by
    rcases hcr with rfl | ⟨m, rfl⟩ <;> simp [hs, ChannelRec.recordApp]
  exact ⟨fun ha => ⟨hwf ha, fun hsv => hdone [] ((h.1 ha).2 hsv)⟩, hcnt ▸ h.2.1,
    fun hsu => ⟨mt hmem.mp (h.2.2.1 hsu).1, fun hsv ha =>
      let ⟨b, hb⟩ := (h.2.2.1 hsu).2 hsv ha; hrec b hb⟩,
    fun hsu ha => (h.2.2.2 hsu ha).elim
      (fun ⟨hm, hr⟩ => Or.inl ⟨hmem.mpr hm, fun hsv => let ⟨b, hb⟩ := hr hsv; hrec b hb⟩)
      (fun ⟨hnm, hsv, s, hs⟩ => Or.inr ⟨mt hmem.mp hnm, hsv, s, hdone s hs⟩)⟩

private lemma edgeInv_recordDest {S M : Type*} {adj : Prop} [Decidable adj]
    {su : Option S} {ch : List (WireMsg M)} {cr : ChannelRec M}
    (h : EdgeInv adj su none ch cr) (s : S) :
    EdgeInv adj su (some s) ch (if adj then .recording [] else .done []) :=
  ⟨fun ha => ⟨(h.1 ha).1, by simp [ha]⟩, h.2.1,
   fun hsu => ⟨(h.2.2.1 hsu).1, fun _ ha => ⟨[], by simp [ha]⟩⟩, fun hsu ha =>
    (h.2.2.2 hsu ha).elim (fun ⟨hm, _⟩ => Or.inl ⟨hm, fun _ => ⟨[], by simp [ha]⟩⟩) (by simp)⟩

private lemma edgeInv_recordSrc {S M : Type*} {adj : Prop} [Decidable adj]
    {sv : Option S} {ch : List (WireMsg M)} {cr : ChannelRec M}
    (h : EdgeInv adj none sv ch cr) (s : S) :
    EdgeInv adj (some s) sv (if adj then ch ++ [.marker] else ch) cr :=
  ⟨fun ha => by simpa [ha] using h.1 ha, by
     split_ifs
     · simp [List.countP_append, countP_isMarker_eq_zero_iff.mpr (h.2.2.1 rfl).1, WireMsg.isMarker]
     · exact h.2.1,
   by simp, fun _ ha => Or.inl ⟨by simp [ha], fun hsv => (h.2.2.1 rfl).2 hsv ha⟩⟩

private lemma edgeInv_deliverMarker {S M : Type*} {adj : Prop} {su : Option S}
    {t : List (WireMsg M)} (hadj : adj) (hsu : su.isSome = true) (hnotm : .marker ∉ t)
    (s : S) (saved : List M) :
    EdgeInv adj su (some s) t (.done saved) :=
  ⟨fun ha => absurd hadj ha, by simp [countP_isMarker_eq_zero_iff.mpr hnotm],
   fun h => by simp [h] at hsu, fun _ _ => Or.inr ⟨hnotm, rfl, saved, rfl⟩⟩

private lemma edgeInv_of {S_aug : SnapGlobalState P S M} (hinv : sys.SnapInv S_aug) (u v : P) :
    EdgeInv (sys.graph.Adj u v) (S_aug.proc u).snapState (S_aug.proc v).snapState
      (S_aug.chan u v) ((S_aug.proc v).chanRec u) :=
  ⟨hinv.nonEdge u v, hinv.markerCount u v, hinv.unrecordedSrc u v, hinv.recordedSrc u v⟩

private lemma edgeInv_record [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {p u v : P} (hinv : sys.SnapInv S₁)
    (hp : (S₁.proc p).snapState = none) :
    EdgeInv (sys.graph.Adj u v)
      (if u = p then some (S₁.proc p).appState else (S₁.proc u).snapState)
      (if v = p then some (S₁.proc p).appState else (S₁.proc v).snapState)
      (if u = p ∧ sys.graph.Adj p v then S₁.chan u v ++ [.marker] else S₁.chan u v)
      (if v = p then (if sys.graph.Adj u p then .recording [] else .done [])
       else (S₁.proc v).chanRec u) := by
  rcases eq_or_ne u p with rfl | hup
  · rcases eq_or_ne v u with rfl | hvu
    · simpa using edgeInv_recordSrc
        (edgeInv_recordDest (hp ▸ sys.edgeInv_of hinv v v) (S₁.proc v).appState)
        (S₁.proc v).appState
    · simpa [hvu] using edgeInv_recordSrc (hp ▸ sys.edgeInv_of hinv u v) (S₁.proc u).appState
  · rcases eq_or_ne v p with rfl | hvp
    · simpa [hup] using edgeInv_recordDest (hp ▸ sys.edgeInv_of hinv u v) (S₁.proc v).appState
    · simpa [hup, hvp] using sys.edgeInv_of hinv u v

private lemma snapInv_of_edgeInv {S_aug : SnapGlobalState P S M}
    (h : ∀ u v, EdgeInv (sys.graph.Adj u v) (S_aug.proc u).snapState (S_aug.proc v).snapState
      (S_aug.chan u v) ((S_aug.proc v).chanRec u)) :
    sys.SnapInv S_aug :=
  ⟨(h · · |>.1), (h · · |>.2.1), (h · · |>.2.2.1), (h · · |>.2.2.2)⟩

private lemma snapInv_tr_app [DecidableEq P]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.app e))
    (hwf₂ : sys.WellFormedSnapChan (S₁.applyApp e)) :
    sys.SnapInv (S₁.applyApp e) :=
  sys.snapInv_of_edgeInv fun u v => by
    rw [applyApp_snapState, applyApp_snapState]
    refine edgeInv_app (sys.edgeInv_of hinv u v) (hwf₂ u v) ?_ ?_
    · rw [applyApp_chan,
        show (if u = e.actor then (outgoingTo e.sent v).map WireMsg.app else []) =
          (if u = e.actor then outgoingTo e.sent v else []).map WireMsg.app by split_ifs <;> rfl,
        countP_isMarker_append_app]
      cases e with
      | internal => simp [Event.popsFrom]
      | recv _ _ _ _ _ =>
        split_ifs with hp
        · rcases hp with ⟨rfl, rfl⟩
          obtain ⟨_, ht⟩ := List.head?_eq_some_iff.mp hen.2.1
          simp [ht, WireMsg.isMarker]
        · rfl
    · cases e with
      | internal p _ _ => exact .inl (by by_cases h : v = p <;> simp [SnapGlobalState.applyApp, h])
      | recv src dest msg _ _ =>
        by_cases hv : v = dest <;> by_cases hs : (S₁.proc dest).snapState.isSome = true <;>
          by_cases hu : u = src
        · exact Or.inr ⟨msg, by simp [SnapGlobalState.applyApp, hv, hs, hu]⟩
        all_goals exact Or.inl (by simp_all [SnapGlobalState.applyApp])

/-- `SnapInv` is preserved by every single transition of `sys.snapLts`. -/
theorem snapInv_tr [DecidableEq P] [DecidableRel sys.graph.Adj] :
    sys.snapLts.TrInv sys.SnapInv := by
  rintro S₁ a _ ⟨hen, rfl⟩ hinv
  cases a with
  | stutter => exact hinv
  | app e =>
    exact sys.snapInv_tr_app hinv hen <|
      sys.wellFormedSnapChan_tr S₁ (.app e) _ ⟨hen, rfl⟩ fun u v huv => (hinv.nonEdge u v huv).1
  | initiateSnapshot p =>
    exact sys.snapInv_of_edgeInv fun u v => by
      simpa [stepSnap, applyInitiate, apply_ite SnapProcState.snapState,
        apply_ite (fun x : SnapProcState _ _ _ => x.chanRec u)] using
        sys.edgeInv_record (u := u) (v := v) hinv hen
  | recvMarker src dest =>
    obtain ⟨hadj, hsrc, t, ht, hnotm⟩ := sys.enabledSnap_recvMarker_spec hinv hen
    refine sys.snapInv_of_edgeInv fun u v => ?_
    cases hdest : (S₁.proc dest).snapState with
    | none =>
      have hne : src ≠ dest := fun h => by simp_all
      by_cases hsd : u = src ∧ v = dest
      · rcases hsd with ⟨rfl, rfl⟩
        simpa [stepSnap, applyRecvMarker, hdest, hne, ht] using
          edgeInv_deliverMarker hadj hsrc hnotm (S₁.proc v).appState []
      · have hcr : (if v = dest then (if u = src ∨ ¬ sys.graph.Adj u dest then .done []
            else .recording []) else (S₁.proc v).chanRec u) =
            if v = dest then (if sys.graph.Adj u dest then .recording [] else .done [])
            else (S₁.proc v).chanRec u := by split_ifs <;> grind
        simpa [stepSnap, applyRecvMarker, hdest, hsd, hne.symm, apply_ite SnapProcState.snapState,
          apply_ite (fun x : SnapProcState _ _ _ => x.chanRec u), hcr] using
          sys.edgeInv_record (u := u) (v := v) hinv hdest
    | some s_d =>
      have hsp (r) : ((sys.applyRecvMarker S₁ src dest).proc r).snapState =
          (S₁.proc r).snapState := by
        by_cases hr : r = dest <;> simp_all [applyRecvMarker]
      rw [stepSnap, hsp u, hsp v]
      by_cases hsd : u = src ∧ v = dest
      · rcases hsd with ⟨rfl, rfl⟩
        simpa [applyRecvMarker, hdest, ht] using
          edgeInv_deliverMarker hadj hsrc hnotm s_d ((S₁.proc v).chanRec u).msgs
      · rw [show ((sys.applyRecvMarker S₁ src dest).proc v).chanRec u = (S₁.proc v).chanRec u by
          simp only [applyRecvMarker, hdest, apply_ite (fun x : SnapProcState _ _ _ => x.chanRec u)]
          split_ifs <;> grind]
        simpa [applyRecvMarker, hdest, hsd] using sys.edgeInv_of hinv u v

/-- `SnapInv` holds at the end of every finite execution starting from an `IsPreSnapshot` state. -/
theorem snapInv_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_aug : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init) (hmtr : sys.snapLts.MTr S_init xl S_aug) :
    sys.SnapInv S_aug :=
  LTS.mtrInv_of_trInv sys.snapInv_tr S_init xl S_aug hmtr (sys.snapInv_of_isPreSnapshot hpre)

/-- **Single-marker bound:** along any execution from a pre-snapshot state, every channel holds at
most one `.marker`. -/
theorem count_marker_le_one [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_aug : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init) (hmtr : sys.snapLts.MTr S_init xl S_aug) (u v : P) :
    (S_aug.chan u v).countP WireMsg.isMarker ≤ 1 :=
  (sys.snapInv_mTr hpre hmtr).markerCount u v

/-- **No markers remain upon completion:** once every process has recorded (`snapState.isSome`) and
every channel recorder has reached `.done`, zero `.marker`s remain in flight on any channel. -/
theorem isSnapshotComplete_no_markers {S_aug : SnapGlobalState P S M}
    (hinv : sys.SnapInv S_aug) (hcomp : IsSnapshotComplete S_aug) (u v : P) :
    .marker ∉ S_aug.chan u v := by
  by_cases hadj : sys.graph.Adj u v
  · rcases hinv.recordedSrc u v (hcomp.1 u) hadj with ⟨_, hrec⟩ | ⟨hnotm, _, _⟩
    · obtain ⟨buf, hbuf⟩ := hrec (hcomp.1 v)
      simpa [hbuf, ChannelRec.isDone] using hcomp.2 u v
    · exact hnotm
  · simp [(hinv.nonEdge u v hadj).1]

/-- Under `SnapInv S_aug`, any underlying `recv` transition enabled in `project S_aug` can execute
in `sys.snapLts` in at most two steps (optionally delivering a single leading `.marker` on
`(src, dest)` first, then delivering `.app msg`) without waiting on any other channel or process. -/
theorem snapMTr_appRecv_of_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_aug : SnapGlobalState P S M} (hinv : sys.SnapInv S_aug)
    {src dest : P} {msg : M} {st' : S} {sent : List (P × M)} {s' : GlobalState P S M}
    (htr : sys.lts.Tr (project S_aug) (.recv src dest msg st' sent) s') :
    ∃ xl S_aug',
      xl.length ≤ 2 ∧
      eraseTrace xl = [.recv src dest msg st' sent] ∧
      sys.snapLts.MTr S_aug xl S_aug' ∧
      project S_aug' = s' := by
  obtain ⟨⟨hadj, hhead, hrecv, hsent⟩, rfl⟩ := htr
  rcases hch : S_aug.chan src dest with _ | ⟨m' | _, ws⟩
  · simp [project, hch] at hhead
  · obtain rfl : m' = msg := by simpa [project, hch] using hhead
    have htr_app : sys.snapLts.Tr S_aug (.app (.recv src dest m' st' sent)) _ :=
      ⟨⟨hadj, by simp [hch], hrecv, hsent⟩, rfl⟩
    exact ⟨_, _, by simp, rfl, .single _ htr_app, (sys.snapTr_project htr_app).2⟩
  · rcases ws with _ | ⟨m' | _, ws₂⟩
    · simp [project, hch] at hhead
    · obtain rfl : m' = msg := by simpa [project, hch] using hhead
      have htr_mk : sys.snapLts.Tr S_aug (.recvMarker src dest) _ := ⟨⟨hadj, by simp [hch]⟩, rfl⟩
      have hproj_mk : project (sys.applyRecvMarker S_aug src dest) = project S_aug :=
        sys.snapTr_project htr_mk
      have htr_app : sys.snapLts.Tr (sys.applyRecvMarker S_aug src dest)
          (.app (.recv src dest m' st' sent)) _ :=
        ⟨⟨hadj, by
            simp only [applyRecvMarker]
            split <;> simp only [and_self, ↓reduceIte, hch, List.tail_cons] <;> (try split_ifs) <;>
              rfl,
          show sys.recv src dest
            ((project (sys.applyRecvMarker S_aug src dest)).proc dest) m' st' sent from
              congrArg (·.proc dest) hproj_mk.symm ▸ hrecv, hsent⟩, rfl⟩
      exact ⟨_, _, by simp, rfl, .stepL htr_mk (.single _ htr_app),
        by simpa [hproj_mk] using (sys.snapTr_project htr_app).2⟩
    · exact absurd (by simp [hch]) (notMem_tail_of_head_marker_of_countP_le_one
        (by simp [hch]) (hinv.markerCount src dest))

end System

end Cslib.Distributed.ChandyLamport
