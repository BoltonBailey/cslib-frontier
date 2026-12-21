/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ChandyLamport.Snapshot

/-!
# Chandy–Lamport Consistent-Cut Permutation and Stable-Property Detection

This module proves the FIFO cut invariant, explicit causal permutation theorem, consistent-cut
reachability theorem, and stable-property detection corollary of the Chandy–Lamport global
snapshot algorithm ([ChandyLamport1985], §4 Theorem 1 and §5, pp. 72–75):

1. **FIFO cut invariant (`project_chan_eq_preInFlight_append_postInFlight`,
   `preRecv_pops_preInFlight`, `postRecv_records_iff_preInFlight`):** At every reachable augmented
   state, each channel `(u, v)` splits into `preInFlight` (application messages sent before `u`
   recorded) followed by `postInFlight` (application messages sent after `u` recorded).
2. **Causal permutation & consistent-cut reachability (`chandyLamport_perm_mTr`,
   `chandyLamport_consistent_cut`):** For any finite execution `S_init →*[xl] S_final` from a
   pre-snapshot state `S_init` to a snapshot-complete state `S_final`, splitting `eraseTrace xl`
   into `tracePreEvents S_init xl` followed by `tracePostEvents S_init xl` yields a valid
   permutation in `sys.lts` passing through `extractSnapshot S_final`.
3. **Stable-property detection (`stablePred_transfer`):** For every `IsStablePred sys Φ`,
   `(Φ (extractSnapshot S_final) → Φ (project S_final))` and
   `(¬ Φ (extractSnapshot S_final) → ¬ Φ (project S_init))`.

## Main definitions

* `Cslib.Distributed.ChandyLamport.preInFlight`, `Cslib.Distributed.ChandyLamport.postInFlight`:
  in-flight pre-snapshot and post-snapshot application message queues on channel `(u, v)`.
* `Cslib.Distributed.ChandyLamport.System.tracePreEvents`,
  `Cslib.Distributed.ChandyLamport.System.tracePostEvents`: exact subsequences of pre-snapshot and
  post-snapshot application events along an augmented trace.

## Main results

* `Cslib.Distributed.ChandyLamport.project_chan_eq_preInFlight_append_postInFlight`: exact FIFO
  partition of every channel into `preInFlight ++ postInFlight`.
* `Cslib.Distributed.ChandyLamport.System.preRecv_pops_preInFlight`: zero post-snapshot sends are
  ever received pre-snapshot.
* `Cslib.Distributed.ChandyLamport.System.postRecv_records_iff_preInFlight`: `chanRec` records the
  exact pre-snapshot messages received post-snapshot.
* `Cslib.Distributed.ChandyLamport.System.chandyLamport_perm_mTr`: explicit causal permutation of
  `eraseTrace xl` into `tracePreEvents ++ tracePostEvents` passing through
  `extractSnapshot S_final`.
* `Cslib.Distributed.ChandyLamport.System.chandyLamport_consistent_cut`: `extractSnapshot S_final`
  is reachable from `project S_init` and can reach `project S_final` in `sys.lts`.
* `Cslib.Distributed.ChandyLamport.System.stablePred_transfer`: forward/backward transfer of any
  stable global predicate `Φ` via `extractSnapshot S_final`.

## References

* [K. M. Chandy, L. Lamport, *Distributed Snapshots: Determining Global States of Distributed
  Systems*][ChandyLamport1985]
-/

public section

namespace Cslib.Distributed.ChandyLamport

open Cslib

/-! ### Part 1: FIFO channel cut partition (`preInFlight` and `postInFlight`) -/

/-- In-flight application messages on channel `(u, v)` sent *before* `u` recorded its snapshot. -/
@[expose] def preInFlight {P S M : Type*} (S_aug : SnapGlobalState P S M) (u v : P) : List M :=
  if (S_aug.chan u v).any WireMsg.isMarker then
    takeBeforeMarker (S_aug.chan u v)
  else if (S_aug.proc u).snapState.isNone then
    unmarker (S_aug.chan u v)
  else
    []

/-- In-flight application messages on channel `(u, v)` sent *after* `u` recorded its snapshot. -/
@[expose] def postInFlight {P S M : Type*} (S_aug : SnapGlobalState P S M) (u v : P) : List M :=
  if (S_aug.chan u v).any WireMsg.isMarker then
    dropAfterMarker (S_aug.chan u v)
  else if (S_aug.proc u).snapState.isNone then
    []
  else
    unmarker (S_aug.chan u v)

/-- Every channel's underlying queue `(project S_aug).chan u v` decomposes into `preInFlight`
followed by `postInFlight`. -/
theorem project_chan_eq_preInFlight_append_postInFlight {P S M : Type*}
    (S_aug : SnapGlobalState P S M) (u v : P) :
    (project S_aug).chan u v = preInFlight S_aug u v ++ postInFlight S_aug u v := by
  simp only [project, preInFlight, postInFlight]
  split_ifs <;> simp [unmarker_eq_takeBeforeMarker_append_dropAfterMarker]

/-! ### Private cut-state helpers for the permutation proof -/

private lemma any_isMarker_eq_true {M : Type*} {ws : List (WireMsg M)} (h : .marker ∈ ws) :
    ws.any WireMsg.isMarker = true :=
  List.any_eq_true.mpr ⟨.marker, h, rfl⟩

private lemma any_isMarker_eq_false {M : Type*} {ws : List (WireMsg M)} (h : .marker ∉ ws) :
    ws.any WireMsg.isMarker = false :=
  List.any_eq_false.mpr fun | .app _, _ => Bool.false_ne_true | .marker, hw => absurd hw h

private def wirePre {S M : Type*} (o : Option S) (ws : List (WireMsg M)) : List M :=
  if ws.any WireMsg.isMarker then takeBeforeMarker ws else if o.isNone then unmarker ws else []

private lemma wirePre_pop_marker {S M : Type*} {o : Option S} {ws : List (WireMsg M)}
    (ho : o.isSome = true) (h : .marker ∉ ws) :
    wirePre o ws = wirePre o (.marker :: ws) := by
  cases o <;> simp_all [wirePre, any_isMarker_eq_false h, takeBeforeMarker]

private lemma wirePre_pop_app {S M : Type*} (o : Option S) (msg : M) (ws : List (WireMsg M)) :
    wirePre o ws = (wirePre o (.app msg :: ws)).tail := by
  cases h : ws.any WireMsg.isMarker <;> cases o <;>
    simp [wirePre, h, WireMsg.isMarker, takeBeforeMarker]

private lemma wirePre_append_app {S M : Type*} {o : Option S} {ws : List (WireMsg M)}
    (ho : o = none → .marker ∉ ws) (ms : List M) :
    wirePre o (ws ++ ms.map WireMsg.app) = wirePre o ws ++ if o.isNone then ms else [] := by
  have hany : (ws ++ ms.map WireMsg.app).any WireMsg.isMarker = ws.any WireMsg.isMarker := by
    rw [List.any_append, any_isMarker_eq_false (marker_notMem_map_app ms), Bool.or_false]
  cases hmk : ws.any WireMsg.isMarker
  · cases o <;> simp [wirePre, hany, hmk]
  · have hmem : .marker ∈ ws := by simpa [List.any_eq_true] using hmk
    cases o
    · exact absurd hmem (ho rfl)
    · simp [wirePre, hany, hmk, takeBeforeMarker_append_app_of_mem hmem]

/-- The intermediate underlying `GlobalState` on the consistent cut reached after executing all
pre-snapshot events along an augmented execution ending at `S_aug`. -/
private def cutState {P S M : Type*} (S_aug : SnapGlobalState P S M) : GlobalState P S M where
  proc p := (S_aug.proc p).snapState.getD (S_aug.proc p).appState
  chan u v :=
    (if (S_aug.proc v).snapState.isSome then ((S_aug.proc v).chanRec u).msgs else []) ++
      wirePre (S_aug.proc u).snapState (S_aug.chan u v)

namespace System

variable {P S M : Type*} (sys : System P S M)

/-- **Zero post-snapshot sends received pre-snapshot:** when an unrecorded process `dest`
(`snapState = none`) receives `msg` from `src`, `msg` comes from the head of
`preInFlight S₁ src dest` (which is non-empty). -/
theorem preRecv_pops_preInFlight [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {src dest : P} {msg : M} {st' : S} {sent : List (P × M)}
    (hinv : sys.SnapInv S₁)
    (htr : sys.snapLts.Tr S₁ (.app (.recv src dest msg st' sent)) S₂)
    (hpre_dest : (S₁.proc dest).snapState = none) :
    ∃ tail, preInFlight S₁ src dest = msg :: tail := by
  obtain ⟨⟨hadj, hhead, _, _⟩, _⟩ := htr
  obtain ⟨ws, hch⟩ := List.head?_eq_some_iff.mp hhead
  rw [preInFlight]
  cases hmk : (S₁.chan src dest).any WireMsg.isMarker
  · cases hsrc : (S₁.proc src).snapState with
    | none => exact ⟨unmarker ws, by simp [hch]⟩
    | some _ =>
      have hnotm : .marker ∉ S₁.chan src dest := fun hm => by simp [any_isMarker_eq_true hm] at hmk
      simpa [hnotm, hpre_dest] using hinv.recordedSrc src dest (by simp [hsrc]) hadj
  · exact ⟨takeBeforeMarker ws, by simp [hch, takeBeforeMarker]⟩

/-- **`chanRec` captures the exact pre-snapshot sends received post-snapshot:** when an
already-recorded process `dest` (`snapState.isSome`) receives `msg` from `src`:
* if `preInFlight S₁ src dest` is non-empty, `msg` is its head and `chanRec src` appends `msg`;
* if `preInFlight S₁ src dest = []`, `msg` is the head of `postInFlight S₁ src dest` and
  `chanRec src` is already `.done` and unchanged. -/
theorem postRecv_records_iff_preInFlight [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {src dest : P} {msg : M} {st' : S} {sent : List (P × M)}
    (hinv : sys.SnapInv S₁)
    (htr : sys.snapLts.Tr S₁ (.app (.recv src dest msg st' sent)) S₂)
    (hpost_dest : (S₁.proc dest).snapState.isSome = true) :
    (preInFlight S₁ src dest ≠ [] ∧
      (preInFlight S₁ src dest).head? = some msg ∧
      ((S₂.proc dest).chanRec src).msgs = ((S₁.proc dest).chanRec src).msgs ++ [msg]) ∨
    (preInFlight S₁ src dest = [] ∧
      (postInFlight S₁ src dest).head? = some msg ∧
      ((S₂.proc dest).chanRec src).msgs = ((S₁.proc dest).chanRec src).msgs) := by
  obtain ⟨⟨hadj, hhead, _, _⟩, rfl⟩ := htr
  obtain ⟨ws, hch⟩ := List.head?_eq_some_iff.mp hhead
  simp only [stepSnap, SnapGlobalState.applyApp, hpost_dest, ↓reduceIte]
  cases hsrc : (S₁.proc src).snapState with
  | none =>
    obtain ⟨hnotm, hrec⟩ := hinv.unrecordedSrc src dest hsrc
    obtain ⟨buf, hbuf⟩ := hrec hpost_dest hadj
    exact Or.inl (by simp [preInFlight, hch, any_isMarker_eq_false (hch ▸ hnotm), hsrc, hbuf,
      ChannelRec.recordApp, ChannelRec.msgs])
  | some _ =>
    rcases hinv.recordedSrc src dest (by simp [hsrc]) hadj with
      ⟨hmem, hrec⟩ | ⟨hnotm, _, _, hsv⟩
    · obtain ⟨buf, hbuf⟩ := hrec hpost_dest
      exact Or.inl (by simp [preInFlight, hch, any_isMarker_eq_true (hch ▸ hmem), takeBeforeMarker,
        hbuf, ChannelRec.recordApp, ChannelRec.msgs])
    · exact Or.inr (by simp [preInFlight, postInFlight, hch, any_isMarker_eq_false (hch ▸ hnotm),
        hsrc, hsv, ChannelRec.recordApp, ChannelRec.msgs])

/-! ### Part 2: Ghost cut executions & causal permutation (`chandyLamport_consistent_cut`) -/

/-- Subsequence of `Pre`-snapshot application events along augmented trace `xl` from `S_aug`
(events whose actor had `snapState = none` when the event fired). -/
@[expose] def tracePreEvents [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → List (Event P S M)
  | [] => []
  | a :: xl =>
    let rest := tracePreEvents (sys.stepSnap S_aug a) xl
    match a with
    | .app e => if (S_aug.proc e.actor).snapState.isNone then e :: rest else rest
    | _ => rest

/-- Subsequence of `Post`-snapshot application events along augmented trace `xl` from `S_aug`
(events whose actor had `snapState.isSome` when the event fired). -/
@[expose] def tracePostEvents [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S_aug : SnapGlobalState P S M) : List (SnapEvent P S M) → List (Event P S M)
  | [] => []
  | a :: xl =>
    let rest := tracePostEvents (sys.stepSnap S_aug a) xl
    match a with
    | .app e => if (S_aug.proc e.actor).snapState.isSome then e :: rest else rest
    | _ => rest

/-! #### Direct evolution of `cutState` and FIFO causal commutation -/

private lemma wirePre_emit_marker [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {p u v : P} (hinv : sys.SnapInv S₁)
    (hp : (S₁.proc p).snapState = none) :
    wirePre (if u = p then some (S₁.proc p).appState else (S₁.proc u).snapState)
      (if u = p ∧ sys.graph.Adj p v then S₁.chan u v ++ [.marker] else S₁.chan u v) =
      wirePre (S₁.proc u).snapState (S₁.chan u v) := by
  rcases eq_or_ne u p with rfl | hu
  · by_cases hadj : sys.graph.Adj u v
    · have hnotm := (hinv.unrecordedSrc u v hp).1
      simp [wirePre, hadj, hp, any_isMarker_eq_false hnotm,
        takeBeforeMarker_append_marker_of_notMem hnotm]
    · simp [wirePre, hadj, (hinv.nonEdge u v hadj).1]
  · simp [hu]

private lemma applyApp_preInFlight [DecidableEq P] {S₁ : SnapGlobalState P S M} {e : Event P S M}
    (hinv : sys.SnapInv S₁) (hen : sys.EnabledSnap S₁ (.app e)) (u v : P) :
    wirePre (S₁.proc u).snapState ((S₁.applyApp e).chan u v) =
      (if e.popsFrom u v then (wirePre (S₁.proc u).snapState (S₁.chan u v)).tail
       else wirePre (S₁.proc u).snapState (S₁.chan u v)) ++
        if (S₁.proc u).snapState.isNone ∧ u = e.actor then outgoingTo e.sent v else [] := by
  rw [applyApp_chan,
    show (if u = e.actor then (outgoingTo e.sent v).map WireMsg.app else []) =
      (if u = e.actor then outgoingTo e.sent v else []).map WireMsg.app by split_ifs <;> rfl,
    wirePre_append_app fun h => by
      have h₁ := (hinv.unrecordedSrc u v h).1
      split_ifs <;> simp [h₁, mt List.mem_of_mem_tail h₁]]
  congr 1
  · cases e with
    | internal => simp [Event.popsFrom]
    | recv _ _ msg _ _ =>
      split_ifs with hp
      · rcases hp with ⟨rfl, rfl⟩
        obtain ⟨ws, hws⟩ := List.head?_eq_some_iff.mp hen.2.1
        simpa [hws] using wirePre_pop_app (S₁.proc u).snapState msg ws
      · rfl
  · cases (S₁.proc u).snapState <;> by_cases hu : u = e.actor <;> simp [hu]

private lemma snapState_isSome_tr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ S₂ : SnapGlobalState P S M} {a : SnapEvent P S M} {p : P}
    (htr : sys.snapLts.Tr S₁ a S₂) (hs : (S₁.proc p).snapState.isSome = true) :
    (S₂.proc p).snapState.isSome = true := by
  obtain ⟨_, rfl⟩ := htr
  cases a with
  | stutter => exact hs
  | app e => exact (applyApp_snapState S₁ e p).symm ▸ hs
  | initiateSnapshot q => by_cases hpq : p = q <;> simp_all [stepSnap, applyInitiate]
  | recvMarker _ dest =>
    cases h : (S₁.proc dest).snapState <;> by_cases hpd : p = dest <;>
      simp_all [stepSnap, applyRecvMarker]

private lemma cutState_step_unchanged [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S₁ : SnapGlobalState P S M} {a : SnapEvent P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ a)
    (hnonpre : ∀ e, a = .app e → (S₁.proc e.actor).snapState.isSome = true) :
    cutState (sys.stepSnap S₁ a) = cutState S₁ := by
  cases a with
  | stutter => rfl
  | initiateSnapshot p =>
    apply GlobalState.ext <;> [funext r; funext u v]
    · by_cases hr : r = p <;> simp_all [cutState, stepSnap, applyInitiate, EnabledSnap]
    · simp only [cutState, stepSnap, applyInitiate]
      congr 1
      · by_cases hv : v = p <;> by_cases hadj : sys.graph.Adj u v <;>
          simp_all [EnabledSnap, ChannelRec.msgs]
      · simpa [apply_ite SnapProcState.snapState] using
          sys.wirePre_emit_marker (u := u) (v := v) hinv hen
  | recvMarker src dest =>
    obtain ⟨_, hsrc_some, t_sd, ht_sd, hnotm_tail⟩ := sys.enabledSnap_recvMarker_spec hinv hen
    apply GlobalState.ext <;> [funext r; funext u v]
    · cases h : (S₁.proc dest).snapState <;> by_cases hr : r = dest <;>
        simp_all [cutState, stepSnap, applyRecvMarker]
    · simp only [cutState, stepSnap]
      congr 1
      · cases hdest : (S₁.proc dest).snapState <;> by_cases hv : v = dest <;>
          by_cases hu : u = src <;> by_cases hadj : sys.graph.Adj u v <;>
          simp_all [applyRecvMarker, ChannelRec.msgs]
      · by_cases hsd : u = src ∧ v = dest
        · rcases hsd with ⟨rfl, rfl⟩
          have h : (sys.applyRecvMarker S₁ u v).chan u v = t_sd ∧
              ((sys.applyRecvMarker S₁ u v).proc u).snapState = (S₁.proc u).snapState := by
            cases h : (S₁.proc v).snapState <;> by_cases hu : u = v <;> simp_all [applyRecvMarker]
          simpa [h.1, h.2, ht_sd] using wirePre_pop_marker hsrc_some hnotm_tail
        · cases hdest : (S₁.proc dest).snapState
          · simpa [applyRecvMarker, hdest, hsd, apply_ite SnapProcState.snapState] using
              sys.wirePre_emit_marker (u := u) (v := v) hinv hdest
          · simp only [applyRecvMarker, hdest, hsd, ↓reduceIte]
            by_cases hud : u = dest <;> simp [hud, hdest]
  | app e =>
    have hact := hnonpre e rfl
    apply GlobalState.ext <;> [funext r; funext u v]
    · obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp hact
      cases e <;> simp only [cutState, stepSnap, SnapGlobalState.applyApp, Event.actor] at hs ⊢ <;>
        split_ifs <;> simp_all
    · have hno : ¬ ((S₁.proc u).snapState.isNone = true ∧ u = e.actor) :=
        fun ⟨h, hu⟩ => by cases h' : (S₁.proc u).snapState <;> simp_all
      simp only [cutState, stepSnap, applyApp_snapState, sys.applyApp_preInFlight hinv hen,
        hno, ↓reduceIte, List.append_nil]
      cases e with
      | internal p _ _ => by_cases h : v = p <;> simp [SnapGlobalState.applyApp, Event.popsFrom, h]
      | recv src dest msg _ _ =>
        simp only [Event.actor] at hact
        by_cases hsd : u = src ∧ v = dest
        · rcases hsd with ⟨rfl, rfl⟩
          rcases sys.postRecv_records_iff_preInFlight hinv ⟨hen, rfl⟩ hact with
            ⟨_, hhead, hmsgs⟩ | ⟨hnil, _, hmsgs⟩
          · obtain ⟨w, ht⟩ := List.head?_eq_some_iff.mp hhead
            simpa [Event.popsFrom, hact, stepSnap, show wirePre _ _ = msg :: w from ht,
              List.append_assoc] using congrArg (· ++ w) hmsgs
          · simpa [Event.popsFrom, hact, stepSnap, show wirePre _ _ = [] from hnil] using hmsgs
        · simp only [Event.popsFrom, hsd, ↓reduceIte]
          by_cases hv : v = dest
          · simp [SnapGlobalState.applyApp, hv, hact, show u ≠ src from fun hu => hsd ⟨hu, hv⟩]
          · simp [SnapGlobalState.applyApp, hv]

open scoped Classical in
private lemma cutState_step_app_pre [DecidableEq P]
    {S₁ : SnapGlobalState P S M} {e : Event P S M} (hinv : sys.SnapInv S₁)
    (hen : sys.EnabledSnap S₁ (.app e)) (hact : (S₁.proc e.actor).snapState = none) :
    sys.lts.Tr (cutState S₁) e (cutState (S₁.applyApp e)) := by
  refine ⟨?_, GlobalState.ext (funext fun r => ?_) (funext fun u => funext fun v => ?_)⟩
  · cases e <;> simp only [Event.actor] at hact
    · simpa [Enabled, EnabledSnap, cutState, hact] using hen
    · obtain ⟨t, hpre⟩ := sys.preRecv_pops_preInFlight hinv ⟨hen, rfl⟩ hact
      exact ⟨hen.1, by simp [cutState, hact, show wirePre _ _ = _ :: t from hpre],
        by simpa [cutState, hact] using hen.2.2.1, hen.2.2.2⟩
  · cases e <;> simp only [cutState, GlobalState.applyEvent_proc, SnapGlobalState.applyApp,
      Event.actor, Event.nextState] at hact ⊢ <;> split_ifs <;> simp_all
  · have hv : e.popsFrom u v → (S₁.proc v).snapState = none := (e.popsFrom_dest · ▸ hact)
    simp only [cutState, GlobalState.applyEvent_chan, applyApp_snapState,
      sys.applyApp_preInFlight hinv hen]
    by_cases hp : e.popsFrom u v <;> by_cases hu : u = e.actor <;> cases e <;>
      simp only [SnapGlobalState.applyApp, Event.actor] at hact hu ⊢ <;>
      split_ifs <;> simp_all [List.append_assoc]

private lemma mTr_comm_right_of_ne [DecidableEq P] {s₀ s₁ s₂ : GlobalState P S M}
    {es : List (Event P S M)} {e : Event P S M}
    (hmtr : sys.lts.MTr s₀ es s₁) (htr : sys.lts.Tr s₁ e s₂)
    (hne : ∀ e' ∈ es, e'.actor ≠ e.actor)
    (hchan : ∀ u, e.popsFrom u e.actor → s₀.chan u e.actor ≠ []) :
    ∃ s₀', sys.lts.Tr s₀ e s₀' ∧ sys.lts.MTr s₀' es s₂ := by
  induction hmtr with
  | refl => exact ⟨s₂, htr, .refl⟩
  | @stepL s_a e' s_b rest _ htr' _ ih =>
    have hne' : e'.actor ≠ e.actor := hne e' List.mem_cons_self
    have hchan_b : ∀ u, e.popsFrom u e.actor → s_b.chan u e.actor ≠ [] := fun u hp => by
      have hnp : ¬ e'.popsFrom u e.actor := fun h => hne' (e'.popsFrom_dest h).symm
      rw [htr'.2, GlobalState.applyEvent_chan, ite_eq_right hnp]
      exact List.append_ne_nil_of_left_ne_nil (hchan u hp) _
    obtain ⟨s_b', htr_e, hmtr'⟩ := ih htr (fun x hx => hne x (List.mem_cons_of_mem e' hx)) hchan_b
    obtain ⟨s_a', htr_e₀, htr_e'⟩ := sys.tr_comm_of_ne htr' htr_e hne' (hchan e'.actor)
    exact ⟨s_a', htr_e₀, .stepL htr_e' hmtr'⟩

private lemma traceEvents_append [DecidableEq P] [DecidableRel sys.graph.Adj]
    (S₀ : SnapGlobalState P S M) (xl : List (SnapEvent P S M)) (a : SnapEvent P S M) :
    sys.tracePreEvents S₀ (xl ++ [a]) =
      sys.tracePreEvents S₀ xl ++ sys.tracePreEvents (sys.runSnapEvents S₀ xl) [a] ∧
    sys.tracePostEvents S₀ (xl ++ [a]) =
      sys.tracePostEvents S₀ xl ++ sys.tracePostEvents (sys.runSnapEvents S₀ xl) [a] := by
  induction xl generalizing S₀ with
  | nil => exact ⟨rfl, rfl⟩
  | cons b xl ih =>
    obtain ⟨h₁, h₂⟩ := ih (sys.stepSnap S₀ b)
    cases b <;> simp only [List.cons_append, tracePreEvents, tracePostEvents, runSnapEvents,
      h₁, h₂] <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

private lemma eraseTrace_singleton (a : SnapEvent P S M) :
    eraseTrace [a] = a.toAppEvent.toList := by
  cases a <;> rfl

private lemma snapMTr_cutState [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_end : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre₀ : sys.IsPreSnapshot S_init) (hmtr : sys.snapLts.MTr S_init xl S_end) :
    sys.lts.MTr (project S_init) (sys.tracePreEvents S_init xl) (cutState S_end) ∧
    sys.lts.MTr (cutState S_end) (sys.tracePostEvents S_init xl) (project S_end) ∧
    (sys.tracePreEvents S_init xl ++ sys.tracePostEvents S_init xl).Perm (eraseTrace xl) ∧
    ∀ e ∈ sys.tracePostEvents S_init xl, (S_end.proc e.actor).snapState.isSome = true := by
  induction xl using List.reverseRecOn generalizing S_end with
  | nil =>
    cases hmtr
    have hinit : cutState S_init = project S_init := GlobalState.ext
      (funext fun p => by simp [cutState, project, hpre₀.1 p]) (funext fun u => funext fun v => by
        simp [cutState, project, wirePre, any_isMarker_eq_false (hpre₀.2.1 u v), hpre₀.1])
    exact ⟨hinit.symm ▸ .refl, hinit ▸ .refl, .refl [], by simp [tracePostEvents]⟩
  | append_singleton xl a ih =>
    obtain ⟨S₁, hmtr₁, htr₁⟩ := hmtr.split
    obtain rfl := (sys.snapMTr_iff_validSnapTrace.mp hmtr₁).2
    obtain ⟨hen, rfl⟩ := LTS.MTr.single_invert _ _ _ _ htr₁
    obtain ⟨hpre, hpost, hperm, hact_post⟩ := ih hmtr₁
    have hinv₁ := sys.snapInv_mTr hpre₀ hmtr₁
    have hmono := fun e he => sys.snapState_isSome_tr ⟨hen, rfl⟩ (hact_post e he)
    rw [(sys.traceEvents_append S_init xl a).1, (sys.traceEvents_append S_init xl a).2,
      eraseTrace_append, eraseTrace_singleton]
    cases a with
    | app e =>
      simp only [tracePreEvents, tracePostEvents, SnapEvent.toAppEvent, Option.toList_some]
      cases hact : ((sys.runSnapEvents S_init xl).proc e.actor).snapState with
      | none =>
        have hcut_tr := sys.cutState_step_app_pre hinv₁ hen hact
        have hchan : ∀ u, e.popsFrom u e.actor →
            (cutState (sys.runSnapEvents S_init xl)).chan u e.actor ≠ [] := fun u hp hnil => by
          have := hcut_tr.1
          cases e <;> simp_all [Event.popsFrom, Event.actor, Enabled]
        obtain ⟨s', htr_e', hpost'⟩ :=
          sys.mTr_comm_right_of_ne hpost (sys.snapTr_project ⟨hen, rfl⟩)
            (fun e' he' h => by simpa [h, hact] using hact_post e' he') hchan
        simp only [Option.isNone_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        refine ⟨hpre.stepR _ hcut_tr, htr_e'.2.trans hcut_tr.2.symm ▸ hpost', ?_, hmono⟩
        rw [List.append_assoc]
        exact ((List.Perm.refl _).append List.perm_append_comm).trans
          (by simpa only [List.append_assoc] using hperm.append_right [e])
      | some _ =>
        have hcut_eq := sys.cutState_step_unchanged hinv₁ hen
          fun _ h => Option.isSome_iff_exists.mpr ⟨_, SnapEvent.app.inj h ▸ hact⟩
        simp only [Option.isNone_some, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        refine ⟨hcut_eq.symm ▸ hpre, hcut_eq.symm ▸ hpost.stepR _ (sys.snapTr_project ⟨hen, rfl⟩),
          by simpa only [List.append_assoc] using hperm.append_right [e], fun e' he' =>
            (List.mem_append.mp he').elim (hmono e') fun h => ?_⟩
        obtain rfl := List.mem_singleton.mp h
        exact sys.snapState_isSome_tr ⟨hen, rfl⟩ (by simp [hact])
    | initiateSnapshot _ | recvMarker _ _ | stutter =>
      have hcut_eq := sys.cutState_step_unchanged hinv₁ hen fun _ h => by cases h
      have hproj_eq : project (sys.stepSnap _ _) = project _ := sys.snapTr_project ⟨hen, rfl⟩
      simpa [tracePreEvents, tracePostEvents, SnapEvent.toAppEvent, hcut_eq, hproj_eq] using
        ⟨hpre, hpost, hperm, hmono⟩

/-- **Chandy–Lamport explicit causal permutation theorem ([ChandyLamport1985], §4, Theorem 1,
pp. 72–73):** for any finite execution `S_init →*[xl] S_final` from a pre-snapshot state `S_init` to
a snapshot-complete state `S_final`, executing all pre-snapshot events (`tracePreEvents S_init xl`)
from `project S_init` reaches `extractSnapshot S_final` in `sys.lts`, executing all post-snapshot
events (`tracePostEvents S_init xl`) from `extractSnapshot S_final` reaches `project S_final` in
`sys.lts`, and `tracePreEvents S_init xl ++ tracePostEvents S_init xl` is a permutation of
`eraseTrace xl` (any prefix before `S_init` and suffix after `S_final` compose unchanged via
`LTS.MTr.comp`). -/
theorem chandyLamport_perm_mTr [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    sys.lts.MTr (project S_init) (sys.tracePreEvents S_init xl) (extractSnapshot S_final) ∧
    sys.lts.MTr (extractSnapshot S_final) (sys.tracePostEvents S_init xl) (project S_final) ∧
    (sys.tracePreEvents S_init xl ++ sys.tracePostEvents S_init xl).Perm (eraseTrace xl) := by
  obtain ⟨hmtr_pre, hmtr_post, hperm, _⟩ := sys.snapMTr_cutState hpre hmtr
  have hfin : cutState S_final = extractSnapshot S_final :=
    GlobalState.ext rfl (funext fun u => funext fun v => by
      simp [cutState, extractSnapshot, wirePre,
        any_isMarker_eq_false (sys.isSnapshotComplete_no_markers (sys.snapInv_mTr hpre hmtr)
          hcomp u v),
        Option.isSome_iff_ne_none.mp (hcomp.1 u), hcomp.1 v])
  exact ⟨hfin ▸ hmtr_pre, hfin ▸ hmtr_post, hperm⟩

/-- **Chandy–Lamport consistent-cut reachability theorem ([ChandyLamport1985], §4, Theorem 1,
p. 72):** if a finite augmented execution starts before any snapshot action (`IsPreSnapshot S_init`)
and ends at a state where the global snapshot is complete (`IsSnapshotComplete S_final`), then in
the underlying FIFO system `sys.lts`, the assembled snapshot `S* = extractSnapshot S_final` is
reachable from `project S_init` and `project S_final` is reachable from `S*`. -/
theorem chandyLamport_consistent_cut [DecidableEq P] [DecidableRel sys.graph.Adj]
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    sys.lts.CanReach (project S_init) (extractSnapshot S_final) ∧
    sys.lts.CanReach (extractSnapshot S_final) (project S_final) :=
  let ⟨h₁, h₂, _⟩ := sys.chandyLamport_perm_mTr hpre hmtr hcomp
  ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-! ### Part 3: Stable-property detection corollary -/

/-- **Stable-property detection (`stablePred_transfer`, [ChandyLamport1985], §5, pp. 74–75):** for
every stable global predicate `Φ` of `sys`, if `Φ` holds in the recorded snapshot
`extractSnapshot S_final`, then `Φ` holds in the actual physical state `project S_final` once the
snapshot finishes; contrapositively (matching `y(S_ι) → definite` on p. 74), if `Φ` fails in
`extractSnapshot S_final`, then `Φ` had not yet become true at `project S_init`. -/
theorem stablePred_transfer [DecidableEq P] [DecidableRel sys.graph.Adj]
    {Φ : GlobalState P S M → Prop} (hΦ : IsStablePred sys Φ)
    {S_init S_final : SnapGlobalState P S M} {xl : List (SnapEvent P S M)}
    (hpre : sys.IsPreSnapshot S_init)
    (hmtr : sys.snapLts.MTr S_init xl S_final)
    (hcomp : IsSnapshotComplete S_final) :
    (Φ (extractSnapshot S_final) → Φ (project S_final)) ∧
    (¬ Φ (extractSnapshot S_final) → ¬ Φ (project S_init)) :=
  let ⟨hr₁, hr₂⟩ := sys.chandyLamport_consistent_cut hpre hmtr hcomp
  ⟨hΦ.canReach hr₂, hΦ.not_of_canReach hr₁⟩

end System

end Cslib.Distributed.ChandyLamport
