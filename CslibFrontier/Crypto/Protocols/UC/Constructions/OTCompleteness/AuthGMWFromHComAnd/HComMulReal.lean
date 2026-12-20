/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Eager Real Execution Machine for `hComMulProtocol`

This module reduces `exec (hComMulProtocol cap) dummyAdversary` to an eager deterministic
subroutine machine `hComMulRealEager cap κ C` whose subroutine state is the flat pair
`HComAndState × (MulOTSID → FixedLenOTState)` instead of a lazy `Fin 2`-dependent session table.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulCompNetQ`, `HComMulCompNetR`, `HComMulExecQ`,
  `HComMulExecSpec`: composed network and execution interfaces of `hComMulProtocol`.
* `Cslib.Crypto.Protocols.UC.multiOTStepIn`, `multiOTStepBack`: pure eager multi-session
  `fotFixedLen` transitions.
* `Cslib.Crypto.Protocols.UC.commitListPure`, `pollCommitsPure`, `openCheckPairPure`,
  `checkRecvPure`, `openB2Pure`, `verifyB2Pure`: pure evaluations of the `hComMulHybrid` loops on
  `HComAndState`.
* `Cslib.Crypto.Protocols.UC.MulSubState`, `HComMulRealState`, `eagerMulSubRouter`,
  `hComMulRealEager`: eager subroutine router and real execution machine.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hComMul_eq_eager`: exact distributional equivalence between
  `exec (hComMulProtocol cap) dummyAdversary` and `hComMulRealEager`.
* `Cslib.Crypto.Protocols.UC.runFrom_eager_qHComAnd`, `runFrom_eager_qOT`,
  `runFrom_eager_commitList`, `runFrom_eager_pollCommits`, `runFrom_eager_openCheckPair`,
  `runFrom_eager_checkRecv`, `runFrom_eager_openB2`, `runFrom_eager_verifyB2`: deterministic
  single-loop evaluation laws against `eagerMulSubRouter`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Composed interfaces and pure loop helpers -/

/-- Composed network query type of `hComMulProtocol cap`. -/
abbrev HComMulCompNetQ : Type :=
  HetMultiNetQ 2 MulNetQ (fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j))

/-- Composed network reply type of `hComMulProtocol cap`. -/
abbrev HComMulCompNetR : Type :=
  MulNetR ⊕ ((j : Fin 2) × RoutedNetR (HComMulSubOut j) (HComMulIdealNR j))

/-- Execution-machine query type of `hComMulProtocol cap` with `dummyAdversary`. -/
abbrev HComMulExecQ : Type :=
  (Fin 2 × HComMulInput) ⊕ RoutedNetQ 2 HComMulInput HComMulCompNetQ

/-- Execution-machine oracle spec of `hComMulProtocol cap` with `dummyAdversary`. -/
abbrev HComMulExecSpec :=
  execSpec 2 HComMulInput HComMulOutput
    (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
    (RoutedNetR HComMulOutput HComMulCompNetR)

/-- Convert an `HComMulOutput` back to `Option HComAndOutput` (dropping `mulShare`). -/
def HComMulOutput.toAnd? : HComMulOutput → Option HComAndOutput
  | .committed id => some (.committed id)
  | .openedLin ids v => some (.openedLin ids v)
  | .andVerified s a b d => some (.andVerified s a b d)
  | .aborted => some .aborted
  | .mulShare _ _ => none

theorem option_map_toMul_bind_toAnd? (o : Option HComAndOutput) :
    (o.map HComAndOutput.toMul).bind HComMulOutput.toAnd? = o := by
  cases o with
  | none => rfl
  | some a => cases a <;> rfl

/-- Pure multi-session input step on eager `MulOTSID → FixedLenOTState`. -/
def multiOTStepIn (i : Fin 2) (req : SubSessionInput MulOTSID (OTInput (List Bool)))
    (ot : MulOTSID → FixedLenOTState) :
    Option (OTOutput (List Bool)) × (MulOTSID → FixedLenOTState) :=
  let res := fotFixedLenInput i req.input (ot req.ssid)
  (res.1, Function.update ot req.ssid res.2)

/-- Pure multi-session backdoor step on eager `MulOTSID → FixedLenOTState`. -/
def multiOTStepBack (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (ot : MulOTSID → FixedLenOTState) :
    OTBackdoorReply × (MulOTSID → FixedLenOTState) :=
  let res := fotFixedLenBackdoor q.query (ot q.ssid)
  (res.1, Function.update ot q.ssid res.2)

/-- Pure effect of `commitListLoop` on `HComAndState`. -/
def commitListPure (party : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ℕ → HComAndState → HComAndState
  | 0, h => h
  | k + 1, h =>
    let h' := commitListPure party slotFn bs k h
    (h'.stepInput party (.commit (slotFn k) (bs.getD k false))).2

/-- Pure result of `pollCommitsLoop` on `HComAndState`. -/
def pollCommitsPure (party : Fin 2) (slotFn : ℕ → ℕ) : ℕ → HComAndState → Bool
  | 0, _ => true
  | k + 1, h =>
    if !pollCommitsPure party slotFn k h then false
    else ((h.stepInput party (.queryCommit (slotFn k))).1 == some (.committed (slotFn k)))

/-- Pure effect of `openCheckPairLoop` on `HComAndState`. -/
def openCheckPairPure (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ℕ → HComAndState → HComAndState
  | 0, h => h
  | k + 1, h =>
    let h1 := openCheckPairPure linY linA es k h
    let e := es.getD k false
    let h2 := (h1.stepInput 0 (.openLin (linY k e))).2
    (h2.stepInput 0 (.openLin (linA k e))).2

/-- Pure result of `checkRecvLoop` on `HComAndState`. -/
def checkRecvPure (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ) (es vs : List Bool) (ch : Bool) :
    ℕ → HComAndState → CheckLoopRes
  | 0, _ => .passed []
  | k + 1, h =>
    match checkRecvPure linY linA vShift es vs ch k h with
    | .waiting => .waiting
    | .failed => .failed
    | .passed ys =>
      let e := es.getD k false
      let oy := (h.stepInput 1 (.queryOpen (linY k e))).1
      let oa := (h.stepInput 1 (.queryOpen (linA k e))).1
      match oy, oa with
      | some (.openedLin _ y), some (.openedLin _ a) =>
        let expect := ((vs.getD (vShift + k + 1) false ^^ (e && vs.getD 0 false)) ^^ (y && ch))
        if a == expect then .passed (ys ++ [y]) else .failed
      | some .aborted, _ | _, some .aborted => .failed
      | _, _ => .waiting

/-- Pure effect of `openB2Loop` on `HComAndState`. -/
def openB2Pure (c κ mId j : ℕ) (es ys : List Bool) : ℕ → HComAndState → HComAndState
  | 0, h => h
  | k + 1, h =>
    let h' := openB2Pure c κ mId j es ys k h
    (h'.stepInput 1 (.openLin (linB2 c κ mId j k (es.getD k false) (ys.getD k false)))).2

/-- Pure result of `verifyB2Loop` on `HComAndState`. -/
def verifyB2Pure (c κ mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool) :
    ℕ → HComAndState → CheckLoopRes
  | 0, _ => .passed []
  | k + 1, h =>
    match verifyB2Pure c κ mId j R rMasks uMasks es k h with
    | .waiting => .waiting
    | .failed => .failed
    | .passed _ =>
      let K := mulCheckReps κ
      let e := es.getD k false
      let y := rMasks.getD (K + k) false ^^ (e && R)
      let a := uMasks.getD (K + k + 1) false ^^ (e && uMasks.getD 0 false)
      match (h.stepInput 0 (.queryOpen (linB2 c κ mId j k e y))).1 with
      | some (.openedLin _ b) => if b == a then .passed [] else .failed
      | some .aborted => .failed
      | _ => .waiting

/-! ### Eager deterministic subroutine router and real machine -/

/-- Subroutine state of `eagerMulSubRouter`: `fHComAnd` state paired with eager OT map. -/
abbrev MulSubState : Type := HComAndState × (MulOTSID → FixedLenOTState)

/-- Real-world state of `hComMulRealEager`. -/
abbrev HComMulRealState : Type := HComMulHybridState × MulSubState

/-- Eager deterministic subroutine router equivalent to `hetSessionRouter C hComMulIdealSubs`. -/
def eagerMulSubRouter (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (hetSessionSpec 2 HComMulSubIn HComMulSubOut
        (fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j))
        (fun j => RoutedNetR (HComMulSubOut j) (HComMulIdealNR j))) where
  State := MulSubState
  init := pure (HComAndState.init (mulExtCap cap κ), fun _ => { msgLen := mulOTLen κ })
  handle
    | ⟨0, .inl (i, x)⟩, (hcom, ot) =>
      if i ∈ C then pure (none, (hcom, ot))
      else let r := hcom.stepInput i x; pure (r.1, (r.2, ot))
    | ⟨0, .inr q⟩, (hcom, ot) =>
      let r := routedPure C HComAndState.stepInput HComAndState.stepBackdoor q hcom
      pure (r.1, (r.2, ot))
    | ⟨1, .inl (i, x)⟩, (hcom, ot) =>
      if i ∈ C then pure (none, (hcom, ot))
      else let r := multiOTStepIn i x ot; pure (r.1, (hcom, r.2))
    | ⟨1, .inr (.inl (i, x))⟩, (hcom, ot) =>
      if i ∈ C then let r := multiOTStepIn i x ot; pure (.inl r.1, (hcom, r.2))
      else pure (.inl none, (hcom, ot))
    | ⟨1, .inr (.inr q)⟩, (hcom, ot) =>
      let r := multiOTStepBack q ot; pure (.inr r.1, (hcom, r.2))

/-- Eager real-world execution machine for `hComMulProtocol cap` with `dummyAdversary`. -/
abbrev hComMulRealEager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  corruptRouter C
    ((pkgMultiHybridWrap (hetReplyPkg 2 HComMulSubOut HComMulIdealNR).inj
      (hComMulHybrid cap κ C)).comp (eagerMulSubRouter cap κ C))

private abbrev HetSubState (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) : Type :=
  (j : Fin 2) → (corruptRouter C (hComMulIdealSubs cap j κ C)).State

private def projectSubState (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : HetSubState cap κ C) : MulSubState :=
  (s 0, fun sid => ((s 1).sessions sid).getD { msgLen := mulOTLen κ })

private theorem projectSubState_update_0 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : HetSubState cap κ C) (h' : HComAndState) :
    projectSubState cap κ C (Function.update s (0 : Fin 2) h') =
      (h', fun sid => ((s 1).sessions sid).getD { msgLen := mulOTLen κ }) := by
  unfold projectSubState
  exact Prod.ext (by simp [Function.update]) (funext fun _ => by simp [Function.update]; rfl)

private theorem projectSubState_update_1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (s : HetSubState cap κ C) (sid : MulOTSID) (st : FixedLenOTState) :
    projectSubState cap κ C
      (Function.update s (1 : Fin 2)
        { s 1 with sessions := Function.update (s 1).sessions sid (some st) }) =
      (s 0, Function.update (projectSubState cap κ C s).2 sid st) := by
  unfold projectSubState
  exact Prod.ext (by simp [Function.update]; rfl)
    (by
      simp only [Function.update]
      exact fun_getD_update { msgLen := mulOTLen κ } (s 1).sessions sid st)

private theorem stateT_map_run_pure {σ α β : Type} {f : α → β} {m : StateT σ ProbComp α}
    {s s' : σ} {a : α} (hm : m.run s = pure (a, s')) :
    (f <$> m).run s = pure (f a, s') := by
  rw [StateT.run_map, hm, map_pure]

private def hetSubInitState (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).State :=
  fun j : Fin 2 => match j with
    | 0 => HComAndState.init (mulExtCap cap κ)
    | 1 => { secParam := κ, corrupted := C, sessions := fun _ => none }

private theorem hetSessionRouter_init_eq (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).init.eval =
      PMF.pure (hetSubInitState cap κ C) := by
  have hpi : (hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).init =
      pure (hetSubInitState cap κ C) := by
    change OracleComp.pi (fun j : Fin 2 => (corruptRouter C (hComMulIdealSubs cap j κ C)).init) = _
    have hfun : (fun j : Fin 2 => (corruptRouter C (hComMulIdealSubs cap j κ C)).init) =
        fun j : Fin 2 => pure (hetSubInitState cap κ C j) := by
      funext j; fin_cases j <;> rfl
    rw [hfun]
    exact OracleComp.pi_pure (hetSubInitState cap κ C)
  rw [hpi, ProbComp.eval_pure]

private theorem multiSessionOT_onInput_eq (κ : ℕ) (i : Fin 2)
    (x : SubSessionInput MulOTSID (OTInput (List Bool)))
    (m : MultiSessionState 2 MulOTSID FixedLenOTState) (hm : m.secParam = κ) :
    (((fotFixedLen mulOTLen).multiSession MulOTSID).onInput i x).run m =
      pure (let r := fotFixedLenInput i x.input ((m.sessions x.ssid).getD { msgLen := mulOTLen κ })
        (r.1, { m with sessions := Function.update m.sessions x.ssid (some r.2) })) := by
  dsimp only [IdealFunctionality.multiSession, StateT.run]
  refine lazySessionStep_pure (initSt := { msgLen := mulOTLen κ }) ?_
    (fun _ => rfl) x.ssid
    m.sessions _
  rw [hm]; rfl

private theorem multiSessionOT_onBackdoor_eq (κ : ℕ)
    (q : SubSessionBackdoor MulOTSID OTBackdoor)
    (m : MultiSessionState 2 MulOTSID FixedLenOTState) (hm : m.secParam = κ) :
    (((fotFixedLen mulOTLen).multiSession MulOTSID).onBackdoor q).run m =
      pure (let r := fotFixedLenBackdoor q.query ((m.sessions q.ssid).getD { msgLen := mulOTLen κ })
        (r.1, { m with sessions := Function.update m.sessions q.ssid (some r.2) })) := by
  dsimp only [IdealFunctionality.multiSession, StateT.run]
  refine lazySessionStep_pure (initSt := { msgLen := mulOTLen κ }) ?_
    (fun _ => rfl) q.ssid
    m.sessions _
  rw [hm]; rfl

private theorem hetSub_handle_0 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (eq : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (s : HetSubState cap κ C) (hs : (s 1).secParam = κ) :
    ∃ r s', ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).handle ⟨0, eq⟩).run s =
      pure (r, s') ∧ (s' 1).secParam = κ ∧
      ((eagerMulSubRouter cap κ C).handle ⟨0, eq⟩).run (projectSubState cap κ C s) =
        pure (r, projectSubState cap κ C s') := by
  rcases eq with ⟨i, x⟩ | bq
  · have hstep := (fHComAnd (mulExtCap cap)).corruptRouter_handle_inl_run_pure κ C
      (fun _ _ _ => rfl) i x (s 0)
    by_cases hi : i ∈ C
    · refine ⟨none, s, ?_, hs, ?_⟩
      · change (fun y => (y.1, Function.update s 0 y.2)) <$>
          ((corruptRouter C ((fHComAnd (mulExtCap cap)).toProtocol κ C)).handle (.inl (i, x))).run
            (s 0) = _
        rw [hstep]; simp only [hi, ↓reduceIte]
        conv_rhs => rw [← Function.update_eq_self 0 s]
        rfl
      · simp [eagerMulSubRouter, StateT.run, hi]
    · refine ⟨((s 0).stepInput i x).1, Function.update s 0 ((s 0).stepInput i x).2, ?_,
        by simp [Function.update, hs], ?_⟩
      · change (fun y => (y.1, Function.update s 0 y.2)) <$>
          ((corruptRouter C ((fHComAnd (mulExtCap cap)).toProtocol κ C)).handle (.inl (i, x))).run
            (s 0) = _
        rw [hstep]; simp only [hi, ↓reduceIte]; rfl
      · rw [projectSubState_update_0]
        simp only [eagerMulSubRouter, StateT.run, hi, ↓reduceIte, projectSubState]
        rfl
  · have hstep := (fHComAnd (mulExtCap cap)).corruptRouter_handle_inr_run_pure κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) bq (s 0)
    let res := routedPure C HComAndState.stepInput HComAndState.stepBackdoor bq (s 0)
    refine ⟨res.1, Function.update s 0 res.2, ?_, ?_, ?_⟩
    · change (fun y => (y.1, Function.update s 0 y.2)) <$>
        ((corruptRouter C ((fHComAnd (mulExtCap cap)).toProtocol κ C)).handle (.inr bq)).run
          (s 0) = _
      rw [hstep]; rfl
    · simp [Function.update, hs]
    · rw [projectSubState_update_0]; rfl

private theorem hetSub_handle_1_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : SubSessionInput MulOTSID (OTInput (List Bool)))
    (s : HetSubState cap κ C) (hs : (s 1).secParam = κ) :
    ∃ r s', ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).handle
        ⟨1, .inl (i, x)⟩).run s = pure (r, s') ∧ (s' 1).secParam = κ ∧
      ((eagerMulSubRouter cap κ C).handle ⟨1, .inl (i, x)⟩).run (projectSubState cap κ C s) =
        pure (r, projectSubState cap κ C s') := by
  by_cases hi : i ∈ C
  · refine ⟨none, s, ?_, hs, ?_⟩
    · change (fun y => (y.1, Function.update s 1 y.2)) <$>
        ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
          (.inl (i, x))).run (s 1) = _
      rw [corruptRouter_handle_inl_of_mem C _ hi]
      conv_rhs => rw [← Function.update_eq_self 1 s]
      rfl
    · simp [eagerMulSubRouter, StateT.run, hi]
  · let r := fotFixedLenInput i x.input (((s 1).sessions x.ssid).getD { msgLen := mulOTLen κ })
    let m' : MultiSessionState 2 MulOTSID FixedLenOTState :=
      { s 1 with sessions := Function.update (s 1).sessions x.ssid (some r.2) }
    refine ⟨r.1, Function.update s 1 m', ?_, by simp [Function.update, m', hs], ?_⟩
    · change (fun y => (y.1, Function.update s 1 y.2)) <$>
        ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
          (.inl (i, x))).run (s 1) = _
      rw [corruptRouter_handle_inl_of_notMem C _ hi]
      change (fun y => (y.1, Function.update s 1 y.2)) <$> ProbOracleComp.sample
        ((((fotFixedLen mulOTLen).multiSession MulOTSID).onInput i x).run (s 1)) = _
      rw [multiSessionOT_onInput_eq κ i x (s 1) hs]
      rfl
    · simp only [eagerMulSubRouter, StateT.run, multiOTStepIn, hi, ↓reduceIte, m']
      exact congrArg pure (Prod.ext rfl (projectSubState_update_1 cap κ C s x.ssid r.2).symm)

private theorem hetSub_handle_1_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    (s : HetSubState cap κ C) (hs : (s 1).secParam = κ) :
    ∃ r s', ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).handle ⟨1, .inr bq⟩).run s =
      pure (r, s') ∧ (s' 1).secParam = κ ∧
      ((eagerMulSubRouter cap κ C).handle ⟨1, .inr bq⟩).run (projectSubState cap κ C s) =
        pure (r, projectSubState cap κ C s') := by
  let upd (sid : MulOTSID) (st : FixedLenOTState) : HetSubState cap κ C :=
    Function.update s 1 { s 1 with sessions := Function.update (s 1).sessions sid (some st) }
  have hupd_sec : ∀ sid st, (upd sid st 1).secParam = κ := fun sid st => by
    simp [upd, Function.update, hs]
  have hrouted : ∀ q,
      ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
        (.inr q)).run (s 1) =
        ProbOracleComp.sample
          ((((fotFixedLen mulOTLen).multiSession MulOTSID).routedStep C q).run (s 1)) :=
    fun q => ((fotFixedLen mulOTLen).multiSession MulOTSID).routedStep_eq_corruptRouter κ C q (s 1)
  rcases bq with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · let r := fotFixedLenInput i x.input (((s 1).sessions x.ssid).getD { msgLen := mulOTLen κ })
      refine ⟨.inl r.1, upd x.ssid r.2, ?_, hupd_sec _ _, ?_⟩
      · change (fun y => (y.1, Function.update s 1 y.2)) <$>
          ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
            (.inr (.inl (i, x)))).run (s 1) = _
        rw [hrouted]
        simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
        rw [stateT_map_run_pure (multiSessionOT_onInput_eq κ i x (s 1) hs)]
        rfl
      · simp only [eagerMulSubRouter, StateT.run, multiOTStepIn, hi, ↓reduceIte, upd]
        exact congrArg pure (Prod.ext rfl (projectSubState_update_1 cap κ C s x.ssid r.2).symm)
    · refine ⟨.inl none, s, ?_, hs, ?_⟩
      · change (fun y => (y.1, Function.update s 1 y.2)) <$>
          ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
            (.inr (.inl (i, x)))).run (s 1) = _
        rw [hrouted]
        simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
        conv_rhs => rw [← Function.update_eq_self 1 s]
        rfl
      · simp [eagerMulSubRouter, StateT.run, hi]
  · let r := fotFixedLenBackdoor bq.query (((s 1).sessions bq.ssid).getD { msgLen := mulOTLen κ })
    refine ⟨.inr r.1, upd bq.ssid r.2, ?_, hupd_sec _ _, ?_⟩
    · change (fun y => (y.1, Function.update s 1 y.2)) <$>
        ((corruptRouter C (((fotFixedLen mulOTLen).multiSession MulOTSID).toProtocol κ C)).handle
          (.inr (.inr bq))).run (s 1) = _
      rw [hrouted]
      simp only [IdealFunctionality.routedStep, routeNet]
      rw [stateT_map_run_pure (multiSessionOT_onBackdoor_eq κ bq (s 1) hs)]
      rfl
    · simp only [eagerMulSubRouter, StateT.run, multiOTStepBack, upd]
      exact congrArg pure (Prod.ext rfl (projectSubState_update_1 cap κ C s bq.ssid r.2).symm)

private theorem hetSub_handle_1 (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (eq : (Fin 2 × SubSessionInput MulOTSID (OTInput (List Bool))) ⊕
      RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
        (SubSessionBackdoor MulOTSID OTBackdoor))
    (s : HetSubState cap κ C) (hs : (s 1).secParam = κ) :
    ∃ r s', ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).handle ⟨1, eq⟩).run s =
      pure (r, s') ∧ (s' 1).secParam = κ ∧
      ((eagerMulSubRouter cap κ C).handle ⟨1, eq⟩).run (projectSubState cap κ C s) =
        pure (r, projectSubState cap κ C s') := by
  rcases eq with ⟨i, x⟩ | bq
  · exact hetSub_handle_1_inl cap κ C i x s hs
  · exact hetSub_handle_1_inr cap κ C bq s hs

private theorem eval_run_hetSessionRouter_eq_eager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp
      (hetSessionSpec 2 HComMulSubIn HComMulSubOut
        (fun j => RoutedNetQ 2 (HComMulSubIn j) (HComMulIdealNQ j))
        (fun j => RoutedNetR (HComMulSubOut j) (HComMulIdealNR j))) Bool) :
    ((eagerMulSubRouter cap κ C).run prog).eval =
      ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).run prog).eval := by
  have hboth : ∀ q s, (s 1).secParam = κ →
      ∃ r s', ((hetSessionRouter C fun j => hComMulIdealSubs cap j κ C).handle q).run s =
        pure (r, s') ∧ (s' 1).secParam = κ ∧
        ((eagerMulSubRouter cap κ C).handle q).run (projectSubState cap κ C s) =
          pure (r, projectSubState cap κ C s') := fun ⟨j, eq⟩ s hs => by
    fin_cases j
    · exact hetSub_handle_0 cap κ C eq s hs
    · exact hetSub_handle_1 cap κ C eq s hs
  refine Machine.eval_run_eq_of_kernel (eagerMulSubRouter cap κ C)
    (hetSessionRouter C fun j => hComMulIdealSubs cap j κ C)
    (fun s => (s 1).secParam = κ) (fun s => PMF.pure (projectSubState cap κ C s))
    (fun q s hs => ?_) (fun q s hs y hy => ?_) ?_ ?_ prog
  · obtain ⟨r, s', hH, _, hE⟩ := hboth q s hs
    uc_norm! [hE, hH]
  · obtain ⟨r, s', hH, hs', _⟩ := hboth q s hs
    rw [hH, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hs'
  · rw [hetSessionRouter_init_eq, PMF.pure_bind]; rfl
  · intro s hs
    rw [hetSessionRouter_init_eq, PMF.mem_support_pure_iff] at hs
    subst hs; rfl

/-- Running `hComMulProtocol cap` with `dummyAdversary` has the exact same output distribution as
running `hComMulRealEager cap κ C`. -/
theorem eval_exec_hComMul_eq_eager (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)) (z : List Bool) :
    (exec (hComMulProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      ((hComMulRealEager cap κ C).run (Z κ z)).eval := by
  rw [exec_composeHetFamily_dummy, ← eval_run_hetSessionRouter_eq_eager cap κ C]
  simp only [hComMulRealEager, corruptRouter_comp, Machine.run_comp, absorbHetMultiHybrid,
    pkgAbsorbHetMultiHybrid]

/-! ### Eager loop evaluation lemmas -/

private theorem runFrom_eager_bind {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α β : Type}
    {m : ProbOracleComp MulPartySpec α} {k : α → ProbOracleComp MulPartySpec β}
    {a : α} {sub sub' : MulSubState}
    (hm : (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty m) sub = pure (a, sub')) :
    (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (m >>= k)) sub =
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (k a)) sub' := by
  uc_norm! [liftHetMultiParty_bind, hm]

theorem runFrom_eager_qHComAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {party : Fin 2}
    (hp : party ∉ C) (x : HComAndInput) (sub : MulSubState) :
    (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (qHComAnd party x)) sub =
      pure ((sub.1.stepInput party x).1, ((sub.1.stepInput party x).2, sub.2)) := by
  uc_norm! [qHComAnd, ProbOracleComp.query, liftHetMultiParty_query_inr, eagerMulSubRouter, hp]

theorem runFrom_eager_qOT {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {party : Fin 2}
    (hp : party ∉ C) (sid : MulOTSID) (x : OTInput (List Bool)) (sub : MulSubState) :
    (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (qOT party sid x)) sub =
      pure ((multiOTStepIn party ⟨sid, x⟩ sub.2).1,
        (sub.1, (multiOTStepIn party ⟨sid, x⟩ sub.2).2)) := by
  uc_norm! [qOT, ProbOracleComp.query, liftHetMultiParty_query_inr, eagerMulSubRouter, hp]

theorem runFrom_eager_commitList {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {party : Fin 2}
    (hp : party ∉ C) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (commitListLoop party slotFn bs k))
        sub = pure ((), (commitListPure party slotFn bs k sub.1, sub.2))
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [commitListLoop, commitListPure]
    rw [runFrom_eager_bind (runFrom_eager_commitList hp slotFn bs k sub),
      runFrom_eager_bind (runFrom_eager_qHComAnd hp _ _)]
    rfl

theorem runFrom_eager_pollCommits {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {party : Fin 2}
    (hp : party ∉ C) (slotFn : ℕ → ℕ) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (pollCommitsLoop party slotFn k))
        sub = pure (pollCommitsPure party slotFn k sub.1, sub)
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [pollCommitsLoop, pollCommitsPure]
    rw [runFrom_eager_bind (runFrom_eager_pollCommits hp slotFn k sub)]
    cases pollCommitsPure party slotFn k sub.1
    · rfl
    · uc_norm! [Bool.not_true, Bool.false_eq_true, ite_false,
        runFrom_eager_bind (runFrom_eager_qHComAnd hp _ _)]

theorem runFrom_eager_openCheckPair {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (openCheckPairLoop linY linA es k))
        sub = pure ((), (openCheckPairPure linY linA es k sub.1, sub.2))
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [openCheckPairLoop, openCheckPairPure]
    rw [runFrom_eager_bind (runFrom_eager_openCheckPair h0 linY linA es k sub),
      runFrom_eager_bind (runFrom_eager_qHComAnd h0 _ _),
      runFrom_eager_bind (runFrom_eager_qHComAnd h0 _ _)]
    rfl

theorem runFrom_eager_checkRecv {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (linY linA : ℕ → Bool → List ℕ) (vShift : ℕ)
    (es vs : List Bool) (ch : Bool) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom
        (liftHetMultiParty (checkRecvLoop linY linA vShift es vs ch k)) sub =
        pure (checkRecvPure linY linA vShift es vs ch k sub.1, sub)
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [checkRecvLoop, checkRecvPure]
    rw [runFrom_eager_bind (runFrom_eager_checkRecv h1 linY linA vShift es vs ch k sub)]
    cases checkRecvPure linY linA vShift es vs ch k sub.1 with
    | waiting | failed => rfl
    | passed ys =>
      dsimp only
      rw [runFrom_eager_bind (runFrom_eager_qHComAnd h1 _ _),
        runFrom_eager_bind (runFrom_eager_qHComAnd h1 _ _)]
      have h2 : (sub.1.stepInput 1 (.queryOpen (linY k (es.getD k false)))).2 = sub.1 := rfl
      have h2' : (sub.1.stepInput 1 (.queryOpen (linA k (es.getD k false)))).2 = sub.1 := rfl
      rw [h2, h2']
      cases (sub.1.stepInput 1 (.queryOpen (linY k (es.getD k false)))).1 <;>
        cases (sub.1.stepInput 1 (.queryOpen (linA k (es.getD k false)))).1 <;>
        (try cases ‹HComAndOutput›) <;> (try cases ‹HComAndOutput›) <;>
        dsimp only <;> (try split_ifs) <;> rfl

theorem runFrom_eager_openB2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (c κ' mId j : ℕ) (es ys : List Bool) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom (liftHetMultiParty (openB2Loop c κ' mId j es ys k))
        sub = pure ((), (openB2Pure c κ' mId j es ys k sub.1, sub.2))
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [openB2Loop, openB2Pure]
    rw [runFrom_eager_bind (runFrom_eager_openB2 h1 c κ' mId j es ys k sub),
      runFrom_eager_bind (runFrom_eager_qHComAnd h1 _ _)]
    rfl

theorem runFrom_eager_verifyB2 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (c κ' mId j : ℕ) (R : Bool) (rMasks uMasks es : List Bool) :
    ∀ (k : ℕ) (sub : MulSubState),
      (eagerMulSubRouter cap κ C).runFrom
        (liftHetMultiParty (verifyB2Loop c κ' mId j R rMasks uMasks es k)) sub =
        pure (verifyB2Pure c κ' mId j R rMasks uMasks es k sub.1, sub)
  | 0, _ => rfl
  | k + 1, sub => by
    dsimp only [verifyB2Loop, verifyB2Pure]
    rw [runFrom_eager_bind (runFrom_eager_verifyB2 h0 c κ' mId j R rMasks uMasks es k sub)]
    cases verifyB2Pure c κ' mId j R rMasks uMasks es k sub.1 with
    | waiting | failed => rfl
    | passed _ =>
      dsimp only
      rw [runFrom_eager_bind (runFrom_eager_qHComAnd h0 _ _)]
      cases (sub.1.stepInput 0 (.queryOpen (linB2 c κ' mId j k (es.getD k false)
          (rMasks.getD (mulCheckReps κ' + k) false ^^ (es.getD k false && R))))).1 with
      | none => rfl
      | some o => cases o <;> dsimp only <;> (try split_ifs) <;> rfl

end Cslib.Crypto.Protocols.UC
