/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Internal
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-session UC DHKE reduction: all-honest ideal-world tuple identity

This module proves `eval_exec_dhMultiIdeal_empty`, identifying the all-honest (`C = ∅`) execution
of `(fkeGroupMulti F gen SID).toProtocol` with `compSim (dhMultiSim F SID) A` with the lazy
`SSP.parFinLazy` tuple world sampling independent `dhRandomTriple F κ d` tuples per session.

The proof factors through a lightweight flag-and-key oracle `dhIdealFlagOracle` backed by
`SSP.parFinLazy (dhUnitResource (dhResolveExps F κ d none))`:
1. `dhMultiIdealMachine` collapses directly onto `dhIdealFlagOracle false` via a per-session
   invariant `IdealSessInv` reusing `dhSyncAuth_get_eq`, `duplexRouted_props`, and
   `dhFlushBackdoor_empty_props`.
2. Discarded `(sid, ())` queries toggle `dhIdealFlagOracle false` to `dhIdealFlagOracle true` via
   `eval_runFrom_parFinLazy_discard_query` (no invariant needed).
3. `dhIdealFlagOracle true` couples with `dhMultiMappedOracle (dhRandomTripleOfPair F d)` over
   `dhIdealPairDraw` via a two-field coupling invariant `PairCoupleInv`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiIdeal_empty`: exact lazy `parFinLazy`
  `dhRandomTriple` tuple-world identity for the all-honest ideal multi-session execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped DuplexState DhMultiInternal
open DhMultiInternal

section

variable {F : DecodablePrimeOrderGroupFamily} {gen : ℕ → ProbComp F.Desc}
  {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}

private noncomputable def dhIdealPairDraw (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp (DhExps × List Bool) := do
  let e ← dhResolveExps F κ d none
  let k ← uniformKey F d
  return (e, k)

private def dhRandomTripleOfPair (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (p : DhExps × List Bool) : DhTriple :=
  { share0 := shareWord F d p.1.exp0, share1 := shareWord F d p.1.exp1, key := p.2 }

private theorem eval_dhRandomTriple_eq_pair :
    (dhRandomTriple F κ d).eval =
      (dhIdealPairDraw F κ d).eval.map (dhRandomTripleOfPair F d) := by
  simp only [dhRandomTriple, dhIdealPairDraw, dhRandomTripleOfPair, dhResolveExps,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, shareWord_mod]

private abbrev DhFlagKeyState (SID : Type) : Type :=
  List (SID × (DhFlags × Option (List Bool)))

private def keReq (ke : KeState) (i : Fin 2) : Bool := if i = 0 then ke.req0 else ke.req1

@[local simp] private theorem keReq_zero (ke : KeState) : keReq ke 0 = ke.req0 := rfl
@[local simp] private theorem keReq_one (ke : KeState) : keReq ke 1 = ke.req1 := rfl

private def dhFlagDuplexRes (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (d : F.Desc) (st : DhFlagKeyState SID)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (eOpt : Option DhExps) : DhMultiRealR F × DhFlagKeyState SID :=
  let sid := routedNetSID a
  let p := (assocGet st sid).getD ({}, none)
  match routedNetToSingle a with
  | .inl _ => (.inr (.inr (.inl none)), st)
  | .inr (.leak i) =>
    (.inr (.inr (.inr (if p.1.started i then eOpt.map fun e => shareWord F d (e.get i)
      else none))), st)
  | .inr (.release i) =>
    (.inr (.inr (.inr none)),
      if p.1.started i then assocSet st sid (p.1.setReleased i, p.2) else st)

private def dhFlagDuplexNeedQuery {SID : Type} (eagerExps : Bool)
    (fl : DhFlags)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor)) :
    Bool :=
  if eagerExps then
    match routedNetToSingle a with
    | .inr (.leak i) => fl.started i
    | _ => false
  else fl.started0 || fl.started1

private theorem dhFlagDuplexRes_indep (st : DhFlagKeyState SID)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (e : DhExps)
    (h : dhFlagDuplexNeedQuery true ((assocGet st (routedNetSID a)).getD ({}, none)).1 a = false) :
    dhFlagDuplexRes F d st a (some e) = dhFlagDuplexRes F d st a none := by
  dsimp only [dhFlagDuplexRes, dhFlagDuplexNeedQuery] at h ⊢
  cases hto : routedNetToSingle a with
  | inl _ => rfl
  | inr b => cases b with | leak i => simp_all | release _ => rfl

private theorem dhFlagDuplexNeedQuery_mono {SID : Type} {fl : DhFlags}
    {a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor)}
    (h : dhFlagDuplexNeedQuery true fl a = true) : (fl.started0 || fl.started1) = true := by
  dsimp only [dhFlagDuplexNeedQuery] at h
  cases hto : routedNetToSingle a with
  | inl _ => simp [hto] at h
  | inr b =>
    cases b with
    | leak i =>
      simp only [hto, ↓reduceIte] at h
      fin_cases i <;> simp_all
    | release _ => simp [hto] at h

private theorem dhFlagDuplexRes_of_idle (st : DhFlagKeyState SID)
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (h : (((assocGet st (routedNetSID a)).getD ({}, none)).1.started0 ||
      ((assocGet st (routedNetSID a)).getD ({}, none)).1.started1) = false) :
    dhFlagDuplexRes F d st a none =
      (.inr (.inr (match routedNetToSingle a with
        | .inl _ => .inl none
        | .inr (.leak _) => .inr none
        | .inr (.release _) => .inr none)), st) := by
  have hst (i : Fin 2) : ((assocGet st (routedNetSID a)).getD ({}, none)).1.started i = false := by
    have h01 := Bool.or_eq_false_iff.mp h
    fin_cases i <;> simp [h01.1, h01.2]
  dsimp only [dhFlagDuplexRes]
  cases routedNetToSingle a with
  | inl _ => rfl
  | inr b => cases b with | leak i => simp [hst i] | release i => simp [hst i]

@[reducible] private noncomputable def dhIdealFlagOracle
    (F : DecodablePrimeOrderGroupFamily) (SID : Type) [DecidableEq SID]
    (d : F.Desc) (eagerExps : Bool) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := DhFlagKeyState SID
  init := pure []
  handle
    | .inl (i, req) => fun st =>
        match req.input with
        | .params => pure (some (.inl d), st)
        | .key => do
          let p := (assocGet st req.ssid).getD ({}, none)
          let k ← match p.2 with
            | some k0 => pure k0
            | none => ProbOracleComp.sample (uniformKey F d)
          let fl₁ := p.1.setStarted i
          let res := (if fl₁.released (1 - i) then some (.inr k) else none,
            assocSet st req.ssid (fl₁, some k))
          if eagerExps then do
            let _ ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (req.ssid, ())
            pure res
          else pure res
    | .inr (.inl _) => fun st => pure (.inl none, st)
    | .inr (.inr (.inl ())) => fun st => pure (.inr (.inl (some d)), st)
    | .inr (.inr (.inr a)) => fun st =>
        let sid := routedNetSID a
        if dhFlagDuplexNeedQuery eagerExps ((assocGet st sid).getD ({}, none)).1 a then do
          let e ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhExps)) (sid, ())
          pure (dhFlagDuplexRes F d st a (some e))
        else pure (dhFlagDuplexRes F d st a none)

private theorem dhIdealFlagOracle_handle_key_true (i : Fin 2) (sid : SID)
    (st : DhFlagKeyState SID) :
    ((dhIdealFlagOracle F SID d true).handle (.inl (i, ⟨sid, .key⟩))).run st = (do
      let p := (assocGet st sid).getD ({}, none)
      let k ← match p.2 with | some k0 => pure k0 | none => ProbOracleComp.sample (uniformKey F d)
      let fl₁ := p.1.setStarted i
      let _ ← ProbOracleComp.query (sid, ())
      pure (if fl₁.released (1 - i) then some (.inr k) else none,
        assocSet st sid (fl₁, some k))) := rfl

private theorem dhMultiMappedOracle_handle_key {α : Type} (proj : α → DhTriple) (i : Fin 2)
    (sid : SID) (flMap : List (SID × DhFlags)) :
    ((dhMultiMappedOracle F SID proj d).handle (.inl (i, ⟨sid, .key⟩))).run flMap = (do
      let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
      let x ← ProbOracleComp.query (sid, ())
      pure (if fl₁.released (1 - i) then some (.inr (proj x).key) else none,
        assocSet flMap sid fl₁)) := rfl

private theorem dhIdealFlagOracle_handle_leak_true (i : Fin 2) (sid : SID)
    (st : DhFlagKeyState SID) :
    ((dhIdealFlagOracle F SID d true).handle
      (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run st =
      (if ((assocGet st sid).getD ({}, none)).1.started i then do
        let e ← ProbOracleComp.query (sid, ())
        pure (.inr (.inr (.inr (some (shareWord F d (e.get i))))), st)
      else pure (.inr (.inr (.inr none)), st)) := by
  dsimp only [dhIdealFlagOracle, dhFlagDuplexNeedQuery, dhFlagDuplexRes, routedNetSID,
    routedNetToSingle, StateT.run]
  by_cases h : ((assocGet st sid).getD ({}, none)).1.started i <;> simp [h]

private theorem dhMultiMappedOracle_handle_leak {α : Type} (proj : α → DhTriple) (i : Fin 2)
    (sid : SID) (flMap : List (SID × DhFlags)) :
    ((dhMultiMappedOracle F SID proj d).handle
      (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run flMap =
      (if ((assocGet flMap sid).getD {}).started i then do
        let x ← ProbOracleComp.query (sid, ())
        pure (.inr (.inr (.inr (some ((proj x).share i)))), flMap)
      else pure (.inr (.inr (.inr none)), flMap)) := rfl

private theorem dhIdealFlagOracle_handle_release_true (i : Fin 2) (sid : SID)
    (st : DhFlagKeyState SID) :
    ((dhIdealFlagOracle F SID d true).handle
      (.inr (.inr (.inr (.inr ⟨sid, .release i⟩))))).run st =
      pure (.inr (.inr (.inr none)),
        let p := (assocGet st sid).getD ({}, none)
        if p.1.started i then assocSet st sid (p.1.setReleased i, p.2) else st) := rfl

private theorem dhMultiMappedOracle_handle_release {α : Type} (proj : α → DhTriple) (i : Fin 2)
    (sid : SID) (flMap : List (SID × DhFlags)) :
    ((dhMultiMappedOracle F SID proj d).handle
      (.inr (.inr (.inr (.inr ⟨sid, .release i⟩))))).run flMap =
      pure (.inr (.inr (.inr none)),
        let fl := (assocGet flMap sid).getD {}
        if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap) := rfl

private theorem dhMultiIdealMachine_handle_inl_key_empty (i : Fin 2) (sid : SID)
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID)
    (hext : ke.external = false) (hdesc : ke.desc = d) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inl (i, ⟨sid, .key⟩))).run (sim, ke)) =
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    (if ke0.key.isNone then
      (uniformKey F d).eval.map fun k => { ke0 with key := some k }
     else PMF.pure ke0).map fun ke1 =>
      let (out, ke2) := KeState.input i ke1
      (Sum.inr <$> out, (sim, { ke with sessions := assocSet ke.sessions sid ke2 })) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inl_of_notMem
    (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) κ ∅ (Finset.notMem_empty i)
    ⟨sid, .key⟩ (sim, ke))).trans ?_
  have hu : uniformKey F ke.desc = uniformKey F d := by rw [hdesc]
  uc_norm [fkeGroupMulti, IdealFunctionality.toProtocol, KeGroupMultiState.input,
    KeGroupMultiState.resolveKey, hext, Bool.not_false, Bool.true_and, StateT.run]
  cases hkey : ((assocGet ke.sessions sid).getD ke.emptySession).key <;>
    uc_norm [hu, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]

private theorem dhMultiIdealMachine_handle_inr_inr_inr_empty
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (sim : List (SID × DhSimState)) (ke : KeGroupMultiState F SID)
    (hsec : ke.secParam = κ) (hdesc : ke.desc = d) :
    Machine.closeEval
      (((dhMultiIdealMachine F gen SID κ ∅).handle (.inr (.inr (.inr a)))).run (sim, ke)) =
    let sid := routedNetSID a
    let sess := (assocGet sim sid).getD { auth := { secParam := κ } }
    let ke0 := (assocGet ke.sessions sid).getD ke.emptySession
    if ke0.req0 || ke0.req1 then
      (dhResolveExps F κ d sess.exps).eval.map fun e =>
        let res := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sess d ke0
        ((Sum.inr (.inr res.1) : DhMultiRealR F),
          (assocSet sim sid res.2.1, { ke with sessions := assocSet ke.sessions sid res.2.2 }))
    else
      let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
        { sess.auth with secParam := κ }
      PMF.pure ((Sum.inr (.inr step.1) : DhMultiRealR F),
        (assocSet sim sid { sess with auth := step.2 },
          { ke with sessions := assocSet ke.sessions sid ke0 })) := by
  have hresD : ∀ x, dhResolveExps F κ ke.desc x = dhResolveExps F κ d x := fun _ => by rw [hdesc]
  have hstepD : ∀ e s k, dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e s ke.desc k =
      dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e s d k := fun _ _ _ => by rw [hdesc]
  simpa [← Bool.or_eq_true, hresD, hstepD] using
    closeEval_dhMultiIdealMachine_inr_inr_inr F gen κ ∅ a sim ke hsec

/-! ### Hop 1: `dhMultiIdealMachine` equals `parFinLazy` + `dhIdealFlagOracle false` -/

private structure IdealSessInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (eOpt : Option DhExps) (fl : DhFlags) (kOpt : Option (List Bool))
    (sim : DhSimState) (ke : KeState) : Prop where
  keyEq : kOpt = ke.key
  keyOfReq : (ke.req0 || ke.req1) = true → ke.key.isSome = true
  st : ∀ i : Fin 2, fl.started i = keReq ke i
  rel : ∀ i : Fin 2, fl.released i = (sim.auth.get i).released
  out : ∀ i : Fin 2, ke.out i = (sim.auth.get (1 - i)).released
  expsEq : eOpt = sim.exps
  expsLt : ∀ e, eOpt = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d
  noneAuth : sim.exps = none → sim.auth.slot0 = {} ∧ sim.auth.slot1 = {}
  relImp : ∀ i : Fin 2, (sim.auth.get i).released = true → (sim.auth.get i).msg.isSome = true
  msgImp : ∀ i : Fin 2, (sim.auth.get i).msg.isSome = true →
    keReq ke i = true ∧ ∀ e, sim.exps = some e →
      (sim.auth.get i).msg = some (shareWord F d (e.get i))

private theorem IdealSessInv.startedOr_eq {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke) :
    (fl.started0 || fl.started1) = (ke.req0 || ke.req1) := by
  have h0 : fl.started0 = ke.req0 := hs.st 0
  have h1 : fl.started1 = ke.req1 := hs.st 1
  rw [h0, h1]

private theorem IdealSessInv.key_step {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke) (i : Fin 2) (k : List Bool) :
    let ke1 := { ke with key := some k }
    IdealSessInv F d eOpt (fl.setStarted i) (some k) sim (KeState.input i ke1).2 ∧
      (if (fl.setStarted i).released (1 - i) then some (.inr k) else none) =
        (Sum.inr <$> (KeState.input i ke1).1 : Option (F.Desc ⊕ List Bool)) := by
  have hst0 : fl.started0 = ke.req0 := hs.st 0
  have hst1 : fl.started1 = ke.req1 := hs.st 1
  have hr0 : fl.released0 = sim.auth.slot0.released := hs.rel 0
  have hr1 : fl.released1 = sim.auth.slot1.released := hs.rel 1
  have ho0 : ke.out0 = sim.auth.slot1.released := hs.out 0
  have ho1 : ke.out1 = sim.auth.slot0.released := hs.out 1
  fin_cases i <;>
    refine ⟨⟨by simp [KeState.input, KeState.setReq],
      fun _ => by simp [KeState.input, KeState.setReq],
      fun j => by fin_cases j <;> simp [KeState.input, KeState.setReq, hst0, hst1],
      fun j => by fin_cases j <;> simp [hr0, hr1],
      fun j => by fin_cases j <;> simp [KeState.input, KeState.setReq, KeState.out, ho0, ho1],
      hs.expsEq, hs.expsLt, hs.noneAuth, hs.relImp, fun j hm =>
        ⟨by
          have hrj := (hs.msgImp j hm).1
          fin_cases j <;> simp_all [KeState.input, KeState.setReq],
        (hs.msgImp j hm).2⟩⟩,
      by simp [KeState.input, KeState.setReq, KeState.out, hr0, hr1, ← ho0, ← ho1]⟩

private theorem IdealSessInv.syncSlot {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke)
    {e : DhExps} (he : e ∈ (dhResolveExps F κ d sim.exps).eval.support) (j : Fin 2) :
    (dhSyncAuth F ∅ { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ }).get j =
      { msg := if keReq ke j then some (shareWord F d (e.get j)) else none
        released := (sim.auth.get j).released } := by
  have hlt : ∀ prev, sim.exps = some prev → prev.exp0 < F.order d ∧ prev.exp1 < F.order d :=
    fun prev hp => hs.expsLt prev (hs.expsEq.trans hp)
  have hreq (i : Fin 2) : ({ desc := d, ke := ke } : KeGroupState F).req i = keReq ke i := by
    fin_cases i <;> rfl
  simpa only [Finset.notMem_empty, ↓reduceIte, KeGroupState.toStatus, hreq] using
    dhSyncAuth_get_eq (F := F) (κ := κ) (C := ∅) (sim := sim) (ke := { desc := d, ke := ke })
      hs.noneAuth hlt (fun i _ hm => hs.msgImp i hm) he j

private theorem IdealSessInv.duplex_rel {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    {e : DhExps} (he : e ∈ (dhResolveExps F κ d sim.exps).eval.support) (j : Fin 2) :
    let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke.req0, req1 := ke.req1 } e
      { sim.auth with secParam := κ }
    let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    fl'.released j = (auth₂.get j).released := by
  dsimp only
  let a₁ := dhSyncAuth F ∅ { desc := d, req0 := ke.req0, req1 := ke.req1 } e
    { sim.auth with secParam := κ }
  have hbase : fl.released j = (a₁.get j).released :=
    (hs.rel j).trans (by rw [hs.syncSlot he j])
  rcases a with ⟨i, y⟩ | ⟨i | i⟩
  · simpa [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty] using hbase
  · exact hbase
  · have hsi := hs.st i
    have hsj := hs.syncSlot he j
    have hrj := hs.rel j
    fin_cases i <;> fin_cases j <;> by_cases hst : fl.started 0 <;> by_cases hst1 : fl.started 1 <;>
      simp_all [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
        AuthSlot.release, a₁]

private theorem IdealSessInv.duplex_step {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (hreq : (ke.req0 || ke.req1) = true)
    {e : DhExps} (he : e ∈ (dhResolveExps F κ d sim.exps).eval.support)
    (hl0 : e.exp0 < F.order d) (hl1 : e.exp1 < F.order d) :
    let step := dhMultiIdealDuplexStep F κ ∅ a e sim d ke
    let fl' := match a with
      | .inr (.release i) => if fl.started i then fl.setReleased i else fl
      | _ => fl
    IdealSessInv F d (some e) fl' kOpt step.2.1 step.2.2 ∧
      step.1 = match a with
        | .inl _ => .inl none
        | .inr (.leak i) => .inr (if fl.started i then some (shareWord F d (e.get i)) else none)
        | .inr (.release _) => .inr none := by
  let auth₁ := dhSyncAuth F ∅ { desc := d, req0 := ke.req0, req1 := ke.req1 } e
    { sim.auth with secParam := κ }
  let auth₂ := (DuplexState.routed (fun _ _ => true) ∅ a auth₁).2
  have hsyncRel : ∀ j : Fin 2, (auth₁.get j).released = true → (auth₁.get j).msg.isSome = true := by
    intro j hr
    rw [hs.syncSlot he j] at hr ⊢
    simp [(hs.msgImp j (hs.relImp j hr)).1]
  obtain ⟨hrel2, hmsg2, -, hmonoR, -⟩ := duplexRouted_props ∅ a auth₁ hsyncRel
  obtain ⟨-, -, hkF, hr0, hr1, ho0, ho1⟩ :=
    dhFlushBackdoor_empty_props (F := F) (d := d) (e := e) (ke := ke) (auth₂ := auth₂)
      (hs.keyOfReq hreq)
  dsimp only [auth₁, auth₂] at hkF hr0 hr1 ho0 ho1 hrel2 hmsg2 hmonoR
  refine ⟨⟨hs.keyEq.trans hkF.symm,
    fun _ => by simpa [dhMultiIdealDuplexStep, hkF] using hs.keyOfReq hreq,
    fun j => by
      have hreqEq : keReq (dhMultiIdealDuplexStep F κ ∅ a e sim d ke).2.2 j = keReq ke j := by
        fin_cases j <;> simp [dhMultiIdealDuplexStep, hr0, hr1]
      rw [hreqEq, ← hs.st j]
      rcases a with ⟨i, y⟩ | ⟨i | i⟩
      · rfl
      · rfl
      · dsimp only
        split_ifs <;> simp,
    fun j => hs.duplex_rel a he j,
    fun j => by
      have hstep : (dhMultiIdealDuplexStep F κ ∅ a e sim d ke).2.2.out j =
          (ke.out j || (auth₂.get (1 - j)).released) := by
        fin_cases j <;> simp [dhMultiIdealDuplexStep, KeState.out, ho0, ho1, auth₁, auth₂]
      rw [hstep, hs.out j]
      change ((sim.auth.get (1 - j)).released || (auth₂.get (1 - j)).released) =
        (auth₂.get (1 - j)).released
      cases h : (sim.auth.get (1 - j)).released
      · simp only [Bool.false_or]
      · simp only [Bool.true_or]
        exact (hmonoR (1 - j) (by rw [hs.syncSlot he (1 - j)]; exact h)).symm,
    rfl, fun e' he' => by
      obtain rfl := Option.some.inj he'
      exact ⟨hl0, hl1⟩,
    fun h => by simp [dhMultiIdealDuplexStep] at h, hrel2, fun j hm => ?_⟩, ?_⟩
  · have hmi : (auth₂.get j).msg =
        if keReq ke j then some (shareWord F d (e.get j)) else none := by
      simpa [auth₁, auth₂, hs.syncSlot he j] using hmsg2 j (Finset.notMem_empty j)
    have hreqj : keReq ke j = true := by
      by_cases hkj : keReq ke j
      · exact hkj
      · change (auth₂.get j).msg.isSome = true at hm
        simp [hmi, hkj] at hm
    refine ⟨by fin_cases j <;> simpa [dhMultiIdealDuplexStep, hr0, hr1] using hreqj,
      fun e1 he1 => by
        obtain rfl := Option.some.inj he1
        simpa [dhMultiIdealDuplexStep, auth₁, auth₂, hreqj] using hmi⟩
  · dsimp only [dhMultiIdealDuplexStep]
    rcases a with ⟨i, y⟩ | ⟨i | i⟩
    · simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
    · dsimp only
      rw [hs.st i]
      exact congrArg (Sum.inr ∘ AuthSlot.msg) (hs.syncSlot he i)
    · rfl

private theorem IdealSessInv.idle_noop {eOpt : Option DhExps} {fl : DhFlags}
    {kOpt : Option (List Bool)} {sim : DhSimState} {ke : KeState}
    (hs : IdealSessInv F d eOpt fl kOpt sim ke) (a : RoutedNetQ 2 AuthInput DuplexBackdoor)
    (hidle : (ke.req0 || ke.req1) = false) :
    DuplexState.routed (fun _ _ => true) ∅ a { sim.auth with secParam := κ } =
      (match a with
        | .inl _ => .inl none
        | .inr (.leak _) => .inr none
        | .inr (.release _) => .inr none,
      { sim.auth with secParam := κ }) := by
  have hreq := Bool.or_eq_false_iff.mp hidle
  have hslot (j : Fin 2) : sim.auth.get j = {} := by
    rcases hgj : sim.auth.get j with ⟨m, r⟩
    cases m with
    | some w =>
      have hkj := (hs.msgImp j (by simp [hgj])).1
      fin_cases j <;> simp [hreq.1, hreq.2] at hkj
    | none =>
      cases r with
      | false => rfl
      | true => simpa [hgj] using hs.relImp j (by simp [hgj])
  have ha0 : sim.auth.slot0 = {} := hslot 0
  have ha1 : sim.auth.slot1 = {} := hslot 1
  rcases a with ⟨i, x⟩ | ⟨i | i⟩
  · simp [DuplexState.routed, routedPure, routeNet, Finset.notMem_empty]
  · fin_cases i <;>
      simp [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor, ha0, ha1]
  · fin_cases i <;>
      simp [DuplexState.routed, routedPure, routeNet, DuplexState.backdoor,
        AuthSlot.release, ha0, ha1]

private structure IdealFlagInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (s0 : SID → Option DhExps) (st : DhFlagKeyState SID)
    (s2 : List (SID × DhSimState) × KeGroupMultiState F SID) : Prop where
  secEq : s2.2.secParam = κ
  extFalse : s2.2.external = false
  descEq : s2.2.desc = d
  sess : ∀ sid,
    let p := (assocGet st sid).getD ({}, none)
    IdealSessInv F d (s0 sid) p.1 p.2
      ((assocGet s2.1 sid).getD { auth := { secParam := κ } })
      ((assocGet s2.2.sessions sid).getD s2.2.emptySession)

private theorem idealFlagInv_key_step (i : Fin 2) (sid : SID)
    (s0 : SID → Option DhExps) (st : DhFlagKeyState SID)
    (sim2 : List (SID × DhSimState)) (ke2 : KeGroupMultiState F SID)
    (hinv : IdealFlagInv F κ d s0 st (sim2, ke2)) :
    ParFinStep (dhResolveExps F κ d none) (dhIdealFlagOracle F SID d false)
      (dhMultiIdealMachine F gen SID κ ∅) (IdealFlagInv F κ d) s0 st (sim2, ke2)
      (.inl (i, ⟨sid, .key⟩)) := by
  let fl := ((assocGet st sid).getD ({}, none)).1
  let ke0 := (assocGet ke2.sessions sid).getD ke2.emptySession
  have hs := hinv.sess sid
  have hkeq : ((assocGet st sid).getD ({}, none)).2 = ke0.key := hs.keyEq
  have h2 := dhMultiIdealMachine_handle_inl_key_empty (gen := gen) (κ := κ) i sid sim2 ke2
    hinv.extFalse hinv.descEq
  have hpres (k : List Bool) :
      IdealFlagInv F κ d s0 (assocSet st sid (fl.setStarted i, some k))
        (sim2,
          { ke2 with
            sessions :=
              assocSet ke2.sessions sid (KeState.input i { ke0 with key := some k }).2 }) :=
    ⟨hinv.secEq, hinv.extFalse, hinv.descEq, fun x => by
      by_cases hx : x = sid
      · subst hx
        simpa [fl, ke0, KeGroupMultiState.emptySession] using (hs.key_step i k).1
      · simpa [KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using hinv.sess x⟩
  cases hk : ke0.key with
  | some k0 =>
    have hke0 : { ke0 with key := some k0 } = ke0 := by rw [← hk]
    have hout := (hs.key_step i k0).2.symm
    rw [hke0] at hout
    refine .inl ⟨if (fl.setStarted i).released (1 - i) then some (.inr k0) else none,
      assocSet st sid (fl.setStarted i, some k0),
      (sim2, { ke2 with sessions := assocSet ke2.sessions sid (KeState.input i ke0).2 }),
      ?_, ?_, ?_⟩
    · dsimp only [dhIdealFlagOracle, StateT.run]
      simp [hkeq, hk, fl]
    · refine h2.trans ?_
      dsimp only
      simp only [show ((assocGet ke2.sessions sid).getD ke2.emptySession).key = some k0 from hk,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext hout rfl)
    · rw [← hke0]
      exact hpres k0
  | none =>
    let p : ProbComp (Option (F.Desc ⊕ List Bool) × DhFlagKeyState SID) :=
      uniformKey F d >>= fun k =>
        pure (if (fl.setStarted i).released (1 - i) then some (.inr k) else none,
          assocSet st sid (fl.setStarted i, some k))
    let g (st' : DhFlagKeyState SID) : List (SID × DhSimState) × KeGroupMultiState F SID :=
      (sim2,
        { ke2 with
          sessions := assocSet ke2.sessions sid
            (KeState.input i { ke0 with key := ((assocGet st' sid).getD ({}, none)).2 }).2 })
    refine .inr (.inl ⟨p, g, ?_, ?_, fun y hy => ?_⟩)
    · dsimp only [dhIdealFlagOracle, StateT.run, p, fl]
      simp [hkeq, hk]
    · refine h2.trans ?_
      dsimp only [p, g, fl]
      simp only [show ((assocGet ke2.sessions sid).getD ke2.emptySession).key = none from hk,
        Option.isNone_none, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map, PMF.map_comp, Function.comp_def, assocGet_assocSet_self, Option.getD_some]
      exact Probability.PMF.map_congr_on_support _ _ _ fun k _ =>
        Prod.ext (hs.key_step i k).2.symm rfl
    · supp_cases hy [p] with ⟨k, -, rfl⟩
      simpa [g] using hpres k

private theorem idealFlagInv_duplex_ready
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (st : DhFlagKeyState SID)
    (sim2 : List (SID × DhSimState)) (ke2 : KeGroupMultiState F SID)
    (hinv : IdealFlagInv F κ d s0 st (sim2, ke2))
    (hreq : (((assocGet st (routedNetSID a)).getD ({}, none)).1.started0 ||
      ((assocGet st (routedNetSID a)).getD ({}, none)).1.started1) = true) :
    ParFinStep (dhResolveExps F κ d none) (dhIdealFlagOracle F SID d false)
      (dhMultiIdealMachine F gen SID κ ∅) (IdealFlagInv F κ d) s0 st (sim2, ke2)
      (.inr (.inr (.inr a))) := by
  let sid := routedNetSID a
  let sim0 := (assocGet sim2 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet ke2.sessions sid).getD ke2.emptySession
  have hs := hinv.sess sid
  have hreqK : (ke0.req0 || ke0.req1) = true := hs.startedOr_eq.symm.trans hreq
  refine .inr (.inr ⟨sid, fun e => dhFlagDuplexRes F d st a (some e),
    fun e =>
      let res := dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) e sim0 d ke0
      (assocSet sim2 sid res.2.1, { ke2 with sessions := assocSet ke2.sessions sid res.2.2 }),
    ?_, ?_, fun y hy => ?_⟩)
  · dsimp only [dhIdealFlagOracle, dhFlagDuplexNeedQuery, StateT.run, sid]
    simp [hreq]
  · refine (dhMultiIdealMachine_handle_inr_inr_inr_empty (gen := gen) a sim2 ke2
      hinv.secEq hinv.descEq).trans ?_
    dsimp only
    simp only [show (((assocGet ke2.sessions (routedNetSID a)).getD ke2.emptySession).req0 ||
      ((assocGet ke2.sessions (routedNetSID a)).getD ke2.emptySession).req1) = true from hreqK,
      ↓reduceIte]
    rw [eval_dhResolveExps_eq_map_fst_parFinLazy (κ := κ) sid s0 sim0.exps hs.expsEq hs.expsLt,
      PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    obtain ⟨-, he, hl0, hl1, -⟩ :=
      mem_support_parFinLazy_dhResolveExps hs.expsEq hs.expsLt hy
    refine Prod.ext ?_ rfl
    have hout := (hs.duplex_step (routedNetToSingle a) hreqK he hl0 hl1).2
    change Sum.inr (Sum.inr (dhMultiIdealDuplexStep F κ ∅ (routedNetToSingle a) y.1
      ((assocGet (sim2, ke2).1 sid).getD { auth := { secParam := κ } }) d
      ((assocGet (sim2, ke2).2.sessions sid).getD (sim2, ke2).2.emptySession)).1) = _
    rw [hout]
    dsimp only [dhFlagDuplexRes]
    cases routedNetToSingle a with
    | inl _ => rfl
    | inr b =>
      cases b with
      | leak i => by_cases hsi : ((assocGet st sid).getD ({}, none)).1.started i <;>
          simp [sid, hsi]
      | release _ => rfl
  · obtain ⟨hupd, he, hl0, hl1, -⟩ :=
      mem_support_parFinLazy_dhResolveExps hs.expsEq hs.expsLt hy
    refine ⟨hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_⟩
    by_cases hx : x = sid
    · subst hx
      have hself := (hs.duplex_step (routedNetToSingle a) hreqK he hl0 hl1).1
      rw [hupd, Function.update_self]
      dsimp only [dhFlagDuplexRes]
      cases hto : routedNetToSingle a with
      | inl _ => simpa [hto, sim0, ke0, sid, KeGroupMultiState.emptySession] using hself
      | inr b =>
        cases b with
        | leak i => simpa [hto, sim0, ke0, sid, KeGroupMultiState.emptySession] using hself
        | release i =>
          by_cases hsi : ((assocGet st sid).getD ({}, none)).1.started i <;>
            simpa [hto, sim0, ke0, sid, KeGroupMultiState.emptySession, hsi] using hself
    · have hstNe : assocGet (dhFlagDuplexRes F d st a (some y.1)).2 x = assocGet st x := by
        dsimp only [dhFlagDuplexRes]
        cases routedNetToSingle a with
        | inl _ => rfl
        | inr b =>
          cases b with
          | leak _ => rfl
          | release i =>
            dsimp only [sid] at hx ⊢
            split_ifs <;> simp [assocGet_assocSet_ne _ hx]
      simpa only [hupd, Function.update_of_ne hx, hstNe, KeGroupMultiState.emptySession,
        assocGet_assocSet_ne _ hx] using hinv.sess x

private theorem idealFlagInv_duplex_idle
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (st : DhFlagKeyState SID)
    (sim2 : List (SID × DhSimState)) (ke2 : KeGroupMultiState F SID)
    (hinv : IdealFlagInv F κ d s0 st (sim2, ke2))
    (hreqF : (((assocGet st (routedNetSID a)).getD ({}, none)).1.started0 ||
      ((assocGet st (routedNetSID a)).getD ({}, none)).1.started1) = false) :
    ParFinStep (dhResolveExps F κ d none) (dhIdealFlagOracle F SID d false)
      (dhMultiIdealMachine F gen SID κ ∅) (IdealFlagInv F κ d) s0 st (sim2, ke2)
      (.inr (.inr (.inr a))) := by
  let sid := routedNetSID a
  let sim0 := (assocGet sim2 sid).getD { auth := { secParam := κ } }
  let ke0 := (assocGet ke2.sessions sid).getD ke2.emptySession
  have hs := hinv.sess sid
  have hreqKF : (ke0.req0 || ke0.req1) = false := hs.startedOr_eq.symm.trans hreqF
  have hnoop := hs.idle_noop (κ := κ) (routedNetToSingle a) hreqKF
  let step := DuplexState.routed (fun _ _ => true) ∅ (routedNetToSingle a)
    { sim0.auth with secParam := κ }
  let sessInit := assocSet ke2.sessions sid ke0
  have hidleRes := dhFlagDuplexRes_of_idle (F := F) (d := d) st a hreqF
  refine .inl ⟨(dhFlagDuplexRes F d st a none).1, st,
    (assocSet sim2 sid { sim0 with auth := step.2 }, { ke2 with sessions := sessInit }),
    ?_, ?_, ⟨hinv.secEq, hinv.extFalse, hinv.descEq, fun x => ?_⟩⟩
  · dsimp only [dhIdealFlagOracle, dhFlagDuplexNeedQuery, StateT.run]
    simp only [hreqF, Bool.false_eq_true, ↓reduceIte, hidleRes]
  · refine (dhMultiIdealMachine_handle_inr_inr_inr_empty (gen := gen) a sim2 ke2
      hinv.secEq hinv.descEq).trans ?_
    dsimp only
    simp only [show (((assocGet ke2.sessions (routedNetSID a)).getD ke2.emptySession).req0 ||
      ((assocGet ke2.sessions (routedNetSID a)).getD ke2.emptySession).req1) = false from hreqKF,
      Bool.false_eq_true, ↓reduceIte]
    refine congrArg (fun r => PMF.pure (r,
      (assocSet sim2 sid { sim0 with auth := step.2 }, { ke2 with sessions := sessInit }))) ?_
    rw [congrArg Prod.fst hidleRes]
    exact congrArg (Sum.inr ∘ Sum.inr) (congrArg Prod.fst hnoop)
  · by_cases hx : x = sid
    · subst hx
      have hauth : step.2 = { sim0.auth with secParam := κ } := congrArg Prod.snd hnoop
      simp only [sessInit, assocGet_assocSet_self, Option.getD_some, hauth]
      exact ⟨hs.keyEq, hs.keyOfReq, hs.st,
        fun j => (hs.rel j).trans (by fin_cases j <;> rfl),
        fun j => (hs.out j).trans (by fin_cases j <;> rfl),
        hs.expsEq, hs.expsLt, hs.noneAuth,
        fun j hr => hs.relImp j (by fin_cases j <;> exact hr),
        fun j hm => hs.msgImp j (by fin_cases j <;> exact hm)⟩
    · simpa only [sessInit, KeGroupMultiState.emptySession, assocGet_assocSet_ne _ hx] using
        hinv.sess x

private theorem idealFlagInv_step (s0 : SID → Option DhExps) (st : DhFlagKeyState SID)
    (sim2 : List (SID × DhSimState)) (ke2 : KeGroupMultiState F SID)
    (hinv : IdealFlagInv F κ d s0 st (sim2, ke2))
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID) :
    ParFinStep (dhResolveExps F κ d none) (dhIdealFlagOracle F SID d false)
      (dhMultiIdealMachine F gen SID κ ∅) (IdealFlagInv F κ d) s0 st (sim2, ke2) q := by
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨u | a⟩
  · cases inp with
    | params =>
      refine .inl ⟨some (.inl d), st, (sim2, ke2), rfl, ?_, hinv⟩
      rw [dhMultiIdealMachine_handle_inl_params F gen κ ∅ (Finset.notMem_empty i) sid sim2 ke2,
        hinv.descEq]
      rfl
    | key => exact idealFlagInv_key_step i sid s0 st sim2 ke2 hinv
  · refine .inl ⟨.inl none, st, (sim2, ke2), rfl, ?_, hinv⟩
    uc_norm [dhMultiIdealMachine_handle_inr_inl F gen κ ∅ i req (sim2, ke2)]
  · cases u
    refine .inl ⟨.inr (.inl (some d)), st, (sim2, ke2), rfl, ?_, hinv⟩
    rw [dhMultiIdealMachine_handle_inr_inr_inl F gen κ ∅ sim2 ke2, hinv.descEq]
    rfl
  · cases hreq : (((assocGet st (routedNetSID a)).getD ({}, none)).1.started0 ||
        ((assocGet st (routedNetSID a)).getD ({}, none)).1.started1)
    · exact idealFlagInv_duplex_idle a s0 st sim2 ke2 hinv hreq
    · exact idealFlagInv_duplex_ready a s0 st sim2 ke2 hinv hreq

private theorem eval_runFrom_dhMultiIdealMachine_eq_flag {β : Type}
    (prog : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β) :
    (Machine.closeEval ((dhMultiIdealMachine F gen SID κ ∅).runFrom prog
      ([], { secParam := κ, external := false, desc := d, sessions := [] }))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhIdealFlagOracle F SID d false).runFrom prog [])
        (fun _ => none))).map (fun ((b, _), _) => b) := by
  symm
  exact eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none)) (dhIdealFlagOracle F SID d false)
    (dhMultiIdealMachine F gen SID κ ∅) (IdealFlagInv F κ d)
    (fun s0 st s2 hinv q => idealFlagInv_step s0 st s2.1 s2.2 hinv q)
    prog (fun _ => none) []
    ([], { secParam := κ, external := false, desc := d, sessions := [] })
    { secEq := rfl, extFalse := rfl, descEq := rfl
      sess := fun _ =>
        ⟨rfl, fun h => by simp [KeGroupMultiState.emptySession] at h,
          fun j => by fin_cases j <;> rfl,
          fun j => by fin_cases j <;> rfl,
          fun j => by fin_cases j <;> rfl,
          rfl, fun _ h => by simp at h, fun _ => ⟨rfl, rfl⟩,
          fun j h => by fin_cases j <;> simp at h,
          fun j h => by fin_cases j <;> simp at h⟩ }

/-! ### Hop 2: shift discarded `(sid, ())` queries from duplex calls to `.key` -/

private theorem eval_runFrom_dhIdealFlagOracle_eager {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (st : DhFlagKeyState SID) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhIdealFlagOracle F SID d true).runFrom cont st) s0)).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhIdealFlagOracle F SID d false).runFrom cont st) s0)).map Prod.fst := by
  have hdisc (sid : SID)
      (p : ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhExps))
        (β × DhFlagKeyState SID))
      (s : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State) :=
    eval_runFrom_parFinLazy_discard_query
      (M₀ := dhUnitResource (dhResolveExps F κ d none)) id (fun _ => rfl) sid p s
  induction cont using OracleComp.induction generalizing s0 st with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhIdealFlagOracle F SID d true),
        runFrom_coin_eq (dhIdealFlagOracle F SID d false)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 st
    · rw [runFrom_query_bind (dhIdealFlagOracle F SID d true),
        runFrom_query_bind (dhIdealFlagOracle F SID d false)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 st
        | key =>
          dsimp only [dhIdealFlagOracle, StateT.run]
          cases hk : ((assocGet st sid).getD ({}, none)).2 with
          | some k0 =>
            simp only [bind_assoc, pure_bind, ↓reduceIte, Bool.false_eq_true]
            exact (hdisc sid _ s0).trans (ih _ s0 _)
          | none =>
            simp only [bind_assoc, pure_bind, ↓reduceIte, Bool.false_eq_true]
            rw [Machine.closeEval_runFrom_sample_bind, Machine.closeEval_runFrom_sample_bind,
              PMF.map_bind, PMF.map_bind]
            exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ =>
              (hdisc sid _ s0).trans (ih _ s0 _)
      · exact ih (.inl none) s0 st
      · exact ih (.inr (.inl (some d))) s0 st
      · dsimp only [dhIdealFlagOracle, StateT.run]
        let sid := routedNetSID a
        cases hT :
            dhFlagDuplexNeedQuery true ((assocGet st (routedNetSID a)).getD ({}, none)).1 a with
        | true =>
          have hF : dhFlagDuplexNeedQuery false
              ((assocGet st (routedNetSID a)).getD ({}, none)).1 a = true :=
            dhFlagDuplexNeedQuery_mono hT
          simp only [hF, ↓reduceIte, bind_assoc, pure_bind]
          uc_norm
          exact Probability.PMF.bind_congr_on_support _ _ _ fun y _ => ih _ y.2 _
        | false =>
          cases hF : dhFlagDuplexNeedQuery false
              ((assocGet st (routedNetSID a)).getD ({}, none)).1 a with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
            exact ih _ s0 _
          | true =>
            have hind (e : DhExps) := dhFlagDuplexRes_indep (F := F) (d := d) st a e hT
            simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, hind]
            exact (ih _ s0 _).trans (hdisc sid _ s0).symm

/-! ### Hop 3: couple `dhIdealFlagOracle true` with `dhMultiMappedOracle (dhRandomTripleOfPair)` -/

private structure PairCoupleInv {SID : Type} [DecidableEq SID]
    (s0E : SID → Option DhExps) (st : DhFlagKeyState SID)
    (s0P : SID → Option (DhExps × List Bool)) (flMap : List (SID × DhFlags)) : Prop where
  flEq : ∀ sid, ((assocGet st sid).getD ({}, none)).1 = (assocGet flMap sid).getD {}
  sync : ∀ sid,
    if ((assocGet st sid).getD ({}, none)).1.started0 ||
        ((assocGet st sid).getD ({}, none)).1.started1 then
      ∃ e k, ((assocGet st sid).getD ({}, none)).2 = some k ∧
        s0E sid = some e ∧ s0P sid = some (e, k)
    else
      ((assocGet st sid).getD ({}, none)).2 = none ∧ s0E sid = none ∧ s0P sid = none

private theorem pairCouple_key_preserves (i : Fin 2) (sid : SID)
    {s0E : SID → Option DhExps} {st : DhFlagKeyState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : PairCoupleInv s0E st s0P flMap) (e : DhExps) (k : List Bool) :
    let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
    PairCoupleInv (Function.update s0E sid (some e)) (assocSet st sid (fl₁, some k))
      (Function.update s0P sid (some (e, k))) (assocSet flMap sid fl₁) :=
  { flEq := fun x => by by_cases hx : x = sid <;> simp [hx, hinv.flEq x]
    sync := fun x => by
      by_cases hx : x = sid
      · subst hx
        have hor : ((((assocGet flMap x).getD {}).setStarted i).started0 ||
            (((assocGet flMap x).getD {}).setStarted i).started1) = true := by
          fin_cases i <;> simp
        simp [hor]
      · simpa [hx] using hinv.sync x }

private theorem pairCouple_release_preserves (i : Fin 2) (sid : SID)
    {s0E : SID → Option DhExps} {st : DhFlagKeyState SID}
    {s0P : SID → Option (DhExps × List Bool)} {flMap : List (SID × DhFlags)}
    (hinv : PairCoupleInv s0E st s0P flMap) :
    let fl := (assocGet flMap sid).getD {}
    let kOpt := ((assocGet st sid).getD ({}, none)).2
    PairCoupleInv s0E (assocSet st sid (fl.setReleased i, kOpt))
      s0P (assocSet flMap sid (fl.setReleased i)) :=
  { flEq := fun x => by by_cases hx : x = sid <;> simp [hx, hinv.flEq x]
    sync := fun x => by
      by_cases hx : x = sid
      · subst hx
        have hor : (((assocGet flMap x).getD {}).setReleased i).started0 =
              ((assocGet st x).getD ({}, none)).1.started0 ∧
            (((assocGet flMap x).getD {}).setReleased i).started1 =
              ((assocGet st x).getD ({}, none)).1.started1 := by
          rw [hinv.flEq x]
          fin_cases i <;> exact ⟨rfl, rfl⟩
        simpa [hor.1, hor.2] using hinv.sync x
      · simpa [hx] using hinv.sync x }

private theorem eval_runFrom_dhIdealFlagOracle_eq_pair {β : Type}
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0E : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhResolveExps F κ d none)).State)
    (st : DhFlagKeyState SID)
    (s0P : (SSP.parFinLazy fun _ : SID => dhUnitResource (dhIdealPairDraw F κ d)).State)
    (flMap : List (SID × DhFlags)) (hinv : PairCoupleInv s0E st s0P flMap) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhIdealFlagOracle F SID d true).runFrom cont st) s0E)).map (fun ((b, _), _) => b) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhIdealPairDraw F κ d)).runFrom
        ((dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d).runFrom cont flMap) s0P)).map
        (fun ((b, _), _) => b) := by
  induction cont using OracleComp.induction generalizing s0E st s0P flMap with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhIdealFlagOracle F SID d true),
        runFrom_coin_eq (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0E st s0P flMap hinv
    · rw [runFrom_query_bind (dhIdealFlagOracle F SID d true),
        runFrom_query_bind (dhMultiMappedOracle F SID (dhRandomTripleOfPair F d) d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0E st s0P flMap hinv
        | key =>
          have hfl := hinv.flEq sid
          have hsync := hinv.sync sid
          rw [dhIdealFlagOracle_handle_key_true, dhMultiMappedOracle_handle_key]
          cases hact : (((assocGet st sid).getD ({}, none)).1.started0 ||
              ((assocGet st sid).getD ({}, none)).1.started1) with
          | true =>
            simp only [hact, ↓reduceIte] at hsync
            obtain ⟨e0, k0, hk0, hsE0, hsP0⟩ := hsync
            uc_norm [hk0, hfl, closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0,
              closeEval_parFinLazy_unitResource_some _ sid s0P (e0, k0) hsP0]
            exact ih _ _ _ _ _ (pairCouple_key_preserves i sid hinv e0 k0)
          | false =>
            simp only [hact, Bool.false_eq_true, ↓reduceIte] at hsync
            obtain ⟨hkn, hsEn, hsPn⟩ := hsync
            have hid : (dhIdealPairDraw F κ d).eval = (uniformKey F d).eval.bind fun k =>
                (dhResolveExps F κ d none).eval.bind fun e => PMF.pure (e, k) := by
              simp only [dhIdealPairDraw, ProbComp.eval_bind, ProbComp.eval_pure]
              exact PMF.bind_comm _ _ _
            uc_norm [hkn, hfl, closeEval_parFinLazy_unitResource_none _ sid s0P hsPn, hid]
            peel_binds kVal
            uc_norm [closeEval_parFinLazy_unitResource_none _ sid s0E hsEn]
            peel_binds eVal
            exact ih _ _ _ _ _ (pairCouple_key_preserves i sid hinv eVal kVal)
      · exact ih (.inl none) s0E st s0P flMap hinv
      · exact ih (.inr (.inl (some d))) s0E st s0P flMap hinv
      · rcases a with ⟨i, x⟩ | ⟨sid, b⟩
        · exact ih (.inr (.inr (.inl none))) s0E st s0P flMap hinv
        · have hfl := hinv.flEq sid
          cases b with
          | leak i =>
            rw [dhIdealFlagOracle_handle_leak_true, dhMultiMappedOracle_handle_leak, hfl]
            cases hst : ((assocGet flMap sid).getD {}).started i with
            | true =>
              have hact : (((assocGet st sid).getD ({}, none)).1.started0 ||
                  ((assocGet st sid).getD ({}, none)).1.started1) = true := by
                rw [hfl]
                fin_cases i <;> simp_all
              have hsync := hinv.sync sid
              simp only [hact, ↓reduceIte] at hsync
              obtain ⟨e0, k0, -, hsE0, hsP0⟩ := hsync
              uc_norm [hst, ↓reduceIte,
                closeEval_parFinLazy_unitResource_some _ sid s0E e0 hsE0,
                closeEval_parFinLazy_unitResource_some _ sid s0P (e0, k0) hsP0,
                (Function.update_eq_self_iff (f := (s0E : SID → Option DhExps))).mpr hsE0.symm,
                (Function.update_eq_self_iff
                  (f := (s0P : SID → Option (DhExps × List Bool)))).mpr hsP0.symm]
              have hsh : (dhRandomTripleOfPair F d (e0, k0)).share i = shareWord F d (e0.get i) :=
                by fin_cases i <;> rfl
              rw [hsh]
              exact ih _ s0E st s0P flMap hinv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact ih (.inr (.inr (.inr none))) s0E st s0P flMap hinv
          | release i =>
            rw [dhIdealFlagOracle_handle_release_true, dhMultiMappedOracle_handle_release]
            simp only [pure_bind, hfl]
            cases hst : ((assocGet flMap sid).getD {}).started i with
            | true =>
              simp only [↓reduceIte]
              exact ih _ s0E _ s0P _ (pairCouple_release_preserves i sid hinv)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih _ s0E st s0P flMap hinv

end

/-- Exact all-honest (`C = ∅`) ideal-world execution equals the `parFinLazy` `dhRandomTriple` tuple
world. -/
theorem eval_exec_dhMultiIdeal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRandomTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_compSim (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID) A ∅ Z κ aux]
  set Z' := absorbAdversary ∅ A Z κ aux
  have hinitI : (dhMultiIdealMachine F gen SID κ ∅).init =
      (fun d => (([] : List (SID × DhSimState)),
        ({ secParam := κ, external := false, desc := d,
           sessions := [] } : KeGroupMultiState F SID))) <$>
        gen κ := by
    uc_norm [dhMultiIdealMachine, execMachine, dhMultiSim, liftAdversary, Machine.liftRight,
      Machine.comp, corruptRouter, fkeGroupMulti, IdealFunctionality.toProtocol, bind_pure_comp,
      ne_eq, not_true_eq_false, decide_false]
  rw [exec, Machine.eval_run_eq_bind_closeEval, hinitI]
  uc_norm
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have h1 := eval_runFrom_dhMultiIdealMachine_eq_flag (F := F) (gen := gen) (κ := κ) (d := d) Z'
  have h2 := congrArg (PMF.map Prod.fst)
    (eval_runFrom_dhIdealFlagOracle_eager (F := F) (κ := κ) (d := d) Z' (fun _ => none) []).symm
  simp only [PMF.map_comp, Function.comp_def] at h2
  have h3 := eval_runFrom_dhIdealFlagOracle_eq_pair (F := F) (κ := κ) (d := d) Z'
    (fun _ => none) [] (fun _ => none) [] ⟨fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have h4 := eval_runFrom_parFinLazy_map_unitResource F d (dhIdealPairDraw F κ d)
    (dhRandomTriple F κ d) (dhRandomTripleOfPair F d) eval_dhRandomTriple_eq_pair Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  rw [eval_parFinLazy_comp_eq_run (dhRandomTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  exact h1.trans (h2.trans (h3.trans h4))

end Cslib.Crypto.Protocols.UC
