/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.JointState
public import Cslib.Foundations.Data.Nat.PolynomialBound
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial

/-!
# Dynamic-SID Multi-Session Wrapper for Fixed-Length String OT from Bit OT

This module bridges dynamic-SID composition (`UC.composeDyn`) to the lazy multi-session ideal
functionality `IdealFunctionality.multiSession` (`JointState.lean`):

1. **Generic exact `0`-error wrapper for deterministic ideal functionalities:**
   `dynMultiSessionHybrid SID n SubIn SubOut` is a stateless `1`-call `DynHybridProtocol` that
   routes each party input `(i, ⟨sid, x⟩)` to dynamic subroutine session `sid`. For any pure
   deterministic ideal functionality `F`, `composeDyn (dynMultiSessionHybrid ...) F.toProtocol`
   realizes `F.multiSession SID` with exact `0` statistical error
   (`realizesWithin_dynMultiSession_of_pure`).
2. **Dynamic multi-session fixed-length string OT from bit OT:**
   Instantiating `F = fotFixedLen len` and replacing each dynamic session with `stringOTProtocol`
   via `Realizes.composeDyn_trans` and `realizes_stringOT` yields `dynStringOTProtocol SID len`
   unconditionally realizing `(fotFixedLen len).multiSession SID` from `fot Bool` whenever `len` is
   polynomially bounded (`realizes_dynStringOT_of_fot`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynMultiSessionHybrid`: stateless dynamic-SID routing hybrid protocol.
* `Cslib.Crypto.Protocols.UC.dynStringOTProtocol`: dynamic-SID `fot Bool`-hybrid protocol
  implementing `(fotFixedLen len).multiSession SID`.

## Main results

* `Cslib.Crypto.Protocols.UC.dynMultiSessionHybrid_polyBounded`: constant call budget `1`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_dynMultiSession_of_pure`,
  `Cslib.Crypto.Protocols.UC.realizes_dynMultiSession_of_pure`: exact `0`-error realization of
  `F.multiSession SID` by `composeDyn (dynMultiSessionHybrid ...) F.toProtocol`.
* `Cslib.Crypto.Protocols.UC.dynStringOTProtocol_polyBounded`: polynomial call budget for
  `dynStringOTProtocol SID len`.
* `Cslib.Crypto.Protocols.UC.realizes_dynStringOT_of_fot`: unconditional UC realization of
  `(fotFixedLen len).multiSession SID` from `fot Bool` for polynomially bounded `len`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC realization, dummy adversary,
  and multi-session composition in this library's call-bounded static-corruption port model.
* [R. Canetti, T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003]: multi-session
  extension `IdealFunctionality.multiSession`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal

/-! ### Stateless dynamic-SID wrapper realizing `F.multiSession SID` -/

/-- Stateless `1`-call `DynHybridProtocol` forwarding party input `(i, ⟨sid, x⟩)` directly to
dynamic subroutine session `sid` at party port `i`. -/
@[expose] def dynMultiSessionHybrid (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    DynHybridProtocol SID n (SubSessionInput SID SubIn) SubOut Empty Empty SubIn SubOut :=
  fun _ _ =>
    { State := Unit
      init := pure ()
      handle
        | .inl (i, req) => StateT.lift <|
            ProbOracleComp.query (spec := dynPartySpec SID n SubIn SubOut) ⟨req.ssid, i, req.input⟩
        | .inr e => Empty.elim e }

/-- `dynMultiSessionHybrid` makes at most `1` subroutine call per activation. -/
theorem dynMultiSessionHybrid_polyBounded (SID : Type) (n : ℕ) (SubIn SubOut : Type) :
    (dynMultiSessionHybrid SID n SubIn SubOut).PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q _ => ?_⟩
  rcases q with ⟨i, req⟩ | e
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact Empty.elim e

private def dynMultiSessionSim (SID : Type) (n : ℕ) (SubIn SubOut BackQ BackR : Type)
    (fallback : ℕ → Finset (Fin n) → BackQ → BackR) :
    Adversary n
      (RoutedNetQ n (SubSessionInput SID SubIn) (DynNetQ SID Empty (RoutedNetQ n SubIn BackQ)))
      (RoutedNetR SubOut (Empty ⊕ RoutedNetR SubOut BackR))
      (RoutedNetQ n (SubSessionInput SID SubIn) (SubSessionBackdoor SID BackQ))
      (RoutedNetR SubOut BackR) :=
  fun κ C =>
    { State := Unit
      init := pure ()
      handle
        | .inl _ => pure (.inl none)
        | .inr (.outer e) => Empty.elim e
        | .inr (.sub sid (.inl (i, x))) => fun _ =>
          if i ∈ C then do
            let r ← ProbOracleComp.query
              (spec := netSpec
                (RoutedNetQ n (SubSessionInput SID SubIn) (SubSessionBackdoor SID BackQ))
                (RoutedNetR SubOut BackR))
              (.inl (i, ⟨sid, x⟩))
            match r with
            | .inl out => return (.inr (.inr (.inl out)), ())
            | .inr _ => return (.inr (.inr (.inl none)), ())
          else return (.inr (.inr (.inl none)), ())
        | .inr (.sub sid (.inr bq)) => fun _ => do
          let r ← ProbOracleComp.query
            (spec := netSpec
              (RoutedNetQ n (SubSessionInput SID SubIn) (SubSessionBackdoor SID BackQ))
              (RoutedNetR SubOut BackR))
            (.inr ⟨sid, bq⟩)
          match r with
          | .inr out => return (.inr (.inr (.inr out)), ())
          | .inl _ => return (.inr (.inr (.inr (fallback κ C bq))), ()) }

private theorem dynMultiSessionSim_polyBounded (SID : Type) (n : ℕ)
    (SubIn SubOut BackQ BackR : Type) (fallback : ℕ → Finset (Fin n) → BackQ → BackR) :
    (dynMultiSessionSim SID n SubIn SubOut BackQ BackR fallback).PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨.pure _ _, fun q _ => ?_⟩
  rcases q with _ | e | ⟨_, ⟨_, _⟩ | _⟩
  · exact .pure _ _
  · exact Empty.elim e
  · dsimp only [dynMultiSessionSim, StateT.run]
    split_ifs
    · exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => by
        cases r <;> exact .pure _ _).mono (by omega)
    · exact .pure _ _
  · dsimp only [dynMultiSessionSim, StateT.run]
    exact ((OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 0) fun r => by
      cases r <;> exact .pure _ _).mono (by omega)

/-- When both session initialization and the per-session step are pure, `lazySessionStep` reduces
to a single pure update of `sessions` at `sid`. -/
theorem lazySessionStep_pure {SID FState S α : Type} [DecidableEq SID]
    {initSt : FState} {f : FState → α × FState}
    {init : ProbComp FState} {step : StateT FState ProbComp α}
    (hinit : init = pure initSt) (hstep : ∀ st, step.run st = pure (f st))
    (sid : SID) (sessions : SID → Option FState) (wrap : (SID → Option FState) → S) :
    lazySessionStep init step sid sessions wrap =
      let res := f ((sessions sid).getD initSt)
      pure (res.1, wrap (Function.update sessions sid (some res.2))) := by
  dsimp only [lazySessionStep]
  cases sessions sid <;> simp [hinit, hstep]

/-- Updating a lazy `Option`-valued session table with `some st` and defaulting with `initSt` equals
updating the defaulted table directly, across any two `DecidableEq SID` instances. -/
theorem fun_getD_update {SID α : Type} {d₁ : DecidableEq SID} [d₂ : DecidableEq SID] (initSt : α)
    (sessions : SID → Option α) (sid : SID) (st : α) :
    (fun s => (@Function.update _ _ d₁ sessions sid (some st) s).getD initSt) =
      @Function.update _ _ d₂ (fun s => (sessions s).getD initSt) sid st := by
  funext s
  by_cases hs : s = sid <;> simp [hs]

private theorem dynHybrid_runCall {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S : Type} (C : Finset (Fin n)) (st0 : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S) (onBack : BackQ → S → BackR × S)
    (κ : ℕ) (i : Fin n) (req : SubSessionInput SID SubIn) (sub : SID → S) :
    Machine.closeEval ((eagerDynSessionRouter C st0 onIn onBack).runFrom
        (((dynHybridWrap (NQ := RoutedNetQ n SubIn BackQ) (NR := RoutedNetR SubOut BackR)
          (dynMultiSessionHybrid SID n SubIn SubOut κ C)).handle (.inl (i, req))).run ()) sub) =
      if i ∈ C then PMF.pure ((none, ()), sub)
      else
        let p := onIn i req.input (sub req.ssid)
        PMF.pure ((p.1, ()), Function.update sub req.ssid p.2) := by
  dsimp only [dynHybridWrap, dynMultiSessionHybrid, StateT.run, StateT.lift]
  by_cases hi : i ∈ C <;>
    uc_norm! [map_eq_bind_pure_comp, liftDynParty_bind, liftDynParty_query, liftDynParty_pure,
      runFrom_eagerDynSessionRouter_query_inl, hi, ite_true, ite_false]

private theorem dynHybrid_runSub {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR S : Type} (C : Finset (Fin n)) (st0 : S)
    (onIn : Fin n → SubIn → S → Option SubOut × S) (onBack : BackQ → S → BackR × S)
    (κ : ℕ) (sid : SID) (rq : RoutedNetQ n SubIn BackQ) (sub : SID → S) :
    Machine.closeEval ((eagerDynSessionRouter C st0 onIn onBack).runFrom
        (((dynHybridWrap (NQ := RoutedNetQ n SubIn BackQ) (NR := RoutedNetR SubOut BackR)
          (dynMultiSessionHybrid SID n SubIn SubOut κ C)).handle (.inr (.sub sid rq))).run ())
        sub) =
      let p := routedPure C onIn onBack rq (sub sid)
      PMF.pure ((Sum.inr p.1, ()), Function.update sub sid p.2) := by
  uc_norm! [dynHybridWrap, dynMultiSessionHybrid, runFrom_eagerDynSessionRouter_query_inr]

private theorem dynMultiSession_step_sub {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (initSt : ℕ → Finset (Fin n) → F.State)
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : BackQ → F.State → BackR × F.State)
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (κ : ℕ) (C : Finset (Fin n)) (sid : SID) (rq : RoutedNetQ n SubIn BackQ)
    (sF : MultiSessionState n SID F.State) (hκ : sF.secParam = κ) (hC : sF.corrupted = C)
    (hi0 : F.init sF.secParam sF.corrupted = pure (initSt κ C)) :
    ∃ r sF',
      Machine.closeEval (((execMachine (F.multiSession SID).toProtocol
          (dynMultiSessionSim SID n SubIn SubOut BackQ BackR
            (fun κ' C' bq => (onBack bq (initSt κ' C')).1)) κ C).handle
          (.inr (.inr (.sub sid rq)))).run ((), sF)) = PMF.pure (r, ((), sF')) ∧
      Machine.closeEval (((corruptRouter C
          ((dynHybridWrap (dynMultiSessionHybrid SID n SubIn SubOut κ C)).comp
            (eagerDynSessionRouter C (initSt κ C) onIn onBack))).handle
          (.inr (.inr (.sub sid rq)))).run
          ((), fun s => (sF.sessions s).getD (initSt κ C))) =
        PMF.pure (r, ((), fun s => (sF'.sessions s).getD (initSt κ C))) ∧
      sF'.secParam = κ ∧ sF'.corrupted = C := by
  rcases rq with ⟨i, x⟩ | bq
  · by_cases hi : i ∈ C
    · let res := onIn i x ((sF.sessions sid).getD (initSt κ C))
      refine ⟨.inr (.inr (.inl res.1)),
        { sF with sessions := Function.update sF.sessions sid (some res.2) }, ?_, ?_, hκ, hC⟩
      · refine (closeEval_execMachine_ideal_inr _ _ _ _ _ _ _).trans ?_
        dsimp only [dynMultiSessionSim, StateT.run]
        simp only [hi, ↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, idealNetOracle_inl, IdealFunctionality.multiSession,
          StateT.run, lazySessionStep_pure hi0 (hIn i x), ProbComp.eval_pure, PMF.pure_bind,
          PMF.pure_map]
        rfl
      · refine (closeEval_corruptRouter_inr_inr _ _ _ _).trans ?_
        refine (congrArg (PMF.map _) ((Machine.closeEval_comp_handle _ _ _ _ _).trans
          (congrArg (PMF.map _) (dynHybrid_runSub C _ onIn onBack κ sid _ _)))).trans ?_
        simp only [routedPure_inl, hi, ↓reduceIte, res, fun_getD_update]
        exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
    · refine ⟨.inr (.inr (.inl none)), sF, ?_, ?_, hκ, hC⟩
      · refine (closeEval_execMachine_ideal_inr _ _ _ _ _ _ _).trans ?_
        dsimp only [dynMultiSessionSim, StateT.run]
        simp only [hi, ↓reduceIte]
        exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ _)).trans (PMF.pure_map _ _)
      · refine (closeEval_corruptRouter_inr_inr _ _ _ _).trans ?_
        refine (congrArg (PMF.map _) ((Machine.closeEval_comp_handle _ _ _ _ _).trans
          (congrArg (PMF.map _) (dynHybrid_runSub C _ onIn onBack κ sid _ _)))).trans ?_
        simp only [routedPure_inl, hi, ↓reduceIte, Function.update_eq_self]
        exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  · let res := onBack bq ((sF.sessions sid).getD (initSt κ C))
    refine ⟨.inr (.inr (.inr res.1)),
      { sF with sessions := Function.update sF.sessions sid (some res.2) }, ?_, ?_, hκ, hC⟩
    · refine (closeEval_execMachine_ideal_inr _ _ _ _ _ _ _).trans ?_
      dsimp only [dynMultiSessionSim, StateT.run]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, idealNetOracle_inr, IdealFunctionality.multiSession,
        StateT.run, lazySessionStep_pure hi0 (hBack bq), ProbComp.eval_pure, PMF.pure_bind,
        PMF.pure_map]
      rfl
    · refine (closeEval_corruptRouter_inr_inr _ _ _ _).trans ?_
      refine (congrArg (PMF.map _) ((Machine.closeEval_comp_handle _ _ _ _ _).trans
        (congrArg (PMF.map _) (dynHybrid_runSub C _ onIn onBack κ sid _ _)))).trans ?_
      simp only [routedPure_inr, res, fun_getD_update]
      exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)

private theorem dynMultiSession_step {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (initSt : ℕ → Finset (Fin n) → F.State)
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : BackQ → F.State → BackR × F.State)
    (hinitF : ∀ κ C, F.init κ C = pure (initSt κ C))
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × SubSessionInput SID SubIn) ⊕
      RoutedNetQ n (SubSessionInput SID SubIn) (DynNetQ SID Empty (RoutedNetQ n SubIn BackQ)))
    (sF : MultiSessionState n SID F.State) (hκ : sF.secParam = κ) (hC : sF.corrupted = C) :
    ∃ r sF',
      Machine.closeEval (((execMachine (F.multiSession SID).toProtocol
          (dynMultiSessionSim SID n SubIn SubOut BackQ BackR
            (fun κ' C' bq => (onBack bq (initSt κ' C')).1)) κ C).handle q).run
          ((), sF)) = PMF.pure (r, ((), sF')) ∧
      Machine.closeEval (((corruptRouter C
          ((dynHybridWrap (dynMultiSessionHybrid SID n SubIn SubOut κ C)).comp
            (eagerDynSessionRouter C (initSt κ C) onIn onBack))).handle q).run
          ((), fun sid => (sF.sessions sid).getD (initSt κ C))) =
        PMF.pure (r, ((), fun sid => (sF'.sessions sid).getD (initSt κ C))) ∧
      sF'.secParam = κ ∧ sF'.corrupted = C := by
  have hi0 : F.init sF.secParam sF.corrupted = pure (initSt κ C) := by
    rw [hκ, hC]
    exact hinitF κ C
  rcases q with ⟨i, req⟩ | ⟨i, req⟩ | e | ⟨sid, rq⟩
  · by_cases hi : i ∈ C
    · refine ⟨none, sF, closeEval_execMachine_ideal_inl_of_mem (F.multiSession SID) _ κ hi _ _,
        ?_, hκ, hC⟩
      exact (congrArg Machine.closeEval (by
        rw [corruptRouter_handle_inl_of_mem _ _ hi]
        rfl)).trans (Machine.closeEval_pure _)
    · let res := onIn i req.input ((sF.sessions req.ssid).getD (initSt κ C))
      refine ⟨res.1, { sF with sessions := Function.update sF.sessions req.ssid (some res.2) },
        ?_, ?_, hκ, hC⟩
      · refine (closeEval_execMachine_ideal_inl_of_notMem (F.multiSession SID) _ κ hi _ _).trans ?_
        dsimp only [IdealFunctionality.multiSession, StateT.run]
        simp only [lazySessionStep_pure hi0 (hIn i req.input), ProbComp.eval_pure, PMF.pure_map]
        rfl
      · refine (congrArg Machine.closeEval
          (by rw [corruptRouter_handle_inl_of_notMem _ _ hi])).trans ?_
        refine ((Machine.closeEval_comp_handle _ _ _ _ _).trans
          (congrArg (PMF.map _) (dynHybrid_runCall C _ onIn onBack κ i req _))).trans ?_
        simp only [hi, ↓reduceIte, res, fun_getD_update]
        exact PMF.pure_map _ _
  · refine ⟨.inl none, sF, ?_, ?_, hκ, hC⟩
    · refine (closeEval_execMachine_ideal_inr _ _ _ _ _ _ _).trans ?_
      dsimp only [dynMultiSessionSim, StateT.run]
      exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ _)).trans (PMF.pure_map _ _)
    · by_cases hi : i ∈ C
      · refine (closeEval_corruptRouter_inr_inl_mem _ _ hi _ _).trans ?_
        refine (congrArg (PMF.map _) ((Machine.closeEval_comp_handle _ _ _ _ _).trans
          (congrArg (PMF.map _) (dynHybrid_runCall C _ onIn onBack κ i req _)))).trans ?_
        simp only [hi, ↓reduceIte]
        exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
      · exact closeEval_corruptRouter_inr_inl_notMem _ _ hi _ _
  · exact Empty.elim e
  · exact dynMultiSession_step_sub F initSt onIn onBack hIn hBack κ C sid rq sF hκ hC hi0

private theorem eval_exec_dynMultiSession_dummy_eq {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (initSt : ℕ → Finset (Fin n) → F.State)
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : BackQ → F.State → BackR × F.State)
    (hinitF : ∀ κ C, F.init κ C = pure (initSt κ C))
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s))
    (C : Finset (Fin n))
    (Z : Environment n (SubSessionInput SID SubIn) SubOut
      (RoutedNetQ n (SubSessionInput SID SubIn) (DynNetQ SID Empty (RoutedNetQ n SubIn BackQ)))
      (RoutedNetR SubOut (Empty ⊕ RoutedNetR SubOut BackR)))
    (κ : ℕ) (z : List Bool) :
    (exec (composeDyn (dynMultiSessionHybrid SID n SubIn SubOut) F.toProtocol)
        (dummyAdversary n _ _) C Z κ z).eval =
      (exec (F.multiSession SID).toProtocol
        (dynMultiSessionSim SID n SubIn SubOut BackQ BackR
          (fun κ' C' bq => (onBack bq (initSt κ' C')).1)) C Z κ z).eval := by
  rw [exec_dummyAdversary]
  dsimp only [exec]
  rw [eval_run_corruptRouter_composeDyn_eq_eager (dynMultiSessionHybrid SID n SubIn SubOut) F κ C
    (hinitF κ C) hIn hBack]
  let st0 := initSt κ C
  let M₁ := corruptRouter C
    ((dynHybridWrap (dynMultiSessionHybrid SID n SubIn SubOut κ C)).comp
      (eagerDynSessionRouter C st0 onIn onBack))
  let M₂ := execMachine (F.multiSession SID).toProtocol
    (dynMultiSessionSim SID n SubIn SubOut BackQ BackR
      (fun κ' C' bq => (onBack bq (initSt κ' C')).1)) κ C
  let μ : M₂.State → PMF M₁.State := fun s => PMF.pure ((), fun sid => (s.2.sessions sid).getD st0)
  have hM2init : M₂.init.eval =
      PMF.pure ((), { secParam := κ, corrupted := C, sessions := fun _ => none }) := by
    change ProbComp.eval ((pure _ : ProbComp (MultiSessionState n SID F.State)) >>= fun sF =>
      (pure () : ProbComp Unit) >>= fun sA => pure (sA, sF)) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    rfl
  refine Machine.eval_run_eq_of_kernel M₁ M₂
    (fun s => s.2.secParam = κ ∧ s.2.corrupted = C) μ ?_ ?_ ?_ ?_ (Z κ z)
  · rintro q ⟨⟨⟩, sF⟩ ⟨hκ, hC⟩
    obtain ⟨r, sF', hsim, hreal, _⟩ :=
      dynMultiSession_step F initSt onIn onBack hinitF hIn hBack κ C q sF hκ hC
    refine (PMF.pure_bind _ _).trans (hreal.trans ?_)
    exact hsim.symm ▸ ((PMF.pure_bind (r, ((), sF')) fun y => (μ y.2).map (y.1, ·)).trans
      (PMF.pure_map _ _)).symm
  · rintro q ⟨⟨⟩, sF⟩ ⟨hκ, hC⟩ y hmem
    obtain ⟨r, sF', hsim, _, hκ', hC'⟩ :=
      dynMultiSession_step F initSt onIn onBack hinitF hIn hBack κ C q sF hκ hC
    have hy : y = (r, ((), sF')) :=
      (PMF.mem_support_pure_iff _ _).mp ((congrArg (fun p : PMF _ => y ∈ p.support) hsim).mp hmem)
    subst hy
    exact ⟨hκ', hC'⟩
  · change ProbComp.eval ((pure () : ProbComp Unit) >>= fun a =>
        (pure (fun _ : SID => st0) : ProbComp (SID → F.State)) >>= fun b => pure (a, b)) = _
    have hlhs : ProbComp.eval ((pure () : ProbComp Unit) >>= fun a =>
        (pure (fun _ : SID => st0) : ProbComp (SID → F.State)) >>= fun b => pure (a, b)) =
        PMF.pure ((), fun _ : SID => st0) := by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hrhs : (PMF.pure (((), { secParam := κ, corrupted := C, sessions := fun _ => none }) :
        M₂.State)).bind μ = PMF.pure ((), fun _ : SID => st0) := PMF.pure_bind _ μ
    exact hlhs.trans (hM2init.symm ▸ hrhs.symm)
  · intro s hs
    have hs' : s = ((), { secParam := κ, corrupted := C, sessions := fun _ => none }) :=
      (PMF.mem_support_pure_iff _ _).mp ((congrArg (fun p : PMF _ => s ∈ p.support) hM2init).mp hs)
    subst hs'
    exact ⟨rfl, rfl⟩

/-- Exact `0`-error UC realization of `F.multiSession SID` by composing `dynMultiSessionHybrid` with
any pure deterministic ideal functionality `F`. -/
theorem realizesWithin_dynMultiSession_of_pure {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (initSt : ℕ → Finset (Fin n) → F.State)
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : BackQ → F.State → BackR × F.State)
    (hinitF : ∀ κ C, F.init κ C = pure (initSt κ C))
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    RealizesWithin (composeDyn (dynMultiSessionHybrid SID n SubIn SubOut) F.toProtocol)
      (F.multiSession SID) (compSimPoly 1) (fun _ _ _ => 0) :=
  let fb : ℕ → Finset (Fin n) → BackQ → BackR := fun κ C bq => (onBack bq (initSt κ C)).1
  EmulatesDummyWithin.emulatesWithin
    ⟨dynMultiSessionSim SID n SubIn SubOut BackQ BackR fb,
      dynMultiSessionSim_polyBounded SID n SubIn SubOut BackQ BackR fb,
      fun C Z _ _ κ z => by
        unfold advantage
        rw [eval_exec_dynMultiSession_dummy_eq F initSt onIn onBack hinitF hIn hBack
          C Z κ z, Game.advantage_self]⟩

/-- Unconditional exact `0`-error UC realization of `F.multiSession SID` by
`composeDyn (dynMultiSessionHybrid SID n SubIn SubOut) F.toProtocol`. -/
theorem realizes_dynMultiSession_of_pure {SID : Type} [DecidableEq SID] {n : ℕ}
    {SubIn SubOut BackQ BackR : Type}
    (F : IdealFunctionality n SubIn SubOut BackQ BackR)
    (initSt : ℕ → Finset (Fin n) → F.State)
    (onIn : Fin n → SubIn → F.State → Option SubOut × F.State)
    (onBack : BackQ → F.State → BackR × F.State)
    (hinitF : ∀ κ C, F.init κ C = pure (initSt κ C))
    (hIn : ∀ i x s, (F.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (F.onBackdoor q).run s = pure (onBack q s)) :
    Realizes (composeDyn (dynMultiSessionHybrid SID n SubIn SubOut) F.toProtocol)
      (F.multiSession SID) :=
  (realizesWithin_dynMultiSession_of_pure F initSt onIn onBack hinitF hIn hBack).emulates
    fun _ _ => Crypto.negligible_zero

/-! ### Dynamic-SID multi-session fixed-length string OT from bit OT -/

/-- Dynamic-SID `fot Bool`-hybrid protocol implementing `(fotFixedLen len).multiSession SID` by
running `stringOTProtocol len` inside each dynamic session `sid : SID`. -/
abbrev dynStringOTProtocol (SID : Type) [DecidableEq SID] (len : ℕ → ℕ) :=
  composeDyn (dynMultiSessionHybrid SID 2 (OTInput (List Bool)) (OTOutput (List Bool)))
    (stringOTProtocol len)

/-- Polynomial call-budget bound for `dynStringOTProtocol SID len` when `len κ ≤ pLen.eval κ`. -/
theorem dynStringOTProtocol_polyBounded (SID : Type) [DecidableEq SID]
    {len : ℕ → ℕ} {pLen : Polynomial ℕ} (hlen : ∀ κ, len κ ≤ pLen.eval κ) :
    (dynStringOTProtocol SID len).PolyBounded (48 * pLen + 66 * Polynomial.X + 41) :=
  (composeDyn_polyBounded (dynMultiSessionHybrid_polyBounded SID 2 _ _)
    (stringOTProtocol_polyBounded hlen)).mono fun κ => by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]
      omega

/-- Unconditional UC realization of `(fotFixedLen len).multiSession SID` from `fot Bool` whenever
`len` is polynomially bounded. -/
theorem realizes_dynStringOT_of_fot (SID : Type) [DecidableEq SID]
    {len : ℕ → ℕ} (hlen : PolynomiallyBounded len) :
    Realizes (dynStringOTProtocol SID len) ((fotFixedLen len).multiSession SID) := by
  obtain ⟨pLen, hpLen⟩ := hlen.exists_polynomial_le
  exact Realizes.composeDyn_trans (dynMultiSessionHybrid_polyBounded SID 2 _ _)
    (stringOTProtocol_polyBounded fun κ => (hpLen κ).2)
    (fotFixedLen_polyBounded len)
    (realizes_stringOT len)
    (realizes_dynMultiSession_of_pure (fotFixedLen len)
      (fun κ _ => { msgLen := len κ })
      fotFixedLenInput
      fotFixedLenBackdoor
      (fun _ _ => rfl)
      (fun _ _ _ => rfl)
      (fun _ _ => rfl))

end Cslib.Crypto.Protocols.UC
