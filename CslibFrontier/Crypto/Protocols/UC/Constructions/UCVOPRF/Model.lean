/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Function-Table Real Execution Model for Verifiable `2HashDH` UC VOPRF

This module lifts the real execution `voprfReal` onto the `RandomOracle.answer` function-table
oracle by interpreting `voprfHybridHandle` directly against the corrupt-aware function-table party
oracle `fnVPartyRO` (`voprfRealFnHandler`) on state
`VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)` for every static corruption set
`C : Finset (Fin 2)` (`eval_exec_voprfReal_eq_realFn`).

This is an original state-representation lemma for `cslib-frontier`'s call-bounded pull and
programmable-RO UC model (mirroring
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Model`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `voprfReal` and `voprfSim`.
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfInitProtoState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.stepVROFn`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fnVPartyRO`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfRealFnHandler`: function-table real execution model for
  all `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.eval_exec_voprfReal_eq_realFn`: universal function-table
  presentation of the real `voprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and function-table real handler -/

/-- Environment oracle signature for dummy-adversary executions of `voprfReal` and `voprfSim`. -/
abbrev VOPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F) → Type :=
  execSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
    (RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))

/-- Initial `VOPRFProtoState F` for fixed group description `d` and scalar `k`: when `0 ∈ C`,
the key is uninitialized (`pubKey := none`, `key := 0`); when `0 ∉ C`, `key := k.val` and
`pubKey := some (k • g)`. -/
@[expose] def voprfInitProtoState (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) : VOPRFProtoState F :=
  if (0 : Fin 2) ∈ C then { desc := d, key := 0, pubKey := none }
  else { desc := d, key := k.val, pubKey := some (F.encode d (k • F.generator d)) }

open Classical in
/-- Single `voprfRO` query step on a total random-oracle table. -/
@[expose] noncomputable def stepVROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : VOPRFROQuery F) (ro : VOPRFROQuery F → Option VOPRFROValue) :
    PMF (VOPRFROValue × (VOPRFROQuery F → Option VOPRFROValue)) :=
  RandomOracle.answer (fun q => (voprfROSample F outBits κ q).eval) roQ ro

open Classical in
/-- Corrupt-aware function-table party oracle for `voprfHybridHandle`, matching `corruptRouter C`
around `voprfRO`: honest parties (`i ∉ C`) query `stepVROFn`, while corrupted parties (`i ∈ C`)
receive `none`. -/
@[expose] noncomputable def fnVPartyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × VOPRFROQuery F) →
      StateT (VOPRFROQuery F → Option VOPRFROValue) PMF (Option VOPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else (stepVROFn F outBits κ roQ ro).map fun (v, ro') => (some v, ro')

open Classical in
/-- Function-table execution handler of `voprfReal` for every `C`, interpreting `voprfHybridHandle`
against `fnVPartyRO` on state `VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)`. -/
@[expose] noncomputable def voprfRealFnHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)) PMF
        (VOPRFExecSpec F q)
  | .inl (i, x), (p, ro) =>
    if i ∈ C then PMF.pure (none, (p, ro))
    else (ProbOracleComp.runWith (fnVPartyRO F outBits κ C)
        (voprfHybridHandle F C (.inl (i, x)) p) ro).map (Equiv.prodAssoc _ _ _)
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl netQ)), (p, ro) =>
    (ProbOracleComp.runWith (fnVPartyRO F outBits κ C)
        (voprfHybridHandle F C (.inr netQ) p) ro).map
      fun ((out, p'), ro') => (.inr (.inl out), (p', ro'))
  | .inr (.inr (.inr (.inl (i, roQ)))), (p, ro) =>
    if i ∈ C then
      (stepVROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), (p, ro'))
    else PMF.pure (.inr (.inr (.inl none)), (p, ro))
  | .inr (.inr (.inr (.inr roQ))), (p, ro) =>
    (stepVROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), (p, ro'))

/-! ### Lifting `voprfReal` to `voprfRealFnHandler` -/

private noncomputable def voprfRealHandler (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFProtoState F × RandomOracleState (VOPRFROQuery F) VOPRFROValue) PMF
        (VOPRFExecSpec F q) :=
  fun q s => Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle q).run s)

private noncomputable def runVRO {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue) α)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    PMF (α × RandomOracleState (VOPRFROQuery F) VOPRFROValue) :=
  Machine.closeEval ((corruptRouter C ((voprfRO F outBits).toProtocol κ C)).runFrom
    (liftParty prog) ro)

private noncomputable def partyVROHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × VOPRFROQuery F) →
      StateT (RandomOracleState (VOPRFROQuery F) VOPRFROValue) PMF (Option VOPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else ((evalRandomOracle (voprfROSample F outBits) roQ).run ro).eval.map fun r => (some r.1, r.2)

open Classical in
private theorem evalVRO_map_ofList (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : VOPRFROQuery F) (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue)
    (hsec : ro.secParam = κ) :
    ((evalRandomOracle (voprfROSample F outBits) roQ).run ro).eval.map
        (fun r => (r.1, RandomOracle.ofList r.2.cache)) =
      stepVROFn F outBits κ roQ (RandomOracle.ofList ro.cache) := by
  rw [eval_evalRandomOracle, hsec, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList _ roQ ro.cache

private theorem runVRO_eq_runWith {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue) α)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    runVRO F outBits κ C prog ro =
      ProbOracleComp.runWith (partyVROHandler F outBits C) prog ro := by
  rw [runVRO]
  erw [closeEval_runFrom_liftParty]
  have horacle :
      (fun (q : Fin 2 × VOPRFROQuery F) t => Machine.closeEval
        (((corruptRouter C ((voprfRO F outBits).toProtocol κ C)).handle (.inl q)).run t)) =
        partyVROHandler F outBits C := by
    funext ⟨i, roQ⟩ s
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi]
      erw [StateT.run_pure, Machine.closeEval_pure]
      simp only [partyVROHandler, hi, ↓reduceIte]; rfl
    · rw [corruptRouter_handle_inl_of_notMem C _ hi]
      change Machine.closeEval (ProbOracleComp.sample
        ((evalRandomOracle (voprfROSample F outBits) roQ).run s >>= fun r =>
          pure (some r.1, r.2))) = _
      rw [Machine.closeEval_sample, ProbComp.eval_bind]
      simp only [partyVROHandler, hi, ↓reduceIte]; rfl
  erw [horacle]; rfl

private theorem partyVROHandler_secParam (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (C : Finset (Fin 2)) (q : Fin 2 × VOPRFROQuery F)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue)
    {a : Option VOPRFROValue} {ro' : RandomOracleState (VOPRFROQuery F) VOPRFROValue}
    (h : (a, ro') ∈ (partyVROHandler F outBits C q ro).support) :
    ro'.secParam = ro.secParam := by
  rcases q with ⟨i, roQ⟩
  supp_cases h [partyVROHandler] with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _⟩, h1, -, rfl⟩
  · rfl
  · exact evalRandomOracle_secParam_eq _ _ _ h1

private theorem runVRO_secParam_eq {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue) α)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) (r : α × _)
    (hr : r ∈ (runVRO F outBits κ C prog ro).support) : r.2.secParam = ro.secParam := by
  rw [runVRO_eq_runWith] at hr
  exact ProbOracleComp.runWith_invariant (partyVROHandler F outBits C)
    (fun s => s.secParam = ro.secParam)
    (fun q s hs a s' h => (partyVROHandler_secParam F outBits C q s h).trans hs)
    prog ro rfl r.1 r.2 hr

open Classical in
private theorem runVRO_map_ofList {α : Type} (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp (partySpec 2 (VOPRFROQuery F) VOPRFROValue) α)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) (hsec : ro.secParam = κ) :
    (runVRO F outBits κ C prog ro).map (fun (a, ro') => (a, RandomOracle.ofList ro'.cache)) =
      ProbOracleComp.runWith (fnVPartyRO F outBits κ C) prog (RandomOracle.ofList ro.cache) := by
  rw [runVRO_eq_runWith]
  refine ProbOracleComp.runWith_map_state_of_invariant (partyVROHandler F outBits C)
    (fnVPartyRO F outBits κ C) (fun ro => RandomOracle.ofList ro.cache)
    (fun ro => ro.secParam = κ) (fun q ro hro a ro' h => ?_) (fun q ro hro => ?_) prog ro hsec
  · exact (partyVROHandler_secParam F outBits C q ro h).trans hro
  · rcases q with ⟨i, roQ⟩
    by_cases hi : i ∈ C
    · simp only [partyVROHandler, fnVPartyRO, hi, ↓reduceIte, PMF.pure_map]
    · simp only [partyVROHandler, fnVPartyRO, hi, ↓reduceIte, PMF.map_comp]
      rw [← evalVRO_map_ofList F outBits κ roQ ro hro, PMF.map_comp]; rfl

private theorem real_handle_vro_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roNetQ : RoutedNetQ 2 (VOPRFROQuery F) (VOPRFROQuery F)) (p : VOPRFProtoState F)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inr (.inr (.inr roNetQ))) (p, ro) =
      (Machine.closeEval (((corruptRouter C ((voprfRO F outBits).toProtocol κ C)).handle
        (.inr roNetQ)).run ro)).map
          fun (r, ro') => (.inr (.inr r), (p, ro')) :=
  closeEval_corruptHybrid_inr_inr_inr C (M := voprfHybrid F gen κ C)
    (P := corruptRouter C ((voprfRO F outBits).toProtocol κ C)) roNetQ

private theorem real_handle_vro_corrupt (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (roQ : VOPRFROQuery F) (p : VOPRFProtoState F)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inl (i, roQ))))) (p, ro) =
      if i ∈ C then
        ((evalRandomOracle (voprfROSample F outBits) roQ).run ro).eval.map
          fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
      else PMF.pure (.inr (.inr (.inl none)), (p, ro)) := by
  rw [real_handle_vro_step]
  by_cases hi : i ∈ C
  · erw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    uc_norm [hi, ↓reduceIte]
    dsimp only [voprfRO, fro, IdealFunctionality.toProtocol]
    uc_norm
    dsimp only [StateT.run]
    uc_norm
  · erw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    uc_norm [hi, ↓reduceIte]

private theorem real_handle_vro_backdoor (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (roQ : VOPRFROQuery F) (p : VOPRFProtoState F)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inr (.inr (.inr (.inr roQ)))) (p, ro) =
      ((evalRandomOracle (voprfROSample F outBits) roQ).run ro).eval.map
        fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  rw [real_handle_vro_step]
  erw [corruptRouter_handle_inr_inr]
  uc_norm
  dsimp only [voprfRO, fro, IdealFunctionality.toProtocol, StateT.run]
  uc_norm

private theorem real_handle_vinl (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : VOPRFInput)
    (p : VOPRFProtoState F) (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inl (i, x)) (p, ro) =
      if i ∈ C then PMF.pure (none, (p, ro))
      else (runVRO F outBits κ C (voprfHybridHandle F C (.inl (i, x)) p) ro).map
        (Equiv.prodAssoc _ _ _) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inl_of_mem C (voprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch, StateT.run_pure]
    rw [Machine.closeEval_pure]
    simp only [hi, ↓reduceIte]
    rfl
  · have hch := corruptRouter_handle_inl_of_notMem C (voprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle
      (.inl (i, x))).run (p, ro)) = _
    erw [hch]
    change Machine.closeEval ((((hybridWrap (voprfHybrid F gen κ C)).comp
      (corruptRouter C ((voprfRO F outBits).toProtocol κ C))).handle (.inl (i, x))).run
        (p, ro)) = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl]
    simp only [voprfHybrid, hi, ↓reduceIte]; rfl

private theorem real_handle_vinr_inl (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : VOPRFInput) (p : VOPRFProtoState F)
    (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inr (.inl (i, x))) (p, ro) =
      PMF.pure (.inl none, (p, ro)) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inr_inl_of_mem C (voprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_map]; rw [Machine.closeEval_map]
    change (Machine.closeEval ((((hybridWrap (voprfHybrid F gen κ C)).comp
      (corruptRouter C ((voprfRO F outBits).toProtocol κ C))).handle
        (.inl (i, x))).run (p, ro))).map _ = _
    erw [Machine.closeEval_comp_handle, hybridWrap_handle_inl, PMF.map_comp]
    change (runVRO F outBits κ C (voprfHybridHandle F C (.inl (i, x)) p) ro).map _ = _
    by_cases h0 : i = 0
    · subst h0
      simp only [voprfHybridHandle, hi, ↓reduceIte, runVRO_eq_runWith, ProbOracleComp.runWith_pure]
      erw [PMF.pure_map]; rfl
    · have h1 : i = 1 := by omega
      subst h1
      simp only [voprfHybridHandle, h0, hi, ↓reduceIte, runVRO_eq_runWith,
        ProbOracleComp.runWith_pure]
      erw [PMF.pure_map]; rfl
  · have hch := corruptRouter_handle_inr_inl_of_notMem C (voprfReal F gen outBits κ C) hi x
    change Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle
      (.inr (.inl (i, x)))).run (p, ro)) = _
    erw [hch, StateT.run_pure]; exact Machine.closeEval_pure _

private theorem real_handle_vnet (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (netQ : VOPRFNetQ)
    (p : VOPRFProtoState F) (ro : RandomOracleState (VOPRFROQuery F) VOPRFROValue) :
    voprfRealHandler F gen outBits κ C (.inr (.inr (.inl netQ))) (p, ro) =
      (runVRO F outBits κ C (voprfHybridHandle F C (.inr netQ) p) ro).map
        fun ((out, p'), ro') => (.inr (.inl out), (p', ro')) := by
  have hch := corruptRouter_handle_inr_inr C (voprfReal F gen outBits κ C) (.inl netQ)
  change Machine.closeEval (((corruptRouter C (voprfReal F gen outBits κ C)).handle
    (.inr (.inr (.inl netQ)))).run (p, ro)) = _
  erw [hch, StateT.run_map, Machine.closeEval_map, Machine.closeEval_comp_handle,
    hybridWrap_handle_inr_inl]
  uc_norm

private theorem real_vhandle_secParam (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFProtoState F × RandomOracleState (VOPRFROQuery F) VOPRFROValue)
    (hsec : st.2.secParam = κ) {a : VOPRFExecSpec F q}
    {st' : VOPRFProtoState F × RandomOracleState (VOPRFROQuery F) VOPRFROValue}
    (hy : (a, st') ∈ (voprfRealHandler F gen outBits κ C q st).support) :
    st'.2.secParam = κ := by
  rcases st with ⟨p, ro⟩; rcases st' with ⟨p', ro'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · supp_cases hy [real_handle_vinl] with ⟨-, -, -, rfl⟩ | ⟨-, r, hr, hEq⟩
    · exact hsec
    · rw [← congrArg (fun x => x.2.2) hEq]
      exact (runVRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · supp_cases hy [real_handle_vinr_inl]
    exact hsec
  · supp_cases hy [real_handle_vnet] with ⟨r, hr, -, -, rfl⟩
    exact (runVRO_secParam_eq F outBits κ C _ ro r hr).trans hsec
  · supp_cases hy [real_handle_vro_corrupt] with ⟨-, r, hr, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec
    · exact hsec
  · supp_cases hy [real_handle_vro_backdoor] with ⟨r, hr, -, -, rfl⟩
    exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec

open Classical in
private theorem real_vhandle_step (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (st : VOPRFProtoState F × RandomOracleState (VOPRFROQuery F) VOPRFROValue)
    (hsec : st.2.secParam = κ) :
    (voprfRealHandler F gen outBits κ C q st).map
        (fun (a, (p', ro')) => (a, (p', RandomOracle.ofList ro'.cache))) =
      voprfRealFnHandler F outBits κ C q (st.1, RandomOracle.ofList st.2.cache) := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · rw [real_handle_vinl]; by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.pure_map, voprfRealFnHandler]
    · simp only [hi, ↓reduceIte, PMF.map_comp, voprfRealFnHandler]
      rw [← runVRO_map_ofList F outBits κ C _ ro hsec, PMF.map_comp]; rfl
  · rw [real_handle_vinr_inl, PMF.pure_map]; rfl
  · rw [real_handle_vnet, PMF.map_comp, voprfRealFnHandler]
    rw [← runVRO_map_ofList F outBits κ C _ ro hsec, PMF.map_comp]; rfl
  · rw [real_handle_vro_corrupt, voprfRealFnHandler]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.map_comp]
      rw [← evalVRO_map_ofList F outBits κ roQ ro hsec, PMF.map_comp]; rfl
    · simp only [hi, ↓reduceIte, PMF.pure_map]
  · rw [real_handle_vro_backdoor, PMF.map_comp, voprfRealFnHandler]
    rw [← evalVRO_map_ofList F outBits κ roQ ro hsec, PMF.map_comp]; rfl

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `voprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `voprfRealFnHandler` from `voprfInitProtoState F C d k`.
-/
theorem eval_exec_voprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (voprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            (voprfInitProtoState F C d k, fun _ => none)).map Prod.fst := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change ((((voprfHybrid F gen κ C).init >>= fun p =>
      (pure ({ secParam := κ } : RandomOracleState (VOPRFROQuery F) VOPRFROValue)) >>= fun ro =>
        pure (p, ro)).eval).bind
    (fun s : VOPRFProtoState F × RandomOracleState (VOPRFROQuery F) VOPRFROValue =>
      (ProbOracleComp.runWith (voprfRealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst)) = _
  uc_norm [voprfHybrid]
  congr 1; funext d
  have hlift : ∀ p : VOPRFProtoState F,
      (ProbOracleComp.runWith (voprfRealHandler F gen outBits κ C)
        (absorbAdversary C A Z κ z) (p, { secParam := κ })).map Prod.fst =
      (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C)
        (absorbAdversary C A Z κ z) (p, fun _ => none)).map Prod.fst := fun p =>
    ProbOracleComp.runWith_map_fst_of_invariant (voprfRealHandler F gen outBits κ C)
      (voprfRealFnHandler F outBits κ C)
      (fun (p, ro) => (p, RandomOracle.ofList ro.cache)) (fun (_, ro) => ro.secParam = κ)
      (fun q st hsec a st' hy => real_vhandle_secParam F gen outBits κ C q st hsec hy)
      (real_vhandle_step F gen outBits κ C) (absorbAdversary C A Z κ z) (p, { secParam := κ }) rfl
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, voprfInitProtoState,
      PMF.bind_const]
    exact hlift _
  · simp only [h0, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, voprfInitProtoState]
    congr 1; funext k
    exact hlift _

end Cslib.Crypto.Protocols.UC.VOPRF
