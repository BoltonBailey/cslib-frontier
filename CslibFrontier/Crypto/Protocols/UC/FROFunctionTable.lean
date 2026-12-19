/-
Copyright (c) 2026 Chris Wood, Karn Seth, Samuel Schlesinger,
Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Karn Seth, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Generic Function-Table Execution Model for `fro`-Hybrid UC Protocols

This module lifts any `n`-party hybrid protocol `H` composed with a local random oracle
`(fro n sample).toProtocol` onto a `RandomOracle.answer` function table (`froStepFn`,
`froPartyFn`, `froRealFnHandler`), proving the universal execution equivalence
`eval_exec_compose_fro_eq_fn` for every static corruption set `C : Finset (Fin n)` whenever `H`
ignores inputs to corrupted parties (`i ∈ C`).

This is an original state-representation lemma in the local typed pull and programmable
random-oracle UC port model (`CslibFrontier/Crypto/Protocols/UC/Composition.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.FROExecSpec`: environment oracle signature for dummy-adversary
  executions of `compose H (fro n sample).toProtocol`.
* `Cslib.Crypto.Protocols.UC.froStepFn`, `Cslib.Crypto.Protocols.UC.froPartyFn`,
  `Cslib.Crypto.Protocols.UC.froRealFnHandler`: total function-table step, corrupt-aware party
  oracle, and full composed execution handler.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_compose_fro_eq_fn`: universal function-table presentation of
  `exec (compose H (fro n sample).toProtocol) A C Z κ z` for every `C : Finset (Fin n)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability

/-! ### Function-table definitions -/

/-- Environment oracle signature for dummy-adversary executions of
`compose H (fro n sample).toProtocol`. -/
abbrev FROExecSpec (n : ℕ) (In Out NetQ NetR Query Value : Type) :
    (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query) → Type :=
  execSpec n In Out
    (RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query))
    (RoutedNetR Out (NetR ⊕ RoutedNetR Value Value))

/-- Single `fro` query step on a total function-table cache `Query → Option Value`. -/
noncomputable abbrev froStepFn {Query Value : Type} [DecidableEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (roQ : Query) (ro : Query → Option Value) :
    PMF (Value × (Query → Option Value)) :=
  RandomOracle.answer (fun q => (sample κ q).eval) roQ ro

/-- Corrupt-aware function-table party oracle matching `corruptRouter C (fro n sample).toProtocol`:
honest parties (`i ∉ C`) query `froStepFn`, while corrupted parties (`i ∈ C`) receive `none`. -/
noncomputable abbrev froPartyFn {n : ℕ} {Query Value : Type} [DecidableEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n)) :
    (q : Fin n × Query) → StateT (Query → Option Value) PMF (Option Value)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else (froStepFn sample κ roQ ro).map fun (v, ro') => (some v, ro')

/-- Function-table execution handler of `compose H (fro n sample).toProtocol` for every static
corruption set `C`, interpreting `handle` against `froPartyFn` on state
`State × (Query → Option Value)`. -/
noncomputable abbrev froRealFnHandler {n : ℕ} {In Out NetQ NetR Query Value State : Type}
    [DecidableEq Query]
    (handle : (q : (Fin n × In) ⊕ NetQ) → State →
      ProbOracleComp (partySpec n Query Value) (protocolSpec n In Out NetQ NetR q × State))
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n)) :
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query)) →
      StateT (State × (Query → Option Value)) PMF (FROExecSpec n In Out NetQ NetR Query Value q)
  | .inl (i, x), (p, ro) =>
    if i ∈ C then PMF.pure (none, (p, ro))
    else (ProbOracleComp.runWith (froPartyFn sample κ C) (handle (.inl (i, x)) p) ro).map
      (Equiv.prodAssoc _ _ _)
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl netQ)), (p, ro) =>
    (ProbOracleComp.runWith (froPartyFn sample κ C) (handle (.inr netQ) p) ro).map
      fun ((out, p'), ro') => (.inr (.inl out), (p', ro'))
  | .inr (.inr (.inr (.inl (i, roQ)))), (p, ro) =>
    if i ∈ C then
      (froStepFn sample κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), (p, ro'))
    else PMF.pure (.inr (.inr (.inl none)), (p, ro))
  | .inr (.inr (.inr (.inr roQ))), (p, ro) =>
    (froStepFn sample κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), (p, ro'))

/-! ### Lifting `compose H (fro n sample).toProtocol` to `froRealFnHandler` -/

private noncomputable def froRealHandler {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n)) :
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query)) →
      StateT ((H κ C).State × RandomOracleState Query Value) PMF
        (FROExecSpec n In Out NetQ NetR Query Value q) :=
  fun q s =>
    Machine.closeEval
      (((corruptRouter C (compose H (fro n sample).toProtocol κ C)).handle q).run s)

private noncomputable def runFRO {n : ℕ} {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (partySpec n Query Value) α)
    (ro : RandomOracleState Query Value) :
    PMF (α × RandomOracleState Query Value) :=
  Machine.closeEval
    ((corruptRouter C ((fro n sample).toProtocol κ C)).runFrom (liftParty prog) ro)

private noncomputable def partyFROHandler {n : ℕ} {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) :
    (q : Fin n × Query) → StateT (RandomOracleState Query Value) PMF (Option Value)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else ((evalRandomOracle sample roQ).run ro).eval.map fun r => (some r.1, r.2)

private theorem evalFRO_map_ofList {Query Value : Type} [BEq Query] [LawfulBEq Query]
    [DecidableEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (roQ : Query)
    (ro : RandomOracleState Query Value) (hsec : ro.secParam = κ) :
    ((evalRandomOracle sample roQ).run ro).eval.map
        (fun r => (r.1, RandomOracle.ofList r.2.cache)) =
      froStepFn sample κ roQ (RandomOracle.ofList ro.cache) := by
  rw [eval_evalRandomOracle, hsec, PMF.map_comp]
  exact RandomOracle.memoize_map_ofList _ roQ ro.cache

private theorem partyFROHandler_eq {n : ℕ} {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n)) :
    (fun (q : Fin n × Query) t => Machine.closeEval
      (((corruptRouter C ((fro n sample).toProtocol κ C)).handle (.inl q)).run t)) =
      partyFROHandler sample C := by
  funext ⟨i, roQ⟩ s
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inl_of_mem C _ hi]
    uc_norm [partyFROHandler, hi]
  · rw [corruptRouter_handle_inl_of_notMem C _ hi]
    change Machine.closeEval (ProbOracleComp.sample
      ((evalRandomOracle sample roQ).run s >>= fun r => pure (some r.1, r.2))) = _
    rw [Machine.closeEval_sample, ProbComp.eval_bind]
    simp only [partyFROHandler, hi, ↓reduceIte]
    rfl

private theorem runFRO_eq_runWith {n : ℕ} {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (partySpec n Query Value) α)
    (ro : RandomOracleState Query Value) :
    runFRO sample κ C prog ro =
      ProbOracleComp.runWith (partyFROHandler sample C) prog ro := by
  rw [runFRO]
  refine (closeEval_runFrom_liftParty (corruptRouter C ((fro n sample).toProtocol κ C)) prog
    (show (corruptRouter C ((fro n sample).toProtocol κ C)).State from ro)).trans ?_
  change ProbOracleComp.runWith
    (fun (q : Fin n × Query) t => Machine.closeEval
      (((corruptRouter C ((fro n sample).toProtocol κ C)).handle (.inl q)).run t))
    prog ro = _
  rw [partyFROHandler_eq]
  rfl

private theorem partyFROHandler_secParam {n : ℕ} {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (C : Finset (Fin n)) (q : Fin n × Query)
    (ro : RandomOracleState Query Value) {a : Option Value}
    {ro' : RandomOracleState Query Value}
    (h : (a, ro') ∈ (partyFROHandler sample C q ro).support) :
    ro'.secParam = ro.secParam := by
  rcases q with ⟨i, roQ⟩
  supp_cases h [partyFROHandler] with ⟨-, -, rfl⟩ | ⟨-, ⟨_, _⟩, h1, -, rfl⟩
  · rfl
  · exact evalRandomOracle_secParam_eq _ _ _ h1

private theorem runFRO_secParam_eq {n : ℕ} {Query Value α : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (partySpec n Query Value) α)
    (ro : RandomOracleState Query Value) (r : α × _)
    (hr : r ∈ (runFRO sample κ C prog ro).support) : r.2.secParam = ro.secParam := by
  rw [runFRO_eq_runWith] at hr
  exact ProbOracleComp.runWith_invariant (partyFROHandler sample C)
    (fun s => s.secParam = ro.secParam)
    (fun q s hs a s' h => (partyFROHandler_secParam sample C q s h).trans hs)
    prog ro rfl r.1 r.2 hr

private theorem runFRO_map_ofList {n : ℕ} {Query Value α : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Query]
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp (partySpec n Query Value) α)
    (ro : RandomOracleState Query Value) (hsec : ro.secParam = κ) :
    (runFRO sample κ C prog ro).map (fun (a, ro') => (a, RandomOracle.ofList ro'.cache)) =
      ProbOracleComp.runWith (froPartyFn sample κ C) prog (RandomOracle.ofList ro.cache) := by
  rw [runFRO_eq_runWith]
  refine ProbOracleComp.runWith_map_state_of_invariant (partyFROHandler sample C)
    (froPartyFn sample κ C) (fun ro => RandomOracle.ofList ro.cache)
    (fun ro => ro.secParam = κ) (fun q ro hro a ro' h => ?_) (fun q ro hro => ?_) prog ro hsec
  · exact (partyFROHandler_secParam sample C q ro h).trans hro
  · rcases q with ⟨i, roQ⟩
    by_cases hi : i ∈ C
    · simp only [partyFROHandler, froPartyFn, hi, ↓reduceIte, PMF.pure_map]
    · simp only [partyFROHandler, froPartyFn, hi, ↓reduceIte, PMF.map_comp]
      rw [← evalFRO_map_ofList sample κ roQ ro hro, PMF.map_comp]
      rfl

private theorem froReal_handle_ro_step {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (roNetQ : RoutedNetQ n Query Query) (p : (H κ C).State)
    (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inr (.inr (.inr roNetQ))) (p, ro) =
      (Machine.closeEval (((corruptRouter C ((fro n sample).toProtocol κ C)).handle
        (.inr roNetQ)).run ro)).map fun (r, ro') => (.inr (.inr r), (p, ro')) :=
  closeEval_corruptHybrid_inr_inr_inr C (M := H κ C)
    (P := corruptRouter C ((fro n sample).toProtocol κ C)) roNetQ

private theorem froReal_handle_ro_corrupt {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (roQ : Query) (p : (H κ C).State) (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inr (.inr (.inr (.inl (i, roQ))))) (p, ro) =
      if i ∈ C then
        ((evalRandomOracle sample roQ).run ro).eval.map
          fun r => (.inr (.inr (.inl (some r.1))), (p, r.2))
      else PMF.pure (.inr (.inr (.inl none)), (p, ro)) := by
  rw [froReal_handle_ro_step]
  by_cases hi : i ∈ C
  · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi, hi]
    dsimp only [fro, IdealFunctionality.toProtocol]
    uc_norm
    dsimp only [StateT.run]
    uc_norm
  · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi, hi]

private theorem froReal_handle_ro_backdoor {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (roQ : Query) (p : (H κ C).State) (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inr (.inr (.inr (.inr roQ)))) (p, ro) =
      ((evalRandomOracle sample roQ).run ro).eval.map
        fun r => (.inr (.inr (.inr r.1)), (p, r.2)) := by
  rw [froReal_handle_ro_step]
  uc_norm [corruptRouter_handle_inr_inr]
  dsimp only [fro, IdealFunctionality.toProtocol, StateT.run]
  uc_norm

private theorem froReal_handle_inl {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : In) (p : (H κ C).State) (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inl (i, x)) (p, ro) =
      if i ∈ C then PMF.pure (none, (p, ro))
      else (runFRO sample κ C (((H κ C).handle (.inl (i, x))).run p) ro).map
        (Equiv.prodAssoc _ _ _) := by
  by_cases hi : i ∈ C
  · have hch := corruptRouter_handle_inl_of_mem C
      (compose H (fro n sample).toProtocol κ C) hi x
    change Machine.closeEval (((corruptRouter C
      (compose H (fro n sample).toProtocol κ C)).handle (.inl (i, x))).run (p, ro)) = _
    rw [hch]
    uc_norm [hi]
  · refine (closeEval_corruptHybrid_inl (M := H κ C)
      (P := corruptRouter C ((fro n sample).toProtocol κ C)) C hi x).trans ?_
    simp only [hi, ↓reduceIte, runFRO_eq_runWith]
    have hpe :
        (fun q t => Machine.closeEval
          (((corruptRouter C ((fro n sample).toProtocol κ C)).handle (.inl q)).run t)) =
          partyFROHandler sample C := partyFROHandler_eq sample κ C
    change (ProbOracleComp.runWith
      (fun q t => Machine.closeEval
        (((corruptRouter C ((fro n sample).toProtocol κ C)).handle (.inl q)).run t))
      (((H κ C).handle (.inl (i, x))).run p) ro).map _ = _
    rw [hpe]
    rfl

private theorem froReal_handle_inr_inl {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (hcorrupt : ∀ i x s, i ∈ C → ((H κ C).handle (.inl (i, x))).run s = pure (none, s))
    (i : Fin n) (x : In) (p : (H κ C).State) (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inr (.inl (i, x))) (p, ro) =
      PMF.pure (.inl none, (p, ro)) :=
  closeEval_corruptRouter_compose_routed_party H (fro n sample).toProtocol κ C i x p ro
    (hcorrupt i x p)

private theorem froReal_handle_net {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (netQ : NetQ) (p : (H κ C).State) (ro : RandomOracleState Query Value) :
    froRealHandler H sample κ C (.inr (.inr (.inl netQ))) (p, ro) =
      (runFRO sample κ C (((H κ C).handle (.inr netQ)).run p) ro).map
        fun ((out, p'), ro') => (.inr (.inl out), (p', ro')) :=
  closeEval_corruptRouter_compose_hybridNet H (fro n sample).toProtocol κ C netQ p ro

private theorem froReal_handle_secParam {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (hcorrupt : ∀ i x s, i ∈ C → ((H κ C).handle (.inl (i, x))).run s = pure (none, s))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query))
    (st : (H κ C).State × RandomOracleState Query Value)
    (hsec : st.2.secParam = κ)
    {a : FROExecSpec n In Out NetQ NetR Query Value q}
    {st' : (H κ C).State × RandomOracleState Query Value}
    (hy : (a, st') ∈ (froRealHandler H sample κ C q st).support) :
    st'.2.secParam = κ := by
  rcases st with ⟨p, ro⟩
  rcases st' with ⟨p', ro'⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · supp_cases hy [froReal_handle_inl] with ⟨-, -, -, rfl⟩ | ⟨-, r, hr, hEq⟩
    · exact hsec
    · rw [← congrArg (fun x => x.2.2) hEq]
      exact (runFRO_secParam_eq sample κ C _ ro r hr).trans hsec
  · rw [froReal_handle_inr_inl H sample κ C hcorrupt] at hy
    supp_cases hy
    exact hsec
  · supp_cases hy [froReal_handle_net] with ⟨r, hr, -, -, rfl⟩
    exact (runFRO_secParam_eq sample κ C _ ro r hr).trans hsec
  · supp_cases hy [froReal_handle_ro_corrupt] with ⟨-, r, hr, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
    · exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec
    · exact hsec
  · supp_cases hy [froReal_handle_ro_backdoor] with ⟨r, hr, -, -, rfl⟩
    exact (evalRandomOracle_secParam_eq _ _ _ hr).trans hsec

private theorem froReal_handle_step {n : ℕ} {In Out NetQ NetR Query Value : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value) (κ : ℕ) (C : Finset (Fin n))
    (hcorrupt : ∀ i x s, i ∈ C → ((H κ C).handle (.inl (i, x))).run s = pure (none, s))
    (q : (Fin n × In) ⊕ RoutedNetQ n In (NetQ ⊕ RoutedNetQ n Query Query))
    (st : (H κ C).State × RandomOracleState Query Value)
    (hsec : st.2.secParam = κ) :
    (froRealHandler H sample κ C q st).map
        (fun (a, (p', ro')) => (a, (p', RandomOracle.ofList ro'.cache))) =
      froRealFnHandler (fun q s => ((H κ C).handle q).run s) sample κ C q
        (st.1, RandomOracle.ofList st.2.cache) := by
  rcases st with ⟨p, ro⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · rw [froReal_handle_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.pure_map, froRealFnHandler]
    · simp only [hi, ↓reduceIte, PMF.map_comp, froRealFnHandler]
      rw [← runFRO_map_ofList sample κ C _ ro hsec, PMF.map_comp]
      rfl
  · rw [froReal_handle_inr_inl H sample κ C hcorrupt, PMF.pure_map]
  · rw [froReal_handle_net, PMF.map_comp, froRealFnHandler]
    rw [← runFRO_map_ofList sample κ C _ ro hsec, PMF.map_comp]
    rfl
  · rw [froReal_handle_ro_corrupt, froRealFnHandler]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.map_comp]
      rw [← evalFRO_map_ofList sample κ roQ ro hsec, PMF.map_comp]
      rfl
    · simp only [hi, ↓reduceIte, PMF.pure_map]
  · rw [froReal_handle_ro_backdoor, PMF.map_comp, froRealFnHandler]
    rw [← evalFRO_map_ofList sample κ roQ ro hsec, PMF.map_comp]
    rfl

/-- **Universal function-table execution equation for `fro`-hybrid protocols:** for any hybrid
protocol `H` that returns `pure (none, s)` on corrupted party inputs (`i ∈ C`), any adversary `A`,
environment `Z`, and `(κ, z)`, executing `compose H (fro n sample).toProtocol` matches sampling
`p ← (H κ C).init` and running `froRealFnHandler` from `(p, fun _ => none)`. -/
theorem eval_exec_compose_fro_eq_fn
    {n : ℕ} {In Out NetQ NetR Query Value AdvQ AdvR : Type}
    [BEq Query] [LawfulBEq Query] [DecidableEq Query]
    (H : HybridProtocol n In Out NetQ NetR Query Value)
    (sample : ℕ → Query → ProbComp Value)
    (A : ExecAdversary n In Out (NetQ ⊕ RoutedNetQ n Query Query)
      (NetR ⊕ RoutedNetR Value Value) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n In Out AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hcorrupt : ∀ i x s, i ∈ C → ((H κ C).handle (.inl (i, x))).run s = pure (none, s)) :
    (exec (compose H (fro n sample).toProtocol) A C Z κ z).eval =
      ((H κ C).init).eval.bind fun p =>
        (ProbOracleComp.runWith
          (froRealFnHandler (fun q s => ((H κ C).handle q).run s) sample κ C)
          (absorbAdversary C A Z κ z) (p, fun _ => none)).map Prod.fst := by
  rw [exec_eq_exec_dummy, exec_dummyAdversary, SSP.eval_run_eq_runWith]
  change ((((H κ C).init >>= fun p =>
      (pure ({ secParam := κ } : RandomOracleState Query Value)) >>= fun ro =>
        pure (p, ro)).eval).bind
    (fun s : (H κ C).State × RandomOracleState Query Value =>
      (ProbOracleComp.runWith (froRealHandler H sample κ C)
        (absorbAdversary C A Z κ z) s).map Prod.fst)) = _
  uc_norm
  congr 1
  funext p
  exact ProbOracleComp.runWith_map_fst_of_invariant (froRealHandler H sample κ C)
    (froRealFnHandler (fun q s => ((H κ C).handle q).run s) sample κ C)
    (fun (p, ro) => (p, RandomOracle.ofList ro.cache)) (fun (_, ro) => ro.secParam = κ)
    (fun q st hsec a st' hy => froReal_handle_secParam H sample κ C hcorrupt q st hsec hy)
    (froReal_handle_step H sample κ C hcorrupt) (absorbAdversary C A Z κ z)
    (p, { secParam := κ }) rfl

end Cslib.Crypto.Protocols.UC
