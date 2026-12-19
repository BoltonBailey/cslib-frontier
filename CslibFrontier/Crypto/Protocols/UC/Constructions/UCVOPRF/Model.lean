/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.FROFunctionTable
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Function-Table Real Execution Model for Verifiable `2HashDH` UC VOPRF

This module specializes the generic `fro` function-table lift (`eval_exec_compose_fro_eq_fn` in
`CslibFrontier/Crypto/Protocols/UC/FROFunctionTable.lean`) to `voprfReal` by interpreting
`voprfHybridHandle` directly against the corrupt-aware function-table party oracle `fnVPartyRO`
(`voprfRealFnHandler`) on state `VOPRFProtoState F × (VOPRFROQuery F → Option VOPRFROValue)` for
every static corruption set `C : Finset (Fin 2)` (`eval_exec_voprfReal_eq_realFn`).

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
  FROExecSpec 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) VOPRFNetQ (VOPRFNetR F.Desc)
    (VOPRFROQuery F) VOPRFROValue

/-- Initial `VOPRFProtoState F` for fixed group description `d` and nonzero scalar `k`: `pubKey`
starts at `none` for all corruption sets; when `0 ∈ C`, `key := 0`; when `0 ∉ C`, `key := k.val`.
-/
@[expose] def voprfInitProtoState (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : (ZMod (F.order d))ˣ) : VOPRFProtoState F :=
  if (0 : Fin 2) ∈ C then { desc := d, key := 0, pubKey := none }
  else { desc := d, key := (k : ZMod (F.order d)).val, pubKey := none }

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

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `voprfReal` execution equals sampling `d ← gen κ` and
uniform nonzero `k : (ZMod (F.order d))ˣ` and running `voprfRealFnHandler` from
`voprfInitProtoState F C d k`. -/
theorem eval_exec_voprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 VOPRFInput (VOPRFOutput F.Desc (List Bool))
      (VOPRFRealNetQ F) (VOPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2))
    (Z : Environment 2 VOPRFInput (VOPRFOutput F.Desc (List Bool)) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (voprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun k =>
          (ProbOracleComp.runWith (voprfRealFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            (voprfInitProtoState F C d k, fun _ => none)).map Prod.fst := by
  classical
  have hcorrupt : ∀ i x (s : VOPRFProtoState F),
      i ∈ C → ((voprfHybrid F gen κ C).handle (.inl (i, x))).run s = pure (none, s) := by
    intro i x s hi
    by_cases h0 : i = 0
    · subst h0
      simp only [voprfHybrid, StateT.run, voprfHybridHandle, hi, ↓reduceIte]
    · have h1 : i = 1 := by omega
      subst h1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [voprfHybrid, StateT.run, voprfHybridHandle, hi, h10, ↓reduceIte]
  have hparty : froPartyFn (voprfROSample F outBits) κ C = fnVPartyRO F outBits κ C := by
    funext ⟨i, roQ⟩ ro
    rfl
  have hfn : froRealFnHandler (fun q s => ((voprfHybrid F gen κ C).handle q).run s)
      (voprfROSample F outBits) κ C = voprfRealFnHandler F outBits κ C := by
    funext q ⟨p, ro⟩
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
    · simp only [froRealFnHandler, voprfRealFnHandler, hparty, voprfHybrid, StateT.run]
      rfl
    · rfl
    · simp only [froRealFnHandler, voprfRealFnHandler, hparty, voprfHybrid, StateT.run]
    · rfl
    · rfl
  rw [voprfReal, eval_exec_compose_fro_eq_fn (voprfHybrid F gen) (voprfROSample F outBits) A C Z κ
    z hcorrupt, hfn]
  change ((voprfHybrid F gen κ C).init).eval.bind _ = _
  uc_norm [voprfHybrid]
  congr 1
  funext d
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind, voprfInitProtoState,
      PMF.bind_const]
  · simp only [h0, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.bind_bind, PMF.pure_bind, voprfInitProtoState]

end Cslib.Crypto.Protocols.UC.VOPRF
