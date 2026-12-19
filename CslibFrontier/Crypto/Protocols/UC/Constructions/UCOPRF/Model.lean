/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.FROFunctionTable
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Function-Table Execution Model for Hashed-DH (`2HashDH`) UC OPRF

This module specializes the generic `fro` function-table lift (`eval_exec_compose_fro_eq_fn` in
`CslibFrontier/Crypto/Protocols/UC/FROFunctionTable.lean`) to `oprfReal` by interpreting
`oprfHybridHandle` directly against the corrupt-aware function-table party oracle `fnPartyRO`
(`realFnHandler`) on state `OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)` for every
static corruption set `C : Finset (Fin 2)` (`eval_exec_oprfReal_eq_realFn`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `oprfReal` and `oprfSim`.
* `Cslib.Crypto.Protocols.UC.OPRF.stepROFn`, `Cslib.Crypto.Protocols.UC.OPRF.fnPartyRO`,
  `Cslib.Crypto.Protocols.UC.OPRF.realFnHandler`: function-table real execution model for all
  `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.eval_exec_oprfReal_eq_realFn`: universal function-table
  presentation of the real `oprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and function-table real handler -/

/-- Environment oracle signature for dummy-adversary executions of `oprfReal` and `oprfSim`. -/
abbrev OPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F) → Type :=
  FROExecSpec 2 OPRFInput (OPRFOutput F.Desc) OPRFNetQ (OPRFNetR F.Desc) (OPRFROQuery F)
    OPRFROValue

open Classical in
/-- Single `oprfRO` query step on a total random-oracle table. -/
@[expose] noncomputable def stepROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : OPRFROQuery F) (ro : OPRFROQuery F → Option OPRFROValue) :
    PMF (OPRFROValue × (OPRFROQuery F → Option OPRFROValue)) :=
  RandomOracle.answer (fun q => (oprfROSample F outBits κ q).eval) roQ ro

open Classical in
/-- Corrupt-aware function-table party oracle for `oprfHybridHandle`, matching `corruptRouter C`
around `oprfRO`: honest parties (`i ∉ C`) query `stepROFn`, while corrupted parties (`i ∈ C`)
receive `none`. -/
@[expose] noncomputable def fnPartyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × OPRFROQuery F) →
      StateT (OPRFROQuery F → Option OPRFROValue) PMF (Option OPRFROValue)
  | (i, roQ), ro =>
    if i ∈ C then PMF.pure (none, ro)
    else (stepROFn F outBits κ roQ ro).map fun (v, ro') => (some v, ro')

open Classical in
/-- Function-table execution handler of `oprfReal` for every `C`, interpreting `oprfHybridHandle`
against `fnPartyRO` on state `OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)`. -/
@[expose] noncomputable def realFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × OPRFInput) ⊕ RoutedNetQ 2 OPRFInput (OPRFRealNetQ F)) →
      StateT (OPRFProtoState F × (OPRFROQuery F → Option OPRFROValue)) PMF (OPRFExecSpec F q)
  | .inl (i, x), (p, ro) =>
    if i ∈ C then PMF.pure (none, (p, ro))
    else (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (oprfHybridHandle F C (.inl (i, x)) p) ro).map (Equiv.prodAssoc _ _ _)
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr (.inl netQ)), (p, ro) =>
    (ProbOracleComp.runWith (fnPartyRO F outBits κ C)
        (oprfHybridHandle F C (.inr netQ) p) ro).map
      fun ((out, p'), ro') => (.inr (.inl out), (p', ro'))
  | .inr (.inr (.inr (.inl (i, roQ)))), (p, ro) =>
    if i ∈ C then
      (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inl (some v))), (p, ro'))
    else PMF.pure (.inr (.inr (.inl none)), (p, ro))
  | .inr (.inr (.inr (.inr roQ))), (p, ro) =>
    (stepROFn F outBits κ roQ ro).map fun (v, ro') => (.inr (.inr (.inr v)), (p, ro'))

/-! ### Lifting `oprfReal` to `realFnHandler` -/

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `oprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `realFnHandler`. -/
theorem eval_exec_oprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 OPRFInput (OPRFOutput F.Desc) (OPRFRealNetQ F) (OPRFRealNetR F) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 OPRFInput (OPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (oprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (realFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            ({ desc := d, key := k.val }, fun _ => none)).map Prod.fst := by
  classical
  have hcorrupt : ∀ i x (s : OPRFProtoState F),
      i ∈ C → ((oprfHybrid F gen κ C).handle (.inl (i, x))).run s = pure (none, s) := by
    intro i x s hi
    by_cases h0 : i = 0
    · subst h0
      simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, ↓reduceIte]
    · have h1 : i = 1 := by omega
      subst h1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [oprfHybrid, StateT.run, oprfHybridHandle, hi, h10, ↓reduceIte]
  have hparty : froPartyFn (oprfROSample F outBits) κ C = fnPartyRO F outBits κ C := by
    funext ⟨i, roQ⟩ ro
    rfl
  have hfn : froRealFnHandler (fun q s => ((oprfHybrid F gen κ C).handle q).run s)
      (oprfROSample F outBits) κ C = realFnHandler F outBits κ C := by
    funext q ⟨p, ro⟩
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
    · simp only [froRealFnHandler, realFnHandler, hparty, oprfHybrid, StateT.run]
      rfl
    · rfl
    · simp only [froRealFnHandler, realFnHandler, hparty, oprfHybrid, StateT.run]
    · rfl
    · rfl
  rw [oprfReal, eval_exec_compose_fro_eq_fn (oprfHybrid F gen) (oprfROSample F outBits) A C Z κ
    z hcorrupt, hfn]
  change ((((do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))
    return ({ desc := d, key := k.val } : OPRFProtoState F)).eval)).bind _) = _
  uc_norm [ProbComp.eval_uniform]

end Cslib.Crypto.Protocols.UC.OPRF
