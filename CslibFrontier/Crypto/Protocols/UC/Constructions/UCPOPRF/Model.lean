/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPOPRF.Protocol
public import CslibFrontier.Crypto.Protocols.UC.FROFunctionTable
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Function-Table Execution Model for `3HashSDHI` UC POPRF

This module specializes the generic `fro` function-table lift (`eval_exec_compose_fro_eq_fn` in
`CslibFrontier/Crypto/Protocols/UC/FROFunctionTable.lean`) to `poprfReal`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPOPRF/Protocol.lean`), interpreting
`poprfHybridHandle` directly against the corrupt-aware function-table party oracle `fnPartyRO`
(`realFnHandler`) on state `POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)` for every
static corruption set `C : Finset (Fin 2)` (`eval_exec_poprfReal_eq_realFn`).

This is an original state-representation lemma in the local typed pull and programmable
random-oracle UC port model (not a cited result), part of Layer 2 of `#17987`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.POPRF.POPRFExecSpec`: environment execution spec for dummy-adversary
  executions of `poprfReal` and `poprfSim`.
* `Cslib.Crypto.Protocols.UC.POPRF.stepROFn`, `Cslib.Crypto.Protocols.UC.POPRF.fnPartyRO`,
  `Cslib.Crypto.Protocols.UC.POPRF.realFnHandler`: function-table real execution model for all
  `C : Finset (Fin 2)`.

## Main results

* `Cslib.Crypto.Protocols.UC.POPRF.eval_exec_poprfReal_eq_realFn`: universal function-table
  presentation of the real `poprfReal` execution for every `C : Finset (Fin 2)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid execution and dummy
  adversary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.POPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC

/-! ### Execution oracle specification and function-table real handler -/

/-- Environment oracle signature for dummy-adversary executions of `poprfReal` and `poprfSim`. -/
abbrev POPRFExecSpec (F : DecodablePrimeOrderGroupFamily) :
    (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F) → Type :=
  FROExecSpec 2 POPRFInput (POPRFOutput F.Desc) POPRFNetQ (POPRFNetR F.Desc) (POPRFROQuery F)
    POPRFROValue

open Classical in
/-- Single `poprfRO` query step on a total random-oracle table. -/
@[expose] noncomputable def stepROFn (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (roQ : POPRFROQuery F) (ro : POPRFROQuery F → Option POPRFROValue) :
    PMF (POPRFROValue × (POPRFROQuery F → Option POPRFROValue)) :=
  froStepFn (poprfROSample F outBits) κ roQ ro

open Classical in
/-- Corrupt-aware function-table party oracle for `poprfHybridHandle`, matching `corruptRouter C`
around `poprfRO`: honest parties (`i ∉ C`) query `stepROFn`, while corrupted parties (`i ∈ C`)
receive `none`. -/
@[expose] noncomputable def fnPartyRO (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : Fin 2 × POPRFROQuery F) →
      StateT (POPRFROQuery F → Option POPRFROValue) PMF (Option POPRFROValue) :=
  froPartyFn (poprfROSample F outBits) κ C

open Classical in
/-- Function-table execution handler of `poprfReal` for every `C`, interpreting `poprfHybridHandle`
against `fnPartyRO` on state `POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)`. -/
@[expose] noncomputable def realFnHandler (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × POPRFInput) ⊕ RoutedNetQ 2 POPRFInput (POPRFRealNetQ F)) →
      StateT (POPRFProtoState F × (POPRFROQuery F → Option POPRFROValue)) PMF (POPRFExecSpec F q) :=
  froRealFnHandler (poprfHybridHandle F C) (poprfROSample F outBits) κ C

/-! ### Lifting `poprfReal` to `realFnHandler` -/

/-- **Universal function-table real execution equation:** for every corruption set `C`, adversary
`A`, environment `Z`, and `(κ, z)`, the real `poprfReal` execution equals sampling `d ← gen κ` and
uniform `k : ZMod (F.order d)` and running `realFnHandler`. -/
theorem eval_exec_poprfReal_eq_realFn (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (outBits : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 POPRFInput (POPRFOutput F.Desc) (POPRFRealNetQ F) (POPRFRealNetR F)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 POPRFInput (POPRFOutput F.Desc) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (poprfReal F gen outBits) A C Z κ z).eval =
      (gen κ).eval.bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun k =>
          (ProbOracleComp.runWith (realFnHandler F outBits κ C)
            (absorbAdversary C A Z κ z)
            ({ desc := d, key := k.val }, fun _ => none)).map Prod.fst := by
  classical
  have hcorrupt : ∀ i x (s : POPRFProtoState F),
      i ∈ C → ((poprfHybrid F gen κ C).handle (.inl (i, x))).run s = pure (none, s) := by
    intro i x s hi
    by_cases h0 : i = 0
    · subst h0
      simp only [poprfHybrid, StateT.run, poprfHybridHandle, hi, ↓reduceIte]
    · have h1 : i = 1 := by omega
      subst h1
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [poprfHybrid, StateT.run, poprfHybridHandle, hi, h10, ↓reduceIte]
  rw [poprfReal, eval_exec_compose_fro_eq_fn (poprfHybrid F gen) (poprfROSample F outBits) A C Z κ
    z hcorrupt]
  change ((((do
    let d ← gen κ
    let k ← ProbComp.uniform (ZMod (F.order d))
    return ({ desc := d, key := k.val } : POPRFProtoState F)).eval)).bind _) = _
  uc_norm [ProbComp.eval_uniform]

end Cslib.Crypto.Protocols.UC.POPRF
