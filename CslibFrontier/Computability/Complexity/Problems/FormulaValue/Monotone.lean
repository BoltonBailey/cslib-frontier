/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.FormulaValue.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Monotone Boolean formula value problem in logarithmic space

This module proves that the monotone Boolean formula value problem lies in deterministic
logarithmic space on the general formula-value encoding `Cslib.Complexity.encFormulaValue`
(`Cslib.Complexity.monotoneFormulaValue_mem_L`).

Monotonicity (`Cslib.Circuits.Formula.IsMonotone`) is recognized by a 7-state finite-state
transducer (`Turing.MultiTapeTM.ComputableInLogSpace.of_foldl_bool`) scanning the framed prefix
token stream for any `.not` token (`delimit [true, false]`) and combined with
`Cslib.Complexity.computableInLogSpace_evalFormula`.

## Main results

* `Cslib.Complexity.monotoneFormulaValue_mem_L`: `MonotoneFormulaValue ∈ L encFormulaValue`.

## References

* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
-/

public section

open Cslib.Circuits Cslib.Circuits.Boolean

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

namespace FormulaValue

/-- States of the 7-state DFA checking whether a prefix-token-encoded formula contains no `.not`
token (`delimit [true, false]`). -/
private inductive MonoState where
  | tokStart
  | bit0
  | afterOne
  | bit1
  | skipMark
  | skipData
  | bad
  deriving DecidableEq

private instance : Fintype MonoState :=
  ⟨{.tokStart, .bit0, .afterOne, .bit1, .skipMark, .skipData, .bad},
    fun s => by cases s <;> simp⟩

private def monoStep : MonoState → Bool → MonoState
  | .bad, _ => .bad
  | .tokStart, true => .bit0
  | .tokStart, false => .tokStart
  | .bit0, false => .skipMark
  | .bit0, true => .afterOne
  | .afterOne, true => .bit1
  | .afterOne, false => .tokStart
  | .bit1, false => .bad
  | .bit1, true => .skipMark
  | .skipMark, true => .skipData
  | .skipMark, false => .tokStart
  | .skipData, _ => .skipMark

private theorem foldl_monoStep_bad (w : List Bool) : w.foldl monoStep .bad = .bad := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [monoStep] using ih

private theorem foldl_monoStep_skipMark_frame (w : List Bool) :
    (delimit w).foldl monoStep .skipMark = .tokStart := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [delimit_cons, monoStep] using ih

private theorem foldl_monoStep_encFormula {n : ℕ} (F : Formula Boolean.signature n) :
    (encFormula F).foldl monoStep .tokStart = if F.isMonotone then .tokStart else .bad := by
  induction F with
  | input i =>
    simp only [encFormula_apply, Formula.tokens, encList_cons, encList_nil, List.append_nil,
      encFormulaToken, Function.Embedding.coeFn_mk, delimit_cons,
      List.foldl_cons, monoStep, foldl_monoStep_skipMark_frame, Formula.isMonotone, ↓reduceIte]
  | gate op args ih =>
    cases op with
    | const c =>
      cases c <;>
        simp [encFormula_apply, Formula.tokens, encFormulaToken,
          delimit_cons, delimit_nil, monoStep, Formula.isMonotone]
    | not =>
      simp only [encFormula_apply, Formula.tokens, encList_cons, List.foldl_append,
        encFormulaToken, Function.Embedding.coeFn_mk, delimit_cons,
        delimit_nil, List.foldl_cons, List.foldl_nil, monoStep, foldl_monoStep_bad,
        Formula.isMonotone, Bool.false_eq_true, ↓reduceIte]
    | and | or =>
      simp only [encFormula_apply, Formula.tokens, encList_cons, encList_append,
        List.foldl_append, Formula.isMonotone]
      rw [show (delimit (encFormulaToken _)).foldl monoStep .tokStart = .tokStart by decide,
        ← encFormula_apply, ih 0]
      rcases Bool.eq_false_or_eq_true (args 0).isMonotone with h0 | h0
      · simp [h0, ← encFormula_apply, ih 1]
      · simp [h0, foldl_monoStep_bad]

private theorem computableInLogSpace_isMonotone :
    ComputableInLogSpace (fun x : FormulaValueInstance => x.formula.isMonotone)
      encFormulaValue encBool := by
  have hproj : ComputableInLogSpace (fun x : FormulaValueInstance => encFormula x.formula)
      encFormulaValue encBits :=
    ComputableInLogSpace.of_undelimit fun x => by
      simp [encFormulaValue_apply, undelimit_delimit_append]
  have hdfa : ComputableInLogSpace (fun w : List Bool => decide (w.foldl monoStep .tokStart ≠ .bad))
      encBits encBool :=
    ComputableInLogSpace.of_foldl_bool .tokStart monoStep (fun s => decide (s ≠ .bad)) fun _ => rfl
  refine (hdfa.comp hproj).congr_fun fun x => ?_
  simp only [Function.comp_apply, foldl_monoStep_encFormula]
  cases x.formula.isMonotone <;> rfl

end FormulaValue

/-- **Monotone formula evaluation is in `L`**, on the same general encoding `encFormulaValue`
[Lynch1977]. -/
theorem monotoneFormulaValue_mem_L : MonotoneFormulaValue ∈ L encFormulaValue := by
  refine ⟨fun x => x.formula.eval Boolean.interpretation x.input && x.formula.isMonotone,
    ComputableInLogSpace.bool_and computableInLogSpace_evalFormula
      FormulaValue.computableInLogSpace_isMonotone, fun x => ?_⟩
  simp only [mem_MonotoneFormulaValue, mem_FormulaValue, Bool.and_eq_true,
    Formula.isMonotone_eq_true_iff]

end Cslib.Complexity
