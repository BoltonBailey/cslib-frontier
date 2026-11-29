/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/
module
-- upstream: local-only (formula-to-equation regression tests)

import CslibFrontier.Computability.Complexity.Problems.RealArithmetic
import CslibFrontier.Logics.RealArithmetic.FormulaEquation

/-! Real zeros for a mixed Boolean formula and rejection of malformed input. -/

set_option linter.privateModule false

namespace CslibFrontierTests.FormulaEquation

open Cslib.Logic.RealArithmetic Cslib.Complexity

private def mixed : Formula 1 :=
  .and (.not (.ltZero (.var 0))) (.or (.eqZero (.const 1)) (.ltZero (.const (-1))))

example : ∃ y, (formulaWordEquation true (encFormula 1 mixed)).eval y = 0 := by
  have hmem : encFormula 1 mixed ∈ ETR := (encFormula_mem_ETR _).mpr
    ⟨fun _ => 0, by simp [mixed, Formula.solutionSet, Term.eval]⟩
  obtain ⟨x, hx⟩ := (mem_ETR_iff_ofWord _).mp hmem
  obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff true _ x).mpr hx
  exact ⟨y, hy⟩

private theorem empty_formula_word_invalid : validFormulaWord [] ≠ true := by
  intro hvalid
  obtain ⟨p, hp⟩ := validFormulaWord_eq_true_iff.mp hvalid
  cases p <;> simp [encFormula_apply, encFormula_tokens] at hp

example : ¬ ∃ y, (formulaWordEquation true []).eval y = 0 := by
  rintro ⟨y, hy⟩
  have h := (formulaWordEquation_eval_zero_iff true [] _).mp ⟨y, rfl, hy⟩
  rw [Formula.ofWord_of_not_valid empty_formula_word_invalid, Formula.solutionSet] at h
  exact h

example : ∃ y, (formulaWordEquation false []).eval y = 0 := by
  have h : Fin.elim0 ∉ (Formula.ofWord []).solutionSet := by
    simp [Formula.ofWord_of_not_valid empty_formula_word_invalid, Formula.solutionSet]
  obtain ⟨y, _, hy⟩ := (formulaWordEquation_eval_zero_iff false [] Fin.elim0).mpr h
  exact ⟨y, hy⟩

end CslibFrontierTests.FormulaEquation
