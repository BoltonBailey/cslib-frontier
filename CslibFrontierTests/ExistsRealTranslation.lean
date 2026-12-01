/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (SAT-to-ETR translation regression tests)

-- `import all`: exercises the private SAT-to-ETR translation (`coordinate`, `cnfFormula`,
-- `variableWord`, `cnfTokens`, `encList_cnfTokens`) directly without exporting the reduction
-- from `ExistsReal`.
import all CslibFrontier.Computability.Complexity.Classes.ExistsReal

/-!
# SAT-to-ETR translation regression witnesses

Checked witnesses exercising occurrence renumbering, polarity handling, token-stream encoding,
validity, and ETR membership/non-membership on concrete CNF instances with large binary variable
labels (`2 ^ 80`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ExistsRealTranslation

open Cslib.Complexity Cslib.Logic.PL Cslib.Logic.RealArithmetic Turing.MultiTapeTM

/-- Contradictory CNF using a large binary variable label (`2 ^ 80`) in both polarities:
`x_{2^80} ∧ ¬x_{2^80}`. -/
private def largeVarContradiction : CNF ℕ :=
  [[(2 ^ 80, true)], [(2 ^ 80, false)]]

/-- Both polarities of `2 ^ 80` renumber to rank `0` and emit a compact token stream. -/
example :
    cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction =
      [FormulaToken.and, FormulaToken.or, FormulaToken.eqZero (variableWord 0), FormulaToken.false,
        FormulaToken.and, FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 0),
        FormulaToken.false, FormulaToken.not, FormulaToken.false] ∧
      (encList encFormulaToken
        (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction)).length < 200 := by
  decide +kernel

/-- The translated ETR word of `largeVarContradiction` is syntactically valid and rejected by
`ETR`, because occurrence renumbering maps both polarities of `2 ^ 80` to coordinate `0`. -/
example :
    validFormulaWord
        (encList encFormulaToken
          (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction)) = true ∧
      encList encFormulaToken
          (cnfTokens (largeVarContradiction.vars.idxOf ·) largeVarContradiction) ∉ ETR := by
  rw [encList_cnfTokens]
  refine ⟨validFormulaWord_encFormula _, ?_⟩
  rw [encFormula_mem_ETR]
  rintro ⟨x, hpos, hneg, -⟩
  exact (hneg.resolve_right id) (hpos.resolve_right id)

/-- Satisfiable CNF using `2 ^ 80` in both polarities together with a second large binary label
`2 ^ 80 + 1`: `(x_{2^80} ∨ ¬x_{2^80 + 1}) ∧ ¬x_{2^80}`. -/
private def largeVarSat : CNF ℕ :=
  [[(2 ^ 80, true), (2 ^ 80 + 1, false)], [(2 ^ 80, false)]]

/-- First-occurrence renumbering assigns `2 ^ 80 ↦ 0` in both polarities and `2 ^ 80 + 1 ↦ 1`,
producing a compact ETR word. -/
example :
    cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat =
      [FormulaToken.and, FormulaToken.or, FormulaToken.eqZero (variableWord 0),
        FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 1), FormulaToken.false,
        FormulaToken.and, FormulaToken.or, FormulaToken.not, FormulaToken.eqZero (variableWord 0),
        FormulaToken.false, FormulaToken.not, FormulaToken.false] ∧
      (encList encFormulaToken
        (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat)).length < 250 := by
  decide +kernel

/-- The satisfiable large-label instance translates to a valid formula word accepted by `ETR`,
witnessed by setting every renumbered coordinate to `1` (`x_0 ≠ 0` and `x_1 ≠ 0`). -/
example :
    validFormulaWord
        (encList encFormulaToken (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat)) = true ∧
      encList encFormulaToken (cnfTokens (largeVarSat.vars.idxOf ·) largeVarSat) ∈ ETR := by
  rw [encList_cnfTokens]
  refine ⟨validFormulaWord_encFormula _, ?_⟩
  rw [encFormula_mem_ETR]
  exact ⟨fun _ => 1, Or.inr (Or.inl one_ne_zero), Or.inl one_ne_zero, id⟩

end CslibFrontierTests.ExistsRealTranslation
