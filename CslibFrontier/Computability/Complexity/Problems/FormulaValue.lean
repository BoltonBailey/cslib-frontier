/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue.Encoding
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.FormulaValue.Monotone
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

/-!
# The Boolean formula value problem in logarithmic space

The *Boolean formula value problem* (`Cslib.Complexity.FormulaValue`) asks whether an arbitrary
(possibly deeply unbalanced, linear-depth) De Morgan Boolean formula evaluates to `true` on a
given Boolean input assignment. In stark contrast to `Cslib.Complexity.CircuitValue`, which is
`P`-complete under logarithmic-space reductions [Ladner1975], Nancy Lynch proved that evaluating
arbitrary unbalanced Boolean formulas lies in deterministic logarithmic space `L` [Lynch1977].

## Module structure

* `CslibFrontier.Computability.Complexity.Problems.FormulaValue.Encoding`: monotone formulas
  (`Cslib.Circuits.Formula.IsMonotone`, `Cslib.Circuits.Formula.isMonotone`), prefix-order
  tokenization and injective encodings (`Cslib.Complexity.FormulaToken`,
  `Cslib.Circuits.Formula.tokens`, `Cslib.Complexity.encFormulaToken`,
  `Cslib.Complexity.encFormula`, `Cslib.Circuits.Boolean.encDeMorganFormula`), and problem
  definitions (`Cslib.Complexity.FormulaValueInstance`, `Cslib.Complexity.encFormulaValue`,
  `Cslib.Complexity.FormulaValue`, `Cslib.Complexity.MonotoneFormulaValue`).
* `CslibFrontier.Computability.Complexity.Problems.FormulaValue.LogSpace`: stackless
  `O(log N)`-space Lynch (1977) counter-program evaluator
  (`Cslib.Complexity.computableInLogSpace_evalFormula`, `Cslib.Complexity.formulaValue_mem_L`).
* `CslibFrontier.Computability.Complexity.Problems.FormulaValue.Monotone`: 7-state finite-state
  monotonicity recognizer (`Cslib.Complexity.monotoneFormulaValue_mem_L`).
* This module re-exports all three submodules and records the `P` membership and logspace
  reduction to `CircuitValue` corollaries.

## Main results

* `Cslib.Complexity.formulaValue_mem_P`: `FormulaValue ∈ P encFormulaValue`.
* `Cslib.Complexity.formulaValue_logSpaceReducible_circuitValue`: `FormulaValue` reduces in
  logarithmic space to `CircuitValue`.

## References

* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
-/

public section

namespace Cslib.Complexity

/-- **Boolean formula evaluation is in `P`**, directly from `FormulaValue ∈ L ⊆ P`. -/
theorem formulaValue_mem_P : FormulaValue ∈ P encFormulaValue :=
  L_subset_P formulaValue_mem_L

/-- **Boolean formula evaluation reduces in logarithmic space to the circuit value problem**,
combining `FormulaValue ∈ L ⊆ P` with Ladner's `P`-hardness of `CircuitValue` [Ladner1975]. -/
theorem formulaValue_logSpaceReducible_circuitValue :
    LogSpaceReducible encFormulaValue encCircuitValue FormulaValue CircuitValue :=
  CircuitValue.logSpaceHard encFormulaValue FormulaValue formulaValue_mem_P

end Cslib.Complexity
