/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/
module
-- upstream: local-only (shared real circuit regression tests)

import CslibFrontier.Computability.Complexity.RealAlgebraic.SharedCircuitCounting

/-! The second gate reads the same square wire twice. -/

set_option linter.privateModule false

namespace CslibFrontierTests.RealCircuitEquation

open Cslib.Circuits Cslib.Logic.RealArithmetic
open Cslib.Complexity Cslib.Complexity.RealAlgebraic
open Turing.MultiTapeTM

private def doubledSquare : Program (arithSignature ℤ) 1 2 :=
  ((Program.empty : Program (arithSignature ℤ) 1 0).gate
    ⟨ArithOp.mul, fun _ => .input 0⟩).gate ⟨ArithOp.add, fun _ => .gate 0⟩

example (x : ℝ) :
    Fin.append (fun _ : Fin 1 => x) ![x * x, x * x + x * x] ∈
      doubledSquare.realGateGuard.solutionSet := by
  rw [Program.append_mem_realGateGuard_iff]
  funext i
  fin_cases i <;> rfl

-- The two shared gates are universally quantified under the guard, with the input fixed.
example (x : Fin 1 → ℝ) :
    x ∈ (doubledSquare.realUniversalMatrix (r := 1) (s := 0)
      (.eqZero (.var 2))).existsForallSolutionSet ↔ x 0 = 0 := by
  rw [Program.mem_realUniversalMatrix_iff]
  change (∀ _ : Fin 0 → ℝ, x 0 * x 0 + x 0 * x 0 = 0) ↔ _
  constructor
  · intro h
    have hz := h Fin.elim0
    simpa [← two_mul] using hz
  · intro hx y
    simp [hx]

example : ComputableInPolyTime
    (fun _ : List Bool => encFormula 3
      (doubledSquare.realUniversalMatrix (r := 1) (s := 0) (.eqZero (.var 2))))
    encBits encBits := by
  let program := fun _ : List Bool => doubledSquare
  let matrix : Formula 3 := .eqZero (.var 2)
  let words := (List.finRange 2).map fun i => encTerm 3 (doubledSquare.realGateEquation i)
  exact Program.realUniversalMatrix_word_polyTime (r := fun _ => 1) (s := fun _ => 0)
    program (fun _ => matrix) (Program.realGateGuard_word_polyTime program (.const words))
    (.const (encFormula 3 matrix))

-- With one input in each block, the matrix refers to both a universal input and the gate.
private def inputProduct : Program (arithSignature ℤ) 2 1 :=
  (Program.empty : Program (arithSignature ℤ) 2 0).gate ⟨ArithOp.mul, fun i => .input i⟩

example : ComputableInPolyTime
    (fun _ : List Bool => encFormula 3
      (inputProduct.realUniversalMatrix (r := 1) (s := 1)
        (.and (.eqZero (.var 1)) (.eqZero (.var 2)))))
    encBits encBits := by
  let program := fun _ : List Bool => inputProduct
  let matrix : Formula 3 := .and (.eqZero (.var 1)) (.eqZero (.var 2))
  let words := (List.finRange 1).map fun i => encTerm 3 (inputProduct.realGateEquation i)
  exact Program.realUniversalMatrix_word_polyTime (r := fun _ => 1) (s := fun _ => 1)
    program (fun _ => matrix) (Program.realGateGuard_word_polyTime program (.const words))
    (.const (encFormula 3 matrix))

example :
    Set.ofPred (fun _ : List Bool => ∃ x : Fin 1 → ℝ,
      Fin.append x (doubledSquare.eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) x) ∈
        (Formula.eqZero (.var (2 : Fin 3))).solutionSet) ∈ CountingLevel 26 encBits := by
  let program := fun _ : List Bool => doubledSquare
  let matrix : Formula 3 := .eqZero (.var 2)
  let words := (List.finRange 2).map fun i => encTerm 3 (doubledSquare.realGateEquation i)
  exact realCircuitFeasibility_mem_CountingLevel program (fun _ => matrix)
    (.const words) (.const (encFormula 3 matrix))

-- The universal input is quantified in the source sentence. Its product with the
-- existential input is then read from the generated gate coordinate.
example :
    Set.ofPred (fun _ : List Bool => ∃ x : Fin 1 → ℝ, ∀ y : Fin 1 → ℝ,
      Fin.append (Fin.append x y) (inputProduct.eval
        (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (Fin.append x y)) ∈
          (Formula.eqZero (.var (2 : Fin 3))).solutionSet) ∈ CountingLevel 60 encBits := by
  let program := fun _ : List Bool => inputProduct
  let matrix : Formula 3 := .eqZero (.var 2)
  let words := (List.finRange 1).map fun i => encTerm 3 (inputProduct.realGateEquation i)
  exact realCircuitTwoBlock_mem_CountingLevel (r := fun _ => 1) (s := fun _ => 1)
    program (fun _ => matrix) (.const 1) (.const words) (.const (encFormula 3 matrix))

end CslibFrontierTests.RealCircuitEquation
