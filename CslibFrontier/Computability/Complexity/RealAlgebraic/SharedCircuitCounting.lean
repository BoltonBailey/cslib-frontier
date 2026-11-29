/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
public import CslibFrontier.Logics.RealArithmetic.CircuitEquationEncoding
import CslibFrontier.Computability.Complexity.RealAlgebraic.ETRCounting
import CslibFrontier.Computability.Complexity.RealAlgebraic.TwoBlockCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Counting bounds for native families of shared real circuits

The input machines write the shallow gate equations and their Boolean matrix.
The existential reduction conjoins the gate guard with the matrix. The two-block
reduction places all gate values under the universal guard, preserving the
original existential prefix. Both reductions write the canonical framed words
in polynomial time without unfolding shared wires.

This adapts `LeanCanny.CountingHierarchy.RealCircuit.generated_feasibility_mem_CountingLevel`
and `LeanCanny.CountingHierarchy.RealCircuit.generated_mem_CountingLevel` from
`LeanCanny/CountingHierarchy/RealCircuit` at `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace Cslib.Complexity.RealAlgebraic

open Cslib.Circuits Cslib.Logic.RealArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool} {n g : α → ℕ}

/-- A family of shared circuits with polynomial-time writers for its gate
equations and matrix has real feasibility in C₂₆P. -/
theorem realCircuitFeasibility_mem_CountingLevel
    (program : (a : α) → Program (arithSignature ℤ) (n a) (g a))
    (matrix : (a : α) → Formula (n a + g a))
    (hgate : ComputableInPolyTime (fun a => (List.finRange (g a)).map fun i =>
      encTerm (n a + g a) ((program a).realGateEquation i)) input (encList encBits))
    (hmatrix : ComputableInPolyTime (fun a => encFormula (n a + g a) (matrix a))
      input encBits) :
    {a | ∃ x : Fin (n a) → ℝ,
      Fin.append x ((program a).eval (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) x) ∈
        (matrix a).solutionSet} ∈ CountingLevel 26 input := by
  refine (show PolyTimeReducible input encBits _ ETR from ?_).mem_CountingLevel
    etr_mem_CountingLevel
  refine ⟨fun a => encFormula (n a + g a) (.and (program a).realGateGuard (matrix a)),
    Program.realExistentialMatrix_word_polyTime program matrix
      (Program.realGateGuard_word_polyTime program hgate) hmatrix, ?_⟩
  intro a
  exact ((program a).exists_append_eval_mem_iff (matrix a)).trans
    (encFormula_mem_ETR _).symm

/-- A family of shared circuits with polynomial-time writers for its gate
equations and matrix and a unary outer-block reader has two-block truth in C₆₀P. -/
theorem realCircuitTwoBlock_mem_CountingLevel {r s : α → ℕ}
    (program : (a : α) → Program (arithSignature ℤ) (r a + s a) (g a))
    (matrix : (a : α) → Formula ((r a + s a) + g a))
    (hr : ComputableInPolyTime r input encUnary)
    (hgate : ComputableInPolyTime (fun a => (List.finRange (g a)).map fun i =>
      encTerm ((r a + s a) + g a) ((program a).realGateEquation i)) input (encList encBits))
    (hmatrix : ComputableInPolyTime (fun a => encFormula ((r a + s a) + g a) (matrix a))
      input encBits) :
    {a | ∃ x : Fin (r a) → ℝ, ∀ y : Fin (s a) → ℝ,
      Fin.append (Fin.append x y) ((program a).eval
        (arithInterpretationWith ℤ (Int.cast : ℤ → ℝ)) (Fin.append x y)) ∈
          (matrix a).solutionSet} ∈ CountingLevel 60 input := by
  let word a := encFormula (r a + (s a + g a)) ((program a).realUniversalMatrix (matrix a))
  have hword : ComputableInPolyTime word input encBits :=
    Program.realUniversalMatrix_word_polyTime program matrix
      (Program.realGateGuard_word_polyTime program hgate) hmatrix
  refine (show PolyTimeReducible input encBits _ ExistsForallTheory from ?_).mem_CountingLevel
    existsForallTheory_mem_CountingLevel
  refine ⟨fun a => encPair encUnary encBits (r a, word a), (hr.prod hword).encoding_comp, ?_⟩
  intro a
  change _ ↔ encPair encUnary encBits (r a, word a) ∈ ExistsForallTheory
  dsimp only [word]
  rw [encFormula_mem_ExistsForallTheory]
  exact exists_congr fun x => ((program a).mem_realUniversalMatrix_iff (matrix a) x).symm

end Cslib.Complexity.RealAlgebraic
