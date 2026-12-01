/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module

import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.PCR
import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole
import CslibFrontier.Logics.Propositional.Pigeonhole.Variants
import Mathlib.Data.ZMod.Basic

/-!
# Boolean assignments distinguishing the pigeonhole variants
-/

namespace CslibFrontierTests.ProofComplexity.PigeonholeVariants

open Cslib.Logic.PL Cslib.Logic.PL.Algebraic Cslib.BitString

example : (CNF.ontoPigeonhole 1 2).eval (fun _ => true) = true ∧
    (CNF.functionalPigeonhole 1 2).eval (fun _ => true) = false := by decide

example : (CNF.functionalPigeonhole 1 2).eval (fun v => decide (v.2 = 0)) = true ∧
    (CNF.ontoFunctionalPigeonhole 1 2).eval (fun v => decide (v.2 = 0)) = false := by decide

example : (CNF.ontoFunctionalPigeonhole 2 2).eval (fun v => decide (v.1 = v.2)) = true ∧
    (CNF.ontoFunctionalPigeonhole 0 0).eval (fun _ => false) = true ∧
    (CNF.ontoPigeonhole 0 1).eval (fun _ => false) = false := by decide

-- In characteristic two one pigeon can occupy all three holes of the linear onto system.
example : IsBoolSolution (algOntoPHP 1 3 (ZMod 2)) (fun _ => true) := by
  rw [isBoolSolution_algOntoPHP_iff, isBoolSolution_algPHP_iff]
  refine ⟨⟨fun _ => ?_, fun i i' _ h => (h.ne (Subsingleton.elim i i')).elim⟩, fun _ => ?_⟩
  · simpa [bitPoint] using (show (3 : ZMod 2) = 1 by decide)
  · simp [bitPoint]

-- Identifying the two variables in a row still counts the occupied coordinate twice.
example : MvPolynomial.eval (fun _ : Unit => (1 : ℤ))
    (MvPolynomial.rename (fun _ : Fin 2 => ()) (sumEqOnePoly Finset.univ id)) = -1 := by
  rw [rename_sumEqOnePoly, eval_sumEqOnePoly]
  norm_num

example : ¬ IsBoolSolution (algPHP 1 3 ℚ) (fun _ => true) := by
  intro h
  have hrow := ((isBoolSolution_algPHP_iff _).1 h).1 0
  norm_num [bitPoint] at hrow

example : ¬ IsBoolSolution (algOntoFPHP 1 3 (ZMod 2)) (fun _ => true) := by
  intro h
  have hf := ((isBoolSolution_algOntoFPHP_iff _).1 h).1 _
    (algPHPFunctionalityAxiom_mem_algFPHP 0 (by decide : (0 : Fin 3) ≠ 1))
  simp [bitPoint] at hf

example (R : Type*) [CommRing R] :
    IsBoolSolution (algOntoFPHP 1 1 R) (pigeonIndicator id) := by
  refine (isBoolSolution_algOntoFPHP_iff _).2
    ⟨isBoolSolution_algFPHP_pigeonIndicator Function.injective_id, fun j => ?_⟩
  fin_cases j
  simp [bitPoint, pigeonIndicator]

example : ¬ IsBoolSolution (algOntoPHP 0 1 ℤ) (fun _ => false) := by
  intro h
  have hcol := ((isBoolSolution_algOntoPHP_iff _).1 h).2 0
  simp at hcol

example (R : Type*) [CommRing R] :
    ∀ p ∈ algFPHPWithTwins 1 1 R,
      MvPolynomial.eval (Literal.toPolyAssignment R (pigeonIndicator id)) p = 0 :=
  (eval_algFPHPWithTwins_eq_zero_iff _).2
    (isBoolSolution_algFPHP_pigeonIndicator Function.injective_id)

-- With no holes both presentations admit the same one-line refutation.
example (K : Type*) [Field K] :
    PC.IsProof ((CNF.functionalPigeonhole 1 0).toPCRPolys K) [1] ∧
      PC.IsProof (algFPHPWithTwins 1 0 K) [1] ∧
      PC.size [(1 : MvPolynomial (Literal (Fin 1 × Fin 0)) K)] = 1 ∧
      PC.degree [(1 : MvPolynomial (Literal (Fin 1 × Fin 0)) K)] = 0 := by
  have hc : ([] : Clause (Fin 1 × Fin 0)) ∈ CNF.functionalPigeonhole 1 0 := by decide
  have ha : 1 ∈ algFPHPConstraints 1 0 K :=
    mem_algFPHPConstraints.2 (.inl ⟨0, algPHPPigeonPoly_zero 0⟩)
  refine ⟨PC.IsProof.nil.mem ?_, PC.IsProof.nil.mem ?_, by simp, by simp⟩
  · simpa using CNF.toPCRPoly_mem_toPCRPolys (R := K) hc
  · exact List.mem_append_left _ (List.mem_map.2 ⟨1, ha, map_one _⟩)

end CslibFrontierTests.ProofComplexity.PigeonholeVariants
