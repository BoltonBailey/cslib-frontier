/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of exact matrix cross interpolation)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CrossInterpolation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Cross-interpolation boundary tests

A rectangular matrix with a nonsymmetric rank-two core gives total `9`; reversing its row and
column marginals gives `6`. A single modified entry in a rank-one matrix forces a second pivot.
The empty selection and a singular selected minor exercise the two boundaries of the
discrepancy oracle.
-/

open Matrix Cslib.ForMathlib.Matrix
open scoped Matrix BigOperators

-- This module contains regression witnesses, not a public library interface.
set_option linter.privateModule false

namespace CslibFrontierTests.MatrixCrossInterpolation

private def weighted : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 4], ![3, 6, 12]]

private def selectedRow : Fin 1 → Fin 2 := fun _ => 0

private def selectedCol : Fin 1 → Fin 3 := fun _ => 0

private theorem weighted_core : weighted.submatrix selectedRow selectedCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

-- Weighted entries count multiple interior completions: the rank-one cross interpolant
-- reconstructs `weighted` and contracts via `sum_crossInterpolation` to `28`.
example :
    crossInterpolation weighted selectedRow selectedCol = weighted ∧
      (∑ i, ∑ j, crossInterpolation weighted selectedRow selectedCol i j) = 28 := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [crossInterpolation_apply, weighted_core]
    simp only [inv_one, one_mulVec, dotProduct, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> norm_num [weighted, selectedRow, selectedCol]
  · rw [sum_crossInterpolation, weighted_core]
    norm_num [weighted, selectedRow, selectedCol, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

-- A nonsymmetric two-dimensional core makes exchanging the marginals observable.
private def oriented : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 1, 2], ![0, 1, 4]]

private theorem oriented_core :
    oriented.submatrix (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3) =
      ![![1, 1], ![0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem oriented_inverse :
    (oriented.submatrix (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3))⁻¹ =
      ![![1, -1], ![0, 1]] := by
  apply Matrix.inv_eq_right_inv
  rw [oriented_core]
  decide +kernel

private theorem oriented_reconstructed :
    crossInterpolation oriented (id : Fin 2 → Fin 2) (Fin.castSucc : Fin 2 → Fin 3) =
      oriented :=
  crossInterpolation_eq_of_rank_le (by rw [oriented_core]; decide +kernel)
    (by simpa using rank_le_card_height oriented)

example :
    (∑ i, ∑ j, oriented i j) = 9 ∧
      (fun a : Fin 2 => ∑ j, oriented a j) ⬝ᵥ
        ((oriented.submatrix id Fin.castSucc)⁻¹ *ᵥ
          fun a => ∑ i, oriented i (Fin.castSucc a)) = 6 := by
  constructor
  · conv_lhs => rw [← oriented_reconstructed]
    rw [sum_crossInterpolation, oriented_inverse]
    norm_num [oriented, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp only [oriented_inverse]
    norm_num [oriented, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def perturbed : Matrix (Fin 2) (Fin 3) ℚ := ![![1, 2, 4], ![3, 7, 12]]

private theorem perturbed_core : perturbed.submatrix selectedRow selectedCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private theorem perturbed_discrepancy :
    perturbed 1 1 ≠ crossInterpolation perturbed selectedRow selectedCol 1 1 := by
  rw [crossInterpolation_apply, perturbed_core]
  norm_num [perturbed, selectedRow, selectedCol, dotProduct, Fin.sum_univ_one]

example : 1 < perturbed.rank :=
  rank_lt_of_ne_crossInterpolation (by simp [perturbed_core]) perturbed_discrepancy

example : crossResidualNumerator perturbed selectedRow selectedCol 1 1 = 1 := by
  rw [crossResidualNumerator_eq (by simp [perturbed_core]), crossInterpolation_apply,
    perturbed_core]
  norm_num [perturbed, selectedRow, selectedCol, dotProduct, Fin.sum_univ_one]

-- No pivots: the interpolant is zero and the discrepancy is the original entry.
example (A : Matrix (Fin 2) (Fin 3) ℚ) :
    crossInterpolation A (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 3) = 0 := by
  ext i j
  simp [crossInterpolation, Matrix.mul_apply]

example (A : Matrix (Fin 2) (Fin 3) ℚ) (i : Fin 2) (j : Fin 3) :
    crossResidualNumerator A (Fin.elim0 : Fin 0 → Fin 2) (Fin.elim0 : Fin 0 → Fin 3) i j =
      A i j := by
  rw [crossResidualNumerator_eq (by simp)]
  simp [crossInterpolation, Matrix.mul_apply]

-- A singular selected core violates `hdet`: `crossResidualNumerator` is `-1` even though
-- `det = 0` and entry `(1, 1)` equals the zero cross interpolant, demonstrating why `hdet`
-- is required in `crossResidualNumerator_eq` and `crossResidualNumerator_ne_zero_iff`.
private def singularCore : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![1, 0]]

example :
    (singularCore.submatrix selectedRow selectedRow).det = 0 ∧
      crossResidualNumerator singularCore selectedRow selectedRow 1 1 = -1 ∧
      crossInterpolation singularCore selectedRow selectedRow 1 1 = singularCore 1 1 := by
  refine ⟨by rw [Matrix.det_fin_one]; rfl, ?_, ?_⟩
  · let e : Fin 1 ⊕ Unit ≃ Fin 2 :=
      (Equiv.sumCongr (Equiv.refl (Fin 1)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
    have hsub :
        border (singularCore.submatrix selectedRow selectedRow)
          (fun a => singularCore (selectedRow a) 1)
          (fun a => singularCore 1 (selectedRow a)) (singularCore 1 1) =
          singularCore.submatrix e e := by
      ext (a | ⟨⟩) (b | ⟨⟩) <;>
        (try obtain rfl : a = 0 := Fin.eq_zero a) <;>
        (try obtain rfl : b = 0 := Fin.eq_zero b) <;> rfl
    rw [crossResidualNumerator, hsub, Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]
    norm_num [singularCore]
  · rw [crossInterpolation_apply]
    have h0 : singularCore.submatrix selectedRow selectedRow = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      rfl
    rw [h0, Matrix.inv_zero]
    norm_num [singularCore, selectedRow, dotProduct]

end CslibFrontierTests.MatrixCrossInterpolation
