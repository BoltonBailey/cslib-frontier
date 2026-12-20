/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Analysis/ODE/TransferFunction.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Descriptor
public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The degree of a transfer function and the dimension of an index-one state

Every entry of the transfer function `H s = C (s I - A)⁻¹ B + D` of an LTI system with `n` states
is a real-rational function `P(s) / χ(s)`, where `χ` is the characteristic polynomial of `A` and
the numerator `P = Cslib.ForMathlib.LTISystem.numerator` has degree at most `n`
(`Cslib.ForMathlib.LTISystem.natDegree_numerator_le`,
`Cslib.ForMathlib.LTISystem.transferFunction_eq_div`). So the degree `max (deg P) (deg χ)` of this
representation, and hence the degree of the reduced fraction, is at most the number of states.

The numerator comes from the **matrix determinant lemma**: for the row `c` of `C` and the column
`b` of `B`, `det (s I - (A - b c)) = det (s I - A) (1 + c (s I - A)⁻¹ b)`, so
`c (s I - A)⁻¹ b = (χ_{A - b c}(s) - χ_A(s)) / χ_A(s)`. Both characteristic polynomials have degree
`n`, so no degree bound on the adjugate is needed.

For a descriptor system `E ż = F z + G u + b`, every index-one decoupling has exactly `rank E`
differential coordinates (`Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.card_eq_rank`):
`P₁ E Q₁ = 1` gives `≥`, and `E = E Q₁ Q₁'` gives `≤`. The realization of the decoupling therefore
has `rank E` states, whichever decoupling is chosen.

## Main definitions

* `Cslib.ForMathlib.LTISystem.numerator`: the numerator polynomial of an entry of the transfer
  function.

## Main results

* `Cslib.ForMathlib.LTISystem.natDegree_numerator_le`: its degree is at most the number of states.
* `Cslib.ForMathlib.LTISystem.transferFunction_eq_div`: off the roots of the characteristic
  polynomial, `H s i j = P(s) / χ(s)`.
* `Cslib.ForMathlib.DescriptorSystem.IndexOneDecoupling.card_eq_rank`: an index-one decoupling has
  `rank E` differential coordinates.
-/

public section

open Matrix Polynomial

namespace Cslib.ForMathlib

namespace LTISystem

variable {n m p : Type*} [Fintype n] [DecidableEq n] (S : LTISystem n m p)

/-- The **numerator** of entry `(i, j)` of the transfer function:
`χ_{A - b c} - χ_A + D i j χ_A`, for `b` the column `j` of `B` and `c` the row `i` of `C`. -/
@[expose] noncomputable def numerator (i : p) (j : m) : ℝ[X] :=
  (S.A - replicateCol Unit (fun k => S.B k j) * replicateRow Unit (S.C i)).charpoly -
    S.A.charpoly + Polynomial.C (S.D i j) * S.A.charpoly

/-- The numerator of an entry of the transfer function has degree at most the number of
states. -/
theorem natDegree_numerator_le (i : p) (j : m) :
    (numerator S i j).natDegree ≤ Fintype.card n := by
  refine natDegree_add_le_of_degree_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_
  · exact (charpoly_natDegree_eq_dim _).le
  · exact (charpoly_natDegree_eq_dim _).le
  · exact (natDegree_C_mul_le _ _).trans (charpoly_natDegree_eq_dim _).le

/-- A real characteristic polynomial evaluated at a complex `s` is `det (s I - A)`. -/
private theorem aeval_charpoly (A : Matrix n n ℝ) (s : ℂ) :
    aeval s A.charpoly = det (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)) := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, scalar_apply,
    smul_one_eq_diagonal]

/-- **The transfer function is real-rational of degree at most the number of states.** Off the
roots of the characteristic polynomial `χ` of `A` (the eigenvalues of `A`),
`H s i j = P(s) / χ(s)` with `P = S.numerator i j`. -/
theorem transferFunction_eq_div {s : ℂ} (hs : aeval s S.A.charpoly ≠ 0) (i : p) (j : m) :
    S.transferFunction s i j = aeval s (numerator S i j) / aeval s S.A.charpoly := by
  set M := s • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)
  have hM : IsUnit M.det := by rw [← aeval_charpoly]; exact isUnit_iff_ne_zero.2 hs
  have hsub : s • (1 : Matrix n n ℂ) - (S.A - replicateCol Unit (fun k => S.B k j) *
      replicateRow Unit (S.C i)).map (algebraMap ℝ ℂ) =
        M + replicateCol Unit (fun k => (S.B k j : ℂ)) * replicateRow Unit (fun k => (S.C i k : ℂ))
      := by
    ext a b
    simp [M, Matrix.mul_apply, sub_add]
  have key : aeval s (S.A - replicateCol Unit (fun k => S.B k j) *
      replicateRow Unit (S.C i)).charpoly =
        M.det * (1 + (S.C.map (algebraMap ℝ ℂ) * M⁻¹ * S.B.map (algebraMap ℝ ℂ)) i j) := by
    rw [aeval_charpoly, hsub, det_add_mul _ _ hM]
    congr 1
    rw [det_unique]
    simp [Matrix.mul_apply, Finset.sum_mul]
  have hH : S.transferFunction s i j =
      (S.C.map (algebraMap ℝ ℂ) * M⁻¹ * S.B.map (algebraMap ℝ ℂ)) i j + (S.D i j : ℂ) := rfl
  rw [hH, numerator, map_add, map_sub, map_mul, key, aeval_C, ← aeval_charpoly]
  have hχ : aeval s S.A.charpoly ≠ 0 := hs
  rw [aeval_charpoly] at hχ
  field_simp
  simp only [Complex.coe_algebraMap]
  ring

end LTISystem

namespace DescriptorSystem.IndexOneDecoupling

variable {ι m κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ρ] [DecidableEq κ]
  [DecidableEq ρ] {S : DescriptorSystem ι m}

/-- **An index-one decoupling has `rank E` differential coordinates.** In particular every
decoupling of the same system has the same number of states. -/
theorem card_eq_rank (D : S.IndexOneDecoupling κ ρ) : Fintype.card κ = S.E.rank := by
  refine le_antisymm ?_ ?_
  · calc Fintype.card κ = (1 : Matrix κ κ ℝ).rank := rank_one.symm
      _ = (D.P₁ * S.E * D.Q₁).rank := by rw [D.E₁₁]
      _ ≤ (D.P₁ * S.E).rank := rank_mul_le_left _ _
      _ ≤ S.E.rank := rank_mul_le_right _ _
  · calc S.E.rank = (S.E * D.Q₁ * D.Q₁').rank := by rw [← D.E_eq_mul_Q₁_mul_Q₁']
      _ ≤ D.Q₁'.rank := rank_mul_le_right _ _
      _ ≤ Fintype.card κ := rank_le_card_height _

end DescriptorSystem.IndexOneDecoupling

end Cslib.ForMathlib
