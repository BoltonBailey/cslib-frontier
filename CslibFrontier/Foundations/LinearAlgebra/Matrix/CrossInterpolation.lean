/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, exact matrix cross interpolation and contraction)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact matrix cross interpolation

A nonsingular selected minor determines a cross interpolant from its full rows and columns.
The interpolant agrees with those rows and columns. A disagreement elsewhere supplies a larger
nonsingular minor, so a selection reaching the matrix rank reconstructs the entire matrix.
Its total sum needs only the selected row and column sums and the inverse of the small minor.

`Cslib.ForMathlib.Matrix.crossResidualNumerator` is a bordered determinant over any commutative
ring. Over a field, it is the interpolation error multiplied by the selected determinant.
Consequently an integer matrix admits a division-free discrepancy test, including at the empty
selection.

These are standard exact cross-interpolation identities, obtained from the Schur-complement
identity in `Matrix.det_border`; no algorithmic running-time claim is made here.

## Main results

* `Cslib.ForMathlib.Matrix.rank_lt_of_ne_crossInterpolation`: a discrepancy certifies that the
  selected minor has not reached the full rank.
* `Cslib.ForMathlib.Matrix.crossInterpolation_eq_of_rank_le`: a nonsingular minor of the full rank
  reconstructs the matrix.
* `Cslib.ForMathlib.Matrix.sum_crossInterpolation`: contract the interpolant using selected
  marginals.

## References

* Exact tensor cross interpolation: [NunezFernandezEtAl2022].
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped _root_.Matrix BigOperators

variable {m n : Type*} {k : ℕ}

/-- The determinant of the selected minor bordered by entry `(i, j)`. This uses no division and
is defined even when the selected minor is singular. -/
@[expose] def crossResidualNumerator {R : Type*} [CommRing R]
    (A : Matrix m n R) (rows : Fin k → m) (cols : Fin k → n) (i : m) (j : n) : R :=
  (border (A.submatrix rows cols) (fun a => A (rows a) j)
    (fun a => A i (cols a)) (A i j)).det

variable {K : Type*} [Field K]

/-- The cross interpolant `A[:, cols] * A[rows, cols]⁻¹ * A[rows, :]`. Its reconstruction
properties require the selected minor to be nonsingular. -/
@[expose] noncomputable def crossInterpolation (A : Matrix m n K)
    (rows : Fin k → m) (cols : Fin k → n) : Matrix m n K :=
  A.submatrix id cols * (A.submatrix rows cols)⁻¹ * A.submatrix rows id

/-- Evaluate the interpolant from the selected entries in one row and one column. -/
theorem crossInterpolation_apply (A : Matrix m n K) (rows : Fin k → m) (cols : Fin k → n)
    (i : m) (j : n) :
    crossInterpolation A rows cols i j =
      (fun a => A i (cols a)) ⬝ᵥ
        ((A.submatrix rows cols)⁻¹ *ᵥ fun a => A (rows a) j) := by
  rw [crossInterpolation, Matrix.mul_assoc]
  rfl

/-- A nonsingular selected minor makes the interpolant agree on every selected row. -/
theorem crossInterpolation_rows {A : Matrix m n K} {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) :
    (crossInterpolation A rows cols).submatrix rows id = A.submatrix rows id := by
  change A.submatrix rows cols * (A.submatrix rows cols)⁻¹ * A.submatrix rows id = _
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]

/-- A nonsingular selected minor makes the interpolant agree on every selected column. -/
theorem crossInterpolation_cols {A : Matrix m n K} {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) :
    (crossInterpolation A rows cols).submatrix id cols = A.submatrix id cols := by
  change A.submatrix id cols * (A.submatrix rows cols)⁻¹ * A.submatrix rows cols = _
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- The bordered determinant is the discrepancy multiplied by the selected determinant. -/
theorem crossResidualNumerator_eq {A : Matrix m n K} {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) (i : m) (j : n) :
    crossResidualNumerator A rows cols i j =
      (A.submatrix rows cols).det * (A i j - crossInterpolation A rows cols i j) := by
  rw [crossResidualNumerator, det_border hdet, crossInterpolation_apply]

/-- With a nonsingular core, the division-free test detects exactly the interpolation errors. -/
theorem crossResidualNumerator_ne_zero_iff {A : Matrix m n K}
    {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) (i : m) (j : n) :
    crossResidualNumerator A rows cols i j ≠ 0 ↔
      A i j ≠ crossInterpolation A rows cols i j := by
  rw [crossResidualNumerator_eq hdet]
  simp [hdet, sub_eq_zero]

/-- A discrepancy extends the nonsingular selected minor by one row and one column. Thus its
size is strictly below the full rank. -/
theorem rank_lt_of_ne_crossInterpolation [Finite n] {A : Matrix m n K}
    {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) {i : m} {j : n}
    (hne : A i j ≠ crossInterpolation A rows cols i j) : k < A.rank := by
  have hnew : (A.submatrix (Fin.snoc rows i) (Fin.snoc cols j)).det ≠ 0 := by
    rw [det_snoc_eq_det_border]
    exact (crossResidualNumerator_ne_zero_iff hdet i j).mpr hne
  have hle := rank_submatrix_le_of_finite_width A (Fin.snoc rows i) (Fin.snoc cols j)
  rw [rank_of_det_ne_zero hnew, Fintype.card_fin] at hle
  exact hle

/-- A nonsingular selected minor reaching the full matrix rank gives exact reconstruction. -/
theorem crossInterpolation_eq_of_rank_le [Finite n] {A : Matrix m n K}
    {rows : Fin k → m} {cols : Fin k → n}
    (hdet : (A.submatrix rows cols).det ≠ 0) (hrank : A.rank ≤ k) :
    crossInterpolation A rows cols = A := by
  ext i j
  by_contra hne
  exact (rank_lt_of_ne_crossInterpolation hdet (Ne.symm hne)).not_ge hrank

/-- Sum the interpolant by contracting the selected column sums, the small inverse, and the
selected row sums. Neither the ambient matrix nor the interpolant needs to be materialized. -/
theorem sum_crossInterpolation [Fintype m] [Fintype n] (A : Matrix m n K)
    (rows : Fin k → m) (cols : Fin k → n) :
    (∑ i, ∑ j, crossInterpolation A rows cols i j) =
      (fun a => ∑ i, A i (cols a)) ⬝ᵥ
        ((A.submatrix rows cols)⁻¹ *ᵥ fun a => ∑ j, A (rows a) j) := by
  have hrows : (fun a : Fin k => ∑ j, A (rows a) j) =
      ∑ j, (fun a : Fin k => A (rows a) j) := by
    ext a
    simp
  have hcols : (fun a : Fin k => ∑ i, A i (cols a)) =
      ∑ i, (fun a : Fin k => A i (cols a)) := by
    ext a
    simp
  rw [hrows, hcols]
  simp only [sum_dotProduct, mulVec_sum, dotProduct_sum, crossInterpolation_apply]
  exact Finset.sum_comm

end Cslib.ForMathlib.Matrix
