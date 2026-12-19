/-
Copyright (c) 2026 Samuel Schlesinger, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.TopDegreeProd
import CslibFrontier.Tactic.TotalDegree

/-!
# Degree bounds and top-degree stability for polynomial determinants

This module bounds determinants of matrices of multivariate polynomials: a determinant with
entries of total degree at most `d` has total degree at most the matrix size times `d`
(`Cslib.ForMathlib.MvPolynomial.totalDegree_det_le`), and perturbing each entry only below degree
`d` preserves all coefficients at or above that maximal determinant degree
(`MvPolynomial.coeff_det_eq_of_totalDegree_sub_lt`), adapted from
[lean-canny](https://github.com/edemaine/lean-canny/blob/970f28a5ecefc1327402ade16c068aa4b1b2c183/LeanCanny/CountingHierarchy/DeterminantTopDegree.lean).

## Main results

* `Cslib.ForMathlib.MvPolynomial.totalDegree_det_le`: total-degree bound for determinants of
  polynomial matrices.
* `MvPolynomial.coeff_det_eq_of_totalDegree_sub_lt`: top-degree coefficient stability for
  determinants of polynomial matrices under lower-degree entry perturbations.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset Fintype

/-- A determinant of polynomials of total degree at most `d` has total degree at most
`|ι| * d`. -/
theorem totalDegree_det_le {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ R)) (d : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ d) :
    A.det.totalDegree ≤ card ι * d := by
  rw [Matrix.det_apply]
  total_degree

end Cslib.ForMathlib.MvPolynomial

namespace MvPolynomial

open Finset Fintype

section Determinant

open scoped BigOperators

variable {A σ : Type*} [CommRing A]

/-- Lower-degree changes to matrix entries preserve all coefficients at
 the maximal determinant degree. -/
theorem coeff_det_eq_of_totalDegree_sub_lt {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) (MvPolynomial σ A))
    (d : ℕ) (hM : ∀ i j, (M i j).totalDegree ≤ d)
    (_hN : ∀ i j, (N i j).totalDegree ≤ d)
    (hd : ∀ i j, (M i j - N i j).totalDegree < d)
    (e : σ →₀ ℕ) (he : n * d ≤ e.degree) : M.det.coeff e = N.det.coeff e := by
  rw [Matrix.det_apply, Matrix.det_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [AddMonoidAlgebra.coeff_smul, smul_apply]
  congr 1
  exact Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq Finset.univ
    (fun j => M (π j) j) (fun j => N (π j) j) (fun _ => d)
    (fun j _ => hM (π j) j)
    (fun j _ m hm => Cslib.ForMathlib.MvPolynomial.coeff_eq_of_totalDegree_sub_lt (hd (π j) j) hm)
    e (by simpa using he)

end Determinant

end MvPolynomial
