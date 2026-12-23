/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Hessians of the generic determinant)

public import CslibFrontier.Foundations.Data.MvPolynomial.HessianChainRule
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialDerivatives
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Hessians of the determinant at singular matrices

The Hessian of a permutation sum `∑ σ, w σ • ∏ i, X (σ i, i)` at `x`, at the entries `a` and
`b`, sums the weighted products over the remaining columns of the permutations through `a` and
`b`. If a column `z` of `x` vanishes, every such product for the determinant vanishes unless `a`
or `b` lies in column `z`, so the Hessian is supported on `2 · m` rows and columns and has rank at
most `2 · m`. A general singular matrix becomes one with a zero column after right multiplication
by an invertible matrix whose column `z` spans the kernel. That substitution is linear and
multiplies the determinant by a nonzero constant. By the chain rule
(`MvPolynomial.rank_hessian_aeval_le`), the Hessian of the determinant of any `m × m` matrix of
affine polynomials has rank at most `2 · m` at every zero of the determinant
[Mignon and Ressayre][MignonRessayre2004]. The statements hold over every field.

## Main results

* `Cslib.ForMathlib.Matrix.gradient_sum_smul_prod_X`: the gradient of a permutation sum.
* `Cslib.ForMathlib.Matrix.exists_mul_zero_col`: any singular square matrix over a field admits an
  invertible right multiplier producing a zero column.
* `Matrix.hessian_sum_smul_prod_X`: the Hessian of a permutation sum.
* `Matrix.rank_hessian_det_mvPolynomialX_le`: the generic determinant's Hessian has rank at most
  `2 · m` at a singular matrix.
* `Matrix.rank_hessian_det_le`: the same bound for the determinant of a matrix of affine
  polynomials at a zero of its determinant.

## References

* [T. Mignon, N. Ressayre, *A quadratic bound for the determinant and permanent
  problem*][MignonRessayre2004]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey], chapter "Determinantal Complexity Lower Bounds",
  Lemma `lem:MR-det-ub`.
-/

public section

open _root_.MvPolynomial Equiv Finset

namespace Cslib.ForMathlib.Matrix

/-- The gradient of a weighted permutation sum over any commutative semiring. -/
theorem gradient_sum_smul_prod_X {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (w : Perm ι → R) (x : ι × ι → R) (a : ι × ι) :
    gradient x (∑ σ : Perm ι, w σ • ∏ i, X (σ i, i) : MvPolynomial (ι × ι) R) a =
      ∑ σ : Perm ι, if σ a.2 = a.1 then w σ * ∏ i ∈ univ.erase a.2, x (σ i, i) else 0 := by
  obtain ⟨r, c⟩ := a
  simp only [gradient, map_sum, Derivation.map_smul, _root_.Matrix.pderiv_prod_X,
    mem_univ, true_and]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_prod]
    exact congrArg (w σ * ·) (Finset.prod_congr rfl fun _ _ => eval_X _)
  · rw [smul_zero, map_zero]

/-- Any singular square matrix over a field can be multiplied on the right by an invertible matrix
so that some column vanishes. -/
theorem exists_mul_zero_col {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {M : Matrix ι ι K} (hM : M.det = 0) :
    ∃ Q : Matrix ι ι K, Q.det ≠ 0 ∧ ∃ z : ι, ∀ i, (M * Q) i z = 0 := by
  obtain ⟨v, hv0, hv⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.2 hM
  obtain ⟨z, hz⟩ : ∃ z, v z ≠ 0 := Function.ne_iff.mp hv0
  refine ⟨(1 : Matrix ι ι K).updateCol z v, ?_, z, fun i => ?_⟩
  · rwa [show ((1 : Matrix ι ι K).updateCol z v).det = v z by
      simpa [_root_.Matrix.one_apply] using
        _root_.Matrix.det_updateCol_sum (1 : Matrix ι ι K) z v]
  · simpa only [_root_.Matrix.mul_apply, _root_.Matrix.updateCol_self,
      _root_.Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hv i

end Cslib.ForMathlib.Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hessian of a weighted permutation sum over any commutative semiring. -/
theorem hessian_sum_smul_prod_X {R : Type*} [CommSemiring R]
    (w : Perm ι → R) (x : ι × ι → R) (a b : ι × ι) :
    hessian x (∑ σ : Perm ι, w σ • ∏ i, X (σ i, i) : MvPolynomial (ι × ι) R) a b =
      ∑ σ : Perm ι, if a.2 ≠ b.2 ∧ σ a.2 = a.1 ∧ σ b.2 = b.1 then
        w σ * ∏ i ∈ (univ.erase b.2).erase a.2, x (σ i, i) else 0 := by
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  simp only [hessian, map_sum, Derivation.map_smul, pderiv_prod_X]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h' : σ c' = r'
  · simp only [mem_univ, h', and_self, ite_true, pderiv_prod_X, mem_erase]
    by_cases h : c ≠ c' ∧ σ c = r
    · simp only [h, ne_eq, not_false_eq_true, and_self, ite_true]
      rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, map_prod]
      exact congrArg (w σ * ·) (Finset.prod_congr rfl fun _ _ => eval_X _)
    · rw [ite_eq_right_iff.2 fun h'' => absurd ⟨h''.1.1, h''.2⟩ h,
        ite_eq_right_iff.2 fun h'' => absurd ⟨h''.1, h''.2.1⟩ h]
      simp only [smul_zero, map_zero]
  · simp only [mem_univ, h', and_false, ite_false, map_zero, smul_zero]

variable {K : Type*} [Field K]

/-- If column `z` of `x` vanishes, the Hessian of the generic determinant at `x` vanishes off the
rows and columns indexed by column `z`. -/
private theorem hessian_det_mvPolynomialX_eq_zero {x : ι × ι → K} {z : ι}
    (hz : ∀ i, x (i, z) = 0) {a b : ι × ι} (ha : a.2 ≠ z) (hb : b.2 ≠ z) :
    hessian x (mvPolynomialX ι ι K).det a b = 0 := by
  rw [det_mvPolynomialX_eq_sum, hessian_sum_smul_prod_X]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · rw [Finset.prod_eq_zero (i := z) (by simp [Ne.symm ha, Ne.symm hb]) (hz _), mul_zero]
  · rfl

omit [DecidableEq ι] in
/-- A matrix over `ι × ι` vanishing off the rows and columns of a fixed second coordinate `z`
has rank at most `2 * card ι`. -/
private theorem rank_le_two_mul_card_of_eq_zero (H : Matrix (ι × ι) (ι × ι) K) (z : ι)
    (hH : ∀ a b : ι × ι, a.2 ≠ z → b.2 ≠ z → H a b = 0) :
    H.rank ≤ 2 * Fintype.card ι := by
  classical
  let E : Matrix (ι × ι) ι K := Matrix.of fun a k => if a = (k, z) then 1 else 0
  let D' : Matrix (ι × ι) (ι × ι) K := Matrix.diagonal fun a => if a.2 = z then 0 else 1
  have hD : E * E.transpose = Matrix.diagonal fun a => if a.2 = z then 1 else 0 := by
    ext ⟨r, c⟩ ⟨r', c'⟩
    simp only [E, Matrix.mul_apply, transpose_apply, of_apply, diagonal_apply, Prod.mk.injEq]
    by_cases hc : c = z <;> by_cases hc' : c' = z <;>
      simp [hc, hc', Finset.sum_ite_eq, @eq_comm _ z]
  have hsplit : H = E * (E.transpose * H) + (D' * H * E) * E.transpose := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (D' * H), hD]
    ext a b
    by_cases ha : a.2 = z <;> by_cases hb : b.2 = z <;> simp [D', ha, hb, hH a b]
  rw [hsplit, two_mul]
  exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans (add_le_add
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
    ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
      (Matrix.rank_le_card_width _))))

/-- **The determinant's Hessian at a singular matrix** has rank at most `2 * m`
[Mignon and Ressayre][MignonRessayre2004]. -/
theorem rank_hessian_det_mvPolynomialX_le {x : ι × ι → K}
    (hx : eval x (mvPolynomialX ι ι K).det = 0) :
    (hessian x (mvPolynomialX ι ι K).det).rank ≤ 2 * Fintype.card ι := by
  set M : Matrix ι ι K := Matrix.of fun i j => x (i, j) with hM
  rw [eval_det_mvPolynomialX] at hx
  obtain ⟨Q, hQ0, z, hQz⟩ := Cslib.ForMathlib.Matrix.exists_mul_zero_col hx
  let L' : ι × ι → MvPolynomial (ι × ι) K := fun p => ∑ k, X (p.1, k) * C (Q k p.2)
  have hL' (p) : (L' p).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun _ _ => (totalDegree_mul _ _).trans (by simp)
  have haeval : aeval L' (mvPolynomialX ι ι K).det = (mvPolynomialX ι ι K).det * C Q.det := by
    rw [AlgHom.map_det, RingHom.map_det (C : K →+* MvPolynomial (ι × ι) K) Q, ← det_mul]
    congr 1
    ext i j
    simp [L', Matrix.mul_apply]
  have hy (i) : eval x (L' (i, z)) = 0 := by
    simpa [L', Matrix.mul_apply, hM] using hQz i
  have key : (hessian x (aeval L' (mvPolynomialX ι ι K).det)).rank ≤ 2 * Fintype.card ι :=
    (rank_hessian_aeval_le x L' hL' _).trans
      (rank_le_two_mul_card_of_eq_zero _ z fun _ _ ha hb =>
        hessian_det_mvPolynomialX_eq_zero hy ha hb)
  rwa [haeval, hessian_mul_C,
    rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hQ0)] at key

/-- **Mignon–Ressayre upper bound**: the determinant of an `m × m` matrix of affine polynomials
has Hessian of rank at most `2 * m` at every zero of the determinant
[Mignon and Ressayre][MignonRessayre2004]. -/
theorem rank_hessian_det_le {σ κ : Type*} [Finite σ] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ (MvPolynomial σ K)) (hA : ∀ i j, (A i j).totalDegree ≤ 1) {x : σ → K}
    (hx : eval x A.det = 0) : (hessian x A.det).rank ≤ 2 * Fintype.card κ := by
  set L : κ × κ → MvPolynomial σ K := fun p => A p.1 p.2 with hL
  have hdet : A.det = aeval L (mvPolynomialX κ κ K).det := by
    rw [AlgHom.map_det, hL, mvPolynomialX_mapMatrix_aeval]
  rw [hdet, eval_aeval] at hx
  rw [hdet]
  exact (MvPolynomial.rank_hessian_aeval_le x L (fun p => hA p.1 p.2)
    (mvPolynomialX κ κ K).det).trans (rank_hessian_det_mvPolynomialX_le hx)

end Matrix
