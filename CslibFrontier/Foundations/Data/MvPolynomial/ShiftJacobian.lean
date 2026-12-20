/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Algebra/MvPolynomial/PDeriv.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The Jacobian factor in the top coefficient of a shifted product

Let `K` be a field of exponential characteristic `p`, and let `x` be a common zero of
polynomials `g i`, indexed by the variables. After shifting the variables to `x`, the coefficient of
`f * ∏ i, g i ^ (p - 1)` at the exponent `p - 1` in every variable is `f x * J ^ (p - 1)`,
where `J` is the Jacobian determinant `det (∂ g i / ∂ X j) (x)`.

The proof replaces each shifted `g i` by its linear part: the coefficient has total degree
`card ι * (p - 1)`, so higher-order terms of the factors cannot reach it. For linear forms
`L i = ∑ j, M i j * X j`, compute in the quotient by the ideal of the `X i ^ p`. There
`∏ i, L i ^ (p - 1) = det M ^ (p - 1) * ∏ i, X i ^ (p - 1)`. This holds for diagonal
matrices. It holds for transvections because `(a + c * b) ^ (p - 1) * b ^ (p - 1)` equals
`a ^ (p - 1) * b ^ (p - 1)` when `b ^ p = 0`. It is preserved by products because
`p`-th powers are additive in characteristic `p`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.coeff_shift_mul_prod_pow_sub_one`: the top coefficient after
  shifting to a common zero is the value of `f` times the `(p - 1)`-st power of the Jacobian
  determinant.

## References

In [OpenAI2026HamiltonianPermanent], Section 18.1, the proof of Lemma 18.2 (pp. 72–73) obtains
the factor `J ^ (q - 1)` differently. It introduces coordinates `y i = g i` through the formal
implicit function theorem and changes the volume form by
`dX₁ ∧ ⋯ ∧ dXₕ ∧ dt = J⁻¹ dy₁ ∧ ⋯ ∧ dyₕ ∧ dt` (p. 73). The coefficient computation here, in
the ambient coordinates and for `q = p`, is a direct substitute for that change of variables.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.1,
  proof of Lemma 18.2 (pp. 72–73)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Finset
open scoped _root_.Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- A matrix over a field acts on the product of the top powers of a tuple of `p`-nilpotents
by its determinant to the power `p - 1`. Singular matrices are allowed. -/
private theorem prod_mulVec_pow_sub_one {A : Type*} [CommRing A] (φ : K →+* A) (p : ℕ)
    [ExpChar A p] (M : Matrix ι ι K) (x : ι → A) (hx : ∀ i, x i ^ p = 0) :
    ∏ i, (φ.mapMatrix M *ᵥ x) i ^ (p - 1) = φ M.det ^ (p - 1) * ∏ i, x i ^ (p - 1) := by
  let P (B : Matrix ι ι K) := ∀ v : ι → A, (∀ i, v i ^ p = 0) →
    ∏ i, (φ.mapMatrix B *ᵥ v) i ^ (p - 1) = φ B.det ^ (p - 1) * ∏ i, v i ^ (p - 1)
  refine Matrix.diagonal_transvection_induction P M (fun D _ x _ => ?_) (fun t x hx => ?_)
    (fun B C hB hC x hx => ?_) x hx
  · simp only [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero φ),
      Matrix.mulVec_diagonal, Matrix.det_diagonal, map_prod, mul_pow, prod_mul_distrib,
      prod_pow]
  · have hw : φ.mapMatrix t.toMatrix *ᵥ x = Function.update x t.i (x t.i + φ t.c * x t.j) := by
      rw [← Matrix.SpecialLinearGroup.transvection_mulVec t.hij,
        ← Cslib.ForMathlib.Matrix.SpecialLinearGroup.map_transvection φ t.hij]
      rfl
    have hj : t.j ∈ univ \ {t.i} := by simpa using t.hij.symm
    have hp : x t.j ^ (p - 1 + 1) = 0 := by rw [Nat.sub_add_cancel (expChar_pos A p), hx]
    obtain ⟨k, hk⟩ := sub_dvd_pow_sub_pow (x t.i + φ t.c * x t.j) (x t.i) (p - 1)
    rw [add_sub_cancel_left] at hk
    rw [hw, t.det, map_one, one_pow, one_mul,
      prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ t.i) (fun i => x i ^ (p - 1))]
    simp only [Function.apply_update (fun _ (a : A) => a ^ (p - 1)),
      prod_update_of_mem (mem_univ t.i), ← mul_prod_erase _ _ hj, ← mul_assoc]
    congr 1
    rw [← sub_eq_zero, ← sub_mul, hk, show φ t.c * x t.j * k * x t.j ^ (p - 1) =
      φ t.c * k * x t.j ^ (p - 1 + 1) by ring, hp, mul_zero]
  · have hCx (i : ι) : (φ.mapMatrix C *ᵥ x) i ^ p = 0 := by
      simp [Matrix.mulVec, dotProduct, sum_pow_char, mul_pow, hx]
    rw [map_mul, ← Matrix.mulVec_mulVec, hB _ hCx, hC _ hx, Matrix.det_mul, map_mul, mul_pow,
      mul_assoc]

/-- In exponential characteristic `p`, the coefficient of `∏ i, (∑ j, M i j * X j) ^ (p - 1)`
at the exponent `p - 1` in every variable is `det M ^ (p - 1)`. -/
private theorem coeff_prod_linear_pow_sub_one (p : ℕ) [ExpChar K p] (M : Matrix ι ι K) :
    (∏ i, (∑ j, C (M i j) * X j) ^ (p - 1)).coeff
      (Finsupp.indicator univ fun (_ : ι) _ => p - 1) = M.det ^ (p - 1) := by
  let I : Ideal (MvPolynomial ι K) := Ideal.span (Set.range fun i : ι => X i ^ p)
  let π := Ideal.Quotient.mk I
  have hp := expChar_pos K p
  have hcoeff (f : MvPolynomial ι K) (h : f ∈ I) (e : ι →₀ ℕ) (he : ∀ i, e i < p) :
      f.coeff e = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    simp only [coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [X_pow_eq_monomial, coeff_mul_monomial', ite_eq_right]
    simpa [Finsupp.single_le_iff] using he i
  have : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h => by
    simpa using hcoeff 1 (by simp [h]) 0 (by simpa using fun _ : ι => hp)
  have : ExpChar (MvPolynomial ι K ⧸ I) p :=
    expChar_of_injective_ringHom (π.comp C).injective p
  have hm := prod_mulVec_pow_sub_one (π.comp C) p M (fun i => π (X i)) fun i => by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  have hfg : π (∏ i, (∑ j, C (M i j) * X j) ^ (p - 1)) =
      π (C (M.det ^ (p - 1)) * ∏ i, X i ^ (p - 1)) := by
    simpa [map_prod, map_sum, Matrix.mulVec, dotProduct] using hm
  have hc := hcoeff _ (Ideal.Quotient.eq.mp hfg) (Finsupp.indicator univ fun _ _ => p - 1)
    (by simp [hp])
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, coeff_C_mul, coeff_prod_X_pow,
    ite_eq_left rfl, mul_one] at hc
  exact hc

/-- `b` is congruent to `a` modulo `I ^ (n + 1)`, both lying in `I ^ n`: the two have the same
leading form in degree `n`. -/
private structure LeadingCongr {R : Type*} [CommRing R] (I : Ideal R) (n : ℕ) (a b : R) :
    Prop where
  left_mem : a ∈ I ^ n
  right_mem : b ∈ I ^ n
  sub_mem : a - b ∈ I ^ (n + 1)

private theorem LeadingCongr.mul {R : Type*} [CommRing R] {I : Ideal R} {a b c d : R}
    {m n : ℕ} (hab : LeadingCongr I m a b) (hcd : LeadingCongr I n c d) :
    LeadingCongr I (m + n) (a * c) (b * d) where
  left_mem := pow_add I m n ▸ Ideal.mul_mem_mul hab.left_mem hcd.left_mem
  right_mem := pow_add I m n ▸ Ideal.mul_mem_mul hab.right_mem hcd.right_mem
  sub_mem := by
    have h₁ := Ideal.mul_mem_mul hab.sub_mem hcd.left_mem
    have h₂ := Ideal.mul_mem_mul hab.right_mem hcd.sub_mem
    rw [← pow_add, Nat.add_right_comm] at h₁
    rw [← pow_add, ← Nat.add_assoc] at h₂
    convert! (I ^ (m + n + 1)).add_mem h₁ h₂ using 1
    ring

omit [Fintype ι] [DecidableEq ι] in
private theorem LeadingCongr.prod_pow {R : Type*} [CommRing R] {I : Ideal R} {a b : ι → R}
    (h : ∀ i, LeadingCongr I 1 (a i) (b i)) (k : ℕ) (s : Finset ι) :
    LeadingCongr I (s.card * k) (∏ i ∈ s, a i ^ k) (∏ i ∈ s, b i ^ k) := by
  classical
  have hpow (i : ι) : LeadingCongr I k (a i ^ k) (b i ^ k) := by
    induction k with
    | zero => exact ⟨by simp, by simp, by simp⟩
    | succ k ih => simpa only [pow_succ] using ih.mul (h i)
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | insert i s hi ih => simpa [hi, Nat.succ_mul, Nat.add_comm] using (hpow i).mul ih

/-- Only the constant term of `f` and the linear parts of the `g i` contribute to the
coefficient at the exponent `p - 1` in every variable. -/
private theorem coeff_mul_prod_pow_sub_one_of_linear (p : ℕ) [ExpChar K p]
    (f : MvPolynomial ι K) (g : ι → MvPolynomial ι K) (M : Matrix ι ι K)
    (hM : ∀ i, g i - ∑ j, C (M i j) * X j ∈ idealOfVars ι K ^ 2) :
    (f * ∏ i, g i ^ (p - 1)).coeff (Finsupp.indicator univ fun (_ : ι) _ => p - 1) =
      f.coeff 0 * M.det ^ (p - 1) := by
  let I := idealOfVars ι K
  let L (i : ι) : MvPolynomial ι K := ∑ j, C (M i j) * X j
  have hL (i : ι) : L i ∈ I := Ideal.sum_mem _ fun j _ =>
    I.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
  have h (i : ι) : LeadingCongr I 1 (g i) (L i) := by
    have h' : g i - L i ∈ I := Ideal.pow_le_self two_ne_zero (hM i)
    exact ⟨by simpa using I.add_mem h' (hL i), by simpa using hL i, hM i⟩
  have hf : LeadingCongr I 0 f (C (f.coeff 0)) := by
    refine ⟨by simp, by simp, (mem_pow_idealOfVars_iff' 1 _).mpr fun e he => ?_⟩
    obtain rfl := (Finsupp.degree_eq_zero_iff e).mp (by omega)
    simp
  have hc := (hf.mul (LeadingCongr.prod_pow h (p - 1) univ)).sub_mem
  have he := (mem_pow_idealOfVars_iff' _ _).mp hc (Finsupp.indicator univ fun _ _ => p - 1)
    (by simp [Finsupp.degree_eq_sum])
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, sub_eq_zero, coeff_C_mul,
    coeff_prod_linear_pow_sub_one] at he
  exact he

omit [DecidableEq ι] in
/-- After shifting to `x`, a polynomial vanishing at `x` agrees with its linear part, whose
coefficients are the partial derivatives at `x`, up to terms of degree at least `2`. -/
private theorem shift_sub_linear_mem (x : ι → K) (g : MvPolynomial ι K) (hx : eval x g = 0) :
    shift x g - ∑ j, C (eval x (pderiv j g)) * X j ∈ idealOfVars ι K ^ 2 := by
  classical
  refine (mem_pow_idealOfVars_iff' 2 _).mpr fun e he => ?_
  obtain h | h : e.degree = 0 ∨ e.degree = 1 := by omega
  · obtain rfl := (Finsupp.degree_eq_zero_iff e).mp h
    simp [coeff_zero_shift, hx, coeff_X, eq_comm]
  · obtain ⟨i, rfl⟩ := (Finsupp.range_single_one (σ := ι)).symm.subset h
    simp [← first_derivative_translation_coeff, coeff_X, Finsupp.single_left_inj]

/-- **Jacobian factor of the top coefficient.** In exponential characteristic `p`, at a common
zero `x` of the `g i`, the coefficient of the shift of `f * ∏ i, g i ^ (p - 1)` to `x` at the
exponent `p - 1` in every variable is `f x` times the `(p - 1)`-st power of the Jacobian
determinant `det (∂ g i / ∂ X j) (x)`. -/
theorem coeff_shift_mul_prod_pow_sub_one (p : ℕ) [ExpChar K p] (x : ι → K)
    (f : MvPolynomial ι K) (g : ι → MvPolynomial ι K) (hx : ∀ i, eval x (g i) = 0) :
    (shift x (f * ∏ i, g i ^ (p - 1))).coeff (Finsupp.indicator univ fun (_ : ι) _ => p - 1) =
      eval x f * (Matrix.of fun i j => eval x (pderiv j (g i))).det ^ (p - 1) := by
  simpa only [map_mul, map_prod, map_pow, coeff_zero_shift] using
    coeff_mul_prod_pow_sub_one_of_linear p (shift x f) (fun i => shift x (g i))
      (Matrix.of fun i j => eval x (pderiv j (g i))) fun i => shift_sub_linear_mem x (g i) (hx i)

end Cslib.ForMathlib.MvPolynomial
