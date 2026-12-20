/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Module.Pi

/-!
# Restricting a multivariate polynomial to an affine line

Substituting `uᵢ + t vᵢ` for each variable gives a univariate polynomial: the algebra homomorphism
`Cslib.ForMathlib.MvPolynomial.affineLineHom u v`, applied to `P` in
`Cslib.ForMathlib.MvPolynomial.restrictAffineLine`. The point and direction may lie in any algebra
over the coefficients. The constant coefficient is the value at `u` and the linear coefficient is
the derivative at `u` in direction `v` (`Cslib.ForMathlib.MvPolynomial.coeff_zero_affineLineHom`,
`Cslib.ForMathlib.MvPolynomial.coeff_one_affineLineHom`). At a degree bound `k` the coefficient of
degree `k` is the value of the homogeneous component at `v`
(`Cslib.ForMathlib.MvPolynomial.coeff_affineLineHom_of_totalDegree_le`). Its degree is bounded by
the total degree, by the sum of individual degrees of the moving coordinates, and by the degree of
the single variable in the axis-parallel case. The line through `0` in direction `u` is
`MvPolynomial.line` (`CslibFrontier/Foundations/RingTheory/MvPolynomial/Line.lean`).
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial
open Finset

variable {ι R : Type*} [CommSemiring R]

section Algebra

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- Evaluation on the parameterized affine line `u + t • v`, as an algebra homomorphism to
univariate polynomials in `t`. -/
@[expose] noncomputable def affineLineHom (u v : ι → S) : MvPolynomial ι R →ₐ[R] Polynomial S :=
  aeval fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X

/-- The constant coefficient along an affine line is the value at its origin. -/
theorem coeff_zero_affineLineHom (u v : ι → S) (P : MvPolynomial ι R) :
    (affineLineHom u v P).coeff 0 = aeval u P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [affineLineHom]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P i hP => simp_all [affineLineHom, Polynomial.mul_coeff_zero]

/-- The linear coefficient along an affine line is the derivative at its origin in its direction,
summed over any set of variables off which the direction vanishes. -/
theorem coeff_one_affineLineHom {s : Finset ι} (u v : ι → S) (hv : ∀ i ∉ s, v i = 0)
    (P : MvPolynomial ι R) :
    (affineLineHom u v P).coeff 1 = ∑ i ∈ s, aeval u (pderiv i P) * v i := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [affineLineHom]
  | add P Q hP hQ => simp [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P j hP =>
    rw [map_mul, Polynomial.mul_coeff_one, hP, coeff_zero_affineLineHom]
    simp only [affineLineHom, aeval_X, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_C_succ, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, mul_zero, add_zero, zero_add, mul_one, Derivation.leibniz,
      smul_eq_mul, pderiv_X, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · by_cases hj : j ∈ s <;> simp [Pi.single_apply, hj, hv]
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- If the total degree is at most `k`, the coefficient of degree `k` on a line is
independent of the base point. Only the direction and the degree-`k` component contribute. -/
theorem coeff_affineLineHom_of_totalDegree_le (u v : ι → S) (P : MvPolynomial ι R)
    {k : ℕ} (hP : P.totalDegree ≤ k) :
    (affineLineHom u v P).coeff k = aeval v (homogeneousComponent k P) := by
  classical
  let g (i : ι) := Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X
  have hg i : (g i).natDegree ≤ 1 := by
    rw [show g i = _ from add_comm (Polynomial.C (u i)) _]
    exact Polynomial.natDegree_linear_le
  have hm (d : ι →₀ ℕ) (r : R) :
      (aeval g (monomial d r)).coeff d.degree = aeval v (monomial d r) := by
    induction d using Finsupp.induction with
    | zero => simp [monomial_zero']
    | single_add i e d _ _ ih =>
      rw [monomial_single_add, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X,
        map_add, Finsupp.degree_single]
      have hd : (aeval g (monomial d r)).natDegree ≤ d.degree :=
        (natDegree_aeval_le_mul hg _).trans ((Nat.mul_one _).le.trans (totalDegree_monomial_le d r))
      have hge : ((g i) ^ e).natDegree ≤ e :=
        Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left e (hg i))
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hge hd, ih]
      have he := Polynomial.coeff_pow_of_natDegree_le (m := e) (hg i)
      simpa [g, Polynomial.coeff_C_mul_X] using congrArg (· * aeval v (monomial d r)) he
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, sum_filter, map_sum]
  refine sum_congr rfl fun d hd => ?_
  change (aeval g (monomial d (P.coeff d))).coeff k =
    aeval v (if d.degree = k then monomial d (P.coeff d) else 0)
  have hdk : d.degree ≤ k := (le_totalDegree hd).trans hP
  rcases hdk.eq_or_lt with h | h
  · rw [ite_eq_left h, ← h, hm]
  · rw [ite_eq_right h.ne, map_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_aeval_le_mul hg _).trans_lt (by
        rw [Nat.mul_one]
        exact (totalDegree_monomial_le _ _).trans_lt h))

end Algebra

/-- Polynomial obtained by evaluating `P` on the parameterized affine line `u + t • v`. -/
@[expose] noncomputable def restrictAffineLine (P : MvPolynomial ι R) (u v : ι → R) :
    Polynomial R :=
  affineLineHom u v P

theorem eval_restrictAffineLine (P : MvPolynomial ι R) (u v : ι → R) (t : R) :
    (restrictAffineLine P u v).eval t = eval (u + t • v) P := by
  rw [restrictAffineLine, affineLineHom, eval_polynomial_aeval]
  exact congrArg (fun x => eval x P) (by
    funext i
    simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v i) t])

/-- Restriction to any affine line has degree at most the total degree. -/
theorem natDegree_restrictAffineLine_le (P : MvPolynomial ι R) (u v : ι → R) :
    (restrictAffineLine P u v).natDegree ≤ P.totalDegree := by
  unfold restrictAffineLine affineLineHom
  simpa only [Nat.mul_one, add_comm] using natDegree_aeval_le_mul
    (fun i => Polynomial.natDegree_linear_le (a := v i) (b := u i)) P

/-- Only variables with nonzero direction coordinates contribute to the degree. -/
theorem natDegree_restrictAffineLine_le_sum_degreeOf [Fintype ι] [DecidableEq R]
    (P : MvPolynomial ι R) (u v : ι → R) :
    (restrictAffineLine P u v).natDegree ≤ ∑ i with v i ≠ 0, P.degreeOf i := by
  classical
  unfold restrictAffineLine affineLineHom
  refine (natDegree_aeval_le_sum_degreeOf_mul (w := fun i => if v i = 0 then 0 else 1)
    ?_ P).trans_eq ?_
  · intro i
    by_cases hi : v i = 0
    · simp [hi]
    · simpa only [ite_eq_right hi, add_comm] using
        Polynomial.natDegree_linear_le (a := v i) (b := u i)
  · simp [Finset.sum_filter, mul_ite, ne_eq, ite_not]

/-- Axis-parallel restriction has degree at most that of the moving variable. -/
theorem natDegree_restrictAffineLine_single_le [DecidableEq ι]
    (P : MvPolynomial ι R) (u : ι → R) (i : ι) :
    (restrictAffineLine P u (Pi.single i (1 : R))).natDegree ≤ P.degreeOf i := by
  classical
  unfold restrictAffineLine affineLineHom
  refine natDegree_aeval_le_of_support (w := fun j => if j = i then 1 else 0) ?_ ?_
  · intro j
    by_cases hj : j = i
    · rw [ite_eq_left hj]
      rw [add_comm]
      exact Polynomial.natDegree_linear_le
    · simp [hj]
  · intro s hs
    rw [Finsupp.sum]
    simp only [mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ s.support
    · simpa [hi] using degreeOf_le_iff.mp (le_rfl : P.degreeOf i ≤ P.degreeOf i) s hs
    · simp [hi]

end Cslib.ForMathlib.MvPolynomial
