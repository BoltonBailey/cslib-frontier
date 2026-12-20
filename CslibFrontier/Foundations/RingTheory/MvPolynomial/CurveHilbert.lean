/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.MvPolynomial.ProjectiveChartJacobian

/-!
# Hilbert dimension bounds at a nonsingular curve component

The degree filtration of the image of the evaluation map counts the independent
coordinate functions through a cutoff. Multiplying representatives by monomials
in the transverse equations gives a binomial comparison in the ambient ring.
This supplies a linear Hilbert bound with an explicit singly exponential slope.

This is an auxiliary dimension estimate for the curve construction in Section 17 of
[OpenAI2026HamiltonianPermanent]. The explicit combinatorial bound is proved here.

## Main results

* `Cslib.ForMathlib.MvPolynomial.normal_powers_binomial_bound` handles arbitrary Jacobian minors.
* `Cslib.ForMathlib.MvPolynomial.curve_filtration_binomial_bound` compares dimensions before and
  after evaluation.
* `Cslib.ForMathlib.MvPolynomial.curve_filtration_le_linear` bounds this dimension linearly in the
  degree.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Module Finset

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Multiplying independent polynomial values by monomials in the equations gives a
dimension bound for any invertible Jacobian minor. The ambient and equation indices
need not coincide. -/
theorem normal_powers_binomial_bound {σ β : Type*} [Fintype σ] [Fintype β]
    [Fintype ι] [DecidableEq ι] {e : ι → σ}
    (x : σ → A) (g : ι → MvPolynomial σ k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (e j) (g i))).det)
    (P : β → MvPolynomial σ k) {N : ℕ} (hP : ∀ i, (P i).totalDegree ≤ N)
    (hind : LinearIndependent k fun j => aeval x (P j)) (T : ℕ) :
    Fintype.card β * (T + Fintype.card ι).choose (Fintype.card ι) ≤
      (N + T * d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let s := (Finsupp.finite_of_degree_le (σ := ι) T).toFinset
  have hdeg (a : s) : (a.val.prod fun i e => (g i) ^ e).totalDegree ≤ T * d := by
    have hab : a.val.degree ≤ T := (Set.Finite.mem_toFinset _).mp a.property
    have h := totalDegree_aeval_le_mul hd (monomial a.val (1 : k))
    simpa [aeval_monomial] using h.trans (Nat.mul_le_mul_right d
      ((totalDegree_monomial_le _ _).trans hab))
  let U := restrictTotalDegree σ k (N + T * d)
  let w (q : β × s) : U := ⟨P q.1 * q.2.val.prod (fun i r => (g i) ^ r),
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (Nat.add_le_add
      (hP q.1) (hdeg q.2)))⟩
  have hw : LinearIndependent k w := LinearIndependent.of_comp U.subtype
    ((linearIndependent_mul_normal_powers (e := e) x g hg hJ
      (P := P) hind).comp (fun q : β × s => (q.1, q.2.val))
      (Function.Injective.prodMap Function.injective_id Subtype.val_injective))
  have hs : s.card = (T + Fintype.card ι).choose (Fintype.card ι) := by
    rw [← finrank_restrictTotalDegree ι k T, restrictTotalDegree,
      Module.finrank_eq_nat_card_basis (basisRestrictSupport k _)]
    exact (Nat.card_eq_card_finite_toFinset _).symm
  have h := hw.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, hs,
    finrank_restrictTotalDegree] at h
  exact h

/-- Normal monomials of degree at most `T` times a basis of the degree-`N`
coordinate filtration fit in the ambient space of degree at most `N + d T`. -/
theorem curve_filtration_binomial_bound [Fintype ι] [DecidableEq ι]
    (x : Option ι → A) (g : ι → MvPolynomial (Option ι) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (some j) (g i))).det) (N T : ℕ) :
    finrank k ((restrictTotalDegree (Option ι) k N).map (aeval x).toLinearMap) *
      (T + Fintype.card ι).choose (Fintype.card ι) ≤
        (N + T * d + (Fintype.card ι + 1)).choose (Fintype.card ι + 1) := by
  classical
  let W := (restrictTotalDegree (Option ι) k N).map (aeval x).toLinearMap
  have : Module.Finite k W := inferInstanceAs (Module.Finite k (Submodule.map _ _))
  let b := Module.finBasis k W
  choose P hP hb using fun j => (b j).property
  have hind : LinearIndependent k (fun j => aeval x (P j)) := by
    convert b.linearIndependent.map' W.subtype W.ker_subtype using 1
    funext j
    exact hb j
  simpa only [Fintype.card_fin, Fintype.card_option] using
    normal_powers_binomial_bound (e := some) x g hd hg hJ P (N := N)
      (fun i => (mem_restrictTotalDegree _ _ _).1 (hP i)) hind T

private theorem le_linear_of_binomial_bound (a d h N : ℕ)
    (hb : ∀ T, a * (T + h).choose h ≤ (N + T * d + (h + 1)).choose (h + 1)) :
    a ≤ (d + 1) ^ (h + 1) * (N + h + 1) := by
  let T := N + h + 1
  have he : N + T * d + (h + 1) = (d + 1) * T := by dsimp [T]; ring
  have hbound : a * T ^ h ≤ ((d + 1) * T) ^ (h + 1) := calc
    a * T ^ h ≤ a * (T + 1).ascFactorial h := Nat.mul_le_mul_left _ <|
      (Nat.pow_le_pow_left (Nat.le_succ T) h).trans (Nat.pow_succ_le_ascFactorial _ _)
    _ = h.factorial * (a * (T + h).choose h) := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose]; ring
    _ ≤ h.factorial * ((d + 1) * T).choose (h + 1) :=
      Nat.mul_le_mul_left _ (he ▸ hb T)
    _ ≤ (h + 1).factorial * ((d + 1) * T).choose (h + 1) :=
      Nat.mul_le_mul_right _ (Nat.factorial_le (Nat.le_succ _))
    _ ≤ ((d + 1) * T) ^ (h + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow ..
  rw [mul_pow, pow_succ T, mul_comm (T ^ h), ← mul_assoc] at hbound
  exact Nat.le_of_mul_le_mul_right hbound (pow_pos (Nat.succ_pos _) _)

/-- Every nonsingular branch of `h` equations of degrees at most `d` in `h + 1`
coordinates has a linear Hilbert bound with slope at most `(d + 1) ^ (h + 1)`. -/
theorem curve_filtration_le_linear [Fintype ι] [DecidableEq ι]
    (x : Option ι → A) (g : ι → MvPolynomial (Option ι) k) {d : ℕ}
    (hd : ∀ i, (g i).totalDegree ≤ d) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (some j) (g i))).det) (N : ℕ) :
    finrank k ((restrictTotalDegree (Option ι) k N).map (aeval x).toLinearMap) ≤
      (d + 1) ^ (Fintype.card ι + 1) * (N + Fintype.card ι + 1) :=
  le_linear_of_binomial_bound _ _ _ _ (curve_filtration_binomial_bound x g hd hg hJ N)

end Cslib.ForMathlib.MvPolynomial
