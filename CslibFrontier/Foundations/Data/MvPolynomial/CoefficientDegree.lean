/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import CslibFrontier.Tactic.TotalDegree

/-!
# Multivariate degree bounds for polynomial coefficients

In `Polynomial (MvPolynomial ι R)`, the outer variable is a Taylor variable `z`, and the
coefficient variables are formal `Xᵢ`. If coefficient `j` of every substituted input has
multivariate total degree at most `j`, the same is true after polynomial evaluation.

This is the algebraic closure behind equation (3.9), p24 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]. The coefficient ring can
be any commutative ring. No Taylor reconstruction, truncation or quotient identification is used.

## Main results

* `Cslib.ForMathlib.MvPolynomial.totalDegree_coeff_eval₂_le`: polynomial substitution preserves the
  coefficient degree bound.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_coeff_X_mul_map_le`: a scalar polynomial with zero
  constant term can multiply a formal variable while preserving the bound.
-/

open scoped BigOperators

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {ι κ R : Type*} [CommRing R]

/-- If every input's coefficient `j` has total degree at most `j` in the formal variables,
then every coefficient of the substituted polynomial satisfies the same bound. Constants of
`R` are embedded as constants in both polynomial layers. -/
public theorem totalDegree_coeff_eval₂_le (p : MvPolynomial κ R)
    (Q : κ → Polynomial (MvPolynomial ι R))
    (hQ : ∀ v j, ((Q v).coeff j).totalDegree ≤ j) (j : ℕ) :
    ((eval₂ (Polynomial.C.comp C) Q p).coeff j).totalDegree ≤ j := by
  induction p using MvPolynomial.induction_on generalizing j with
  | C a =>
    simp only [eval₂_C, RingHom.coe_comp, Function.comp_apply, Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q hp hq =>
    rw [eval₂_add, Polynomial.coeff_add]
    exact totalDegree_add_le (hp j) (hq j)
  | mul_X p v hp =>
    rw [eval₂_mul, eval₂_X, Polynomial.coeff_mul]
    total_degree

/-- Every formal-variable occurrence in this correction carries a positive power of the outer
variable: the scalar polynomial's constant coefficient must be zero. Higher outer powers are
allowed, and no nontrivial-ring hypothesis is needed. -/
public theorem totalDegree_coeff_X_mul_map_le (i : ι) (delta : Polynomial R)
    (hzero : delta.coeff 0 = 0) (j : ℕ) :
    ((Polynomial.C (X i) * delta.map C).coeff j).totalDegree ≤ j := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  by_cases hj : j = 0
  · simp [hj, hzero]
  · total_degree

end Cslib.ForMathlib.MvPolynomial
