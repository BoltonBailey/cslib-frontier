/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, restriction of a polynomial to a line)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Tactic.TotalDegree
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A multivariate polynomial along a line, and monomial extensions

`Cslib.ForMathlib.MvPolynomial.line u p` is the univariate polynomial `t ↦ p (t • u)`: the
restriction of `p` to the line through `0` and `u`, the case of origin `0` of
`Cslib.ForMathlib.MvPolynomial.affineLineHom`
(`CslibFrontier/Foundations/Data/MvPolynomial/AffineLine.lean`). Its constant coefficient is that of
`p` (`Cslib.ForMathlib.MvPolynomial.coeff_zero_line`), and its value at `1` is the value of `p` at
`u` (`Cslib.ForMathlib.MvPolynomial.eval_one_line`); for a polynomial of low degree that value is
the sum of its first coefficients along the line
(`Cslib.ForMathlib.MvPolynomial.sum_coeff_line_eq_eval`).
`Cslib.ForMathlib.Polynomial.coeff_mul_succ` splits a positive coefficient of a product into the
parts that involve a constant coefficient and the rest.

Along a line, the coefficient of degree `i` of `p` is the value at the point of its homogeneous part
of degree `i` (`Cslib.ForMathlib.MvPolynomial.coeff_line`).

The monomial extension `Cslib.ForMathlib.MvPolynomial.monomialExtension` of `f : (ι → Bool) → R` is
the polynomial `∑ u, f u * ∏_{u i} X i`, recording `f` in the coefficients of square-free monomials,
with degree bounded by the maximum Hamming weight of its support
(`Cslib.ForMathlib.MvPolynomial.totalDegree_monomialExtension_le`) and indicator evaluations summing
over points below `c` (`Cslib.ForMathlib.MvPolynomial.eval_indicator_monomialExtension`).

From the proof of Lemma K.2 of *VP ≠ VNP over every field* [AnthropicVPVNP2026], modules
`Nc.LowDegree`, `Nc.Acc.Line` and `Paper.LowDeg` (`line_coeff_eq`).

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.line`.
* `Cslib.ForMathlib.MvPolynomial.monomialExtension`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.line_apply`: `line u` is
  `Cslib.ForMathlib.MvPolynomial.restrictAffineLine` with origin `0` and direction `u`;
  `Cslib.ForMathlib.MvPolynomial.line_X`.
* `Cslib.ForMathlib.MvPolynomial.coeff_line`, `Cslib.ForMathlib.MvPolynomial.coeff_zero_line`,
  `Cslib.ForMathlib.MvPolynomial.eval_one_line`,
  `Cslib.ForMathlib.MvPolynomial.sum_coeff_line_eq_eval`,
  `Cslib.ForMathlib.Polynomial.coeff_mul_succ`.
* `Cslib.ForMathlib.MvPolynomial.totalDegree_monomialExtension_le`,
  `Cslib.ForMathlib.MvPolynomial.eval_indicator_monomialExtension`.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial

variable {F : Type*} [CommSemiring F] {σ : Type*}

/-- `p` along the line through `0` and `u`: the polynomial `t ↦ p (t • u)`, the affine line
`0 + t • u`. -/
@[expose] noncomputable def line (u : σ → F) : MvPolynomial σ F →ₐ[F] Polynomial F :=
  affineLineHom 0 u

theorem line_apply (u : σ → F) (p : MvPolynomial σ F) : line u p = restrictAffineLine p 0 u :=
  rfl

@[simp] theorem line_X (u : σ → F) (i : σ) : line u (X i) = Polynomial.C (u i) * Polynomial.X := by
  simp [line, affineLineHom]

/-- The constant coefficient along a line is the constant coefficient. -/
theorem coeff_zero_line (u : σ → F) (p : MvPolynomial σ F) :
    (line u p).coeff 0 = constantCoeff p := by
  rw [line, coeff_zero_affineLineHom, aeval_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- At `t = 1` the line passes through `u`. -/
theorem eval_one_line (u : σ → F) (p : MvPolynomial σ F) : (line u p).eval 1 = eval u p := by
  rw [line_apply, eval_restrictAffineLine, one_smul, zero_add]

/-- A polynomial of total degree at most `d` is the sum of its first `n > d` coefficients along any
line, evaluated at `1`. -/
theorem sum_coeff_line_eq_eval (u : σ → F) (p : MvPolynomial σ F) {d n : ℕ}
    (hd : p.totalDegree ≤ d) (hn : d < n) :
    ∑ i ∈ Finset.range n, (line u p).coeff i = eval u p := by
  have hdeg : (line u p).natDegree ≤ d := (natDegree_restrictAffineLine_le p 0 u).trans hd
  rw [← eval_one_line, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg hn)]
  simp

/-- The part of degree i is what the point scales by the ith power. -/
theorem coeff_line (u : σ → F) (p : MvPolynomial σ F) (i : ℕ) :
    (line u p).coeff i = eval u (homogeneousComponent i p) := by
  classical
  induction p using induction_on' with
  | monomial d a =>
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      (isHomogeneous_monomial a rfl : (monomial d a).IsHomogeneous d.degree))]
    have e : line u (monomial d a) =
        Polynomial.C (eval u (monomial d a)) * Polynomial.X ^ d.degree := by
      simp only [line, affineLineHom, Pi.zero_apply, map_zero, zero_add, aeval_monomial,
        eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
      simp only [Finsupp.degree, mul_assoc]
      rfl
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp
  | add p q hp hq => simp [map_add, hp, hq]

section MonomialExtension

open Finset

variable {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]

/-- The monomial extension `∑ u, f u * ∏_{u i} X i` of `f`. -/
@[expose] noncomputable def monomialExtension (f : (ι → Bool) → R) : MvPolynomial ι R :=
  ∑ u : ι → Bool, C (f u) * ∏ i, if u i then X i else 1

/-- The degree of the monomial extension is at most the number of set bits of the points where `f`
does not vanish. -/
theorem totalDegree_monomialExtension_le (f : (ι → Bool) → R) {d : ℕ}
    (hd : ∀ u, f u ≠ 0 → #{i | u i = true} ≤ d) : (monomialExtension f).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun u _ => ?_
  by_cases hu : f u = 0
  · simp [hu]
  · rw [← Finset.prod_filter]
    have := hd u hu
    total_degree

/-- At the indicator of `c`, the monomial extension of `f` is the sum of `f` over the points below
`c`: the monomial of `u` is `1` there when every set bit of `u` is set in `c`, and `0` otherwise. -/
theorem eval_indicator_monomialExtension (f : (ι → Bool) → R) (c : ι → Bool) :
    eval (fun i => if c i then 1 else 0) (monomialExtension f) =
      ∑ u with ∀ i, u i = true → c i = true, f u := by
  rw [monomialExtension, map_sum, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul, eval_C, map_prod]
  split_ifs with h
  · rw [prod_eq_one fun i _ => ?_, mul_one]
    cases hu : u i <;> simp [hu, h i]
  · obtain ⟨i, hu, hc⟩ := by simpa only [not_forall, Classical.not_imp] using h
    rw [prod_eq_zero (mem_univ i) (by simp [hu, hc]), mul_zero]

end MonomialExtension

end Cslib.ForMathlib.MvPolynomial

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

variable {F : Type*} [CommSemiring F]

/-- A positive coefficient of a product: the two terms with a constant coefficient, and the products
of positive coefficients. -/
theorem coeff_mul_succ (a b : Polynomial F) (m : ℕ) :
    (a * b).coeff (m + 1) = a.coeff 0 * b.coeff (m + 1) + b.coeff 0 * a.coeff (m + 1) +
      ∑ j ∈ Finset.range m, a.coeff (j + 1) * b.coeff (m - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
  ring

end Cslib.ForMathlib.Polynomial
