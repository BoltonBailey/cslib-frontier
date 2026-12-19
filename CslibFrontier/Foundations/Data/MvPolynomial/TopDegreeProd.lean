/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, top-degree stability of multivariate polynomial products)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight

/-!
# Top-Degree Coefficient Stability for Multivariate Polynomial Products

Proves that over any commutative semiring `R`, if each factor `p x` in a finite product has total
degree at most `d x` and agrees with `q x` on all monomials of degree at least `d x`, then
`∏ x ∈ s, p x` and `∏ x ∈ s, q x` agree on all monomials of degree at least `∑ x ∈ s, d x`
(`Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq`), without requiring a separate
degree bound on `q x` or additive inverses.

## Main results

* `Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq`: finite-product top-degree
  coefficient stability over any commutative semiring.
* `Cslib.ForMathlib.MvPolynomial.coeff_eq_of_totalDegree_sub_lt`: over a commutative ring,
  `(p - q).totalDegree < d` implies equal coefficients at every monomial of degree at least `d`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.ForMathlib.MvPolynomial

open scoped BigOperators

universe u

private theorem coeff_eq_zero_of_totalDegree_lt_degree {R : Type u} [CommSemiring R] {σ : Type*}
    {p : MvPolynomial σ R} {m : σ →₀ ℕ} (h : p.totalDegree < m.degree) : p.coeff m = 0 :=
  MvPolynomial.coeff_eq_zero_of_totalDegree_lt (Finsupp.degree_apply m ▸ h)

private theorem totalDegree_le_of_top_degree_eq {R : Type u} [CommSemiring R] {σ : Type*}
    {p q : MvPolynomial σ R} {d : ℕ} (hp : p.totalDegree ≤ d)
    (heq : ∀ m : σ →₀ ℕ, d ≤ m.degree → p.coeff m = q.coeff m) :
    q.totalDegree ≤ d := by
  refine Finset.sup_le fun m hm => ?_
  by_contra hlt
  have hgt : d < m.degree := Nat.lt_of_not_ge hlt
  exact MvPolynomial.mem_support_iff.mp hm
    ((heq m hgt.le).symm.trans (coeff_eq_zero_of_totalDegree_lt_degree (hp.trans_lt hgt)))

private theorem coeff_mul_eq_of_top_degree_eq {R : Type u} [CommSemiring R] {σ : Type*}
    {p₁ q₁ p₂ q₂ : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hp₁ : p₁.totalDegree ≤ d₁) (hp₂ : p₂.totalDegree ≤ d₂)
    (h₁ : ∀ m : σ →₀ ℕ, d₁ ≤ m.degree → p₁.coeff m = q₁.coeff m)
    (h₂ : ∀ m : σ →₀ ℕ, d₂ ≤ m.degree → p₂.coeff m = q₂.coeff m)
    {m : σ →₀ ℕ} (hm : d₁ + d₂ ≤ m.degree) :
    (p₁ * p₂).coeff m = (q₁ * q₂).coeff m := by
  classical
  have hq₁ : q₁.totalDegree ≤ d₁ := totalDegree_le_of_top_degree_eq hp₁ h₁
  have hq₂ : q₂.totalDegree ≤ d₂ := totalDegree_le_of_top_degree_eq hp₂ h₂
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.fst.degree + uv.snd.degree = m.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp huv]
  by_cases hlt₁ : d₁ < uv.fst.degree
  · rw [coeff_eq_zero_of_totalDegree_lt_degree (hp₁.trans_lt hlt₁),
      coeff_eq_zero_of_totalDegree_lt_degree (hq₁.trans_lt hlt₁), zero_mul, zero_mul]
  · by_cases hlt₂ : d₂ < uv.snd.degree
    · rw [coeff_eq_zero_of_totalDegree_lt_degree (hp₂.trans_lt hlt₂),
        coeff_eq_zero_of_totalDegree_lt_degree (hq₂.trans_lt hlt₂), mul_zero, mul_zero]
    · rw [h₁ uv.fst (by omega), h₂ uv.snd (by omega)]

/-- If `p x` has total degree at most `d x` and agrees with `q x` on all coefficients of degree at
least `d x` for every `x ∈ s`, then `∏ x ∈ s, p x` and `∏ x ∈ s, q x` agree on all coefficients of
degree at least `∑ x ∈ s, d x`. -/
theorem coeff_prod_eq_of_top_degree_eq {R : Type u} [CommSemiring R] {ι σ : Type*}
    (s : Finset ι) (p q : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hp : ∀ x ∈ s, (p x).totalDegree ≤ d x)
    (hdiff : ∀ x ∈ s, ∀ m : σ →₀ ℕ, d x ≤ m.degree → (p x).coeff m = (q x).coeff m) :
    ∀ m : σ →₀ ℕ, (∑ x ∈ s, d x) ≤ m.degree →
      (∏ x ∈ s, p x).coeff m = (∏ x ∈ s, q x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m _
    rfl
  | @insert a t hat ih =>
    intro m hm
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    rw [Finset.sum_insert hat] at hm
    have hPt : (∏ x ∈ t, p x).totalDegree ≤ ∑ x ∈ t, d x :=
      (MvPolynomial.totalDegree_finsetProd t p).trans
        (Finset.sum_le_sum fun x hx => hp x (Finset.mem_insert_of_mem hx))
    exact coeff_mul_eq_of_top_degree_eq (hp a (Finset.mem_insert_self a t)) hPt
      (hdiff a (Finset.mem_insert_self a t))
      (ih (fun x hx => hp x (Finset.mem_insert_of_mem hx))
        (fun x hx => hdiff x (Finset.mem_insert_of_mem hx)))
      hm

/-- Two multivariate polynomials whose difference has total degree strictly below `d` have equal
coefficients at every monomial of degree at least `d`. -/
theorem coeff_eq_of_totalDegree_sub_lt {R : Type u} [CommRing R] {σ : Type*}
    {p q : MvPolynomial σ R} {d : ℕ} (hdeg : (p - q).totalDegree < d)
    {m : σ →₀ ℕ} (hm : d ≤ m.degree) : p.coeff m = q.coeff m :=
  sub_eq_zero.mp <| coeff_eq_zero_of_totalDegree_lt_degree (hdeg.trans_le hm)

end Cslib.ForMathlib.MvPolynomial
