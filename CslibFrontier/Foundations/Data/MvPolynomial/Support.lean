/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate (Mathlib, polynomial support bounds)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Support bounds for multivariate polynomials

The support size of a sum is at most the sum of the support sizes, and the support size of
a product is at most their product. In particular,
multiplication by a monomial does not increase support size, and neither does substituting a
variable or a constant for each variable. These bounds hold over any
commutative semiring, allowing zero coefficients, zero divisors and cancellation.
-/

public section

namespace MvPolynomial

variable {V R : Type*} [CommSemiring R]

/-- A sum has at most as many supported monomials as its two summands together. -/
theorem card_support_add_le (p q : MvPolynomial V R) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  classical
  exact (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)

/-- A monomial has at most one support element, including when the coefficient is zero. -/
theorem card_support_monomial_le_one (m : V →₀ ℕ) (a : R) :
    (monomial m a).support.card ≤ 1 :=
  (Finset.card_le_card support_monomial_subset).trans_eq (Finset.card_singleton _)

/-- A single variable has at most one support element (zero in the trivial semiring). -/
theorem card_support_X_le_one (v : V) :
    (X v : MvPolynomial V R).support.card ≤ 1 :=
  card_support_monomial_le_one (Finsupp.single v 1) 1

/-- A product has at most as many supported monomials as pairs from the two supports. -/
theorem card_support_mul_le (p q : MvPolynomial V R) :
    (p * q).support.card ≤ p.support.card * q.support.card := by
  classical
  exact (Finset.card_le_card (support_mul p q)).trans Finset.card_add_le

/-- Multiplication by a monomial does not increase support size, regardless of its coefficient. -/
theorem card_support_monomial_mul_le (m : V →₀ ℕ) (a : R) (p : MvPolynomial V R) :
    (monomial m a * p).support.card ≤ p.support.card := by
  classical
  calc
    _ ≤ (monomial m a).support.card * p.support.card := card_support_mul_le _ _
    _ ≤ 1 * p.support.card := Nat.mul_le_mul_right _ (card_support_monomial_le_one m a)
    _ = _ := one_mul _

end MvPolynomial

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- Substituting a variable or a constant for each variable does not increase the number of
monomials: the image of a polynomial has at most as many supported monomials as the polynomial. -/
theorem card_support_aeval_le {σ τ : Type*} {g : σ → MvPolynomial τ R}
    (hg : ∀ v, (∃ w, g v = X w) ∨ ∃ c, g v = C c) (p : MvPolynomial σ R) :
    (aeval g p).support.card ≤ p.support.card := by
  classical
  have hC : ∀ c : R, (C c : MvPolynomial τ R).support.card ≤ 1 := fun c => by
    rw [C_apply]; exact card_support_monomial_le_one _ _
  have hone : ∀ v, (g v).support.card ≤ 1 := fun v => (hg v).elim
    (fun ⟨w, hw⟩ => hw ▸ card_support_monomial_le_one _ _) fun ⟨c, hc⟩ => hc ▸ hC c
  have hpow : ∀ (v : σ) (k : ℕ), (g v ^ k).support.card ≤ 1 := by
    intro v k
    induction k with
    | zero => rw [pow_zero, ← C_1]; exact hC 1
    | succ k ih =>
      rw [pow_succ]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul ih (hone v))
  have hprod : ∀ (T : Finset σ) (f : σ → ℕ), (∏ i ∈ T, g i ^ f i).support.card ≤ 1 := by
    intro T f
    induction T using Finset.induction_on with
    | empty => rw [Finset.prod_empty, ← C_1]; exact hC 1
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact (card_support_mul_le _ _).trans (by simpa using Nat.mul_le_mul (hpow a (f a)) ih)
  have hterm : ∀ (s : σ →₀ ℕ) (a : R), (aeval g (monomial s a)).support.card ≤ 1 := by
    intro s a
    rw [aeval_monomial, algebraMap_eq]
    exact (card_support_mul_le _ _).trans (by
      simpa [Finsupp.prod] using Nat.mul_le_mul (hC a) (hprod s.support s))
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans ?_)
  simpa using Finset.sum_le_card_nsmul _ _ 1 fun s _ => hterm s _

end Cslib.ForMathlib.MvPolynomial
