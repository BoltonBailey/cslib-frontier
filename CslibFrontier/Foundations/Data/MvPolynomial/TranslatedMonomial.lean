/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Algebra/MvPolynomial/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum

/-!
# Coefficients of translated monomials

Translating each variable of the monomial `∏ i ∈ s, X i ^ n i` by a point `a` gives
`∏ i ∈ s, (X i + C (a i)) ^ n i`. Its coefficients are products of binomial coefficients, as for
`Polynomial.coeff_X_add_C_pow` in one variable, at exponents supported on `s`, and vanish
elsewhere. In characteristic `p`, Lucas's theorem shows that
the coefficient at the exponent `p - 1` in every variable keeps exactly the monomials whose
exponents are all congruent to `p - 1` modulo `p`. The point `a` may have zero coordinates.

## Main results

* `Cslib.ForMathlib.MvPolynomial.coeff_prod_X_add_C_pow`: every coefficient of
  `∏ i ∈ s, (X i + C (a i)) ^ n i`, for a finite set `s` of variables in a possibly infinite type.
* `Cslib.ForMathlib.MvPolynomial.coeff_prod_X_add_C_pow_char`: in characteristic `p`, the
  coefficient at `p - 1` in every variable is `∏ i, a i ^ (n i - (p - 1))` if `n i % p = p - 1`
  for every `i`, and `0` otherwise.

## References

In [OpenAI2026HamiltonianPermanent], Section 18.1 (p. 72), the operator `Λ_q` keeps the exponents
congruent to `q - 1` in every ambient coordinate, and the proof of Lemma 18.2 (pp. 72–73) reads
the coefficient at `y ^ ((q - 1) • 1)` in coordinates `y` vanishing at the point of the curve.
`Cslib.ForMathlib.MvPolynomial.coeff_prod_X_add_C_pow_char` is this computation for a monomial, the
translation `X = a + y` and `q = p`: the coefficient is nonzero only on the exponent class that
`Λ_p` keeps.

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.1 (p. 72)
  and proof of Lemma 18.2 (pp. 72–73)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset _root_.MvPolynomial

variable {ι K : Type*} [CommSemiring K]

/-- The coefficients of a translated monomial: the multivariate form of
`Polynomial.coeff_X_add_C_pow`. -/
theorem coeff_prod_X_add_C_pow [DecidableEq ι] (s : Finset ι) (a : ι → K) (n : ι → ℕ) (d : ι →₀ ℕ) :
    (∏ i ∈ s, (X i + C (a i)) ^ n i).coeff d =
      if d.support ⊆ s then ∏ i ∈ s, a i ^ (n i - d i) * (n i).choose (d i) else 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    have hterm (k : ℕ) : X i ^ k * C (a i) ^ (n i - k) * ((n i).choose k : MvPolynomial ι K) =
        monomial (Finsupp.single i k) (a i ^ (n i - k) * (n i).choose k) := by
      rw [X_pow_eq_monomial, ← map_pow, ← map_natCast C, mul_assoc, ← map_mul, mul_comm,
        C_mul_monomial, mul_one]
    have hsd (k : ℕ) : ∀ j ∈ s, (d - Finsupp.single i k) j = d j := fun j hj => by
      simp [ne_of_mem_of_not_mem hj hi]
    have hsup : (d - Finsupp.single i (d i)).support ⊆ s ↔ d.support ⊆ insert i s := by
      simp only [subset_iff, Finsupp.mem_support_iff, mem_insert]
      exact forall_congr' fun j => by by_cases hj : j = i <;> simp [hj]
    rw [prod_insert hi, add_pow, sum_mul, coeff_sum]
    simp_rw [hterm, coeff_monomial_mul', ih]
    rw [sum_eq_single (d i), ite_eq_left (Finsupp.single_le_iff.mpr le_rfl),
      prod_congr rfl fun j hj => by rw [hsd _ j hj], prod_insert hi]
    · simp only [hsup, mul_ite, mul_zero]
    · refine fun b _ hb => ite_eq_right_iff.mpr fun hle => ?_
      have hlt : b < d i := (Finsupp.single_le_iff.mp hle).lt_of_ne hb
      rw [ite_eq_right fun h => hi (h (by simpa using Nat.sub_ne_zero_of_lt hlt)), mul_zero]
    · intro h
      simp [Nat.choose_eq_zero_of_lt (by simpa using h : n i < d i)]

/-- In characteristic `p`, the coefficient of a translated monomial at the exponent `p - 1` in
every variable vanishes unless every exponent `n i` is congruent to `p - 1` modulo `p`. -/
theorem coeff_prod_X_add_C_pow_char [Fintype ι] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (a : ι → K) (n : ι → ℕ) :
    (∏ i, (X i + C (a i)) ^ n i).coeff (Finsupp.indicator univ fun (_ : ι) _ => p - 1) =
      if ∀ i, n i % p = p - 1 then ∏ i, a i ^ (n i - (p - 1)) else 0 := by
  classical
  have hlt : p - 1 < p := Nat.sub_one_lt hp.out.ne_zero
  have hb (m : ℕ) : (m.choose (p - 1) : K) = if m % p = p - 1 then 1 else 0 := by
    rw [CharP.natCast_eq_natCast' K p Choose.choose_modEq_choose_mod_mul_choose_div_nat,
      Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_zero_right, mul_one]
    split_ifs with h
    · simp [h]
    · have := Nat.mod_lt m hp.out.pos
      simp [Nat.choose_eq_zero_of_lt (by omega : m % p < p - 1)]
  simp [coeff_prod_X_add_C_pow, Finsupp.indicator_of_mem (mem_univ _), hb, mul_ite, prod_ite_zero]

end Cslib.ForMathlib.MvPolynomial
