/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
import Mathlib.Data.List.GetD

/-!
# Truncated coefficient lists for products of binomials

To multiply an integer coefficient list by `X ^ p - X ^ n`, subtract the two shifted
coefficient lists, computing only the entries through the given degree cutoff. Iterating
this operation computes the low coefficients of a product of monomial differences. This
includes the coefficient step in the packed-witness construction
[OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main definitions

* `Cslib.ForMathlib.Polynomial.CoeffList.mulBinomialTrunc`: truncated shifted subtraction for one
  factor.
* `Cslib.ForMathlib.Polynomial.CoeffList.binomialProductTrunc`: the executable product table, with
  one entry per degree through the cutoff (`length_binomialProductTrunc`).
* `Cslib.ForMathlib.Polynomial.CoeffList.binomialFactor`: the polynomial represented by an exponent
  pair.

## Main results

* `Cslib.ForMathlib.Polynomial.CoeffList.getD_binomialProductTrunc`: entries through the cutoff
  equal the formal product coefficients.
* `Cslib.ForMathlib.Polynomial.CoeffList.natAbs_getD_binomialProductTrunc_le`: the absolute values
  are at most two to the number of factors.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.Polynomial.CoeffList

open _root_.Polynomial

/-- Multiply the coefficient table by `X^p - X^n`, retaining degrees through `S`. -/
@[expose] def mulBinomialTrunc (S : ℕ) (f : ℕ × ℕ) (t : List ℤ) : List ℤ :=
  (List.range (S + 1)).map fun k =>
    (if f.1 ≤ k then t.getD (k - f.1) 0 else 0) -
      (if f.2 ≤ k then t.getD (k - f.2) 0 else 0)

/-- All coefficients through degree `S` of a product of binomials, starting at one. -/
@[expose] def binomialProductTrunc (S : ℕ) (fs : List (ℕ × ℕ)) : List ℤ :=
  fs.foldr (mulBinomialTrunc S) ((List.range (S + 1)).map fun k => if k = 0 then 1 else 0)

/-- The polynomial represented by one pair of exponents. -/
@[expose] noncomputable def binomialFactor (f : ℕ × ℕ) : Polynomial ℤ := X ^ f.1 - X ^ f.2

/-- The executable table gives the coefficients of the formal product. -/
theorem getD_binomialProductTrunc (fs : List (ℕ × ℕ)) {k S : ℕ} (hk : k ≤ S) :
    (binomialProductTrunc S fs).getD k 0 = ((fs.map binomialFactor).prod).coeff k := by
  induction fs generalizing k with
  | nil =>
    rw [binomialProductTrunc, List.foldr_nil, List.getD_map_range _ _ (Nat.lt_succ_of_le hk)]
    simp [Polynomial.coeff_one]
  | cons f fs ih =>
    change (mulBinomialTrunc S f (binomialProductTrunc S fs)).getD k 0 = _
    rw [mulBinomialTrunc, List.getD_map_range _ _ (Nat.lt_succ_of_le hk)]
    simp only [List.map_cons, List.prod_cons, binomialFactor, sub_mul, coeff_sub, coeff_X_pow_mul']
    rw [ih (by omega : k - f.1 ≤ S), ih (by omega : k - f.2 ≤ S)]

/-- The truncated product table contains exactly the degrees from zero through `S`. -/
@[simp] theorem length_binomialProductTrunc (S : ℕ) (fs : List (ℕ × ℕ)) :
    (binomialProductTrunc S fs).length = S + 1 := by
  cases fs <;> simp [binomialProductTrunc, mulBinomialTrunc]

/-- The absolute value of a table entry is bounded by two to the number of factors. -/
theorem natAbs_getD_binomialProductTrunc_le (S : ℕ) (fs : List (ℕ × ℕ)) (k : ℕ) :
    ((binomialProductTrunc S fs).getD k 0).natAbs ≤ 2 ^ fs.length := by
  by_cases h : k ≤ S
  · rw [getD_binomialProductTrunc _ h]
    apply (natAbs_coeff_le_coeffNorm1 ..).trans
    induction fs with
    | nil => simp
    | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      refine (coeffNorm1_mul_le _ _).trans (Nat.mul_le_mul ?_ ih)
      have hp (j : ℕ) : ((Polynomial.X : Polynomial ℤ) ^ j).coeffNorm1 ≤ 1 := by
        simpa using coeffNorm1_pow_le (Polynomial.X : Polynomial ℤ) j
      exact (coeffNorm1_sub_le _ _).trans (Nat.add_le_add (hp _) (hp _))
  · rw [List.getD_eq_default _ _ (by simp; omega)]
    simp

end Cslib.ForMathlib.Polynomial.CoeffList
