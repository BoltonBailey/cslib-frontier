/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.List.GetD

/-!
# Polynomials as lists of their low coefficients

Mathlib's `Polynomial.ofCoeffList` builds a polynomial from its coefficients, the constant
coefficient first. This file evaluates such a polynomial by Horner's rule on the list
(`Polynomial.evalCoeffList`), bounds its degree by the length of the list less one, lists the first
`n` coefficients of a polynomial (`Polynomial.coeffsBelow`), which give the polynomial back when
its degree is less than `n`. An interactive verifier receives polynomials in this form.

Splitting a list splits the polynomial: `l₁ ++ l₂` gives
`ofCoeffList l₁ + X ^ l₁.length * ofCoeffList l₂` (`Polynomial.ofCoeffList_append`). Padding with
zeros does not change it (`Polynomial.ofCoeffList_takeD_of_length_le`), and the zero-padded first
`m + k` coefficients split into the first `m` and the next `k` (`Polynomial.ofCoeffList_takeD_add`).
Divide-and-conquer multiplication of coefficient lists uses these splits. A list ending in `1`
gives a monic polynomial of degree the number of the other coefficients
(`Polynomial.monic_ofCoeffList_append_one`); lists of equal length with the same polynomial are
equal (`Polynomial.ofCoeffList_injective_of_length_eq`).

## Main definitions

* `Polynomial.evalCoeffList`: Horner evaluation of a coefficient list.
* `Polynomial.coeffsBelow`: the coefficients of `X ^ 0`, …, `X ^ (n - 1)`.

## Main results

* `Polynomial.eval_ofCoeffList`: evaluation is Horner's rule.
* `Polynomial.evalCoeffList_headD_add_tail`: peeling the constant term from `evalCoeffList`.
* `Polynomial.evalCoeffList_eq_sum_range`, `Polynomial.evalCoeffList_map_eq_sum_range`:
  converting Horner evaluation (and mapped coefficient lists) to a finite sum over lookups.
* `Polynomial.natDegree_ofCoeffList_le`, `Polynomial.degree_ofCoeffList_lt`: the degree is at most
  the length of the list less one.
* `Polynomial.ofCoeffList_injective_of_length_eq`: lists of equal length are determined by their
  polynomial.
* `Polynomial.ofCoeffList_eq_sum`: the polynomial as a sum of monomials.
* `Polynomial.ofCoeffList_coeffsBelow`: low coefficients determine a polynomial of small degree.
* `Polynomial.ofCoeffList_append`, `Polynomial.ofCoeffList_append_singleton`,
  `Polynomial.ofCoeffList_replicate_append`: concatenation is a shifted sum.
* `Polynomial.monic_ofCoeffList_append_one`: a list ending in `1` gives a monic polynomial.
* `Polynomial.ofCoeffList_takeD_of_length_le`, `Polynomial.ofCoeffList_takeD_add`: zero padding and
  splitting a padded prefix.
-/

@[expose] public section

namespace Polynomial

variable {R : Type*} [Semiring R]

/-- The value at `z` of the polynomial with coefficient list `l`, the constant coefficient first,
by Horner's rule. -/
def evalCoeffList (z : R) (l : List R) : R := l.foldr (fun a acc => a + z * acc) 0

/-- The empty coefficient list evaluates to `0`. -/
@[simp] theorem evalCoeffList_nil (z : R) : evalCoeffList z [] = 0 := rfl

/-- Horner's step: `a :: l` evaluates to `a + z * evalCoeffList z l`. -/
@[simp] theorem evalCoeffList_cons (z a : R) (l : List R) :
    evalCoeffList z (a :: l) = a + z * evalCoeffList z l := rfl

/-- Peeling the constant coefficient from `evalCoeffList`, with `0` for the empty list. -/
theorem evalCoeffList_headD_add_tail (z : R) (l : List R) :
    evalCoeffList z l = l.headD 0 + z * evalCoeffList z l.tail := by
  cases l <;> simp

/-- The value of the polynomial with coefficient list `l` is given by Horner's rule. -/
theorem eval_ofCoeffList {R : Type*} [CommSemiring R] (z : R) (l : List R) :
    (ofCoeffList l).eval z = evalCoeffList z l := by
  induction l <;> simp [ofCoeffList_cons, *]

/-- The polynomial with coefficient list `l` has degree at most `l.length - 1`. -/
theorem natDegree_ofCoeffList_le (l : List R) : (ofCoeffList l).natDegree ≤ l.length - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ hN => by
    rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by omega)]

/-- The polynomial with coefficient list `l` has degree less than `l.length`. -/
theorem degree_ofCoeffList_lt (l : List R) : (ofCoeffList l).degree < l.length :=
  (degree_lt_iff_coeff_zero _ _).2 fun i hi => by
    rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by exact_mod_cast hi)]

/-- Coefficient lists of the same length with the same polynomial are equal. -/
theorem ofCoeffList_injective_of_length_eq {l l' : List R} (hlen : l.length = l'.length)
    (h : ofCoeffList l = ofCoeffList l') : l = l' :=
  List.ext_getElem hlen fun i hi hi' => by
    simpa only [coeff_ofCoeffList, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] using
      congrArg (·.coeff i) h

/-- **`ofCoeffList` as a sum of monomials**, up to the length of the list. -/
theorem ofCoeffList_eq_sum (l : List R) :
    ofCoeffList l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [ofCoeffList_cons, ih, Finset.sum_range_succ', Finset.mul_sum, add_comm, pow_succ',
      ← mul_assoc]

/-- The coefficients of `X ^ 0`, …, `X ^ (n - 1)` of a polynomial, in this order. -/
def coeffsBelow (P : R[X]) (n : ℕ) : List R := (List.range n).map P.coeff

/-- `coeffsBelow P n` has length `n`. -/
@[simp] theorem length_coeffsBelow (P : R[X]) (n : ℕ) : (P.coeffsBelow n).length = n := by
  simp only [coeffsBelow, List.length_map, List.length_range]

/-- The first `n` coefficients of a polynomial of degree less than `n` give the polynomial back. -/
theorem ofCoeffList_coeffsBelow {P : R[X]} {n : ℕ} (hP : P.natDegree < n) :
    ofCoeffList (P.coeffsBelow n) = P := by
  ext i
  by_cases hi : i < n
  · simp [coeff_ofCoeffList, coeffsBelow, List.getD_eq_getElem?_getD, hi]
  · rw [coeff_ofCoeffList,
      List.getD_eq_default _ _ (by simpa [coeffsBelow] using Nat.le_of_not_lt hi),
      coeff_eq_zero_of_natDegree_lt (hP.trans_le (Nat.le_of_not_lt hi))]

/-- Concatenating coefficient lists shifts the second polynomial past the first. -/
theorem ofCoeffList_append (l₁ l₂ : List R) :
    ofCoeffList (l₁ ++ l₂) = ofCoeffList l₁ + X ^ l₁.length * ofCoeffList l₂ := by
  induction l₁ <;> simp [ofCoeffList_cons, pow_succ', mul_add, mul_assoc, add_assoc, *]

/-- Peeling the constant coefficient, with `0` for the empty list. -/
theorem ofCoeffList_eq_C_headD_add_X_mul_tail (l : List R) :
    ofCoeffList l = C (l.headD 0) + X * ofCoeffList l.tail := by
  cases l <;> simp [ofCoeffList_cons]

/-- A list of zeros is the zero polynomial. -/
@[simp] theorem ofCoeffList_replicate_zero (n : ℕ) :
    ofCoeffList (List.replicate n (0 : R)) = 0 := by
  induction n <;> simp [List.replicate_succ, ofCoeffList_zero_cons, *]

/-- The one-entry list `[a]` is the constant `a`. -/
theorem ofCoeffList_singleton (a : R) : ofCoeffList [a] = C a := by
  rw [ofCoeffList_cons, ofCoeffList_nil, mul_zero, add_zero]

/-- Appending a coefficient adds its monomial in degree `l.length`. -/
theorem ofCoeffList_append_singleton (l : List R) (a : R) :
    ofCoeffList (l ++ [a]) = ofCoeffList l + C a * X ^ l.length := by
  rw [ofCoeffList_append, ofCoeffList_singleton, X_pow_mul]

/-- `k` leading zeros multiply the polynomial by `X ^ k`. -/
theorem ofCoeffList_replicate_append (k : ℕ) (l : List R) :
    ofCoeffList (List.replicate k 0 ++ l) = X ^ k * ofCoeffList l := by
  rw [ofCoeffList_append, ofCoeffList_replicate_zero, List.length_replicate, zero_add]

/-- **A coefficient list ending in `1`** gives a monic polynomial whose degree is the number of
the other coefficients. -/
theorem monic_ofCoeffList_append_one [Nontrivial R] (l : List R) :
    (ofCoeffList (l ++ [1])).Monic ∧ (ofCoeffList (l ++ [1])).natDegree = l.length := by
  rw [ofCoeffList_append_singleton, map_one, one_mul, add_comm]
  exact ⟨monic_X_pow_add (degree_ofCoeffList_lt l), by
    rw [natDegree_add_eq_left_of_degree_lt (by simpa using degree_ofCoeffList_lt l),
      natDegree_X_pow]⟩

/-- Padding a coefficient list with zeros does not change the polynomial. -/
theorem ofCoeffList_takeD_of_length_le {l : List R} {n : ℕ} (h : l.length ≤ n) :
    ofCoeffList (l.takeD n 0) = ofCoeffList l := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n => simp [List.takeD_succ, ofCoeffList_cons, ih (Nat.succ_le_succ_iff.mp h)]

/-- The zero-padded first `m + k` coefficients split into the first `m` and the next `k`. -/
theorem ofCoeffList_takeD_add (l : List R) (m k : ℕ) :
    ofCoeffList (l.takeD (m + k) 0) =
      ofCoeffList (l.takeD m 0) + X ^ m * ofCoeffList ((l.drop m).takeD k 0) := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, List.takeD_succ, List.takeD_succ]
    simp [ofCoeffList_cons, ih, List.drop_tail, pow_succ', mul_add, mul_assoc, add_assoc]

/-- Evaluating a coefficient list at `t` equals the range sum over `0, …, n - 1` whenever
`coeffs.length ≤ n`. -/
theorem evalCoeffList_eq_sum_range {R : Type*} [CommSemiring R]
    (t : R) (coeffs : List R) {n : ℕ} (hlen : coeffs.length ≤ n) :
    evalCoeffList t coeffs = ∑ k ∈ Finset.range n, coeffs.getD k 0 * t ^ k := by
  rw [← eval_ofCoeffList, ofCoeffList_eq_sum, ← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_subset (Finset.range_mono hlen) fun k _ hk => by
    simp [List.getElem?_eq_none (by simpa using hk)]

/-- Evaluating a mapped coefficient list `coeffs.map f` at `t` over a `CommSemiring` equals the
range sum over `0, …, n - 1` whenever `f d = 0` and `coeffs.length ≤ n`. -/
theorem evalCoeffList_map_eq_sum_range {α R : Type*} [CommSemiring R]
    (f : α → R) (d : α) (hf : f d = 0) (t : R) (coeffs : List α) {n : ℕ}
    (hlen : coeffs.length ≤ n) :
    evalCoeffList t (coeffs.map f) =
      ∑ k ∈ Finset.range n, f (coeffs.getD k d) * t ^ k := by
  rw [evalCoeffList_eq_sum_range t _ (by simpa only [List.length_map])]
  exact Finset.sum_congr rfl fun k _ => by rw [← hf, List.getD_map coeffs d f]

end Polynomial
