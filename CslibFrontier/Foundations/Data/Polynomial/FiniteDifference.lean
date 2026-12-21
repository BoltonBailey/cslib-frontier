/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Tactic.NatDegree

/-!
# Finite differences of polynomials

Evaluating a univariate polynomial `P : R[X]` of degree at most `n` at `x` is determined by its
values at `x + 1, …, x + n + 1` via the `(n + 1)`-th forward difference vanishing identity:
$$\sum_{j=0}^{n+1} (-1)^j \binom{n+1}{j} P(x + j) = 0,$$
and in particular at `x = 0`:
$$P(0) = \sum_{r=0}^{n} (-1)^r \binom{n+1}{r+1} P(r + 1).$$
Unlike Lagrange interpolation over a field, these identities require no division and hold over any
commutative ring (including `ℤ`).

## Main results

* `Polynomial.sum_neg_one_pow_choose_eval_eq_zero`: vanishing of the `(n + 1)`-th binomial
  difference for `P.natDegree ≤ n`, derived from Mathlib's
  `Polynomial.fwdDiff_iter_eq_zero_of_degree_lt` and `fwdDiff_iter_eq_sum_shift`.
* `Polynomial.eval_zero_eq_sum_neg_one_pow_choose_eval_succ`: recovering `P.eval 0` over any
  commutative ring from `P.eval 1, …, P.eval (n + 1)`.
* `Cslib.ForMathlib.Polynomial.sum_finiteDiff_eval_eq_factorial_mul_coeff`: the `D`-th forward
  difference of any polynomial `P : R[X]` of degree at most `D` equals `D! * P.coeff D` over any
  commutative ring.
-/

public section

namespace Polynomial

open Finset

variable {R : Type*} [CommRing R]

/-- **Vanishing of the `(n + 1)`-th finite difference**: for any polynomial `P : R[X]` of degree
at most `n`, `∑ j = 0 .. n + 1, (-1) ^ j * choose (n + 1) j * P(x + j) = 0`. -/
theorem sum_neg_one_pow_choose_eval_eq_zero {n : ℕ} (P : R[X]) (hP : P.natDegree ≤ n) (x : R) :
    ∑ j ∈ range (n + 2), (-1 : R) ^ j * ((n + 1).choose j : R) * P.eval (x + j) = 0 := by
  have hzero : (_root_.fwdDiff (1 : R))^[n + 1] P.eval x = 0 :=
    congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hP)) x
  rw [fwdDiff_iter_eq_sum_shift] at hzero
  have hsum :
      ∑ j ∈ range (n + 2), (-1 : R) ^ j * ((n + 1).choose j : R) * P.eval (x + j) =
        (-1 : R) ^ (n + 1) *
          ∑ j ∈ range (n + 2),
            ((-1 : ℤ) ^ (n + 1 - j) * ↑((n + 1).choose j)) • P.eval (x + j • (1 : R)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjle : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsign : (-1 : R) ^ j = (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 - j) :=
      calc (-1 : R) ^ j
          = (-1 : R) ^ j * ((-1 : R) * (-1 : R)) ^ (n + 1 - j) := by simp
        _ = (-1 : R) ^ (j + (n + 1 - j)) * (-1 : R) ^ (n + 1 - j) := by
          rw [mul_pow, ← mul_assoc, ← pow_add]
        _ = (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1 - j) := by
          rw [Nat.add_sub_of_le hjle]
    rw [zsmul_eq_mul, nsmul_one, hsign]
    push_cast
    ring
  rw [hsum, hzero, mul_zero]

/-- **Zero-evaluation finite-difference identity**: over any commutative ring `R`, a polynomial
`P : R[X]` of degree at most `n` satisfies
`P.eval 0 = ∑ r ∈ range (n + 1), (-1) ^ r * ((n + 1).choose (r + 1)) * P.eval (r + 1)`. -/
theorem eval_zero_eq_sum_neg_one_pow_choose_eval_succ {n : ℕ} {P : R[X]} (hP : P.natDegree ≤ n) :
    P.eval 0 = ∑ r ∈ range (n + 1),
      (-1 : R) ^ r * ((n + 1).choose (r + 1) : R) * P.eval ((r : R) + 1) := by
  have h := sum_neg_one_pow_choose_eval_eq_zero P hP 0
  rw [sum_range_succ'] at h
  simp only [Nat.cast_zero, zero_add, pow_zero, pow_succ', Nat.choose_zero_right, Nat.cast_one,
    Nat.cast_add, one_mul, neg_mul, sum_neg_distrib] at h
  exact (neg_add_eq_zero.mp h).symm

end Polynomial

namespace Cslib.ForMathlib.Polynomial

open Finset _root_.Polynomial

variable {R : Type*} [CommRing R]

/-- Rewriting the `D`-th iterated unit forward difference of `P.eval` as an alternating binomial
sum. -/
private theorem fwdDiff_iter_eval_eq_sum (D : ℕ) (P : R[X]) (x : R) :
    (_root_.fwdDiff (1 : R))^[D] P.eval x =
      ∑ r ∈ range (D + 1), (-1 : R) ^ (D - r) * (D.choose r : R) * P.eval (x + r) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun r _ => ?_
  rw [zsmul_eq_mul, nsmul_one]
  push_cast
  rfl

/-- Iterated unit forward difference of `P.eval` at degree `D` extracts `D! * P.coeff D`. -/
private theorem fwdDiff_iter_eval_eq_factorial_mul_coeff :
    ∀ (D : ℕ) (P : R[X]), P.natDegree ≤ D → ∀ x : R,
      (_root_.fwdDiff (1 : R))^[D] P.eval x = (D.factorial : R) * P.coeff D
  | 0, P, hP, x => by
    rw [Function.iterate_zero, id_eq, eq_C_of_natDegree_le_zero hP]
    simp
  | D + 1, P, hP, x => by
    let P₀ : R[X] := ∑ k ∈ range (D + 1), C (P.coeff k) * X ^ k
    have hP₀_deg : P₀.natDegree ≤ D := by dsimp only [P₀]; nat_degree
    have hP_split : P = P₀ + C (P.coeff (D + 1)) * X ^ (D + 1) := by
      have h := P.as_sum_range' (D + 2) (Nat.lt_succ_of_le hP)
      simpa only [P₀, sum_range_succ, C_mul_X_pow_eq_monomial] using h
    have hP₀_zero : (_root_.fwdDiff (1 : R))^[D + 1] P₀.eval x = 0 :=
      congrFun (_root_.Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hP₀_deg)) x
    have hadd_fn : P.eval = P₀.eval + (C (P.coeff (D + 1)) * X ^ (D + 1)).eval := by
      funext t
      rw [Pi.add_apply]
      conv_lhs => rw [hP_split]
      rw [eval_add]
    let Q : R[X] := ∑ k ∈ range (D + 1), C (P.coeff (D + 1) * ((D + 1).choose k : R)) * X ^ k
    have hQ_deg : Q.natDegree ≤ D := by dsimp only [Q]; nat_degree
    have hQ_eval : _root_.fwdDiff (1 : R) (C (P.coeff (D + 1)) * X ^ (D + 1)).eval = Q.eval := by
      funext t
      simp only [fwdDiff, eval_mul, eval_C, eval_pow, eval_X, Q, ← coe_evalRingHom, map_sum,
        map_mul, map_pow]
      simp only [coe_evalRingHom, eval_C, eval_X]
      rw [add_pow, sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, one_pow, mul_one,
        mul_add, add_sub_cancel_right, mul_sum]
      refine sum_congr rfl fun k _ => by rw [one_pow, mul_one]; ring
    have hQ_coeff : Q.coeff D = P.coeff (D + 1) * ((D + 1 : ℕ) : R) := by
      rw [finsetSum_coeff]
      simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_self, ite_true,
        Nat.choose_succ_self_right]
    rw [hadd_fn, fwdDiff_iter_add, Pi.add_apply, hP₀_zero, zero_add, Function.iterate_succ_apply,
      hQ_eval, fwdDiff_iter_eval_eq_factorial_mul_coeff D Q hQ_deg x, hQ_coeff,
      Nat.factorial_succ, Nat.cast_mul]
    ring

/-- **Leading-coefficient finite-difference identity**: over any commutative ring `R`, for any
polynomial `P : R[X]` of degree at most `D` and any basepoint `x : R`,
`∑ r ∈ range (D + 1), (-1) ^ (D - r) * (D.choose r) * P.eval (x + r) = D! * P.coeff D`. -/
theorem sum_finiteDiff_eval_eq_factorial_mul_coeff {D : ℕ} (P : R[X]) (hP : P.natDegree ≤ D)
    (x : R) :
    ∑ r ∈ range (D + 1), (-1 : R) ^ (D - r) * (D.choose r : R) * P.eval (x + r) =
      (D.factorial : R) * P.coeff D := by
  rw [← fwdDiff_iter_eval_eq_sum, fwdDiff_iter_eval_eq_factorial_mul_coeff D P hP x]

end Cslib.ForMathlib.Polynomial
