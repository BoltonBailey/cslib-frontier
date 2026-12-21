/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gaussian binomial coefficients evaluated in a commutative semiring

`Cslib.gaussBinom q n k` is the Gaussian binomial coefficient `[n choose k]_q` evaluated at an
element `q` of a commutative semiring, defined by the `q`-Pascal rule
`[n + 1 choose k + 1]_q = [n choose k]_q + q ^ (k + 1) * [n choose k + 1]_q`. At `q = 1` it is
`Nat.choose` (`Cslib.gaussBinom_one`); for a prime power `q` it is the number of `k`-dimensional
subspaces of `𝔽_q ^ n`, which is not proved here. The `q`-number
`[n]_q = 1 + q + ⋯ + q ^ (n - 1)` is written as the geometric sum `∑ i ∈ Finset.range n, q ^ i`,
so no statement divides by `q - 1`.

## Main results

* `Cslib.gaussBinom_succ_succ'`: the second `q`-Pascal rule
  `[n + 1 choose k + 1]_q = q ^ (n - k) * [n choose k]_q + [n choose k + 1]_q`.
* `Cslib.geom_sum_mul_gaussBinom`, `Cslib.geom_sum_succ_mul_gaussBinom`: the absorption identities
  `[n - k]_q [n choose k]_q = [k + 1]_q [n choose k + 1]_q` and
  `[n + 1]_q [n choose k]_q = [k + 1]_q [n + 1 choose k + 1]_q`.
* `Cslib.prod_one_add_mul_pow_eq_sum_gaussBinom`: the `q`-binomial theorem
  `∏_{i < n} (1 + x q ^ i) = ∑_{k ≤ n} q ^ C(k, 2) x ^ k [n choose k]_q`.

## Implementation notes

`Cslib.Algebra.LieAndSl2.qBinomCoeff n k d` is the coefficient of `q ^ d` in `[n choose k]_q`, used
there for unimodality of the coefficient sequence. The identities here are between values in an
arbitrary commutative semiring and never mention single coefficients, so they are proved from the
recursion on values.
-/

public section

namespace Cslib

open Finset

/-- `q`-numbers add: `[a + b]_q = [a]_q + q ^ a * [b]_q`. -/
theorem geom_sum_add {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    ∑ i ∈ range (a + b), q ^ i = ∑ i ∈ range a, q ^ i + q ^ a * ∑ i ∈ range b, q ^ i := by
  rw [sum_range_add, mul_sum]
  simp only [pow_add]

variable {R : Type*} [CommSemiring R]

/-- The Gaussian binomial coefficient `[n choose k]_q` evaluated at `q`, by the `q`-Pascal rule
`[n + 1 choose k + 1]_q = [n choose k]_q + q ^ (k + 1) * [n choose k + 1]_q`. -/
def gaussBinom (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussBinom q n k + q ^ (k + 1) * gaussBinom q n (k + 1)

variable (q : R)

@[simp]
theorem gaussBinom_zero_right (n : ℕ) : gaussBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp]
theorem gaussBinom_zero_succ (k : ℕ) : gaussBinom q 0 (k + 1) = 0 := by
  rw [gaussBinom]

/-- The first `q`-Pascal rule. -/
theorem gaussBinom_succ_succ (n k : ℕ) :
    gaussBinom q (n + 1) (k + 1) = gaussBinom q n k + q ^ (k + 1) * gaussBinom q n (k + 1) := by
  rw [gaussBinom]

theorem gaussBinom_eq_zero_of_lt {n k : ℕ} (h : n < k) : gaussBinom q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> [omega; rfl]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [gaussBinom_succ_succ, ih (by omega : n < k), ih (by omega : n < k + 1)]

/-- At `q = 1` the Gaussian binomial coefficient is the binomial coefficient. -/
theorem gaussBinom_one (n k : ℕ) : gaussBinom (1 : R) n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [gaussBinom_succ_succ, Nat.choose_succ_succ, ih]

/-- `[n choose 1]_q` is the `q`-number `[n]_q = 1 + q + ⋯ + q ^ (n - 1)`. -/
theorem gaussBinom_one_right (n : ℕ) : gaussBinom q n 1 = ∑ i ∈ range n, q ^ i := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gaussBinom_succ_succ, ih, geom_sum_succ, gaussBinom_zero_right]; ring

/-- The second `q`-Pascal rule. Both sides vanish when `n < k`. -/
theorem gaussBinom_succ_succ' (n k : ℕ) :
    gaussBinom q (n + 1) (k + 1) = q ^ (n - k) * gaussBinom q n k + gaussBinom q n (k + 1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [gaussBinom_succ_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [gaussBinom_succ_succ, gaussBinom_one_right, gaussBinom_zero_right, zero_add, pow_one,
        Nat.sub_zero, mul_one, add_comm (1 : R), ← geom_sum_succ, geom_sum_succ']
    | succ k =>
      rw [gaussBinom_succ_succ, Nat.add_sub_add_right]
      conv_lhs => rw [ih k, ih (k + 1)]
      rw [gaussBinom_succ_succ, gaussBinom_succ_succ]
      rcases Nat.lt_or_ge n (k + 1) with h | h
      · simp only [gaussBinom_eq_zero_of_lt q h]; ring
      · rw [mul_add (q ^ (k + 1 + 1)), ← mul_assoc, ← pow_add,
          show k + 1 + 1 + (n - (k + 1)) = n - k + (k + 1) by omega, pow_add]
        ring

private theorem geom_sum_eq_add_mul_sub {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ range b, q ^ i = ∑ i ∈ range a, q ^ i + q ^ a * ∑ i ∈ range (b - a), q ^ i := by
  rw [← geom_sum_add, Nat.add_sub_of_le h]

/-- Absorption: `[n - k]_q [n choose k]_q = [k + 1]_q [n choose k + 1]_q`. Both sides vanish when
`n ≤ k`. -/
theorem geom_sum_mul_gaussBinom (n k : ℕ) :
    (∑ i ∈ range (n - k), q ^ i) * gaussBinom q n k =
      (∑ i ∈ range (k + 1), q ^ i) * gaussBinom q n (k + 1) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp [gaussBinom_one_right]
    | succ k =>
      rcases Nat.lt_or_ge k n with h | h
      · rw [Nat.add_sub_add_right, gaussBinom_succ_succ, gaussBinom_succ_succ q n (k + 1),
          mul_add, ih k, mul_left_comm _ (q ^ (k + 1)), ← mul_assoc, ← add_mul,
          ← geom_sum_add, show k + 1 + (n - k) = n + 1 by omega,
          geom_sum_eq_add_mul_sub q (by omega : k + 2 ≤ n + 1), add_mul, mul_assoc,
          Nat.add_sub_add_right, ih (k + 1)]
        ring
      · simp [Nat.sub_eq_zero_of_le h, gaussBinom_eq_zero_of_lt q (show n + 1 < k + 2 by omega)]

/-- Absorption: `[n + 1]_q [n choose k]_q = [k + 1]_q [n + 1 choose k + 1]_q`. -/
theorem geom_sum_succ_mul_gaussBinom (n k : ℕ) :
    (∑ i ∈ range (n + 1), q ^ i) * gaussBinom q n k =
      (∑ i ∈ range (k + 1), q ^ i) * gaussBinom q (n + 1) (k + 1) := by
  rcases Nat.lt_or_ge n k with h | h
  · simp [gaussBinom_eq_zero_of_lt q h, gaussBinom_eq_zero_of_lt q (Nat.succ_lt_succ h)]
  · rw [geom_sum_eq_add_mul_sub q (by omega : k + 1 ≤ n + 1), add_mul, mul_assoc,
      Nat.add_sub_add_right, geom_sum_mul_gaussBinom, gaussBinom_succ_succ]
    ring

/-- The **`q`-binomial theorem**:
`∏_{i < n} (1 + x q ^ i) = ∑_{k ≤ n} q ^ C(k, 2) x ^ k [n choose k]_q`. -/
theorem prod_one_add_mul_pow_eq_sum_gaussBinom (x : R) (n : ℕ) :
    ∏ i ∈ range n, (1 + x * q ^ i) =
      ∑ k ∈ range (n + 1), q ^ k.choose 2 * x ^ k * gaussBinom q n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key := sum_range_succ' (fun k => q ^ k.choose 2 * x ^ k * gaussBinom q n k) (n + 1)
    rw [sum_range_succ, gaussBinom_eq_zero_of_lt q n.lt_succ_self, mul_zero, add_zero] at key
    rw [prod_range_succ, ih, mul_add, mul_one, sum_mul, key, sum_range_succ' _ (n + 1)]
    simp only [gaussBinom_succ_succ', mul_add, sum_add_distrib, Nat.choose_zero_succ, pow_zero,
      mul_one, gaussBinom_zero_right]
    rw [add_right_comm _ (1 : R), add_comm _ (∑ i ∈ range (n + 1), _)]
    congr 2
    refine sum_congr rfl fun k hk => ?_
    rw [← mul_assoc, mul_right_comm _ (x ^ (k + 1)), ← mul_assoc, ← pow_add,
      Nat.choose_succ_succ', Nat.choose_one_right, add_right_comm,
      Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hk)), add_comm, pow_add]
    ring

/-- For `0 ≤ q`, `[n choose k]_q` is positive when `k ≤ n`. -/
theorem gaussBinom_pos {K : Type*} [CommSemiring K] [PartialOrder K] [IsStrictOrderedRing K]
    {q : K} (hq : 0 ≤ q) {n k : ℕ} (h : k ≤ n) : 0 < gaussBinom q n k := by
  induction n generalizing k with
  | zero => simp [Nat.le_zero.mp h]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have := ih (Nat.le_of_succ_le_succ h)
      have : 0 ≤ gaussBinom q n (k + 1) := (Nat.lt_or_ge n (k + 1)).elim
        (fun h' => (gaussBinom_eq_zero_of_lt q h').ge) fun h' => (ih h').le
      rw [gaussBinom_succ_succ]
      positivity

end Cslib
