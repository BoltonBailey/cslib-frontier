/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib `Data/Nat/Choose/Sum.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial bounds on partial binomial sums

`∑_{i ≤ d} n ^ i ≤ (n + 1) ^ d` (`Cslib.sum_range_pow_le_add_one_pow`), hence
`∑_{i ≤ d} (n choose i) ≤ (n + 1) ^ d` (`Cslib.sum_range_choose_le_add_one_pow`). The second bound
counts the subsets of at most `d` of `n` points, as in Sauer's lemma and in low-degree polynomial
dimension counts. `Cslib.sum_choose_le_exp_one_mul_div_pow` gives the sharper `(e n / d) ^ d`.
Weighting by `a ^ ℓ` bounds the volume of a Hamming ball of radius `r`:
`(∑_{j ≤ r} C(ℓ, j)) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ` (`Cslib.sum_range_choose_mul_pow_le`).
Below a third of `n`, the last term of the partial sum is at least half of it
(`Cslib.sum_range_choose_le_two_mul_choose`).

## Main results

* `Cslib.sum_range_pow_le_add_one_pow`: `∑_{i ≤ d} n ^ i ≤ (n + 1) ^ d`.
* `Cslib.sum_range_choose_le_add_one_pow`: `∑_{i ≤ d} (n choose i) ≤ (n + 1) ^ d`.
* `Cslib.sum_range_choose_le_two_mul_choose`: `∑_{i ≤ d} (n choose i) ≤ 2 (n choose d)` for
  `3 d ≤ n`.
* `Cslib.sum_range_choose_mul_pow_le`: `(∑_{j ≤ r} C(ℓ, j)) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ`.
* `Cslib.choose_mul_pow_le_peak`: `((b + 1) * k).choose j * b ^ ((b + 1) * k - j)` peaks at `j = k`.
* `Cslib.choose_mul_pow_le_add_one_pow`: `n.choose k * b ^ (n - k) ≤ (b + 1) ^ n`.
* `Cslib.add_one_pow_le_mul_choose_mul_pow`:
  `(b + 1) ^ ((b + 1) * k) ≤ ((b + 1) * k + 1) * (((b + 1) * k).choose k * b ^ (b * k))`.
-/

public section

open Finset

namespace Cslib

private theorem sum_range_mul_right (f : ℕ → ℕ) (n c : ℕ) :
    (∑ i ∈ range n, f i) * c = ∑ i ∈ range n, f i * c := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, Nat.add_mul, ih]

private theorem add_one_pow_eq_sum_choose (b : ℕ) :
    ∀ n, (b + 1) ^ n = ∑ j ∈ range (n + 1), n.choose j * b ^ (n - j)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, add_one_pow_eq_sum_choose b n, Nat.mul_add, Nat.mul_one, sum_range_mul_right,
      sum_range_succ' (fun j => (n + 1).choose j * b ^ (n + 1 - j)),
      sum_range_succ' (fun j => n.choose j * b ^ (n - j) * b), sum_range_succ, sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.one_mul, Nat.sub_zero, Nat.choose_self, Nat.sub_self,
      Nat.pow_zero, Nat.pow_succ, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ j ∈ range n, n.choose (j + 1) * b ^ (n - (j + 1)) * b +
        ∑ j ∈ range n, n.choose j * b ^ (n - j) =
        ∑ j ∈ range n, (n + 1).choose (j + 1) * b ^ (n - j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [Nat.mul_assoc, ← Nat.pow_succ, show (n - (j + 1)).succ = n - j by omega,
        ← Nat.add_mul, Nat.add_comm (n.choose (j + 1)), ← Nat.choose_succ_succ]
    omega

/-- `∑_{i ≤ d} n ^ i ≤ (n + 1) ^ d`. -/
theorem sum_range_pow_le_add_one_pow (n d : ℕ) :
    ∑ i ∈ range (d + 1), n ^ i ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, Nat.pow_succ (n + 1) d, Nat.mul_add, Nat.mul_one,
      Nat.add_comm _ ((n + 1) ^ d)]
    refine Nat.add_le_add ih ?_
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) d)

/-- `∑_{i ≤ d} (n choose i) ≤ (n + 1) ^ d`. -/
theorem sum_range_choose_le_add_one_pow (n d : ℕ) :
    ∑ i ∈ range (d + 1), n.choose i ≤ (n + 1) ^ d := by
  have hpow : ∀ k, n.choose k ≤ n ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
      rw [Nat.choose_succ_right_eq, Nat.pow_succ]
      exact (Nat.mul_le_mul ih (Nat.sub_le n k)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))
  exact (sum_le_sum fun i _ => hpow i).trans (sum_range_pow_le_add_one_pow n d)

/-- For `3 d ≤ n` the partial sum of binomial coefficients up to `d` is at most twice the last
one: each term is at least twice the one before it. -/
theorem sum_range_choose_le_two_mul_choose {n d : ℕ} (h : 3 * d ≤ n) :
    ∑ i ∈ range (d + 1), n.choose i ≤ 2 * n.choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 2 * n.choose d ≤ n.choose (d + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
      rw [Nat.choose_succ_right_eq, Nat.mul_comm 2, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ]
    have := ih (by omega)
    omega

/-- A binomial estimate for the volume of a Hamming ball:
`(∑_{j ≤ r} C(ℓ, j)) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ` for `1 ≤ a`, obtained from the
binomial expansion of `(1 + a) ^ ℓ`. -/
theorem sum_range_choose_mul_pow_le (a ℓ r : ℕ) (ha : 1 ≤ a := by omega) :
    (∑ j ∈ range (r + 1), ℓ.choose j) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ := by
  have htrim : ∑ j ∈ range (r + 1), ℓ.choose j = ∑ j ∈ range (min r ℓ + 1), ℓ.choose j :=
    (sum_subset (range_subset_range.2 (by omega)) fun j hj hnot =>
      Nat.choose_eq_zero_of_lt (by rw [mem_range] at hj hnot; omega)).symm
  rw [htrim, add_one_pow_eq_sum_choose, sum_range_mul_right, Nat.mul_comm (a ^ r),
    sum_range_mul_right]
  refine (sum_le_sum fun j hj => ?_).trans
    (sum_le_sum_of_subset (range_subset_range.2 (by omega)))
  have hj' := mem_range.mp hj
  rw [show a ^ ℓ = a ^ j * a ^ (ℓ - j) by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]]
  calc ℓ.choose j * (a ^ j * a ^ (ℓ - j))
      ≤ ℓ.choose j * (a ^ r * a ^ (ℓ - j)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ha (by omega)))
    _ = ℓ.choose j * a ^ (ℓ - j) * a ^ r := by ac_rfl

private theorem choose_mul_pow_step (b n j : ℕ) (hj : j < n) :
    b * (j + 1) * (n.choose (j + 1) * b ^ (n - (j + 1))) =
      (n - j) * (n.choose j * b ^ (n - j)) := by
  have hpow : b * b ^ (n - (j + 1)) = b ^ (n - j) := by
    rw [← Nat.pow_succ', show (n - (j + 1)).succ = n - j by omega]
  calc b * (j + 1) * (n.choose (j + 1) * b ^ (n - (j + 1)))
      = n.choose (j + 1) * (j + 1) * (b * b ^ (n - (j + 1))) := by ac_rfl
    _ = (n - j) * (n.choose j * b ^ (n - j)) := by
        rw [Nat.choose_succ_right_eq, hpow]
        ac_rfl

/-- The weighted binomial term `((b + 1) * k).choose j * b ^ ((b + 1) * k - j)` achieves its
maximum at `j = k`. -/
theorem choose_mul_pow_le_peak (b k j : ℕ) :
    ((b + 1) * k).choose j * b ^ ((b + 1) * k - j) ≤ ((b + 1) * k).choose k * b ^ (b * k) := by
  rw [show b * k = (b + 1) * k - k by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [Nat.zero_pow (show 0 < k - j by omega)]
    · exact le_rfl
    · simp [Nat.choose_eq_zero_of_lt hgt]
  rcases lt_or_ge ((b + 1) * k) j with hgt | hj
  · simp [Nat.choose_eq_zero_of_lt hgt]
  let f (i : ℕ) := ((b + 1) * k).choose i * b ^ ((b + 1) * k - i)
  have hstep_le (i : ℕ) (hi : i < (b + 1) * k) :
      (b * (i + 1) ≤ (b + 1) * k - i → f i ≤ f (i + 1)) ∧
      ((b + 1) * k - i ≤ b * (i + 1) → f (i + 1) ≤ f i) := by
    have hs := choose_mul_pow_step b ((b + 1) * k) i hi
    have hpos := Nat.mul_pos hb (Nat.succ_pos i)
    exact ⟨fun h => Nat.le_of_mul_le_mul_left (hs ▸ Nat.mul_le_mul_right _ h) hpos,
      fun h => Nat.le_of_mul_le_mul_left (hs.symm ▸ Nat.mul_le_mul_right _ h) hpos⟩
  rcases le_total j k with hjk | hkj
  · refine Nat.decreasingInduction' (motive := fun i => f i ≤ f k) (fun i hi _ ih => ?_) hjk le_rfl
    have hik : i < (b + 1) * k := Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left k (Nat.succ_pos b))
    refine ((hstep_le i hik).1 (Nat.le_sub_of_add_le ?_)).trans ih
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left b hi) (Nat.le_of_lt hi)
  · induction hkj with
    | refl => exact le_rfl
    | @step i hki ih =>
      refine ((hstep_le i (by omega)).2 (Nat.sub_le_of_le_add ?_)).trans (ih (by omega))
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left b (Nat.le_succ_of_le hki)) hki

/-- Every weighted binomial term `n.choose k * b ^ (n - k)` is bounded by `(b + 1) ^ n`. -/
theorem choose_mul_pow_le_add_one_pow (b n k : ℕ) :
    n.choose k * b ^ (n - k) ≤ (b + 1) ^ n := by
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.choose_eq_zero_of_lt hlt]
  · rw [add_one_pow_eq_sum_choose]
    exact single_le_sum (f := fun j => n.choose j * b ^ (n - j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hle))

/-- Lower bound on the binomial peak: `(b + 1) ^ ((b + 1) * k)` is at most
`((b + 1) * k + 1)` times its maximum summand `((b + 1) * k).choose k * b ^ (b * k)`. -/
theorem add_one_pow_le_mul_choose_mul_pow (b k : ℕ) :
    (b + 1) ^ ((b + 1) * k) ≤ ((b + 1) * k + 1) * (((b + 1) * k).choose k * b ^ (b * k)) := by
  rw [add_one_pow_eq_sum_choose]
  exact (sum_le_sum fun j _ => choose_mul_pow_le_peak b k j).trans_eq (by simp)

end Cslib
