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
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

/-- `∑_{i ≤ d} n ^ i ≤ (n + 1) ^ d`. -/
theorem sum_range_pow_le_add_one_pow (n d : ℕ) :
    ∑ i ∈ range (d + 1), n ^ i ≤ (n + 1) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ (n + 1) d]
    have h : n ^ (d + 1) ≤ (n + 1) ^ d * n := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (Nat.le_succ n) d)
    linarith [mul_add ((n + 1) ^ d) n 1]

/-- `∑_{i ≤ d} (n choose i) ≤ (n + 1) ^ d`. -/
theorem sum_range_choose_le_add_one_pow (n d : ℕ) :
    ∑ i ∈ range (d + 1), n.choose i ≤ (n + 1) ^ d :=
  (sum_le_sum fun i _ => Nat.choose_le_pow n i).trans (sum_range_pow_le_add_one_pow n d)

/-- For `3 d ≤ n` the partial sum of binomial coefficients up to `d` is at most twice the last
one: each term is at least twice the one before it. -/
theorem sum_range_choose_le_two_mul_choose {n d : ℕ} (h : 3 * d ≤ n) :
    ∑ i ∈ range (d + 1), n.choose i ≤ 2 * n.choose d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : 2 * n.choose d ≤ n.choose (d + 1) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos d)
      rw [Nat.choose_succ_right_eq]
      calc 2 * n.choose d * (d + 1) = n.choose d * (2 * (d + 1)) := by ring
        _ ≤ n.choose d * (n - d) := Nat.mul_le_mul_left _ (by omega)
    rw [sum_range_succ]
    have := ih (by omega)
    omega

/-- A binomial estimate for the volume of a Hamming ball:
`(∑_{j ≤ r} C(ℓ, j)) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ` for `1 ≤ a`, obtained from the
binomial expansion of `(1 + a) ^ ℓ`. -/
theorem sum_range_choose_mul_pow_le (a ℓ r : ℕ) (ha : 1 ≤ a := by omega) :
    (∑ j ∈ range (r + 1), ℓ.choose j) * a ^ ℓ ≤ a ^ r * (a + 1) ^ ℓ := by
  have hterm : ∀ j ∈ range (r + 1),
      ℓ.choose j * a ^ ℓ ≤ a ^ r * (1 ^ j * a ^ (ℓ - j) * ℓ.choose j) := by
    intro j hj
    rcases lt_or_ge ℓ j with hℓj | hjℓ
    · rw [Nat.choose_eq_zero_of_lt hℓj, zero_mul]
      exact Nat.zero_le _
    have hjr := Nat.lt_succ_iff.1 (mem_range.1 hj)
    calc ℓ.choose j * a ^ ℓ = ℓ.choose j * (a ^ j * a ^ (ℓ - j)) := by
          rw [← pow_add, Nat.add_sub_cancel' hjℓ]
      _ ≤ ℓ.choose j * (a ^ r * a ^ (ℓ - j)) := by gcongr
      _ = a ^ r * (1 ^ j * a ^ (ℓ - j) * ℓ.choose j) := by ring
  have htail : ∑ j ∈ range (r + 1), 1 ^ j * a ^ (ℓ - j) * ℓ.choose j ≤ (a + 1) ^ ℓ := by
    calc ∑ j ∈ range (r + 1), 1 ^ j * a ^ (ℓ - j) * ℓ.choose j
        ≤ ∑ j ∈ range (ℓ + 1 + (r + 1)), 1 ^ j * a ^ (ℓ - j) * ℓ.choose j :=
          sum_le_sum_of_subset (range_subset_range.2 (by omega))
      _ = (a + 1) ^ ℓ := by
          have h0 : ∑ j ∈ range (r + 1), 1 ^ (ℓ + 1 + j) * a ^ (ℓ - (ℓ + 1 + j)) *
              ℓ.choose (ℓ + 1 + j) = 0 :=
            sum_eq_zero fun j _ => by rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
          rw [sum_range_add, h0, add_zero, show a + 1 = 1 + a by omega, add_pow]
          simp only [Nat.cast_id]
  calc (∑ j ∈ range (r + 1), ℓ.choose j) * a ^ ℓ
      = ∑ j ∈ range (r + 1), ℓ.choose j * a ^ ℓ := sum_mul _ _ _
    _ ≤ ∑ j ∈ range (r + 1), a ^ r * (1 ^ j * a ^ (ℓ - j) * ℓ.choose j) := sum_le_sum hterm
    _ = a ^ r * ∑ j ∈ range (r + 1), 1 ^ j * a ^ (ℓ - j) * ℓ.choose j := (mul_sum _ _ _).symm
    _ ≤ a ^ r * (a + 1) ^ ℓ := Nat.mul_le_mul_left _ htail

private theorem add_one_pow_eq_sum_choose (b n : ℕ) :
    (b + 1) ^ n = ∑ j ∈ range (n + 1), n.choose j * b ^ (n - j) := by
  rw [add_comm b 1, add_pow]
  refine sum_congr rfl fun j _ => ?_
  simp only [one_pow, one_mul, Nat.cast_id]
  ring

private theorem choose_mul_pow_step (b n j : ℕ) (hj : j < n) :
    b * (j + 1) * (n.choose (j + 1) * b ^ (n - (j + 1))) =
      (n - j) * (n.choose j * b ^ (n - j)) := by
  have hch := Nat.choose_succ_right_eq n j
  have hpow : b * b ^ (n - (j + 1)) = b ^ (n - j) := by
    rw [← pow_succ', show n - (j + 1) + 1 = n - j by omega]
  calc b * (j + 1) * (n.choose (j + 1) * b ^ (n - (j + 1)))
      = (n.choose (j + 1) * (j + 1)) * (b * b ^ (n - (j + 1))) := by ring
    _ = (n.choose j * (n - j)) * b ^ (n - j) := by rw [hch, hpow]
    _ = (n - j) * (n.choose j * b ^ (n - j)) := by ring

/-- The weighted binomial term `((b + 1) * k).choose j * b ^ ((b + 1) * k - j)` achieves its
maximum at `j = k`. -/
theorem choose_mul_pow_le_peak (b k j : ℕ) :
    ((b + 1) * k).choose j * b ^ ((b + 1) * k - j) ≤ ((b + 1) * k).choose k * b ^ (b * k) := by
  have hsub : (b + 1) * k - k = b * k := by rw [add_mul, one_mul, Nat.add_sub_cancel]
  rw [← hsub]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rcases lt_trichotomy j k with hlt | rfl | hgt
    · simp [Nat.zero_pow (show 0 < k - j by omega)]
    · exact le_rfl
    · simp [Nat.choose_eq_zero_of_lt hgt]
  rcases lt_or_ge ((b + 1) * k) j with hgt | hj
  · simp [Nat.choose_eq_zero_of_lt hgt]
  let f (i : ℕ) := ((b + 1) * k).choose i * b ^ ((b + 1) * k - i)
  change f j ≤ f k
  have hinc : ∀ i < k, f i ≤ f (i + 1) := fun i hi => by
    have hstep := choose_mul_pow_step b ((b + 1) * k) i (by nlinarith)
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hb (Nat.succ_pos i))
    dsimp only [f]
    rw [hstep]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le (by nlinarith))
  have hdec : ∀ i, k ≤ i → i < (b + 1) * k → f (i + 1) ≤ f i := fun i hki hi => by
    have hstep := choose_mul_pow_step b ((b + 1) * k) i hi
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hb (Nat.succ_pos i))
    dsimp only [f]
    rw [hstep]
    exact Nat.mul_le_mul_right _ (Nat.sub_le_of_le_add (by nlinarith))
  rcases le_total j k with hjk | hkj
  · have hgo : ∀ i, j ≤ i → i ≤ k → f j ≤ f i := fun i hji hik => by
      induction hji with
      | refl => exact le_rfl
      | @step i _ ih => exact (ih (by omega)).trans (hinc i (by omega))
    exact hgo k hjk le_rfl
  · induction hkj with
    | refl => exact le_rfl
    | @step i hki ih => exact (hdec i hki (by omega)).trans (ih (by omega))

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
  calc ∑ j ∈ range ((b + 1) * k + 1), ((b + 1) * k).choose j * b ^ ((b + 1) * k - j)
      ≤ ∑ _j ∈ range ((b + 1) * k + 1), ((b + 1) * k).choose k * b ^ (b * k) :=
        sum_le_sum fun j _ => choose_mul_pow_le_peak b k j
    _ = ((b + 1) * k + 1) * (((b + 1) * k).choose k * b ^ (b * k)) := by simp

end Cslib
