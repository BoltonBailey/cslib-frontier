/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate (Mathlib, beside Mathlib/RingTheory/PowerSeries/Basic.lean)

public import CslibFrontier.Init
public import Mathlib.RingTheory.PowerSeries.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coefficients of `(1 + X)^r / (1 + y X)^(r + 1)`, and their orthogonality

Over a commutative ring `R` with an element `y`, `Cslib.ForMathlib.PowerSeries.meixnerB y r n` and
`Cslib.ForMathlib.PowerSeries.meixnerC y r n` are defined by recursion in `r` and `n`. They are the
coefficients of
`Xⁿ` in `(1 + X)^r / (1 + y X)^(r + 1)` and in `(1 + y X)^r / (1 + X)^(r + 1)`
(`Cslib.ForMathlib.PowerSeries.mk_meixnerB_mul_pow`,
`Cslib.ForMathlib.PowerSeries.mk_meixnerC_mul_pow`); for `y = q⁻¹` they are
Meixner polynomials up to normalization. If `y` is a unit, the two families are related by
reciprocity (`Cslib.ForMathlib.PowerSeries.pow_mul_meixnerB_of_mul_eq_one`), and the first family is
orthogonal
modulo `y^N` for the weights `(1 - y) y^r`, `r < N`
(`Cslib.ForMathlib.PowerSeries.pow_dvd_meixnerB_orthogonality`).

## Main definitions

* `Cslib.ForMathlib.PowerSeries.meixnerB`, `Cslib.ForMathlib.PowerSeries.meixnerC`.

## Main results

* `Cslib.ForMathlib.PowerSeries.mk_meixnerB_mul_pow`,
  `Cslib.ForMathlib.PowerSeries.mk_meixnerC_mul_pow`: the generating functions.
* `Cslib.ForMathlib.PowerSeries.pow_mul_meixnerB_of_mul_eq_one`,
  `Cslib.ForMathlib.PowerSeries.pow_mul_meixnerC_of_mul_eq_one`:
  reciprocity.
* `Cslib.ForMathlib.PowerSeries.pow_dvd_meixnerB_orthogonality`: orthogonality modulo `y^N`.
* `Cslib.ForMathlib.PowerSeries.map_meixnerB`, `Cslib.ForMathlib.PowerSeries.map_meixnerC`: ring
  homomorphisms commute with both.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  the proof of Proposition B.2 of the paper; modules `Nc.Cross.Meix` and `Paper.Identity`
  (`meixner_B`, `meixner_C`, `meixner_reciprocal`, `eq_orth`)
-/

public section

namespace Cslib.ForMathlib.PowerSeries

open Finset _root_.PowerSeries

variable {R : Type*} [CommRing R]

/-- `[tⁿ] (1+t)^r/(1+yt)^(r+1)`. -/
def meixnerB (y : R) : ℕ → ℕ → R
  | 0, n => (-y) ^ n
  | _ + 1, 0 => 1
  | r + 1, n + 1 => meixnerB y r (n + 1) + meixnerB y r n - y * meixnerB y (r + 1) n
termination_by r n => (r, n)

/-- `[tⁿ] (1+yt)^r/(1+t)^(r+1)`. -/
def meixnerC (y : R) : ℕ → ℕ → R
  | 0, n => (-1) ^ n
  | _ + 1, 0 => 1
  | r + 1, n + 1 => meixnerC y r (n + 1) + y * meixnerC y r n - meixnerC y (r + 1) n
termination_by r n => (r, n)

@[simp] theorem meixnerB_zero (y : R) (n : ℕ) : meixnerB y 0 n = (-y) ^ n := by rw [meixnerB]

@[simp] theorem meixnerB_zero_right (y : R) (r : ℕ) : meixnerB y r 0 = 1 := by
  cases r <;> simp [meixnerB]

theorem meixnerB_succ (y : R) (r n : ℕ) :
    meixnerB y (r + 1) (n + 1) = meixnerB y r (n + 1) + meixnerB y r n - y *
        meixnerB y (r + 1) n := by rw [meixnerB]

@[simp] theorem meixnerC_zero (y : R) (n : ℕ) : meixnerC y 0 n = (-1) ^ n := by rw [meixnerC]

@[simp] theorem meixnerC_zero_right (y : R) (r : ℕ) : meixnerC y r 0 = 1 := by
  cases r <;> simp [meixnerC]

theorem meixnerC_succ (y : R) (r n : ℕ) :
    meixnerC y (r + 1) (n + 1) = meixnerC y r (n + 1) + y * meixnerC y r n -
        meixnerC y (r + 1) n := by rw [meixnerC]

theorem map_meixnerB {S : Type*} [CommRing S] (f : R →+* S) (y : R) (r n : ℕ) :
    f (meixnerB y r n) = meixnerB (f y) r n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => induction n with
    | zero => simp
    | succ n ih' => simp [meixnerB_succ, ih, ih']

theorem map_meixnerC {S : Type*} [CommRing S] (f : R →+* S) (y : R) (r n : ℕ) :
    f (meixnerC y r n) = meixnerC (f y) r n := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => induction n with
    | zero => simp
    | succ n ih' => simp [meixnerC_succ, ih, ih']

/-- The coefficients of a power series times 1 + at. -/
private theorem coeff_mk_mul_one_add_zero (f : ℕ → R) (a : R) :
    coeff 0 (mk f * (1 + C a * X)) = f 0 := by
  simp [mul_add, ← mul_assoc]

private theorem coeff_mk_mul_one_add_succ (f : ℕ → R) (a : R) (n : ℕ) :
    coeff (n + 1) (mk f * (1 + C a * X)) = f (n + 1) + f n * a := by
  simp [mul_add, ← mul_assoc, coeff_succ_mul_X]

private lemma mk_mul_one_add_pow (f : ℕ → ℕ → R) (a b : R) (hz0 : f 0 0 = 1)
    (hzs : ∀ n, f 0 (n + 1) + f 0 n * a = 0) (hr0 : ∀ r, f (r + 1) 0 = f r 0)
    (hrs : ∀ r n, f (r + 1) (n + 1) + f (r + 1) n * a = f r (n + 1) + f r n * b) (r : ℕ) :
    mk (f r) * (1 + C a * X) ^ (r + 1) = (1 + C b * X) ^ r := by
  induction r with
  | zero =>
    rw [zero_add, pow_one, pow_zero]
    ext (_ | n)
    · simp [coeff_mk_mul_one_add_zero, hz0]
    · simp [coeff_mk_mul_one_add_succ, hzs]
  | succ r ih =>
    have step : mk (f (r + 1)) * (1 + C a * X) = mk (f r) * (1 + C b * X) := by
      ext (_ | n)
      · simp [coeff_mk_mul_one_add_zero, hr0]
      · simp [coeff_mk_mul_one_add_succ, hrs]
    rw [pow_succ' _ (r + 1), ← mul_assoc, step, mul_right_comm, ih, pow_succ]

/-- `meixnerB y r` is the sequence of coefficients of `(1 + X)^r / (1 + y X)^(r + 1)`. -/
theorem mk_meixnerB_mul_pow (y : R) (r : ℕ) :
    mk (meixnerB y r) * (1 + C y * X) ^ (r + 1) = (1 + X) ^ r := by
  simpa using mk_mul_one_add_pow (meixnerB y) y 1 (by simp)
    (fun n => by simp; ring)
    (by simp)
    (fun r n => by rw [meixnerB_succ]; ring) r

/-- `meixnerC y r` is the sequence of coefficients of `(1 + y X)^r / (1 + X)^(r + 1)`. -/
theorem mk_meixnerC_mul_pow (y : R) (r : ℕ) :
    mk (meixnerC y r) * (1 + X) ^ (r + 1) = (1 + C y * X) ^ r := by
  simpa using mk_mul_one_add_pow (meixnerC y) 1 y (by simp)
    (fun n => by simp; ring)
    (by simp)
    (fun r n => by rw [meixnerC_succ]; ring) r

/-- Reciprocity: `yⁿ · meixnerB (1/y) r n = meixnerC y r n`, for an inverse `z` of `y`. -/
theorem pow_mul_meixnerB_of_mul_eq_one {y z : R} (h : y * z = 1) (r n : ℕ) : y ^ n *
    meixnerB z r n = meixnerC y r n := by
  induction r generalizing n with
  | zero => rw [meixnerB_zero, meixnerC_zero, ← mul_pow, mul_neg, h]
  | succ r ih => induction n with
    | zero => simp
    | succ n ih' =>
      rw [meixnerB_succ, meixnerC_succ, ← ih, ← ih, ← ih']
      linear_combination (-(y ^ n * meixnerB z (r + 1) n)) * h

/-- Reciprocity read backwards: `yⁿ · meixnerC (1/y) r n = meixnerB y r n`. -/
theorem pow_mul_meixnerC_of_mul_eq_one {y z : R} (h : y * z = 1) (r n : ℕ) : y ^ n *
    meixnerC z r n = meixnerB y r n := by
  rw [← pow_mul_meixnerB_of_mul_eq_one (show z * y = 1 by rw [mul_comm, h]),
    ← mul_assoc, ← mul_pow, h, one_pow, one_mul]

/-- A telescoping sum. -/
private theorem sum_range_pow_mul_sub (y : R) (u v : ℕ → R) (N : ℕ) (h : ∀ r, v (r + 1) = u r) :
    ∑ r ∈ Finset.range N, y ^ r * (v r - y * u r) = v 0 - y ^ N * v N := by
  calc
    _ = ∑ r ∈ Finset.range N, (y ^ r * v r - y ^ (r + 1) * v (r + 1)) :=
      Finset.sum_congr rfl fun r _ => by rw [h, pow_succ, mul_sub, mul_assoc]
    _ = _ := by rw [Finset.sum_range_sub', pow_zero, one_mul]

/-- The first family against `1`: `(1 - y) ∑_{r<N} y^r B(r, k + 1) ≡ 0` modulo `y^N`. -/
private theorem pow_dvd_sum_meixnerB_succ (y : R) (N k : ℕ) :
    y ^ N ∣ (1 - y) * ∑ r ∈ Finset.range N, y ^ r * meixnerB y r (k + 1) := by
  have := sum_range_pow_mul_sub y (fun r => meixnerB y r (k + 1) + meixnerB y r k)
      (fun r => meixnerB y r (k + 1) + y * meixnerB y r k) N
    (fun r => by rw [meixnerB_succ]; ring)
  refine ⟨-(meixnerB y N (k + 1) + y * meixnerB y N k), ?_⟩
  have h0 : (-y) ^ (k + 1) + y * (-y) ^ k - y ^ N * (meixnerB y N (k + 1) + y * meixnerB y N k) =
      y ^ N * -(meixnerB y N (k + 1) + y * meixnerB y N k) := by ring
  simp only [meixnerB_zero, h0] at this
  sum_ring [← this]

/-- Orthogonality modulo `y^N`: `(1 - y) ∑_{r<N} y^r B(r, i) B(r, j) ≡ [i = j] y^i`, where
`B = meixnerB y`, for any element `y` of any commutative ring (the display (B.1) (eq:orth) in the
proof of Proposition B.2 of [AnthropicVPVNP2026], where `y` is the variable of `ℤ[y]`). -/
theorem pow_dvd_meixnerB_orthogonality (y : R) (N i j : ℕ) :
    y ^ N ∣ (1 - y) * ∑ r ∈ Finset.range N, y ^ r * (meixnerB y r i * meixnerB y r j)
      - (if i = j then y ^ i else 0) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero =>
      have := sum_range_pow_mul_sub y (fun _ => (1 : R)) (fun _ => 1) N (fun _ => rfl)
      simp only [mul_one, ← Finset.sum_mul] at this
      refine ⟨-1, ?_⟩
      simp only [meixnerB_zero_right, mul_one, ite_true, pow_zero]
      linear_combination this
    | succ j =>
      simpa [(Nat.succ_ne_zero j).symm] using pow_dvd_sum_meixnerB_succ y N j
  | succ i ih =>
    cases j with
    | zero =>
      simpa [Nat.succ_ne_zero i] using pow_dvd_sum_meixnerB_succ y N i
    | succ j =>
      have := sum_range_pow_mul_sub y
        (fun r => (meixnerB y r (i + 1) + meixnerB y r i) * (meixnerB y r (j + 1) + meixnerB y r j))
        (fun r => (meixnerB y r (i + 1) + y * meixnerB y r i) *
            (meixnerB y r (j + 1) + y * meixnerB y r j)) N
        (fun r => by rw [meixnerB_succ, meixnerB_succ]; ring)
      obtain ⟨w, hw⟩ := ih j
      refine ⟨y * w - (meixnerB y N (i + 1) + y * meixnerB y N i) *
          (meixnerB y N (j + 1) + y * meixnerB y N j), ?_⟩
      have e : ∑ r ∈ Finset.range N, y ^ r * ((meixnerB y r (i + 1) + y * meixnerB y r i) *
            (meixnerB y r (j + 1) + y * meixnerB y r j)
            - y * ((meixnerB y r (i + 1) + meixnerB y r i) *
                (meixnerB y r (j + 1) + meixnerB y r j))) =
          (1 - y) * ∑ r ∈ Finset.range N, y ^ r * (meixnerB y r (i + 1) * meixnerB y r (j + 1))
          - y * ((1 - y) * ∑ r ∈ Finset.range N, y ^ r * (meixnerB y r i * meixnerB y r j)) := by
        sum_ring
      have z0 : meixnerB y 0 (i + 1) + y * meixnerB y 0 i = 0 := by simp only [meixnerB_zero]; ring
      have z1 : (if i + 1 = j + 1 then y ^ (i + 1) else 0) = y * if i = j then y ^ i else 0 := by
        by_cases hmn : i = j <;> simp [hmn, pow_succ, mul_comm]
      rw [e, z0, zero_mul, zero_sub] at this
      rw [z1]
      linear_combination this + y * hw

end Cslib.ForMathlib.PowerSeries
