/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parameters for comparison simulation under a promise

At comparison depth `c`, the family of tests has size at most `4 ^ (384 * c)`.
The bounds below control the accumulated error, the probability of hitting
a rectangle, and the number of bits needed to select an assignment. They apply
to both pair and triple restrictions, which use different moment exponents.
-/

public section

namespace Cslib.Communication.Lifting

/-- A one-comparison estimate suffices for all depths. Here `j` is the number of
halvings per comparison, `α` is the exponent in the restriction estimate, and
`k = j * α` is the resulting decay rate in bits. -/
theorem long_history_budget {c j k : ℕ} {r a b t u α : ℝ} (hc : 1 ≤ c)
    (hr : r ≤ a ^ (j * c) * b ^ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : (j : ℝ) * α = k) (h : 4 * (a ^ j * b) * ((2 : ℝ) ^ k)⁻¹ ≤ (t ^ j * u) ^ 2) :
    4 * r * ((2 : ℝ) ^ (j * c))⁻¹ ^ α ≤ (t ^ (j * c) * u ^ c) ^ 2 := by
  have hp : ((2 : ℝ) ^ (j * c))⁻¹ ^ α = ((2 : ℝ) ^ k)⁻¹ ^ c := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      inv_pow, ← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_mul, mul_right_comm, hk]
  rw [pow_mul] at hr
  rw [hp, pow_mul]
  calc
    _ ≤ 4 ^ c * ((a ^ j) ^ c * b ^ c) * ((2 : ℝ) ^ k)⁻¹ ^ c :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans
          (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hc))
            (by positivity)))
        (by positivity)
    _ = (4 * (a ^ j * b) * ((2 : ℝ) ^ k)⁻¹) ^ c := by rw [mul_pow, mul_pow, mul_pow]
    _ ≤ ((t ^ j * u) ^ 2) ^ c := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by rw [← pow_mul, mul_comm 2 c, pow_mul, mul_pow]

/-- At depth `384 * c`, the sum of the second moments over all possible histories
is at most one quarter of the square of the surviving private fraction. -/
theorem seed_budget {c : ℕ} (hc : 1 ≤ c) {r : ℝ}
    (hr : r ≤ (9 / 4 : ℝ) ^ (384 * c) * 16 ^ c) :
    4 * r * ((2 : ℝ) ^ (384 * c))⁻¹ ^ (4 / 3 : ℝ) ≤
      ((31 / 32 : ℝ) ^ (384 * c) * (1 / 32 : ℝ) ^ c) ^ 2 := by
  refine long_history_budget (k := 512) hc hr (by norm_num) (by norm_num) (by norm_num) ?_
  -- Keep exponents small enough for exact rational normalization.
  rw [show (384 : ℕ) = 24 * 16 by decide, show (512 : ℕ) = 32 * 16 by decide,
    pow_mul, pow_mul, pow_mul]
  norm_num

/-- The long histories together use at most one quarter of the squared private fraction. -/
theorem triple_long_budget {c : ℕ} (hc : 1 ≤ c) {r : ℝ}
    (hr : r ≤ (33 / 16 : ℝ) ^ (336 * c) * 32 ^ c) :
    4 * r * ((2 : ℝ) ^ (336 * c))⁻¹ ^ (8 / 7 : ℝ) ≤
      ((127 / 128 : ℝ) ^ (336 * c) * (1 / 128 : ℝ) ^ c) ^ 2 := by
  refine long_history_budget (k := 384) hc hr (by norm_num) (by norm_num) (by norm_num) ?_
  rw [show (336 : ℕ) = 21 * 16 by decide, show (384 : ℕ) = 24 * 16 by decide,
    pow_mul, pow_mul, pow_mul]
  norm_num

private theorem test_count_le {c j m : ℕ} (hj : j ≤ 384 * c) (hm : m ≤ 4 ^ j) :
    (m : ℝ) ≤ 2 ^ (768 * c) := by
  have h : (m : ℝ) ≤ 4 ^ (384 * c) := by
    exact_mod_cast hm.trans (Nat.pow_le_pow_right (by decide) hj)
  rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Nat.mul_assoc] at h

private theorem private_fraction_sq {c j : ℕ} {t u : ℝ} (hj : j ≤ 384 * c)
    (ht : (2 : ℝ)⁻¹ ≤ t) (hu : ((2 : ℝ) ^ 7)⁻¹ ≤ u) :
    ((2 : ℝ) ^ (782 * c))⁻¹ ≤ (t ^ j * u ^ c) ^ 2 := by
  rw [show 782 * c = (384 * c + 7 * c) * 2 by omega, pow_mul, ← inv_pow, pow_add,
    mul_inv, ← inv_pow, pow_mul (2 : ℝ) 7 c, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hu c)
    (by positivity) (pow_nonneg (le_trans (by positivity) ht) _)
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj).trans
    (pow_le_pow_left₀ (by norm_num) ht _)

/-- For either restriction scheme, the total influence error fits in the square
of the private fraction. The `n`th root cancels the regularity threshold's exponent. -/
theorem influence_budget {c j m n : ℕ} {t u A : ℝ} (hc : 1 ≤ c)
    (hj : j ≤ 384 * c) (hm : m ≤ 4 ^ j) (hn : n ≠ 0) (hA : A ≤ 4096)
    (ht : (2 : ℝ)⁻¹ ≤ t) (hu : ((2 : ℝ) ^ 7)⁻¹ ≤ u) :
    4 * (2 : ℝ) ^ (3000 * c) * (m : ℝ) * A *
        (((2 : ℝ) ^ (7000 * c))⁻¹ ^ n) ^ (1 / (n : ℝ)) ≤ (t ^ j * u ^ c) ^ 2 := by
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hn]
  refine le_trans ?_ (private_fraction_sq hj ht hu)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hA (by positivity)) (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (test_count_le hj hm) (by positivity)) (by norm_num))
    (by positivity)) ?_
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (4096 : ℝ) = 2 ^ 12 by norm_num,
    ← pow_add, ← pow_add, ← pow_add, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- The influence threshold allows the fourth moment loss from revealing the probes. -/
theorem reveal_budget {c j : ℕ} {t u : ℝ} (hc : 1 ≤ c) (hj : j ≤ 384 * c)
    (ht : (2 : ℝ)⁻¹ ≤ t) (hu : ((2 : ℝ) ^ 7)⁻¹ ≤ u) :
    (2 : ℝ) ^ 256 * ((t ^ j * u ^ c) ^ 2 / (2 : ℝ) ^ (3000 * c)) ≤
      (t ^ j * u ^ c) ^ 4 * (((2 : ℝ) ^ c)⁻¹) ^ 4 := by
  let v := t ^ j * u ^ c
  calc
    _ = v ^ 2 * ((2 : ℝ) ^ 256 / 2 ^ (3000 * c)) := by
      rw [← mul_div_assoc, mul_comm _ (v ^ 2), mul_div_assoc]
    _ ≤ v ^ 2 * (((2 : ℝ) ^ (782 * c))⁻¹ * (((2 : ℝ) ^ c)⁻¹) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [inv_pow, ← mul_inv, ← pow_mul, ← pow_add, div_le_iff₀ (by positivity),
        inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ v ^ 2 * (v ^ 2 * (((2 : ℝ) ^ c)⁻¹) ^ 4) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (private_fraction_sq hj ht hu) (by positivity)) (sq_nonneg _)
    _ = _ := by rw [← mul_assoc, ← pow_add]

/-- Selecting a seed costs `7000 * n * c` bits for the inverse threshold,
plus at most `1000 * c` bits for the tests and the number of bits per coordinate. -/
theorem selector_budget {c d j m n w : ℕ} {A : ℝ} (hc : 1 ≤ c)
    (hj : j ≤ 384 * c) (hm : m ≤ 4 ^ j)
    (hd : (d : ℝ) * (((2 : ℝ) ^ (7000 * c))⁻¹) ^ n ≤ A * (m : ℝ))
    (hA : A ≤ 64) (hw : w ≤ 4) :
    Nat.clog 2 (d * w + 1) ≤ (7000 * n + 1000) * c := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  change d * w < 2 ^ ((7000 * n + 1000) * c)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) ?_
  have hd' := hd.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hd'
  have h : (d : ℝ) * 4 < 2 ^ ((7000 * n + 1000) * c) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hd' (by norm_num)) ?_
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (test_count_le hj hm) (by norm_num)) (by positivity))
      (by norm_num)) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (64 : ℝ) = 2 ^ 6 by norm_num,
      ← pow_add, ← pow_add, ← pow_add, Nat.mul_right_comm 7000 c, Nat.add_mul]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast h

end Cslib.Communication.Lifting
