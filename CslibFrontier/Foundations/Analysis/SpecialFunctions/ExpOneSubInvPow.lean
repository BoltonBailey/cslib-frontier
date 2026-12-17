/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/Complex/Exponential.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Exponential bounds for `(1 - a⁻¹) ^ d`

If `d + 1 ≤ a` then `e⁻¹ ≤ (1 - a⁻¹) ^ d` (`Real.exp_neg_one_le_one_sub_inv_pow`). Each factor
satisfies `1 - a⁻¹ ≥ e^{-1 / (a - 1)}`, which is `1 + 1 / (a - 1) ≤ e^{1 / (a - 1)}` inverted, and
`d / (a - 1) ≤ 1`. The case `a = d + 1` is `(d / (d + 1)) ^ d ≥ e⁻¹`, the bound behind the
symmetric Lovász Local Lemma, and the case `a = q - Δ` bounds the probability that `Δ` heat-bath
updates all avoid a given color in [LevinPeres2017], proof of Lemma 14.16.

For `a = d > 0`, we sharpen Mathlib's `Real.one_sub_div_pow_le_exp_neg` by retaining
the gap of at least `1 / (2 e d)` below `e⁻¹`.

## Main results

* `Real.exp_neg_one_le_one_sub_inv_pow`: `e⁻¹ ≤ (1 - a⁻¹) ^ d` for `d + 1 ≤ a`.
* `Cslib.ForMathlib.Real.one_sub_one_div_pow_le_exp_neg_one_mul` gives the upper bound at `a = d`.

## References

* [LevinPeres2017], proof of Lemma 14.16.
-/

public section

namespace Real

/-- `e⁻¹ ≤ (1 - a⁻¹) ^ d` when `d + 1 ≤ a`. -/
theorem exp_neg_one_le_one_sub_inv_pow {a : ℝ} {d : ℕ} (ha : (d : ℝ) + 1 ≤ a) :
    exp (-1) ≤ (1 - a⁻¹) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, exp_le_one_iff]
    norm_num
  have ha0 : 0 < a - 1 := by cast_linarith
  have hpos : 0 < 1 - a⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    right
    linarith
  have heq : (1 - a⁻¹) * (1 / (a - 1) + 1) = 1 := by
    have : a - 1 ≠ 0 := ha0.ne'
    have : a ≠ 0 := by linarith
    field_simp
    ring
  have hd1 : (d : ℝ) * (1 / (a - 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one ha0]
    linarith
  real_log [add_one_le_exp (1 / (a - 1)), heq]

end Real

open Real in
/-- A finite-exponent refinement of `(1 - 1 / k) ^ k ≤ exp (-1)`. -/
theorem Cslib.ForMathlib.Real.one_sub_one_div_pow_le_exp_neg_one_mul {k : ℕ} (hk : 0 < k) :
    (1 - 1 / (k : ℝ)) ^ k ≤ exp (-1) * (1 - 1 / (2 * k)) := by
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
  · rw [← h]
    norm_num
    positivity
  have hk' : (1 : ℝ) < k := by exact_mod_cast h
  have hk0 : 0 < (k : ℝ) := by positivity
  have ht : 0 < 2 * (k : ℝ) - 1 := by linarith
  let x := 1 / (2 * (k : ℝ) - 1)
  have hx : x * (2 * k - 1) = 1 := div_mul_cancel₀ _ ht.ne'
  have hx0 : 0 < x := one_div_pos.mpr ht
  have hx' : 2 * x < 2 :=
    mul_lt_of_lt_one_right two_pos ((div_lt_one ht).mpr (by linarith))
  have hb : 0 ≤ 1 - 1 / (k : ℝ) := sub_nonneg.mpr ((div_le_one hk0).mpr hk'.le)
  have hbase : 1 - 1 / (k : ℝ) ≤ exp (-(2 * x)) := by
    rw [exp_neg, ← one_div (exp _), le_div_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (exp_le_two_add_div_two_sub (by positivity) hx') hb).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hx')]
    field_simp
    linarith only [hx]
  refine (pow_le_pow_left₀ hb hbase k).trans ?_
  rw [← exp_natCast_mul, show (k : ℝ) * -(2 * x) = -1 - x by linarith only [hx],
    exp_sub, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith))
  field_simp
  linarith only [hx]
