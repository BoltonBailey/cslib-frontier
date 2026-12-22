/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The laser exponent of `W^{⊗ 4}` and its value at `ω' = 9 / 4`

The bound of [Singh][Singh2026WRate], Theorem 5.2, is `r(W) ≥ λ(ω') / (4 ω')` with
`λ(ω') = H(P) + 6 b v₀₁₃ + 3 c v₀₂₂ + 3 d v₁₁₂`, maximized over `a, b, c, d ≥ 0` with
`3 a + 6 b + 3 c + 3 d = 1`, where `P = (2a + 2b + c, 2b + 2d, 2c + d, 2b, a)`, `τ = ω' / 3`,
`v₀₁₃ = τ log₂ 4`, `v₀₂₂ = τ log₂ 6` and `v₁₁₂ = 2/3 + τ + (1/3) log₂ (2^{3τ} + 2)`. The
function `Cslib.Circuits.Arithmetic.MatrixMultiplication.wLaserExponent ρ a b c d` is the
expression inside the maximum, with `ρ = ω' = 3 τ`.

At `ρ = 9 / 4` and the rational point `(b, c, d) = (0.0506, 0.0852, 0.1386)`,
`a = (1 - 6b - 3c - 3d) / 3 = 1 / 120`, it is at least `9 · 0.426125`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.nine_mul_le_wLaserExponent`), which the paper
obtains with 40-digit interval arithmetic (`certify.py`). Here the bound is kernel-checked with
rational arithmetic only: `log 2` and `log 3` from Mathlib's ten-digit enclosures
(`Real.log_two_gt_d9`, `Real.log_two_lt_d9`, `Real.log_three_near_10`); each other logarithm by
writing its argument as `2^{-k} (1 - x)` with `|x| < 1/4` and bounding `log (1 - x)` by fourteen
terms of its Taylor series with the remainder of `Real.abs_log_sub_add_sum_range_le`; and
`2^{9/4} ≥ 4 · 1.189207` since `1.189207 ^ 4 ≤ 2`. There are no floating-point steps and no
`native_decide`.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.wLaserExponent`: `λ` at a given point.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.nine_mul_le_wLaserExponent`:
  `9 · 0.426125 ≤ λ(9/4)` at the point above.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Theorem 5.2
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Finset

/-- **The laser exponent of `W^{⊗ 4}`** at `ρ = 3 τ` and the weights `a, b, c, d` of the block
types `(0,0,4)`, `(0,1,3)`, `(0,2,2)`, `(1,1,2)` ([Singh][Singh2026WRate], Theorem 5.2):
`H(P) + 6 b τ log₂ 4 + 3 c τ log₂ 6 + 3 d (2/3 + τ + (1/3) log₂ (2^{3τ} + 2))`, with the entropy
`H(P) = ∑ -P_i log₂ P_i` of `P = (2a + 2b + c, 2b + 2d, 2c + d, 2b, a)`. -/
@[expose] noncomputable def wLaserExponent (ρ a b c d : ℝ) : ℝ :=
  (Real.negMulLog (2 * a + 2 * b + c) + Real.negMulLog (2 * b + 2 * d) +
      Real.negMulLog (2 * c + d) + Real.negMulLog (2 * b) + Real.negMulLog a) / Real.log 2 +
    6 * b * (ρ / 3 * Real.logb 2 4) + 3 * c * (ρ / 3 * Real.logb 2 6) +
    3 * d * (2 / 3 + ρ / 3 + Real.logb 2 (2 ^ ρ + 2) / 3)

/-- Upper bound for `log p` with `p 2^k = 1 - x`, from `n` terms of the series of
`log (1 - x)`. -/
private theorem log_le_of_series {p x : ℝ} (k : ℕ) (hp : 0 < p) (hx : p * 2 ^ k = 1 - x)
    (hxa : |x| < 1) (n : ℕ) :
    Real.log p ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) -
      k * Real.log 2 := by
  have h := Real.abs_log_sub_add_sum_range_le hxa n
  rw [← hx, Real.log_mul hp.ne' (by positivity), Real.log_pow] at h
  linarith [(abs_le.mp h).2]

/-- Lower bound for `log p` with `p 2^{-k} = 1 - x`, from `n` terms of the series of
`log (1 - x)`. -/
private theorem le_log_of_series {p x : ℝ} (k : ℕ) (hp : 0 < p) (hx : p / 2 ^ k = 1 - x)
    (hxa : |x| < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) + k * Real.log 2 ≤
      Real.log p := by
  have h := Real.abs_log_sub_add_sum_range_le hxa n
  rw [← hx, Real.log_div hp.ne' (by positivity), Real.log_pow] at h
  linarith [(abs_le.mp h).1]

/-- `4 · 1.189207 ≤ 2 ^ (9/4)`, since `1.189207 ^ 4 ≤ 2`. -/
private theorem le_two_rpow_nine_quarters :
    4 * (1189207 / 1000000 : ℝ) ≤ (2 : ℝ) ^ (9 / 4 : ℝ) := by
  have h : (2 : ℝ) ^ (9 / 4 : ℝ) = 4 * (2 : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) := by
    rw [show (9 / 4 : ℝ) = 2 + ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_add two_pos]
    norm_num
  rw [h]
  have hr : (1189207 / 1000000 : ℝ) = ((1189207 / 1000000 : ℝ) ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)).symm
  rw [hr]
  gcongr
  norm_num

/-- **The numerical value of the laser bound** ([Singh][Singh2026WRate], Theorem 5.2): at
`ρ = 9/4`, `(b, c, d) = (0.0506, 0.0852, 0.1386)` and `a = 1/120`,
`9 · 0.426125 ≤ λ`, so `λ / 9 ≥ 0.426125`. -/
theorem nine_mul_le_wLaserExponent :
    9 * (426125 / 1000000 : ℝ) ≤
      wLaserExponent (9 / 4) (1 / 120) (253 / 5000) (213 / 2500) (693 / 5000) := by
  have l2lo := Real.log_two_gt_d9
  have l2hi := Real.log_two_lt_d9
  have l3 := (abs_le.mp Real.log_three_near_10).1
  have hl2 : 0 < Real.log 2 := by linarith
  -- upper bounds on `log P_i`
  have h0 := log_le_of_series (p := 1 / 60 + 233 / 1250) (x := 352 / 1875) 2 (by norm_num)
    (by norm_num) (by norm_num [abs_of_pos]) 14
  have h1 := log_le_of_series (p := 473 / 1250) (x := 152 / 625) 1 (by norm_num)
    (by norm_num) (by norm_num [abs_of_pos]) 14
  have h2 := log_le_of_series (p := 309 / 1000) (x := -59 / 250) 2 (by norm_num)
    (by norm_num) (by norm_num [abs_of_neg]) 14
  have h3 := log_le_of_series (p := 253 / 2500) (x := 119 / 625) 3 (by norm_num)
    (by norm_num) (by norm_num [abs_of_pos]) 14
  have h4 := log_le_of_series (p := 1 / 120) (x := -1 / 15) 7 (by norm_num)
    (by norm_num) (by norm_num [abs_of_neg]) 14
  -- lower bound on `log (2 ^ (9/4) + 2)`
  have hA := le_log_of_series (p := 4 * (1189207 / 1000000) + 2) (x := 310793 / 2000000) 3
    (by norm_num) (by norm_num) (by norm_num [abs_of_pos]) 14
  have hA' : Real.log (4 * (1189207 / 1000000) + 2) ≤ Real.log ((2 : ℝ) ^ (9 / 4 : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [le_two_rpow_nine_quarters])
  norm_num [Finset.sum_range_succ, abs_of_pos, abs_of_neg] at h0 h1 h2 h3 h4 hA
  -- assemble
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  rw [wLaserExponent, e4, Real.logb, Real.logb, e6]
  simp only [Real.negMulLog]
  field_simp
  norm_num
  linarith

end Cslib.Circuits.Arithmetic.MatrixMultiplication
