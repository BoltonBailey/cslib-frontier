/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# One-variable inequalities for the proof of Andrews' conjecture

Write `y = exp (-u)`. The Lambert sums `∑_{d ≥ 1} d yᵈ = y / (1 - y)²` and
`∑_{d ≥ 1} d³ yᵈ = y (1 + 4y + y²) / (1 - y)⁴` are `1 / (2c)` and `(c + 3) / (2c²)` with
`c = cosh u - 1`. Bounds for `c` from the power series of `cosh` give the estimates used in the
lower bound for 3-regular partitions:

* `1 / u² - 1 / 12 ≤ y / (1 - y)² ≤ 1 / u²`;
* `y (1 + 4y + y²) / (1 - y)⁴ ≤ 6 / u⁴ + 1 / 120`, and `≤ 6 / u⁴` for `u ≥ 16`.

For the upper bound for basis partitions, `(1 + e^(-v)) / (1 - e^(-v)) ≤ 2 / v + v / 6`, which is
`coth w ≤ 1 / w + w / 3` at `w = v / 2`. Finally a polynomial lower bound for `√(1 - x)`.

## Main results

* `Cslib.ForMathlib.Nat.Partition.Andrews.lambert_one_le`,
  `Cslib.ForMathlib.Nat.Partition.Andrews.le_lambert_one`
* `Cslib.ForMathlib.Nat.Partition.Andrews.lambert_three_le`,
  `Cslib.ForMathlib.Nat.Partition.Andrews.lambert_three_le_of_le`
* `Cslib.ForMathlib.Nat.Partition.Andrews.log_coth_le`
* `Cslib.ForMathlib.Nat.Partition.Andrews.le_sqrt_one_sub`
-/

public section

open Finset Real
open scoped Nat

namespace Cslib.ForMathlib.Nat.Partition.Andrews

/-! ### The power series of `cosh` -/

/-- Five terms of the power series of `cosh`. -/
private theorem le_cosh_sub_one (u : ℝ) :
    u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320 ≤ cosh u - 1 := by
  have h := sum_le_hasSum (range 5)
    (fun n _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh u)
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem two_mul_twelve_pow_le (n : ℕ) : 2 * 12 ^ n ≤ (2 * n + 2)! := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      pow_succ, ← mul_assoc]
    have h12 : 12 ≤ (2 * n + 2 + 1 + 1) * (2 * n + 2 + 1) := by nlinarith
    calc 2 * 12 ^ n * 12 ≤ (2 * n + 2)! * ((2 * n + 2 + 1 + 1) * (2 * n + 2 + 1)) :=
          Nat.mul_le_mul ih h12
      _ = _ := by ring

/-- `cosh u - 1 ≤ (u² / 2) / (1 - u² / 12)`, by comparing the power series with a geometric
series. -/
private theorem cosh_sub_one_le {u : ℝ} (hu : u ^ 2 < 12) :
    cosh u - 1 ≤ 6 * u ^ 2 / (12 - u ^ 2) := by
  have h1 : HasSum (fun n : ℕ => u ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ)) (cosh u - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh u)
  have h2 : HasSum (fun n : ℕ => u ^ 2 / 2 * (u ^ 2 / 12) ^ n) (u ^ 2 / 2 * (1 - u ^ 2 / 12)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  have h := hasSum_le (fun n => ?_) h1 h2
  · refine h.trans (le_of_eq ?_)
    have : (12 - u ^ 2) ≠ 0 := by linarith
    field_simp
    ring
  · rw [show u ^ 2 / 2 * (u ^ 2 / 12) ^ n = u ^ (2 * (n + 1)) / (2 * 12 ^ n) by
      rw [div_pow, mul_add, pow_add, pow_mul]; ring]
    refine div_le_div_of_nonneg_left (by rw [pow_mul]; positivity) (by positivity) ?_
    exact_mod_cast two_mul_twelve_pow_le n

/-! ### Lambert sums -/

/-- `(1 - y)² / y = 2 (cosh u - 1)` for `y = exp (-u)`. -/
private theorem two_mul_cosh_sub_one (u : ℝ) :
    2 * (cosh u - 1) = (1 - exp (-u)) ^ 2 / exp (-u) := by
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

private theorem lambert_one_eq {u : ℝ} :
    exp (-u) / (1 - exp (-u)) ^ 2 = 1 / (2 * (cosh u - 1)) := by
  rw [two_mul_cosh_sub_one, one_div_div]

/-- Upper bound: `∑_{d ≥ 1} d e^(-ud) ≤ 1 / u²`. -/
theorem lambert_one_le {u : ℝ} (hu : 0 < u) : exp (-u) / (1 - exp (-u)) ^ 2 ≤ 1 / u ^ 2 := by
  rw [lambert_one_eq]
  have := le_cosh_sub_one u
  have h : u ^ 2 ≤ 2 * (cosh u - 1) := by
    nlinarith [pow_nonneg (sq_nonneg u) 2, pow_nonneg (sq_nonneg u) 3, pow_nonneg (sq_nonneg u) 4]
  exact one_div_le_one_div_of_le (by positivity) h

/-- Lower bound: `1 / u² - 1 / 12 ≤ ∑_{d ≥ 1} d e^(-ud)`. -/
theorem le_lambert_one {u : ℝ} (hu : 0 < u) :
    1 / u ^ 2 - 1 / 12 ≤ exp (-u) / (1 - exp (-u)) ^ 2 := by
  have hc : 0 < cosh u - 1 := by
    have := le_cosh_sub_one u
    nlinarith [pow_pos hu 2, pow_pos hu 4, pow_pos hu 6, pow_pos hu 8]
  rw [lambert_one_eq]
  rcases le_or_gt 12 (u ^ 2) with h | h
  · have : 1 / u ^ 2 ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) h
    have : 0 ≤ 1 / (2 * (cosh u - 1)) := by positivity
    linarith
  · have h1 := cosh_sub_one_le h
    have h2 : 1 / u ^ 2 - 1 / 12 = 1 / (12 * u ^ 2 / (12 - u ^ 2)) := by
      field_simp
    rw [h2]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [show 12 * u ^ 2 / (12 - u ^ 2) = 2 * (6 * u ^ 2 / (12 - u ^ 2)) by ring]
    linarith

private theorem lambert_three_eq {u : ℝ} (hc : 0 < cosh u - 1) :
    exp (-u) * (1 + 4 * exp (-u) + exp (-u) ^ 2) / (1 - exp (-u)) ^ 4 =
      (cosh u - 1 + 3) / (2 * (cosh u - 1) ^ 2) := by
  have h := two_mul_cosh_sub_one u
  set c := cosh u - 1
  set y := exp (-u)
  have hy : 0 < y := exp_pos _
  have key : (1 - y) ^ 2 = 2 * c * y := by
    rw [h]
    field_simp
  rw [show (1 - y) ^ 4 = ((1 - y) ^ 2) ^ 2 by ring, key,
    show y * (1 + 4 * y + y ^ 2) = y * ((1 - y) ^ 2 + 6 * y) by ring, key]
  field_simp
  ring

/-- The bound `(c + 3) / (2 c²) ≤ (c₀ + 3) / (2 c₀²)` for `c ≥ c₀`, with `c₀` the five-term lower
bound for `cosh u - 1`. -/
private theorem lambert_three_le_aux {u : ℝ} (hu : 0 < u) :
    exp (-u) * (1 + 4 * exp (-u) + exp (-u) ^ 2) / (1 - exp (-u)) ^ 4 ≤
      (u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320 + 3) /
        (2 * (u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320) ^ 2) := by
  have h0 := le_cosh_sub_one u
  set c₀ := u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320
  have hc₀ : 0 < c₀ := by positivity
  have hc : 0 < cosh u - 1 := lt_of_lt_of_le hc₀ h0
  rw [lambert_three_eq hc, div_le_div_iff₀ (by positivity) (by positivity)]
  set c := cosh u - 1
  nlinarith [mul_nonneg (mul_nonneg hc₀.le hc.le) (sub_nonneg.2 h0),
    mul_nonneg (add_nonneg hc₀.le hc.le) (sub_nonneg.2 h0)]

/-- `∑_{d ≥ 1} d³ e^(-ud) ≤ 6 / u⁴ + 1 / 120`. -/
theorem lambert_three_le {u : ℝ} (hu : 0 < u) :
    exp (-u) * (1 + 4 * exp (-u) + exp (-u) ^ 2) / (1 - exp (-u)) ^ 4 ≤ 6 / u ^ 4 + 1 / 120 := by
  refine (lambert_three_le_aux hu).trans ?_
  have e : 6 / u ^ 4 + 1 / 120 = (720 + u ^ 4) / (120 * u ^ 4) := by field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (720 + u ^ 4) *
      (2 * (u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320) ^ 2) -
      (u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320 + 3) * (120 * u ^ 4) =
      u ^ 10 * (u ^ 10 + 112 * u ^ 8 + 7216 * u ^ 6 + 309120 * u ^ 4 + 7338240 * u ^ 2 +
        96768000) / 812851200 := by ring
  nlinarith [key, show 0 ≤ u ^ 10 * (u ^ 10 + 112 * u ^ 8 + 7216 * u ^ 6 + 309120 * u ^ 4 +
    7338240 * u ^ 2 + 96768000) / 812851200 by positivity]

/-- `∑_{d ≥ 1} d³ e^(-ud) ≤ 6 / u⁴` for `u ≥ 16`. -/
theorem lambert_three_le_of_le {u : ℝ} (hu : 16 ≤ u) :
    exp (-u) * (1 + 4 * exp (-u) + exp (-u) ^ 2) / (1 - exp (-u)) ^ 4 ≤ 6 / u ^ 4 := by
  refine (lambert_three_le_aux (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : 256 ≤ u ^ 2 := by nlinarith
  set c₀ := u ^ 2 / 2 + u ^ 4 / 24 + u ^ 6 / 720 + u ^ 8 / 40320 with hc₀
  have h1 : 3 ≤ c₀ := by
    nlinarith [pow_nonneg (sq_nonneg u) 2, pow_nonneg (sq_nonneg u) 3, pow_nonneg (sq_nonneg u) 4]
  have h2 : u ^ 4 ≤ c₀ := by
    have h8 : 65536 * u ^ 4 ≤ u ^ 8 := by
      have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 2)
        (pow_nonneg (sq_nonneg u) 2)
      have : u ^ 8 = (u ^ 2) ^ 2 * (u ^ 2) ^ 2 := by ring
      nlinarith
    nlinarith [pow_nonneg (sq_nonneg u) 2, pow_nonneg (sq_nonneg u) 3]
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ c₀ + 3 by linarith)]

/-! ### The hyperbolic cotangent -/

/-- `w cosh w ≤ (1 + w² / 3) sinh w` for `w ≥ 0`, that is `coth w ≤ 1 / w + w / 3`. -/
private theorem mul_cosh_le (w : ℝ) (hw : 0 ≤ w) : w * cosh w ≤ (1 + w ^ 2 / 3) * sinh w := by
  have hs := Real.hasSum_sinh w
  have hL := (hasSum_nat_add_iff' 1).mpr (((Real.hasSum_cosh w).mul_left w).sub hs)
  have h := hasSum_le (fun n => ?_) hL (hs.mul_left (w ^ 2 / 3))
  · simp only [sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, zero_add, pow_one] at h
    linarith
  · set F : ℝ := ((2 * n + 1)! : ℝ)
    have hF : 0 < F := by positivity
    have e1 : ((2 * (n + 1))! : ℝ) = (2 * n + 2) * F := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have e2 : ((2 * (n + 1) + 1)! : ℝ) = (2 * n + 3) * ((2 * n + 2) * F) := by
      rw [Nat.factorial_succ, Nat.cast_mul, e1]
      push_cast
      ring
    rw [e1, e2]
    have hP : 0 ≤ w ^ (2 * n + 1) := by positivity
    have key : w * (w ^ (2 * (n + 1)) / ((2 * n + 2) * F)) -
        w ^ (2 * (n + 1) + 1) / ((2 * n + 3) * ((2 * n + 2) * F)) =
        w ^ 2 * w ^ (2 * n + 1) / ((2 * n + 3) * F) := by
      field_simp
      ring
    rw [key, mul_div_assoc', show w ^ 2 / 3 * w ^ (2 * n + 1) = w ^ 2 * w ^ (2 * n + 1) / 1 / 3 by
      ring, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg w) hP, mul_nonneg (mul_nonneg (sq_nonneg w) hP) hF.le]

/-- `(1 + e^(-v)) / (1 - e^(-v)) ≤ 2 / v + v / 6` for `v > 0`. -/
private theorem coth_le {v : ℝ} (hv : 0 < v) :
    (1 + exp (-v)) / (1 - exp (-v)) ≤ 2 / v + v / 6 := by
  have h := mul_cosh_le (v / 2) (by positivity)
  have hs : 0 < sinh (v / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hcs : (1 + exp (-v)) / (1 - exp (-v)) = cosh (v / 2) / sinh (v / 2) := by
    have he : exp (-v) = exp (-(v / 2)) * exp (-(v / 2)) := by rw [← Real.exp_add]; ring_nf
    have h1 : exp (v / 2) * exp (-(v / 2)) = 1 := by rw [← Real.exp_add]; simp
    have h2 : 0 < exp (-(v / 2)) := exp_pos _
    have h3 : 1 - exp (-v) ≠ 0 := by
      have : exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have h4 : (exp (v / 2) - exp (-(v / 2))) / 2 ≠ 0 := by
      rw [← Real.sinh_eq]
      exact hs.ne'
    rw [Real.cosh_eq, Real.sinh_eq, he]
    rw [he] at h3
    rw [div_eq_div_iff h3 h4]
    linear_combination exp (-(v / 2)) * h1
  rw [hcs, div_le_iff₀ hs, show 2 / v + v / 6 = (1 + (v / 2) ^ 2 / 3) / (v / 2) by
    field_simp; ring, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- `log ((1 + e^(-v)) / (1 - e^(-v))) ≤ log 2 - log v + v² / 12` for `v > 0`. -/
theorem log_coth_le {v : ℝ} (hv : 0 < v) :
    Real.log ((1 + exp (-v)) / (1 - exp (-v))) ≤ Real.log 2 - Real.log v + v ^ 2 / 12 := by
  have hy : 0 < 1 - exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 2 / v + v / 6 = 2 / v * (1 + v ^ 2 / 12) := by field_simp; ring
  real_log [h2 ▸ coth_le hv, Real.log_le_sub_one_of_pos (show 0 < 1 + v ^ 2 / 12 by positivity)]

/-! ### Square roots -/

/-- `1 - x / 2 - x² / 8 - 3x³ / 8 ≤ √(1 - x)` for `0 ≤ x ≤ 1`. -/
theorem le_sqrt_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - x / 2 - x ^ 2 / 8 - 3 * x ^ 3 / 8 ≤ √(1 - x) := by
  rcases le_or_gt (1 - x / 2 - x ^ 2 / 8 - 3 * x ^ 3 / 8) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  · refine Real.le_sqrt_of_sq_le ?_
    have key : 1 - x - (1 - x / 2 - x ^ 2 / 8 - 3 * x ^ 3 / 8) ^ 2 =
        x ^ 3 * (1 - x) * (9 * x ^ 2 + 15 * x + 40) / 64 := by ring
    have : 0 ≤ x ^ 3 * (1 - x) * (9 * x ^ 2 + 15 * x + 40) / 64 := by
      have : 0 ≤ 1 - x := by linarith
      positivity
    linarith

end Cslib.ForMathlib.Nat.Partition.Andrews
