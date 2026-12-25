/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Exponential.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial bounds on the real exponential

Two Taylor-type bounds on the real exponential. They are the scalar inequalities behind
multiplicative Chernoff bounds and the Johnson–Lindenstrauss lemma.

* `exp (-x) ≤ 1 - x + x² / 2` (`Real.exp_neg_le_one_sub_add_sq_div_two`): multiply by
  `exp x ≥ 1 + x + x² / 2`.
* `1 + x ≤ exp (x - x² / 2 + x³ / 3)` (`Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three`)
  for every real `x`, equivalently `log (1 + x) ≤ x - x² / 2 + x³ / 3` for `-1 < x`: the radial
  product `(1 + x t) exp (-(x t - (x t)² / 2 + (x t)³ / 3))` has nonpositive derivative on `[0, 1]`.

`CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic` has the weaker
`Real.exp_neg_le_one_sub_add_sq`, `exp (-y) ≤ 1 - y + y²`, valid for all `-1 ≤ y`.

A tail bound `c exp (-(a n))` with `c ≤ K` is at most `δ` once `n ≥ log (K / δ) / a`
(`Real.mul_exp_neg_le_of_log`); this turns Chernoff and Hoeffding bounds into sample sizes.

## Main results

* `Real.exp_neg_le_one_sub_add_sq_div_two`: `exp (-x) ≤ 1 - x + x² / 2` for `0 ≤ x`.
* `Real.one_add_le_exp_sub_sq_div_two_add_cube_div_three`: `1 + x ≤ exp (x - x² / 2 + x³ / 3)` for
  every real `x`.
* `Real.exp_neg_two_le_one_third`: `exp (-2) ≤ 1 / 3`.
* `Real.two_pow_le_exp`: `2 ^ n ≤ exp n`.
* `Real.exp_le_half_pow`: `exp x ≤ (1 / 2) ^ n` for `x ≤ -n`.
* `Real.one_sub_pow_le_exp`: `(1 - p) ^ R ≤ exp (-c)` for `p ≤ 1` and `c ≤ R p`.
* `Real.one_add_pow_le_exp`: `(1 + x) ^ n ≤ exp (n x)` for `0 ≤ 1 + x`.
* `Real.pow_le_one_third`: `p ^ k ≤ 1 / 3` for `0 ≤ p ≤ 1 - δ` and `2 ≤ δ k`.
* `Cslib.ForMathlib.Real.two_thirds_le_one_sub_pow`:
  `2 / 3 ≤ 1 - (1 - α (1 - c n exp (-(n + d)))) ^ k` for `α ≥ 1 / (b n)`, `2 c ≤ exp d` and
  `k ≥ 4 b n`.
* `Real.exp_neg_natCast_mul_log`: `exp (-(n log x)) = (x ^ n)⁻¹` for `0 < x`.
* `Real.exp_neg_le_div_of_log`: `exp (-x) ≤ b / a` once `log (a / b) ≤ x`.
* `Real.mul_exp_neg_le_of_log`: `c exp (-(a n)) ≤ δ` once `c ≤ K` and `log (K / δ) / a ≤ n`, the
  step that turns a tail bound into a sample size.
* `Cslib.ForMathlib.Real.tendsto_mul_exp_neg_mul_of_exp`: rewriting `exp (-(n f(n) - log n))` as
  `n exp (-(n f(n)))` transfers limits along any target filter.
* `Cslib.ForMathlib.Real.tendsto_log_pow_div_natCast`: `(log n) ^ m / n → 0` as `n → ∞`.
-/

public section

namespace Real

/-- `exp (-x) ≤ 1 - x + x² / 2` for `0 ≤ x`. -/
theorem exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hq := quadratic_le_exp_of_nonneg hx
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  nlinarith [sq_nonneg x, exp_pos x,
    mul_le_mul_of_nonneg_left hq (show (0 : ℝ) ≤ 1 - x + x ^ 2 / 2 by nlinarith)]

/-- `1 + x ≤ exp (x - x² / 2 + x³ / 3)` for every real `x`; equivalently
`log (1 + x) ≤ x - x² / 2 + x³ / 3` for `-1 < x`. Proved by showing
`f t = (1 + x * t) * exp (-(x * t - (x * t) ^ 2 / 2 + (x * t) ^ 3 / 3))` is antitone on `[0, 1]`
since `f'(t) = -(x ^ 4 * t ^ 3) * exp (...) ≤ 0`. -/
theorem one_add_le_exp_sub_sq_div_two_add_cube_div_three (x : ℝ) :
    1 + x ≤ exp (x - x ^ 2 / 2 + x ^ 3 / 3) := by
  let f : ℝ → ℝ := fun t =>
    (1 + x * t) * exp (-(x * t - (x * t) ^ 2 / 2 + (x * t) ^ 3 / 3))
  have hderiv : ∀ t : ℝ,
      HasDerivAt f (-(x ^ 4 * t ^ 3) * exp (-(x * t - (x * t) ^ 2 / 2 + (x * t) ^ 3 / 3))) t :=
    fun t => by
      have hxt : HasDerivAt (fun s => x * s) x t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul x
      have h1 : HasDerivAt (fun s => 1 + x * s) x t := hxt.const_add 1
      have hpoly : HasDerivAt (fun s => -(x * s - (x * s) ^ 2 / 2 + (x * s) ^ 3 / 3))
          (-(x - x ^ 2 * t + x ^ 3 * t ^ 2)) t :=
        ((hxt.sub ((hxt.pow 2).div_const 2)).add ((hxt.pow 3).div_const 3)).neg.congr_deriv
          (by ring)
      exact (h1.mul hpoly.exp).congr_deriv (by ring)
  have hle : f 1 ≤ f 0 :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have ht0 : 0 ≤ t := ht.1.le
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [f, mul_one, mul_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_div, sub_zero, add_zero, neg_zero, exp_zero] at hle
  rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at hle

/-- `exp (-2) ≤ 1 / 3`. -/
theorem exp_neg_two_le_one_third : exp (-2) ≤ 1 / 3 := by
  rw [exp_neg, inv_le_comm₀ (exp_pos 2) (by norm_num)]
  linarith [add_one_le_exp 2]

/-- `2 ^ n ≤ exp n`, since `2 ≤ exp 1`. -/
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ exp n :=
  (pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) n).trans_eq
    (by rw [← exp_natCast_mul, mul_one])

/-- `exp x ≤ (1 / 2) ^ n` whenever `x ≤ -n`, since `2 ^ n ≤ exp n`. -/
theorem exp_le_half_pow (n : ℕ) {x : ℝ} (hx : x ≤ -(n : ℝ)) : exp x ≤ (1 / 2 : ℝ) ^ n := by
  real_log [two_pow_le_exp n]

/-- `(1 - p) ^ R ≤ exp (-c)` once `c ≤ R p`. -/
theorem one_sub_pow_le_exp {p c : ℝ} {R : ℕ} (hp1 : p ≤ 1) (hc : c ≤ R * p) :
    (1 - p) ^ R ≤ exp (-c) := by
  calc (1 - p) ^ R ≤ exp (-p) ^ R :=
        pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) R
    _ = exp (-(R * p)) := by rw [← exp_natCast_mul]; ring_nf
    _ ≤ exp (-c) := exp_le_exp.mpr (by linarith)

/-- `(1 + x) ^ n ≤ exp (n * x)` whenever `0 ≤ 1 + x`. -/
theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ 1 + x) (n : ℕ) : (1 + x) ^ n ≤ exp (n * x) := by
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hx (by linarith [add_one_le_exp x]) n

/-- Amplification bound: if `0 ≤ p ≤ 1 - δ` and `2 ≤ δ k`, then `p ^ k ≤ 1 / 3`. -/
theorem pow_le_one_third {p δ : ℝ} {k : ℕ} (hp : 0 ≤ p) (hpδ : p ≤ 1 - δ)
    (hk : 2 ≤ δ * k) : p ^ k ≤ 1 / 3 := by
  have hδ1 : δ ≤ 1 := by linarith
  have hpk : p ^ k ≤ (1 - δ) ^ k := pow_le_pow_left₀ hp hpδ k
  have hpow : (1 - δ) ^ k ≤ exp (-2) :=
    one_sub_pow_le_exp hδ1 (by linarith [mul_comm δ (k : ℝ)])
  exact hpk.trans (hpow.trans exp_neg_two_le_one_third)

/-- `exp (-(n * log x)) = (x ^ n)⁻¹` for positive `x`. -/
theorem exp_neg_natCast_mul_log (n : ℕ) {x : ℝ} (hx : 0 < x) :
    exp (-(n * log x)) = (x ^ n)⁻¹ := by
  rw [exp_neg, exp_natCast_mul, exp_log hx]

/-- If `0 < a`, `0 < b`, and `log (a / b) ≤ x`, then `exp (-x) ≤ b / a`. -/
theorem exp_neg_le_div_of_log {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : log (a / b) ≤ x) : exp (-x) ≤ b / a := by real_log [hx]

/-- **Sample size from a logarithm**: if `c ≤ K`, `0 < K`, `0 < a`, `0 < δ` and
`log (K / δ) / a ≤ n`, then `c * exp (-(a * n)) ≤ δ`. -/
theorem mul_exp_neg_le_of_log {c K n a δ : ℝ}
    (hcK : c ≤ K) (hK : 0 < K) (ha : 0 < a) (hδ : 0 < δ)
    (hn : log (K / δ) / a ≤ n) :
    c * exp (-(a * n)) ≤ δ :=
  (mul_le_mul_of_nonneg_right hcK (exp_pos _).le).trans (by real_log [hn])

end Real

namespace Cslib.ForMathlib.Real

open Filter
open scoped Topology

open _root_.Real in
/-- **Amplification with an exponentially small loss**: if one trial succeeds with probability at
least `α (1 - c n exp (-(n + d)))`, where `α ≥ 1 / (b n)` and `2 c ≤ exp d`, then some of
`k ≥ 4 b n` independent trials succeeds with probability at least `2 / 3`. -/
theorem two_thirds_le_one_sub_pow {n b k : ℕ} {α c d : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hα : 1 / (b * n : ℝ) ≤ α) (hα1 : α ≤ 1) (hc : 0 ≤ c) (hcd : 2 * c ≤ exp d)
    (hk : 4 * b * n ≤ k) :
    2 / 3 ≤ 1 - (1 - α * (1 - c * n * exp (-(n + d)))) ^ k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (4 * b * n : ℝ) ≤ k := by exact_mod_cast hk
  have hloss : c * n * exp (-(n + d)) ≤ 1 / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), exp_add]
    have := mul_le_mul hcd ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (n : ℝ)))
      (by positivity) (exp_pos d).le
    nlinarith [exp_pos (n : ℝ)]
  have hloss0 : 0 ≤ c * n * exp (-(n + d)) := by positivity
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hq : 1 / (2 * b * n : ℝ) ≤ α * (1 - c * n * exp (-(n + d))) :=
    calc 1 / (2 * b * n : ℝ) = 1 / (b * n) * (1 / 2) := by field_simp
      _ ≤ _ := mul_le_mul hα (by linarith) (by norm_num) hα0
  have hq1 : α * (1 - c * n * exp (-(n + d))) ≤ 1 :=
    (mul_le_of_le_one_right hα0 (by linarith)).trans hα1
  have h3 := pow_le_one_third (δ := 1 / (2 * b * n)) (k := k) (sub_nonneg.mpr hq1)
    (by linarith) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith)
  linarith

/-- Rewriting `exp (-(n * f n - log n))` as `n * exp (-(n * f n))` transfers limits along any
target filter `l`. -/
theorem tendsto_mul_exp_neg_mul_of_exp {f : ℕ → ℝ} {l : Filter ℝ}
    (h : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * f n - Real.log n))) atTop l) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-((n : ℝ) * f n))) atTop l := by
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  rw [neg_sub, Real.exp_sub, Real.exp_log (by exact_mod_cast hn), div_eq_mul_inv, ← Real.exp_neg]

/-- `(log n) ^ m / n → 0` as `n → ∞` for every `m : ℕ`. -/
theorem tendsto_log_pow_div_natCast (m : ℕ) :
    Tendsto (fun n : ℕ => Real.log n ^ m / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp tendsto_natCast_atTop_atTop

end Cslib.ForMathlib.Real
