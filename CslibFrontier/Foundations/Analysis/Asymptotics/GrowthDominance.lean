/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eventual growth-rate dominance bounds

Eventual real inequalities comparing the standard asymptotic growth scales:
polylogarithms against positive powers, powers with additive constants against larger powers,
powers against stretched exponentials, and geometric decay. Each `eventually_*` lemma packages
the routine `isLittleO`/limit-to-inequality conversion (`Real.norm_of_nonneg`, `Real.log_nonneg`,
`le_abs_self`, and threshold bookkeeping) into a directly composable `Filter.atTop` statement;
callers on `ℕ` or on any sequence `f → ∞` compose via `Tendsto.eventually`.
`Cslib.ForMathlib.Real.le_of_mul_log_le_mul_log_mul` goes the other way, from an inequality at
every positive integer to a comparison of rates.

## Main results

* `Cslib.ForMathlib.Real.half_le_log_two`: elementary `1 / 2 ≤ log 2` bound without
  `Complex.ExponentialBounds`.
* `Cslib.ForMathlib.Real.log_pow_le_pow_mul`: explicit elementary dominance
  `(log x) ^ k ≤ k ^ k * x` for `1 ≤ x`.
* `Real.eventually_mul_log_rpow_le_rpow`: `C * (log x) ^ a ≤ x ^ b` eventually for `b > 0`.
* `Real.eventually_log_le_mul_rpow`: `log x ≤ c * x ^ b` eventually for `b, c > 0`.
* `Real.eventually_logb_le_mul_rpow`: `logb r x ≤ c * x ^ b` eventually for `r > 1` and `b, c > 0`.
* `Real.eventually_mul_log_add_le_rpow`: `C * log x + D ≤ x ^ b` eventually for `b > 0`.
* `Real.eventually_mul_rpow_add_le_rpow`: `C * x ^ a + D ≤ x ^ b` eventually for `a < b` and
  `b > 0`.
* `Real.eventually_mul_rpow_le_rpow_rpow`: `C * x ^ a ≤ r ^ (c * x ^ d)` eventually for `r > 1`
  and `c, d > 0`.
* `Cslib.ForMathlib.Real.tendsto_rpow_mul_exp_neg_mul_rpow`: `x ^ a * exp (-(c * x ^ d)) → 0` for
  `c, d > 0`.
* `Real.eventually_mul_pow_lt`: `C * r ^ n < ε` eventually for `|r| < 1` and `ε > 0`.
* `Cslib.ForMathlib.Real.le_of_mul_log_le_mul_log_mul`: if `a log q ≤ b log (C q)` for all
  positive integers `q` and `C ≠ 0`, then `a ≤ b`; a constant factor does not change the
  logarithmic growth rate.
-/

public section

open Filter

namespace Real

/-- Every constant multiple of a real power of `log x` is eventually bounded by any positive power
of `x`. -/
theorem eventually_mul_log_rpow_le_rpow (C a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ a ≤ x ^ b := by
  simpa only [one_mul] using
    Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_mul_le_of_nonneg
      (isLittleO_log_rpow_rpow_atTop a hb)
      ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx => Real.rpow_nonneg hx b) C one_pos

/-- `log x` is eventually bounded by any positive multiple of any positive power of `x`. -/
theorem eventually_log_le_mul_rpow {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.log x ≤ c * x ^ b := by
  filter_upwards [eventually_mul_log_rpow_le_rpow c⁻¹ 1 hb] with x hx
  rwa [Real.rpow_one, inv_mul_le_iff₀ hc] at hx

/-- For base `r > 1`, `logb r x` is eventually bounded by any positive multiple of any positive
power of `x`. -/
theorem eventually_logb_le_mul_rpow {r b c : ℝ} (hr : 1 < r) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, Real.logb r x ≤ c * x ^ b := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  filter_upwards [eventually_log_le_mul_rpow hb (mul_pos hc hlr)] with x hx
  rw [Real.logb, div_le_iff₀ hlr]
  linarith

/-- Every affine function `C * log x + D` is eventually bounded by any positive power of `x`. -/
theorem eventually_mul_log_add_le_rpow (C D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x + D ≤ x ^ b := by
  filter_upwards [eventually_mul_log_rpow_le_rpow (2 * C) 1 hb,
    (tendsto_rpow_atTop hb).eventually_ge_atTop (2 * D)] with x hC hD
  rw [Real.rpow_one] at hC
  linarith

/-- For `a < b` with `0 < b` and arbitrary real constants `C, D`, `C * x ^ a + D ≤ x ^ b`
eventually. No sign condition is needed on `a`, `C`, or `D`. -/
theorem eventually_mul_rpow_add_le_rpow {a b : ℝ} (hab : a < b) (hb : 0 < b) (C D : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a + D ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (2 * C),
    (tendsto_rpow_atTop hb).eventually_ge_atTop (2 * D), eventually_gt_atTop (0 : ℝ)]
    with x hC hD hx
  have h1 : 2 * C * x ^ a ≤ x ^ b := calc
    2 * C * x ^ a ≤ x ^ (b - a) * x ^ a :=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx.le a)
    _ = x ^ b := by rw [← Real.rpow_add hx, sub_add_cancel]
  linarith

/-- Every constant multiple of a power `x ^ a` is eventually bounded by any stretched exponential
`r ^ (c * x ^ d)` with `r > 1` and `c, d > 0`. -/
theorem eventually_mul_rpow_le_rpow_rpow (C a : ℝ) {r c d : ℝ}
    (hr : 1 < r) (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ r ^ (c * x ^ d) := by
  have hlr : 0 < Real.log r := Real.log_pos hr
  have h := (tendsto_exp_mul_div_rpow_atTop (a / d) (c * Real.log r) (mul_pos hc hlr)).comp
    (tendsto_rpow_atTop hd)
  filter_upwards [h.eventually_ge_atTop C, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  change C ≤ Real.exp (c * Real.log r * x ^ d) / (x ^ d) ^ (a / d) at hx
  rw [← Real.rpow_mul hx0.le, mul_div_cancel₀ _ hd.ne',
    le_div_iff₀ (Real.rpow_pos_of_pos hx0 a)] at hx
  refine hx.trans_eq ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hr)]
  congr 1
  ring

/-- For `|r| < 1`, `C * r ^ n` is eventually strictly below any positive `ε`. -/
theorem eventually_mul_pow_lt (C r : ℝ) {ε : ℝ} (hr : |r| < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * r ^ n < ε := by
  have h : Tendsto (fun n : ℕ => C * r ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).const_mul C
  exact h.eventually (gt_mem_nhds hε)

end Real

namespace Cslib.ForMathlib.Real

open _root_.Real

/-- Elementary lower bound `1 / 2 ≤ Real.log 2`, avoiding `Complex.ExponentialBounds`. -/
theorem half_le_log_two : (1 / 2 : ℝ) ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos two_pos
  norm_num at h
  exact h

/-- Explicit elementary dominance `(Real.log x) ^ k ≤ k ^ k * x` for every `k : ℕ` and `1 ≤ x`. -/
theorem log_pow_le_pow_mul (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log x ^ k ≤ (k : ℝ) ^ k * x := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa only [pow_zero, one_mul] using hx
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hpow : (log x / k) ^ k ≤ (exp (log x / k)) ^ k :=
      pow_le_pow_left₀ (div_nonneg (log_nonneg hx) hk_pos.le)
        (by linarith [add_one_le_exp (log x / k)]) k
    rw [← exp_natCast_mul, mul_div_cancel₀ _ hk_pos.ne', exp_log (by linarith),
      div_pow, div_le_iff₀ (pow_pos hk_pos k)] at hpow
    linarith

/-- Any real power `x ^ a` times a stretched exponential decay `exp (-(c * x ^ d))` with
`c, d > 0` tends to `0` as `x → ∞`. -/
theorem tendsto_rpow_mul_exp_neg_mul_rpow (a : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun x : ℝ => x ^ a * exp (-(c * x ^ d))) atTop (nhds 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a / d) c hc).comp
    (tendsto_rpow_atTop hd)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← rpow_mul hx.le, mul_div_cancel₀ _ hd.ne', neg_mul]

/-- A constant factor `C` contributes only the bounded term `b log |C|`, so comparing
`a log q` with `b log (C q)` at every positive integer `q` compares the rates `a` and `b`. -/
theorem le_of_mul_log_le_mul_log_mul {a b C : ℝ} (hC : C ≠ 0)
    (h : ∀ q : ℕ, 0 < q → a * log q ≤ b * log (C * q)) : a ≤ b := by
  by_contra! bad
  obtain ⟨q, hq⟩ := exists_nat_gt (exp (b * log C / (a - b)))
  have hpos := (exp_pos _).trans hq
  have bound := h q (by exact_mod_cast hpos)
  rw [log_mul hC hpos.ne'] at bound
  have large := (div_lt_iff₀ (sub_pos.mpr bad)).mp ((lt_log_iff_exp_lt hpos).mpr hq)
  linarith

end Cslib.ForMathlib.Real
