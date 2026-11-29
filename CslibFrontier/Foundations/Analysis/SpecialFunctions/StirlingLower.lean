/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Continuous Robbins-Stirling and Riemann Zeta-Gamma Lower Bounds

This module establishes the continuous Robbins-Stirling lower bound for the real Gamma function
together with a companion lower bound for the product of the Riemann zeta function and Gamma
function on the real half-line `[1, ∞)`.

## Main declarations

* `Cslib.Analysis.SpecialFunctions.real_Gamma_stirling_lower`:
  `√(2π x) * (x / e)^x * exp(1 / (12 x + 1)) ≤ Γ(x + 1)` for all real `x ≥ 1`.
* `Cslib.Analysis.SpecialFunctions.zeta_gamma_factor_ge_one`:
  `2 * (p / e)^p ≤ Re(ζ(1 + p)) * (2 - 2^{-p}) * Γ(p + 1) / π` for all real `p ≥ 1`.

## Provenance and Scope

Follows Robbins (1955), equations (1)–(2) (H. Robbins, "A Remark on Stirling's Formula",
*Amer. Math. Monthly* 62(1), 1955, pp. 26–29), which prove the positive-integer factorial
estimate with the `exp(1 / (12 n + 1))` lower-bound factor. `real_Gamma_stirling_lower` is a
real-argument extension proved by applying the one-step inequality at `x + N` and passing to
the limit via the integer Stirling asymptotic. `zeta_gamma_factor_ge_one` is an original
auxiliary real-argument lower bound combining `real_Gamma_stirling_lower` with elementary
partial-sum and integral-comparison lower bounds on `Re(ζ(1 + p))`.
-/

public section

namespace Cslib.Analysis.SpecialFunctions

open scoped BigOperators Real Topology
open Complex Filter Set

/-! ### 1. Continuous Stirling Lower Bound -/

/-- The ratio `Γ(x + 1) / (√(2π x) * (x / e)^x)` for real `x`. -/
private noncomputable def realStirlingRatio (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x)

private lemma realStirlingRatio_pos {x : ℝ} (hx : 0 < x) : 0 < realStirlingRatio x := by
  dsimp [realStirlingRatio]
  have hGamma : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt : 0 < Real.sqrt (2 * π * x) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
  positivity

private lemma log_realStirlingRatio_step_diff {x : ℝ} (hx : 1 ≤ x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤
      Real.log (realStirlingRatio x) - Real.log (realStirlingRatio (x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hrx : 0 < realStirlingRatio x := realStirlingRatio_pos hx0
  have hrx1 : 0 < realStirlingRatio (x + 1) := realStirlingRatio_pos hx1
  rw [← Real.log_div hrx.ne' hrx1.ne']
  have hdiv : realStirlingRatio x / realStirlingRatio (x + 1) =
      ((x + 1) / x) ^ (x + 1 / 2) / Real.exp 1 := by
    dsimp [realStirlingRatio]
    rw [show x + 1 + 1 = (x + 1) + 1 by ring, Real.Gamma_add_one hx1.ne']
    have hsqrt_x : 0 < Real.sqrt (2 * π * x) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_x1 : 0 < Real.sqrt (2 * π * (x + 1)) := Real.sqrt_pos.mpr (by positivity)
    have hGamma_pos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hpow_x : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
    have hpow_x1 : 0 < ((x + 1) / Real.exp 1) ^ (x + 1) :=
      Real.rpow_pos_of_pos (by positivity) (x + 1)
    have hsqrt_ratio : Real.sqrt (2 * π * (x + 1)) / Real.sqrt (2 * π * x) =
        ((x + 1) / x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_div (by positivity),
        show 2 * π * (x + 1) / (2 * π * x) = (x + 1) / x by field_simp [Real.pi_ne_zero, hx0.ne'],
        Real.sqrt_eq_rpow]
    have hpow_split : ((x + 1) / Real.exp 1) ^ (x + 1) =
        ((x + 1) / Real.exp 1) ^ x * ((x + 1) / Real.exp 1) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hpow_ratio : ((x + 1) / Real.exp 1) ^ x / (x / Real.exp 1) ^ x = ((x + 1) / x) ^ x := by
      rw [← Real.div_rpow (by positivity) (by positivity),
        show ((x + 1) / Real.exp 1) / (x / Real.exp 1) = (x + 1) / x by
          field_simp [he_pos.ne']]
    have hrpow_add : ((x + 1) / x) ^ (x + 1 / 2) =
        ((x + 1) / x) ^ x * ((x + 1) / x) ^ (1 / 2 : ℝ) :=
      Real.rpow_add (by positivity) x (1 / 2)
    calc (Real.Gamma (x + 1) / (Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x)) /
          ((x + 1) * Real.Gamma (x + 1) /
            (Real.sqrt (2 * π * (x + 1)) * ((x + 1) / Real.exp 1) ^ (x + 1)))
        = (Real.sqrt (2 * π * (x + 1)) / Real.sqrt (2 * π * x)) *
            ((((x + 1) / Real.exp 1) ^ (x + 1)) / ((x + 1) * (x / Real.exp 1) ^ x)) := by
          field_simp [hsqrt_x.ne', hsqrt_x1.ne', hGamma_pos.ne', hx1.ne', hpow_x.ne', hpow_x1.ne']
      _ = ((x + 1) / x) ^ (1 / 2 : ℝ) *
            ((((x + 1) / Real.exp 1) ^ x * ((x + 1) / Real.exp 1)) /
              ((x + 1) * (x / Real.exp 1) ^ x)) := by
          rw [hsqrt_ratio, hpow_split]
      _ = ((x + 1) / x) ^ (1 / 2 : ℝ) *
            ((((x + 1) / Real.exp 1) ^ x / (x / Real.exp 1) ^ x) / Real.exp 1) := by
          congr 1
          field_simp [hx1.ne', he_pos.ne', hpow_x.ne']
      _ = ((x + 1) / x) ^ (1 / 2 : ℝ) * (((x + 1) / x) ^ x / Real.exp 1) := by
          rw [hpow_ratio]
      _ = ((x + 1) / x) ^ (x + 1 / 2) / Real.exp 1 := by
          rw [hrpow_add]; ring
  rw [hdiv, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_rpow (by positivity)]
  let u : ℝ := 1 / (2 * x + 1)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    dsimp [u]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio_u : (x + 1) / x = (1 + u) / (1 - u) := by
    dsimp [u]
    field_simp [hx0.ne', (show (2 * x + 1 : ℝ) ≠ 0 by linarith)]
    ring
  have hx_half_u : x + 1 / 2 = 1 / (2 * u) := by
    dsimp [u]
    field_simp [(show (2 * x + 1 : ℝ) ≠ 0 by linarith)]
  have hlog_u : 2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
    have h := Real.sum_range_le_log_div hu0 hu1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    linarith
  rw [← hratio_u] at hlog_u
  have hstep1 : 1 / (3 * (2 * x + 1) ^ 2) ≤ (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ x + 1 / 2)
    have hsimp : (x + 1 / 2) * (2 * u + 2 / 3 * u ^ 3) =
        1 + 1 / (3 * (2 * x + 1) ^ 2) := by
      rw [hx_half_u]
      dsimp [u]
      field_simp [(show (2 * x + 1 : ℝ) ≠ 0 by linarith)]
    linarith
  have hstep2 : 1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤ 1 / (3 * (2 * x + 1) ^ 2) := by
    have hpos1 : 0 < 12 * x + 1 := by linarith
    have hpos2 : 0 < 12 * (x + 1) + 1 := by linarith
    have hpos3 : 0 < 3 * (2 * x + 1) ^ 2 := by positivity
    have hdiff : 1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) =
        12 / ((12 * x + 1) * (12 * (x + 1) + 1)) := by
      field_simp [hpos1.ne', hpos2.ne']
      ring
    have hcmp : 12 / ((12 * x + 1) * (12 * (x + 1) + 1)) ≤ 1 / (3 * (2 * x + 1) ^ 2) := by
      rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) hpos3]
      nlinarith
    linarith [hdiff, hcmp]
  exact hstep2.trans hstep1

private lemma log_realStirlingRatio_tail_ge {x : ℝ} (hx : 1 ≤ x) (N : ℕ) (hN : 2 ≤ N) :
    -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) ≤ Real.log (realStirlingRatio (x + N)) := by
  let M : ℕ := ⌊x⌋₊ + N
  let r : ℝ := x - (⌊x⌋₊ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)
  have hM2 : 2 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_eq : x + N = (M : ℝ) + r := by
    dsimp [M, r]; push_cast; ring
  have hy_pos : 0 < x + N := by linarith
  have hGamma_ge : Real.log (Nat.factorial M : ℝ) + r * Real.log (M : ℝ) ≤
      Real.log (Real.Gamma (x + N + 1)) := by
    rw [hy_eq, show (M : ℝ) + r + 1 = ((M + 1 : ℕ) : ℝ) + r by push_cast; ring]
    rcases eq_or_lt_of_le hr0 with hr_zero | hr_pos
    · rw [← hr_zero, add_zero, zero_mul, add_zero,
        show ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
    · have hfeq : ∀ {y : ℝ}, 0 < y → (Real.log ∘ Real.Gamma) (y + 1) =
          (Real.log ∘ Real.Gamma) y + Real.log y := fun {y} hy => by
        simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
          Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne']
        ring
      have hconv := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma hfeq
        (by omega : 2 ≤ M + 1) hr_pos
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hconv
      rw [Real.Gamma_nat_eq_factorial] at hconv
      simpa [Nat.cast_add, Nat.cast_one] using hconv
  have hstirling_fac := Stirling.le_factorial_stirling M
  have hfac_log : Real.log (Real.sqrt (2 * π * M) * (M / Real.exp 1) ^ M) ≤
      Real.log (Nat.factorial M : ℝ) :=
    Real.log_le_log (by positivity) hstirling_fac
  have hsqrt_M : 0 < Real.sqrt (2 * π * M) := Real.sqrt_pos.mpr (by positivity)
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden_pos : 0 < Real.sqrt (2 * π * (x + N)) * ((x + N) / Real.exp 1) ^ (x + N) := by
    positivity
  have hlog_ratio : Real.log (realStirlingRatio (x + N)) =
      Real.log (Real.Gamma (x + N + 1)) -
        (1 / 2 * Real.log (2 * π * (x + N)) + (x + N) * (Real.log (x + N) - 1)) := by
    dsimp [realStirlingRatio]
    rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' hden_pos.ne',
      Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      Real.sqrt_eq_rpow, Real.log_rpow (by positivity),
      Real.log_rpow (by positivity), Real.log_div hy_pos.ne' he_pos.ne', Real.log_exp]
  have hlog_M : Real.log (Real.sqrt (2 * π * M) * (M / Real.exp 1) ^ M) =
      1 / 2 * Real.log (2 * π * M) + (M : ℝ) * (Real.log M - 1) := by
    rw [Real.log_mul hsqrt_M.ne' (by positivity), Real.sqrt_eq_rpow,
      Real.log_rpow (by positivity), Real.log_pow,
      Real.log_div hM_pos.ne' he_pos.ne', Real.log_exp]
  have h1p : Real.log ((x + N) / M) ≤ r / M := by
    have hdiv_eq : (x + N) / M = 1 + r / M := by
      rw [hy_eq]; field_simp [hM_pos.ne']
    have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + N) / M)
    linarith [hdiv_eq]
  have hlog_2pi_diff : Real.log (2 * π * M) - Real.log (2 * π * (x + N)) =
      -Real.log ((x + N) / M) := by
    rw [← Real.log_div (by positivity) (by positivity), ← Real.log_inv]
    congr 1
    field_simp [Real.pi_ne_zero, hM_pos.ne', hy_pos.ne']
  have hlog_xM_diff : Real.log M - Real.log (x + N) = -Real.log ((x + N) / M) := by
    rw [← Real.log_div hM_pos.ne' hy_pos.ne', ← Real.log_inv]
    congr 1
    field_simp [hM_pos.ne', hy_pos.ne']
  have hcomb : Real.log (realStirlingRatio (x + N)) ≥
      r - (x + N + 1 / 2) * Real.log ((x + N) / M) := by
    have hM_r_eq : (M : ℝ) + r = x + N := hy_eq.symm
    have hstep : 1 / 2 * Real.log (2 * π * M) + (M : ℝ) * (Real.log M - 1) + r * Real.log M -
        (1 / 2 * Real.log (2 * π * (x + N)) + (x + N) * (Real.log (x + N) - 1)) =
        r - (x + N + 1 / 2) * Real.log ((x + N) / M) := by
      calc 1 / 2 * Real.log (2 * π * M) + (M : ℝ) * (Real.log M - 1) + r * Real.log M -
            (1 / 2 * Real.log (2 * π * (x + N)) + (x + N) * (Real.log (x + N) - 1))
          = 1 / 2 * (Real.log (2 * π * M) - Real.log (2 * π * (x + N))) +
              (((M : ℝ) + r) * Real.log M - (x + N) * Real.log (x + N)) +
              ((x + N) - (M : ℝ)) := by ring
        _ = 1 / 2 * (Real.log (2 * π * M) - Real.log (2 * π * (x + N))) +
              (x + N) * (Real.log M - Real.log (x + N)) + r := by
            rw [hM_r_eq, hy_eq]; ring
        _ = 1 / 2 * (-Real.log ((x + N) / M)) + (x + N) * (-Real.log ((x + N) / M)) + r := by
              rw [hlog_2pi_diff, hlog_xM_diff]
        _ = r - (x + N + 1 / 2) * Real.log ((x + N) / M) := by ring
    linarith [hlog_ratio, hGamma_ge, hfac_log, hlog_M, hstep]
  have hmul_le : (x + N + 1 / 2) * Real.log ((x + N) / M) ≤ (x + N + 1 / 2) * (r / M) :=
    mul_le_mul_of_nonneg_left h1p (by positivity)
  have hr_rem : r - (x + N + 1 / 2) * (r / M) = -(r * (r + 1 / 2)) / M := by
    rw [hy_eq]; field_simp [hM_pos.ne']; ring
  have hnum_le : r * (r + 1 / 2) ≤ 2 := by nlinarith
  have hdiv_ge : -(2 : ℝ) / (M : ℝ) ≤ -(r * (r + 1 / 2)) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hM_pos.le
  linarith [hcomb, hmul_le, hr_rem, hdiv_ge]

/-- Continuous Stirling lower bound: for all real `x ≥ 1`,
`√(2π x) * (x / e)^x * exp(1 / (12x + 1)) ≤ Γ(x + 1)`. -/
theorem real_Gamma_stirling_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x * Real.exp (1 / (12 * x + 1)) ≤
      Real.Gamma (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hrx : 0 < realStirlingRatio x := realStirlingRatio_pos hx0
  have hsqrt_x : 0 < Real.sqrt (2 * π * x) := Real.sqrt_pos.mpr (by positivity)
  have hpow_x : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (by positivity) x
  suffices hlog : 1 / (12 * x + 1) ≤ Real.log (realStirlingRatio x) by
    have hexp : Real.exp (1 / (12 * x + 1)) ≤ realStirlingRatio x :=
      (Real.le_log_iff_exp_le hrx).mp hlog
    have hmul := mul_le_mul_of_nonneg_left hexp (mul_pos hsqrt_x hpow_x).le
    dsimp [realStirlingRatio] at hmul
    rwa [mul_div_cancel₀ _ (mul_pos hsqrt_x hpow_x).ne'] at hmul
  have hmono : ∀ N : ℕ, Real.log (realStirlingRatio (x + N)) - 1 / (12 * (x + N) + 1) ≤
      Real.log (realStirlingRatio x) - 1 / (12 * x + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := log_realStirlingRatio_step_diff (x := x + N) (by linarith)
      rw [show x + (N + 1 : ℕ) = x + N + 1 by push_cast; ring]
      linarith
  have htend : Tendsto (fun N : ℕ => -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) - 1 / (12 * (x + N) + 1))
      atTop (𝓝 0) := by
    have hden1 : Tendsto (fun N : ℕ => ((⌊x⌋₊ + N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat ⌊x⌋₊).congr (fun _ => add_comm _ _))
    have h1 : Tendsto (fun N : ℕ => -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := -(2 : ℝ))).div_atTop hden1
    have hden2 : Tendsto (fun N : ℕ => 12 * (x + (N : ℝ)) + 1) atTop atTop :=
      (((tendsto_const_nhds (x := x)).add_atTop tendsto_natCast_atTop_atTop).const_mul_atTop
        (by positivity : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun N : ℕ => 1 / (12 * (x + N) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden2
    simpa only [sub_zero] using h1.sub h2
  have hle_event : ∀ᶠ N : ℕ in atTop,
      -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) - 1 / (12 * (x + N) + 1) ≤
        Real.log (realStirlingRatio x) - 1 / (12 * x + 1) := by
    rw [eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    exact (sub_le_sub_right (log_realStirlingRatio_tail_ge hx N hN) _).trans (hmono N)
  have h0 : (0 : ℝ) ≤ Real.log (realStirlingRatio x) - 1 / (12 * x + 1) :=
    le_of_tendsto htend hle_event
  linarith

/-! ### 2. Lower Bound on `ζ(1 + p) * (2 - 2^{-p}) * Γ(p + 1) / π` -/

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s) := Real.summable_one_div_nat_rpow.mpr hs
  rw [← summable_nat_add_iff 1] at h1
  refine h1.congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_neg (by positivity)]

private lemma riemannZeta_re_of_one_lt {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hsC]
  have hsumm : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)) := by
    rw [← summable_norm_iff]
    have hnorm : (fun n : ℕ => ‖(1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ)‖) =
        fun n : ℕ => ((n : ℝ) + 1) ^ (-s) := by
      ext n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [norm_div, norm_one, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.ofReal_re, one_div, Real.rpow_neg hpos.le]
    rw [hnorm]
    exact summable_nat_add_one_rpow_neg hs
  rw [Complex.re_tsum hsumm]
  refine tsum_congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpos.le s, one_div, ← Complex.ofReal_inv, Complex.ofReal_re,
    Real.rpow_neg hpos.le]

private lemma riemannZeta_tail_lower {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 + p))) + ((N : ℝ) + 1) ^ (-p) / p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re := by
  have hp0 : 0 < p := by linarith
  have h1p : 1 < 1 + p := by linarith
  rw [riemannZeta_re_of_one_lt h1p]
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + p))) :=
    summable_nat_add_one_rpow_neg h1p
  rw [← hsumm.sum_add_tsum_nat_add N]
  have hbern_ineq : ∀ u : ℝ, 0 ≤ u → u < 1 → 1 - p * u ≤ (1 - u) ^ p := by
    intro u hu0 hu1
    let ψ : ℝ → ℝ := fun t => (1 - t) ^ p - (1 - p * t)
    have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
        HasDerivAt ψ (p * (1 - (1 - t) ^ (p - 1))) t := by
      intro t ht
      have hd1 := Real.hasDerivAt_one_sub_rpow p ht.2
      have hd2 : HasDerivAt (fun t : ℝ => 1 - p * t) (-p) t := by
        simpa using ((hasDerivAt_id t).const_mul p).const_sub (1 : ℝ)
      exact (hd1.sub hd2).congr_deriv (by ring)
    have hmono : MonotoneOn ψ (Ico 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          have hle1 : (1 - t) ^ (p - 1) ≤ 1 :=
            Real.rpow_le_one (by linarith [ht'.2]) (by linarith [ht'.1]) (by linarith)
          nlinarith)
    have h0 := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
    dsimp [ψ] at h0
    simp only [sub_zero, Real.one_rpow, mul_zero, sub_self] at h0
    linarith
  have hbern : ∀ n : ℕ,
      (((n + N : ℕ) : ℝ) + 1) ^ (-p) - (((n + N + 1 : ℕ) : ℝ) + 1) ^ (-p) ≤
        p * (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)) := by
    intro n
    let k : ℝ := ((n + N : ℕ) : ℝ) + 1
    have hk_pos : 0 < k := by positivity
    have hk1_pos : 0 < k + 1 := by positivity
    have h1 : 1 - p / (k + 1) ≤ (k / (k + 1)) ^ p := by
      have hratio : 1 - 1 / (k + 1) = k / (k + 1) := by field_simp [hk1_pos.ne']; ring
      have hb := hbern_ineq (1 / (k + 1)) (by positivity)
        (div_lt_one hk1_pos |>.mpr (by linarith))
      rw [hratio] at hb
      simpa only [mul_one_div] using hb
    rw [Real.div_rpow hk_pos.le hk1_pos.le] at h1
    have hdiv_eq : k ^ p / (k + 1) ^ p = k ^ p * (k + 1) ^ (-p) := by
      rw [Real.rpow_neg hk1_pos.le p, div_eq_mul_inv]
    have hstep : 1 - k ^ p * (k + 1) ^ (-p) ≤ p / (k + 1) := by
      linarith [h1, hdiv_eq]
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hk_pos.le (-p))
    have hlhs : k ^ (-p) * (1 - k ^ p * (k + 1) ^ (-p)) = k ^ (-p) - (k + 1) ^ (-p) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero,
        one_mul]
    have hrhs : k ^ (-p) * (p / (k + 1)) ≤ p * k ^ (-(1 + p)) := by
      have h1_le : k ≤ k + 1 := by linarith
      have hk_inv : (k + 1)⁻¹ ≤ k⁻¹ := inv_anti₀ hk_pos h1_le
      calc k ^ (-p) * (p / (k + 1))
          = p * (k ^ (-p) * (k + 1)⁻¹) := by ring
        _ ≤ p * (k ^ (-p) * k⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hk_inv (Real.rpow_nonneg hk_pos.le (-p))) hp0.le
        _ = p * k ^ (-(1 + p)) := by
            rw [← Real.rpow_neg_one k, ← Real.rpow_add hk_pos]
            congr 2; ring
    have hk_succ : (((n + N + 1 : ℕ) : ℝ) + 1) = k + 1 := by push_cast [k]; ring
    rw [hk_succ]
    change k ^ (-p) - (k + 1) ^ (-p) ≤ p * k ^ (-(1 + p))
    linarith [hlhs, hmul, hrhs]
  have hsumm_tail : Summable (fun n : ℕ => (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p))) :=
    (summable_nat_add_iff N).mpr hsumm
  have hsum_partial : ∀ M : ℕ, ((N : ℝ) + 1) ^ (-p) - (((M + N : ℕ) : ℝ) + 1) ^ (-p) ≤
      p * ∑ n ∈ Finset.range M, (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)) := by
    intro M
    have hsum_le : ∑ n ∈ Finset.range M,
          ((((n + N : ℕ) : ℝ) + 1) ^ (-p) - (((n + N + 1 : ℕ) : ℝ) + 1) ^ (-p)) ≤
        p * ∑ n ∈ Finset.range M, (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => hbern n
    have htele : ∑ n ∈ Finset.range M,
          ((((n + N : ℕ) : ℝ) + 1) ^ (-p) - (((n + N + 1 : ℕ) : ℝ) + 1) ^ (-p)) =
        ((N : ℝ) + 1) ^ (-p) - (((M + N : ℕ) : ℝ) + 1) ^ (-p) := by
      have h := Finset.sum_range_sub'
        (fun m : ℕ => (((m + N : ℕ) : ℝ) + 1) ^ (-p)) M
      simpa [Nat.add_right_comm] using h
    linarith [hsum_le, htele]
  have htend_zero : Tendsto (fun M : ℕ => ((N : ℝ) + 1) ^ (-p) -
      (((M + N : ℕ) : ℝ) + 1) ^ (-p)) atTop (𝓝 (((N : ℝ) + 1) ^ (-p))) := by
    have hinv : Tendsto (fun M : ℕ => (((M + N : ℕ) : ℝ) + 1) ^ (-p)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun M : ℕ => (((M + N : ℕ) : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))
      exact (tendsto_rpow_neg_atTop hp0).comp hcomp
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have htend_rhs : Tendsto (fun M : ℕ =>
      p * ∑ n ∈ Finset.range M, (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)))
      atTop (𝓝 (p * ∑' n : ℕ, (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)))) :=
    tendsto_const_nhds.mul hsumm_tail.hasSum.tendsto_sum_nat
  have hle_lim := le_of_tendsto_of_tendsto htend_zero htend_rhs (Eventually.of_forall hsum_partial)
  have htail_le : ((N : ℝ) + 1) ^ (-p) / p ≤ ∑' n : ℕ, (((n + N : ℕ) : ℝ) + 1) ^ (-(1 + p)) := by
    rw [div_le_iff₀ hp0]
    simpa [mul_comm] using hle_lim
  exact add_le_add le_rfl htail_le

private lemma rpow_neg_ge_of_pow_le {k num den : ℕ} (hk : 1 ≤ k) (hden : 0 < den)
    {q : ℝ} (hq : 0 < q) (hpow : (k : ℝ) ^ num * q ^ den ≤ 1) :
    q ≤ (k : ℝ) ^ (-((num : ℝ) / den)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [Real.rpow_neg hk_pos.le, le_inv_comm₀ hq (Real.rpow_pos_of_pos hk_pos _)]
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hk_pos.le _) (inv_pos.mpr hq).le hden.ne']
  have hpow_lhs : ((k : ℝ) ^ ((num : ℝ) / den)) ^ den = (k : ℝ) ^ num := by
    rw [← Real.rpow_natCast ((k : ℝ) ^ ((num : ℝ) / den)) den, ← Real.rpow_mul hk_pos.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hden.ne'), Real.rpow_natCast]
  rw [hpow_lhs]
  calc (k : ℝ) ^ num
      = (k : ℝ) ^ num * q ^ den * q⁻¹ ^ den := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
    _ ≤ 1 * q⁻¹ ^ den := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = q⁻¹ ^ den := one_mul _

private lemma two_rpow_neg_le_of_pow_ge {num den : ℕ} (hden : 0 < den)
    {q : ℝ} (hq : 0 < q) (hpow : 1 ≤ (2 : ℝ) ^ num * q ^ den) :
    (2 : ℝ) ^ (-((num : ℝ) / den)) ≤ q := by
  have h2_pos : (0 : ℝ) < (2 : ℝ) := two_pos
  rw [Real.rpow_neg h2_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos h2_pos _) hq]
  rw [← pow_le_pow_iff_left₀ (inv_pos.mpr hq).le (Real.rpow_nonneg h2_pos.le _) hden.ne']
  have hpow_rhs : ((2 : ℝ) ^ ((num : ℝ) / den)) ^ den = (2 : ℝ) ^ num := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((num : ℝ) / den)) den, ← Real.rpow_mul h2_pos.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hden.ne'), Real.rpow_natCast]
  rw [hpow_rhs]
  calc q⁻¹ ^ den
      = 1 * q⁻¹ ^ den := (one_mul _).symm
    _ ≤ ((2 : ℝ) ^ num * q ^ den) * q⁻¹ ^ den :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (2 : ℝ) ^ num := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]

private lemma rpow_neg_frac_le {k num den : ℕ} (hk : 1 ≤ k) (hden : 0 < den)
    (q : ℝ) (hq : 0 < q) (hpow : (k : ℝ) ^ num * q ^ den ≤ 1)
    {e : ℝ} (he : e = (num : ℝ) / den) :
    q ≤ (k : ℝ) ^ (-e) := by
  subst he
  exact rpow_neg_ge_of_pow_le hk hden hq hpow

private lemma two_rpow_neg_frac_ge {num den : ℕ} (hden : 0 < den)
    (q : ℝ) (hq : 0 < q) (hpow : 1 ≤ (2 : ℝ) ^ num * q ^ den)
    {e : ℝ} (he : e = (num : ℝ) / den) :
    (2 : ℝ) ^ (-e) ≤ q := by
  subst he
  exact two_rpow_neg_le_of_pow_ge hden hq hpow

private lemma riemannZeta_re_antitone {p b : ℝ} (hp : 1 ≤ p) (hpb : p ≤ b) :
    (riemannZeta ((1 + b : ℝ) : ℂ)).re ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re := by
  have h1p : 1 < 1 + p := by linarith
  have h1b : 1 < 1 + b := by linarith
  rw [riemannZeta_re_of_one_lt h1p, riemannZeta_re_of_one_lt h1b]
  have hsumm_p : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + p))) :=
    summable_nat_add_one_rpow_neg h1p
  have hsumm_b : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + b))) :=
    summable_nat_add_one_rpow_neg h1b
  exact Summable.tsum_le_tsum (fun n => by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hsumm_b hsumm_p

private lemma zeta_gamma_factor_ge_one_of_bounds {p a hz h2 he : ℝ}
    (ha : 1 ≤ a) (hpa : a ≤ p)
    (hz_le : hz ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re) (hz_nn : 0 ≤ hz)
    (h2_le : (2 : ℝ) ^ (-p) ≤ h2) (h2_le2 : h2 ≤ 2)
    (he_le : he ≤ Real.exp (1 / (12 * p + 1))) (he_nn : 0 ≤ he)
    (hcheck : 2 * (3.1416 : ℝ) ≤ a * (hz * (2 - h2) * he) ^ 2) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by
  have hp1 : 1 ≤ p := ha.trans hpa
  have hp0 : 0 < p := by linarith
  have h2sub_ge : 2 - h2 ≤ 2 - 2 ^ (-p) := by linarith
  have hstir := real_Gamma_stirling_lower hp1
  have hfac_sq : 2 * π ≤ p * ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
      Real.exp (1 / (12 * p + 1))) ^ 2 := by
    have h2pi_lt : 2 * π ≤ 2 * (3.1416 : ℝ) := by nlinarith [Real.pi_lt_d4]
    have hprod_le : hz * (2 - h2) * he ≤
        (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.exp (1 / (12 * p + 1)) := by
      have h1 : 0 ≤ 2 - h2 := by linarith
      exact mul_le_mul (mul_le_mul hz_le h2sub_ge h1 (hz_nn.trans hz_le)) he_le he_nn
        (mul_nonneg (hz_nn.trans hz_le) (h1.trans h2sub_ge))
    have hsq_le : (hz * (2 - h2) * he) ^ 2 ≤
        ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.exp (1 / (12 * p + 1))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg hz_nn (by linarith)) he_nn) hprod_le 2
    exact h2pi_lt.trans (hcheck.trans (mul_le_mul hpa hsq_le (by positivity) hp0.le))
  have hfac_ge_one : 1 ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
      Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1)) := by
    have hsq : 1 ^ 2 ≤ ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
        Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1))) ^ 2 := by
      rw [one_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        show ((riemannZeta ((1 + p : ℝ) : ℂ)).re ^ 2 * (2 - 2 ^ (-p)) ^ 2 * (p / (2 * π)) *
            Real.exp (1 / (12 * p + 1)) ^ 2) =
          (p * ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
            Real.exp (1 / (12 * p + 1))) ^ 2) / (2 * π) by ring]
      exact (one_le_div (by positivity)).mpr hfac_sq
    have hnn : 0 ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
        Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hz_nn.trans hz_le) (by linarith))
        (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    nlinarith
  have hsqrt_id : Real.sqrt (2 * π * p) / π = 2 * Real.sqrt (p / (2 * π)) := by
    have h1 : Real.sqrt (2 * π * p) = 2 * π * Real.sqrt (p / (2 * π)) := by
      have hsq : Real.sqrt (2 * π * p) ^ 2 = (2 * π * Real.sqrt (p / (2 * π))) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [Real.pi_ne_zero]
      have hnonneg1 : 0 ≤ Real.sqrt (2 * π * p) := Real.sqrt_nonneg _
      have hnonneg2 : 0 ≤ 2 * π * Real.sqrt (p / (2 * π)) := by positivity
      nlinarith
    rw [h1]
    field_simp [Real.pi_ne_zero]
  have hre_alg : (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
      Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1)) * (2 * (p / Real.exp 1) ^ p) =
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
        ((Real.sqrt (2 * π * p) * (p / Real.exp 1) ^ p * Real.exp (1 / (12 * p + 1))) / π) := by
    calc (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
          Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1)) * (2 * (p / Real.exp 1) ^ p)
        = (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
            ((2 * Real.sqrt (p / (2 * π))) * (p / Real.exp 1) ^ p *
              Real.exp (1 / (12 * p + 1))) := by ring
      _ = (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
            ((Real.sqrt (2 * π * p) / π) * (p / Real.exp 1) ^ p *
              Real.exp (1 / (12 * p + 1))) := by rw [← hsqrt_id]
      _ = (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
            ((Real.sqrt (2 * π * p) * (p / Real.exp 1) ^ p *
              Real.exp (1 / (12 * p + 1))) / π) := by ring
  calc 2 * (p / Real.exp 1) ^ p
      = 1 * (2 * (p / Real.exp 1) ^ p) := (one_mul _).symm
    _ ≤ ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
          Real.sqrt (p / (2 * π)) * Real.exp (1 / (12 * p + 1))) * (2 * (p / Real.exp 1) ^ p) :=
        mul_le_mul_of_nonneg_right hfac_ge_one (by positivity)
    _ = (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) *
          ((Real.sqrt (2 * π * p) * (p / Real.exp 1) ^ p * Real.exp (1 / (12 * p + 1))) / π) :=
        hre_alg
    _ ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * (Real.Gamma (p + 1) / π) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hstir Real.pi_pos.le) ?_
        exact mul_nonneg (hz_nn.trans hz_le) (by linarith)
    _ = (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by ring

private lemma zeta_gamma_sq_factor_ge_one_of_interval {p a b : ℝ}
    (ha : 1 ≤ a) (hpa : a ≤ p) (hpb : p ≤ b)
    (hz : ℝ) (hz_le : hz ≤ (riemannZeta ((1 + b : ℝ) : ℂ)).re) (hz_nn : 0 ≤ hz)
    (h2 : ℝ) (h2_le : (2 : ℝ) ^ (-a) ≤ h2) (h2_le2 : h2 ≤ 2)
    (hcheck : 2 * (3.1416 : ℝ) ≤ a * (hz * (2 - h2) * (1 + 1 / (12 * b + 1))) ^ 2) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by
  have hp1 : 1 ≤ p := ha.trans hpa
  have hb0 : 0 < b := by linarith
  have hz_ge : hz ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re :=
    hz_le.trans (riemannZeta_re_antitone hp1 hpb)
  have h2p_le : (2 : ℝ) ^ (-p) ≤ h2 :=
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans h2_le
  have hexp_ge : 1 + 1 / (12 * b + 1) ≤ Real.exp (1 / (12 * p + 1)) := by
    have hinv : 1 / (12 * b + 1) ≤ 1 / (12 * p + 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith [Real.add_one_le_exp (1 / (12 * p + 1))]
  exact zeta_gamma_factor_ge_one_of_bounds ha hpa hz_ge hz_nn h2p_le h2_le2 hexp_ge
    (by positivity) hcheck

/-- For every real `p ≥ 1`,
`2 * (p / e)^p ≤ Re(ζ(1 + p)) * (2 - 2^{-p}) * Γ(p + 1) / π`. -/
theorem zeta_gamma_factor_ge_one {p : ℝ} (hp : 1 ≤ p) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by
  have hz_sum5 : ∀ (b : ℝ) (hb : 1 ≤ b) (q2 q3 q4 q5 qt : ℝ),
      q2 ≤ (2 : ℝ) ^ (-(1 + b)) → q3 ≤ (3 : ℝ) ^ (-(1 + b)) →
      q4 ≤ (4 : ℝ) ^ (-(1 + b)) → q5 ≤ (5 : ℝ) ^ (-(1 + b)) →
      qt ≤ (6 : ℝ) ^ (-b) →
      1 + q2 + q3 + q4 + q5 + qt / b ≤ (riemannZeta ((1 + b : ℝ) : ℂ)).re := by
    intro b hb q2 q3 q4 q5 qt hq2 hq3 hq4 hq5 hqt
    have htail := riemannZeta_tail_lower hb 5
    have hsum : ∑ n ∈ Finset.range 5, ((n : ℝ) + 1) ^ (-(1 + b)) =
        1 + (2 : ℝ) ^ (-(1 + b)) + (3 : ℝ) ^ (-(1 + b)) +
          (4 : ℝ) ^ (-(1 + b)) + (5 : ℝ) ^ (-(1 + b)) := by
      simp [Finset.sum_range_succ]; norm_num
    have hqt' : qt / b ≤ ((5 : ℝ) + 1) ^ (-b) / b := by
      rw [show (5 : ℝ) + 1 = 6 by norm_num]
      exact div_le_div_of_nonneg_right hqt (by linarith)
    linarith [htail, hsum, hqt']
  by_cases h1615 : p ≤ 16 / 15
  · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 1) (b := 16 / 15) le_rfl hp h1615
      (1 + 119 / 500 + 103 / 1000 + 7 / 125 + 7 / 200 + (147 / 1000) / (16 / 15))
      (hz_sum5 (16 / 15) (by norm_num) (119 / 500) (103 / 1000) (7 / 125) (7 / 200) (147 / 1000)
        (rpow_neg_frac_le (k := 2) (num := 31) (den := 15) (by omega) (by omega)
          (119 / 500) (by norm_num) (by norm_num) (by norm_num))
        (rpow_neg_frac_le (k := 3) (num := 31) (den := 15) (by omega) (by omega)
          (103 / 1000) (by norm_num) (by norm_num) (by norm_num))
        (rpow_neg_frac_le (k := 4) (num := 31) (den := 15) (by omega) (by omega)
          (7 / 125) (by norm_num) (by norm_num) (by norm_num))
        (rpow_neg_frac_le (k := 5) (num := 31) (den := 15) (by omega) (by omega)
          (7 / 200) (by norm_num) (by norm_num) (by norm_num))
        (rpow_neg_frac_le (k := 6) (num := 16) (den := 15) (by omega) (by omega)
          (147 / 1000) (by norm_num) (by norm_num) (by norm_num)))
      (by norm_num) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  · by_cases h76 : p ≤ 7 / 6
    · have htail := riemannZeta_tail_lower (p := 7 / 6) (by norm_num) 6
      have hsum : ∑ n ∈ Finset.range 6, ((n : ℝ) + 1) ^ (-(1 + (7 / 6 : ℝ))) =
          1 + (2 : ℝ) ^ (-(13 / 6 : ℝ)) + (3 : ℝ) ^ (-(13 / 6 : ℝ)) +
            (4 : ℝ) ^ (-(13 / 6 : ℝ)) + (5 : ℝ) ^ (-(13 / 6 : ℝ)) + (6 : ℝ) ^ (-(13 / 6 : ℝ)) := by
        simp [Finset.sum_range_succ]; norm_num
      have hz_le : 1 + 111 / 500 + 23 / 250 + 49 / 1000 + 3 / 100 + 1 / 50 +
          (103 / 1000) / (7 / 6 : ℝ) ≤ (riemannZeta ((1 + (7 / 6 : ℝ) : ℝ) : ℂ)).re := by
        have h2 := rpow_neg_frac_le (k := 2) (num := 13) (den := 6) (by omega) (by omega)
          (111 / 500) (by norm_num) (by norm_num) (e := (13 / 6 : ℝ)) (by norm_num)
        have h3 := rpow_neg_frac_le (k := 3) (num := 13) (den := 6) (by omega) (by omega)
          (23 / 250) (by norm_num) (by norm_num) (e := (13 / 6 : ℝ)) (by norm_num)
        have h4 := rpow_neg_frac_le (k := 4) (num := 13) (den := 6) (by omega) (by omega)
          (49 / 1000) (by norm_num) (by norm_num) (e := (13 / 6 : ℝ)) (by norm_num)
        have h5 := rpow_neg_frac_le (k := 5) (num := 13) (den := 6) (by omega) (by omega)
          (3 / 100) (by norm_num) (by norm_num) (e := (13 / 6 : ℝ)) (by norm_num)
        have h6 := rpow_neg_frac_le (k := 6) (num := 13) (den := 6) (by omega) (by omega)
          (1 / 50) (by norm_num) (by norm_num) (e := (13 / 6 : ℝ)) (by norm_num)
        have ht := rpow_neg_frac_le (k := 7) (num := 7) (den := 6) (by omega) (by omega)
          (103 / 1000) (by norm_num) (by norm_num) (e := (7 / 6 : ℝ)) (by norm_num)
        have ht' : (103 / 1000 : ℝ) / (7 / 6) ≤ ((6 : ℝ) + 1) ^ (-(7 / 6 : ℝ)) / (7 / 6) := by
          rw [show (6 : ℝ) + 1 = 7 by norm_num]
          exact div_le_div_of_nonneg_right ht (by norm_num)
        linarith [htail, hsum, h2, h3, h4, h5, h6, ht']
      refine zeta_gamma_sq_factor_ge_one_of_interval (a := 16 / 15) (b := 7 / 6) (by norm_num)
        (le_of_not_ge h1615) h76 _ hz_le (by norm_num) (239 / 500)
        (two_rpow_neg_frac_ge (num := 16) (den := 15) (by omega) (239 / 500)
          (by norm_num) (by norm_num) (by norm_num))
        (by norm_num) (by norm_num)
    · by_cases h54 : p ≤ 5 / 4
      · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 7 / 6) (b := 5 / 4) (by norm_num)
          (le_of_not_ge h76) h54
          (1 + 21 / 100 + 21 / 250 + 11 / 250 + 13 / 500 + (53 / 500) / (5 / 4))
          (hz_sum5 (5 / 4) (by norm_num) (21 / 100) (21 / 250) (11 / 250) (13 / 500) (53 / 500)
            (rpow_neg_frac_le (k := 2) (num := 9) (den := 4) (by omega) (by omega)
              (21 / 100) (by norm_num) (by norm_num) (by norm_num))
            (rpow_neg_frac_le (k := 3) (num := 9) (den := 4) (by omega) (by omega)
              (21 / 250) (by norm_num) (by norm_num) (by norm_num))
            (rpow_neg_frac_le (k := 4) (num := 9) (den := 4) (by omega) (by omega)
              (11 / 250) (by norm_num) (by norm_num) (by norm_num))
            (rpow_neg_frac_le (k := 5) (num := 9) (den := 4) (by omega) (by omega)
              (13 / 500) (by norm_num) (by norm_num) (by norm_num))
            (rpow_neg_frac_le (k := 6) (num := 5) (den := 4) (by omega) (by omega)
              (53 / 500) (by norm_num) (by norm_num) (by norm_num)))
          (by norm_num) (223 / 500)
          (two_rpow_neg_frac_ge (num := 7) (den := 6) (by omega) (223 / 500)
            (by norm_num) (by norm_num) (by norm_num))
          (by norm_num) (by norm_num)
      · by_cases h75 : p ≤ 7 / 5
        · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 5 / 4) (b := 7 / 5) (by norm_num)
            (le_of_not_ge h54) h75
            (1 + 189 / 1000 + 71 / 1000 + 7 / 200 + 21 / 1000 + (81 / 1000) / (7 / 5))
            (hz_sum5 (7 / 5) (by norm_num) (189 / 1000) (71 / 1000) (7 / 200) (21 / 1000)
              (81 / 1000)
              (rpow_neg_frac_le (k := 2) (num := 12) (den := 5) (by omega) (by omega)
                (189 / 1000) (by norm_num) (by norm_num) (by norm_num))
              (rpow_neg_frac_le (k := 3) (num := 12) (den := 5) (by omega) (by omega)
                (71 / 1000) (by norm_num) (by norm_num) (by norm_num))
              (rpow_neg_frac_le (k := 4) (num := 12) (den := 5) (by omega) (by omega)
                (7 / 200) (by norm_num) (by norm_num) (by norm_num))
              (rpow_neg_frac_le (k := 5) (num := 12) (den := 5) (by omega) (by omega)
                (21 / 1000) (by norm_num) (by norm_num) (by norm_num))
              (rpow_neg_frac_le (k := 6) (num := 7) (den := 5) (by omega) (by omega)
                (81 / 1000) (by norm_num) (by norm_num) (by norm_num)))
            (by norm_num) (421 / 1000)
            (two_rpow_neg_frac_ge (num := 5) (den := 4) (by omega) (421 / 1000)
              (by norm_num) (by norm_num) (by norm_num))
            (by norm_num) (by norm_num)
        · by_cases h53 : p ≤ 5 / 3
          · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 7 / 5) (b := 5 / 3) (by norm_num)
              (le_of_not_ge h75) h53
              (1 + 157 / 1000 + 53 / 1000 + 3 / 125 + 13 / 1000 + (1 / 20) / (5 / 3))
              (hz_sum5 (5 / 3) (by norm_num) (157 / 1000) (53 / 1000) (3 / 125) (13 / 1000)
                (1 / 20)
                (rpow_neg_frac_le (k := 2) (num := 8) (den := 3) (by omega) (by omega)
                  (157 / 1000) (by norm_num) (by norm_num) (by norm_num))
                (rpow_neg_frac_le (k := 3) (num := 8) (den := 3) (by omega) (by omega)
                  (53 / 1000) (by norm_num) (by norm_num) (by norm_num))
                (rpow_neg_frac_le (k := 4) (num := 8) (den := 3) (by omega) (by omega)
                  (3 / 125) (by norm_num) (by norm_num) (by norm_num))
                (rpow_neg_frac_le (k := 5) (num := 8) (den := 3) (by omega) (by omega)
                  (13 / 1000) (by norm_num) (by norm_num) (by norm_num))
                (rpow_neg_frac_le (k := 6) (num := 5) (den := 3) (by omega) (by omega)
                  (1 / 20) (by norm_num) (by norm_num) (by norm_num)))
              (by norm_num) (379 / 1000)
              (two_rpow_neg_frac_ge (num := 7) (den := 5) (by omega) (379 / 1000)
                (by norm_num) (by norm_num) (by norm_num))
              (by norm_num) (by norm_num)
          · by_cases h2 : p ≤ 2
            · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 5 / 3) (b := 2) (by norm_num)
                (le_of_not_ge h53) h2 (1 + 1 / 8 + 1 / 27 + 1 / 64)
                (by
                  have htail := riemannZeta_tail_lower (p := 2) (by norm_num) 4
                  have hsum : ∑ n ∈ Finset.range 4, ((n : ℝ) + 1) ^ (-(1 + (2 : ℝ))) =
                      1 + 1 / 8 + 1 / 27 + 1 / 64 := by
                    simp [Finset.sum_range_succ]; norm_num
                  have ht : (0 : ℝ) ≤ ((4 : ℝ) + 1) ^ (-2 : ℝ) / 2 := by positivity
                  linarith [htail, hsum, ht])
                (by norm_num) (63 / 200)
                (two_rpow_neg_frac_ge (num := 5) (den := 3) (by omega) (63 / 200)
                  (by norm_num) (by norm_num) (by norm_num))
                (by norm_num) (by norm_num)
            · by_cases h3 : p ≤ 3
              · refine zeta_gamma_sq_factor_ge_one_of_interval (a := 2) (b := 3) (by norm_num)
                  (le_of_not_ge h2) h3 (1 + 1 / 16)
                  (by
                    have htail := riemannZeta_tail_lower (p := 3) (by norm_num) 2
                    have hsum : ∑ n ∈ Finset.range 2, ((n : ℝ) + 1) ^ (-(1 + (3 : ℝ))) =
                        1 + 1 / 16 := by
                      simp [Finset.sum_range_succ]; norm_num
                    have ht : (0 : ℝ) ≤ ((2 : ℝ) + 1) ^ (-3 : ℝ) / 3 := by positivity
                    linarith [htail, hsum, ht])
                  (by norm_num) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
              · have hp3 : 3 ≤ p := le_of_not_ge h3
                have hz_ge1 : 1 ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re := by
                  have htail := riemannZeta_tail_lower hp 1
                  have hsum : ∑ n ∈ Finset.range 1, ((n : ℝ) + 1) ^ (-(1 + p)) = 1 := by simp
                  have ht : (0 : ℝ) ≤ ((1 : ℝ) + 1) ^ (-p) / p := by positivity
                  linarith [htail, hsum, ht]
                have h2_le : (2 : ℝ) ^ (-p) ≤ 1 / 8 := by
                  have h3le : (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
                  norm_num at h3le ⊢
                  exact h3le
                exact zeta_gamma_factor_ge_one_of_bounds (a := 3) (hz := 1) (h2 := 1 / 8)
                  (he := 1) (by norm_num) hp3 hz_ge1 (by norm_num) h2_le (by norm_num)
                  (Real.one_le_exp (by positivity)) (by norm_num) (by norm_num)

end Cslib.Analysis.SpecialFunctions
