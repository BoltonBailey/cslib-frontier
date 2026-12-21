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
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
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
auxiliary real-argument lower bound combining `real_Gamma_stirling_lower` with the odd-integer
Dirichlet series identity `Re(ζ(1 + p)) * (2 - 2^{-p}) = 2 ∑' k, (2k + 1)^{-(1 + p)}`.
-/

public section

namespace Cslib.Analysis.SpecialFunctions

open scoped BigOperators Real Topology
open Complex Filter Set

/-! ### 1. Continuous Stirling Lower Bound -/

/-- The ratio `Γ(x + 1) / (√(2π x) * (x / e)^x)` for real `x`. -/
private noncomputable def realStirlingRatio (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x)

private lemma log_realStirlingRatio {x : ℝ} (hx : 0 < x) :
    Real.log (realStirlingRatio x) =
      Real.log (Real.Gamma (x + 1)) - Real.log (2 * π) / 2 - (x + 1 / 2) * Real.log x + x := by
  have hΓ : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  real_log [realStirlingRatio]

private lemma log_realStirlingRatio_step_diff {x : ℝ} (hx : 1 ≤ x) :
    1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) ≤
      Real.log (realStirlingRatio x) - Real.log (realStirlingRatio (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hΓ : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  rw [log_realStirlingRatio (by linarith), log_realStirlingRatio hx1, Real.Gamma_add_one hx1.ne',
    show Real.log (Real.Gamma (x + 1)) - Real.log (2 * π) / 2 - (x + 1 / 2) * Real.log x + x -
      (Real.log ((x + 1) * Real.Gamma (x + 1)) - Real.log (2 * π) / 2 -
        (x + 1 + 1 / 2) * Real.log (x + 1) + (x + 1)) =
      (x + 1 / 2) * Real.log ((x + 1) / x) - 1 by real_log]
  let u : ℝ := 1 / (2 * x + 1)
  have hlog_u : 2 * u + 2 / 3 * u ^ 3 ≤ Real.log ((x + 1) / x) := by
    have h := Real.sum_range_le_log_div (by positivity)
      ((div_lt_one (by linarith)).mpr (by linarith) : u < 1) 2
    rw [show (1 + u) / (1 - u) = (x + 1) / x by dsimp [u]; field_simp; ring] at h
    norm_num [Finset.sum_range_succ] at h
    dsimp only [u]
    linarith [one_div (2 * x + 1),
      show (1 / (2 * x + 1)) ^ 3 = ((2 * x + 1) ^ 3)⁻¹ by rw [one_div, inv_pow]]
  have hstep1 : 1 / (3 * (2 * x + 1) ^ 2) ≤ (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
    have : (x + 1 / 2) * (2 * u + 2 / 3 * u ^ 3) = 1 + 1 / (3 * (2 * x + 1) ^ 2) := by
      dsimp [u]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hlog_u (by positivity : 0 ≤ x + 1 / 2)]
  refine le_trans ?_ hstep1
  rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hx]

private lemma log_realStirlingRatio_tail_ge {x : ℝ} (hx : 1 ≤ x) (N : ℕ) (hN : 2 ≤ N) :
    -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) ≤ Real.log (realStirlingRatio (x + N)) := by
  let M : ℕ := ⌊x⌋₊ + N
  let r : ℝ := x - (⌊x⌋₊ : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one x)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hy_eq : x + N = M + r := by
    simp only [M, r, Nat.cast_add]
    ring
  have hM_log_nn : 0 ≤ Real.log (realStirlingRatio M) := Real.log_nonneg <|
    (one_le_div (by positivity)).mpr <| by
      simpa [Real.Gamma_nat_eq_factorial] using Stirling.le_factorial_stirling M
  have hΓ_ge : Real.log (Real.Gamma (M + 1)) + r * Real.log M ≤ Real.log (Real.Gamma (M + r + 1)) :=
    hr0.eq_or_lt.elim (fun h => by simp [← h]) fun hr_pos => by
      simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        add_right_comm] using Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
        (fun {y} hy => by
          simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
            Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm])
        (by omega : 2 ≤ M + 1) hr_pos
  have hmul := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by positivity : 0 < (x + N) / M)).trans_eq
      (by rw [hy_eq, add_div, div_self hM_pos.ne', add_sub_cancel_left]))
    (by positivity : 0 ≤ x + N + 1 / 2)
  have hrem : 0 ≤ r - (M + r + 1 / 2) * (r / M) + 2 / M :=
    nonneg_of_mul_nonneg_right (by
      rw [mul_add, mul_sub, mul_div_cancel₀ _ hM_pos.ne', mul_left_comm,
        mul_div_cancel₀ _ hM_pos.ne']
      nlinarith only [hr0, hr1]) hM_pos
  change -(2 : ℝ) / M ≤ _
  rw [neg_div, log_realStirlingRatio (by linarith), hy_eq]
  rw [log_realStirlingRatio hM_pos] at hM_log_nn
  rw [Real.log_div (by linarith) hM_pos.ne', hy_eq] at hmul
  linarith only [hM_log_nn, hΓ_ge, hmul, hrem,
    show ((M : ℝ) + r + 1 / 2) * (Real.log ((M : ℝ) + r) - Real.log (M : ℝ)) =
      ((M : ℝ) + r + 1 / 2) * Real.log ((M : ℝ) + r) - ((M : ℝ) + 1 / 2) * Real.log (M : ℝ) -
        r * Real.log (M : ℝ) by ring]

/-- Continuous Stirling lower bound: for all real `x ≥ 1`,
`√(2π x) * (x / e)^x * exp(1 / (12x + 1)) ≤ Γ(x + 1)`. -/
theorem real_Gamma_stirling_lower {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt (2 * π * x) * (x / Real.exp 1) ^ x * Real.exp (1 / (12 * x + 1)) ≤
      Real.Gamma (x + 1) := by
  suffices hlog : 1 / (12 * x + 1) ≤ Real.log (realStirlingRatio x) by
    have hΓ : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    real_log [realStirlingRatio, hlog]
  have ha : Antitone (fun N : ℕ => Real.log (realStirlingRatio (x + N)) - 1 / (12 * (x + N) + 1)) :=
    antitone_nat_of_succ_le fun N => by
      rw [Nat.cast_succ, ← add_assoc]
      linarith [log_realStirlingRatio_step_diff (x := x + N) (by linarith)]
  have htend : Tendsto (fun N : ℕ => -(2 : ℝ) / ((⌊x⌋₊ + N : ℕ) : ℝ) - 1 / (12 * (x + N) + 1))
      atTop (𝓝 0) := by
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp
        ((tendsto_add_atTop_nat ⌊x⌋₊).congr fun _ => add_comm _ _)).sub
      (tendsto_const_nhds.div_atTop <|
        (((tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop).const_mul_atTop
          (by positivity : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds))
  linarith [le_of_tendsto htend <| eventually_atTop.mpr ⟨2, fun N hN =>
    (sub_le_sub_right (log_realStirlingRatio_tail_ge hx N hN) _).trans
      (by simpa only [Nat.cast_zero, add_zero] using ha (Nat.zero_le N))⟩]

/-! ### 2. Lower Bound on `ζ(1 + p) * (2 - 2^{-p}) * Γ(p + 1) / π` -/

private lemma summable_nat_add_one_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-s)) := by
  simpa using (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-s)) 1).mpr
    (Real.summable_nat_rpow.mpr (by linarith))

private lemma riemannZeta_re_of_one_lt {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have hterm (n : ℕ) :
      (1 : ℂ) / ((n : ℂ) + 1) ^ (s : ℂ) = ((((n : ℝ) + 1) ^ (-s) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, ← Complex.ofReal_neg, Complex.ofReal_cpow (by positivity)]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Euler 2-factor identity: `Re(ζ(1 + p)) * (2 - 2^{-p}) = 2 ∑' k, (2k + 1)^{-(1 + p)}`. -/
private lemma riemannZeta_re_mul_two_sub_rpow {p : ℝ} (hp : 0 < p) :
    (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) =
      2 * ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) := by
  rw [riemannZeta_re_of_one_lt (by linarith)]
  let f : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-(1 + p))
  have hf : Summable f := summable_nat_add_one_rpow_neg (by linarith)
  have hsplit := tsum_even_add_odd
    (hf.comp_injective fun _ _ h => by omega) (hf.comp_injective fun _ _ h => by omega)
  have hodd : ∑' k : ℕ, f (2 * k + 1) = (2 : ℝ) ^ (-(1 + p)) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    dsimp [f]
    rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) by push_cast; ring,
      Real.mul_rpow (by positivity) (by positivity)]
  have h2pow : (2 : ℝ) * (2 : ℝ) ^ (-(1 + p)) = (2 : ℝ) ^ (-p) := by real_log
  rw [hodd] at hsplit
  simp only [f, Nat.cast_mul, Nat.cast_ofNat] at hsplit
  linear_combination -2 * hsplit + (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + p))) * h2pow

private lemma zeta_gamma_factor_ge_one_of_sq {p : ℝ} (hp : 1 ≤ p)
    (hZ_nn : 0 ≤ (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)))
    (hsq : 2 * π ≤ p * ((riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) *
      Real.exp (1 / (12 * p + 1))) ^ 2) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p)) * Real.Gamma (p + 1) / π := by
  set Z := (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p))
  set E := Real.exp (1 / (12 * p + 1))
  have h2pi : 2 * π ≤ Z * Real.sqrt (2 * π * p) * E := by
    have hsq' : (2 * π) ^ 2 ≤ (Z * Real.sqrt (2 * π * p) * E) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * π * p)]
      nlinarith only [hsq, Real.pi_pos]
    nlinarith only [hsq', show 0 ≤ Z * Real.sqrt (2 * π * p) * E by positivity, Real.pi_pos]
  rw [le_div_iff₀ Real.pi_pos]
  have h1 := mul_le_mul_of_nonneg_right h2pi (by positivity : 0 ≤ (p / Real.exp 1) ^ p)
  have h2 := mul_le_mul_of_nonneg_left (real_Gamma_stirling_lower hp) hZ_nn
  linarith

/-- For every real `p ≥ 1`,
`2 * (p / e)^p ≤ Re(ζ(1 + p)) * (2 - 2^{-p}) * Γ(p + 1) / π`. -/
theorem zeta_gamma_factor_ge_one {p : ℝ} (hp : 1 ≤ p) :
    2 * (p / Real.exp 1) ^ p ≤
      (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - 2 ^ (-p)) * Real.Gamma (p + 1) / π := by
  set Z := (riemannZeta ((1 + p : ℝ) : ℂ)).re * (2 - (2 : ℝ) ^ (-p))
  set E := Real.exp (1 / (12 * p + 1))
  have hZ_eq : Z = 2 * ∑' k : ℕ, (2 * (k : ℝ) + 1) ^ (-(1 + p)) :=
    riemannZeta_re_mul_two_sub_rpow (by linarith)
  have hsumm_odd : Summable (fun k : ℕ => (2 * (k : ℝ) + 1) ^ (-(1 + p))) := by
    simpa only [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using
      (summable_nat_add_one_rpow_neg (by linarith : 1 < 1 + p)).comp_injective
        (mul_right_injective₀ two_ne_zero)
  have hZ_ge2 : 2 ≤ Z := by
    have h0 := hsumm_odd.le_tsum 0 fun _ _ => by positivity
    conv_lhs at h0 => norm_num
    linarith only [hZ_eq, h0]
  refine zeta_gamma_factor_ge_one_of_sq hp (by linarith only [hZ_ge2])
    ((show 2 * π ≤ 2 * (3.1416 : ℝ) by linarith only [Real.pi_lt_d4]).trans ?_)
  by_cases h11 : p ≤ 11 / 7
  · set t : ℝ := p - 1
    have ht0 : 0 ≤ t := by linarith only [hp]
    have ht1 : t ≤ 4 / 7 := by linarith only [h11]
    have h4 : 2 * (1 + (3 : ℝ) ^ (-(1 + p)) + (5 : ℝ) ^ (-(1 + p)) + (7 : ℝ) ^ (-(1 + p))) ≤ Z := by
      have h := hsumm_odd.sum_le_tsum (Finset.range 4) fun _ _ => by positivity
      conv_lhs at h => simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
      rw [show (-p + -1 : ℝ) = -(1 + p) by ring] at h
      linarith only [hZ_eq, h]
    have h7_exp : (7 : ℝ) ≤ Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg zero_le_two 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      exact h
    have hrpow_lb {a : ℝ} (ha : 0 < a) (ha7 : a ≤ 7) : (1 - 2 * t) / a ^ 2 ≤ a ^ (-(1 + p)) := by
      have hl : Real.log a ≤ 2 := by real_log [ha7, h7_exp]
      rw [show a ^ (-(1 + p)) = Real.exp (-(Real.log a * t)) / a ^ 2 by real_log [t]]
      exact div_le_div_of_nonneg_right
        (by nlinarith [Real.add_one_le_exp (-(Real.log a * t)), mul_le_mul_of_nonneg_right hl ht0])
        (by positivity)
    have hZ_lin : 2 * (1 + (1 / 9 + 1 / 25 + 1 / 49) * (1 - 2 * t)) ≤ Z := by
      linarith only [h4, hrpow_lb (a := 3) (by positivity) (by norm_num),
        hrpow_lb (a := 5) (by positivity) (by norm_num), hrpow_lb (a := 7) (by positivity) le_rfl]
    have hE_lin : (182 - 12 * t) / 169 ≤ E := by
      linarith only [Real.add_one_le_exp (1 / (12 * p + 1)),
        ((div_le_div_iff₀ (by positivity) (by linarith only [hp])).mpr
          (by dsimp [t]; nlinarith [sq_nonneg (p - 1)]) : (13 - 12 * t) / 169 ≤ 1 / (12 * p + 1))]
    have hZE : 63 / 25 - 91 / 100 * t ≤ Z * E :=
      (by nlinarith only [ht0, sq_nonneg t] : _ ≤ _).trans
        (mul_le_mul hZ_lin hE_lin (by linarith only [ht1]) (by linarith only [hZ_ge2]))
    have hcub : 2 * (3.1416 : ℝ) ≤ p * (63 / 25 - 91 / 100 * t) ^ 2 := by
      have hrem : 0 ≤ t * (4 / 7 - t) *
          (2 * (63 / 25) * (91 / 100) - (91 / 100) ^ 2 * (11 / 7 + t)) :=
        mul_nonneg (mul_nonneg ht0 (by linarith only [ht1])) (by linarith only [ht1])
      nlinarith only [ht0, ht1, hrem, show p = 1 + t by ring]
    exact hcub.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [ht1]) hZE 2) (by linarith only [hp]))
  · nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / (12 * p + 1)),
      sq_nonneg (Z * E - 2), show 2 ≤ Z * E by
        nlinarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 1 / (12 * p + 1))]]

end Cslib.Analysis.SpecialFunctions
