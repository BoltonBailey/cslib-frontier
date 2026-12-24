/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.StarkSiegelZero.Lemmas
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Stark (1974) Lemmas 1 and 2 Specialized to Riemann's `s(s - 1)ζ(s)`

This module instantiates `Cslib.NumberTheory.StarkSiegelZero.CompletedLData`, `stark_lemma_one`,
and `stark_lemma_two` unconditionally on Riemann's entire function `s(s - 1)ζ(s)` (via
`completedRiemannZeta₀`), and verifies the exceptional-zero branch (`starkZeroFactor ≠ 1`) on an
explicit quadratic witness.

## Main definitions

* `Cslib.NumberTheory.StarkSiegelZero.riemannXiF`: `s * DirichletCharacter.LFunctionTrivChar₁ 1 s`.
* `Cslib.NumberTheory.StarkSiegelZero.riemannXiG`: `s * (s - 1) * completedRiemannZeta₀ s + 1`.
* `Cslib.NumberTheory.StarkSiegelZero.riemannCompletedLData`: unconditional `CompletedLData`
  witness with `α = π⁻¹`, `a = 1`, `b = c = 0`.

## Main results

* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one_riemannXi`: Stark Lemma 1 for `riemannXiF`.
* `Cslib.NumberTheory.StarkSiegelZero.exists_stark_lemma_two_riemannXi`: Stark Lemma 2 for
  `riemannXiF` for all sufficiently large `d ≥ d₀ ≥ 3` via
  `DeLaValleePoussinPNT.exists_zetaOneLogDerivBound`.
-/

public section

noncomputable section

namespace Cslib.NumberTheory.StarkSiegelZero

open Complex Filter Set Topology
open Cslib.ForMathlib.Complex
open scoped BigOperators Real

/-- The entire pole-cleared Riemann zeta factor `f(s) = s * (s - 1) * ζ(s)` (taking `f(1) = 1`
via Mathlib's `DirichletCharacter.LFunctionTrivChar₁ 1`). -/
@[expose] def riemannXiF (s : ℂ) : ℂ := s * DirichletCharacter.LFunctionTrivChar₁ 1 s

/-- The entire completed Riemann xi function `g(s) = s * (s - 1) * Λ₀(s) + 1`, matching
`π ^ (-s / 2) * Γ(s / 2) * riemannXiF s` away from `{0, -2, -4, ...}`. -/
@[expose] def riemannXiG (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma LFunctionTrivChar₁_one_apply_one :
    DirichletCharacter.LFunctionTrivChar₁ 1 1 = 1 := by
  simp [DirichletCharacter.LFunctionTrivChar₁]

private lemma half_ne_neg_natCast {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z / 2 ≠ -(m : ℂ) :=
  fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma inv_pi_cpow_eq (z : ℂ) : ((π⁻¹ : ℝ) : ℂ) ^ (z / 2) = (π : ℂ) ^ (-z / 2) := by
  have h1 : ((π⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero)
  have h2 : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2,
    ← Complex.ofReal_log (inv_pos.mpr Real.pi_pos).le,
    ← Complex.ofReal_log Real.pi_pos.le, Real.log_inv]
  congr 1
  push_cast
  ring

private lemma pi_cpow_mul_gamma_ne_zero {z : ℂ} (hz : 0 < z.re) :
    (π : ℂ) ^ (-z / 2) ≠ 0 ∧ Complex.Gamma (z / 2) ≠ 0 := by
  have hpi : (π : ℂ) ^ (-z / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  exact ⟨hpi, Complex.Gamma_ne_zero (half_ne_neg_natCast hz)⟩

private lemma riemannXiG_eq_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    riemannXiG s = ((π⁻¹ : ℝ) : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ 1 *
      Complex.Gamma ((s + 1) / 2) ^ 0 * Complex.Gamma s ^ 0 * riemannXiF s := by
  simp only [pow_one, pow_zero, mul_one, inv_pi_cpow_eq]
  by_cases hs1 : s = 1
  · subst hs1
    rw [riemannXiG, riemannXiF, LFunctionTrivChar₁_one_apply_one, mul_one, mul_one, sub_self,
      mul_zero, zero_mul, zero_add, Complex.Gamma_one_half_eq,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    ring_nf
    simp
  · have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
    obtain ⟨hpi_ne, hΓ_ne⟩ := pi_cpow_mul_gamma_ne_zero hs
    rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hs1,
      riemannZeta_eq_completedRiemannZeta₀ hs0, riemannXiG]
    field_simp [hpi_ne, hΓ_ne, hs0, sub_ne_zero.mpr hs1]
    ring

private lemma norm_sub_mul_sub_le_exp {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖(z - a) * (z - b)‖ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := by
  have hR1 : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  have hza : ‖z - a‖ ≤ 1 + ‖z‖ := (norm_sub_le z a).trans (by linarith)
  have hzb : ‖z - b‖ ≤ 1 + ‖z‖ := (norm_sub_le z b).trans (by linarith)
  have hexp : 1 + ‖z‖ ≤ Real.exp (1 + ‖z‖) := by linarith [Real.add_one_le_exp (1 + ‖z‖)]
  have hpow : 1 + ‖z‖ ≤ (1 + ‖z‖) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 ≤ 1 + ε)
  calc ‖(z - a) * (z - b)‖ = ‖z - a‖ * ‖z - b‖ := norm_mul _ _
    _ ≤ (1 + ‖z‖) ^ (2 : ℕ) := by
      rw [sq]
      exact mul_le_mul hza hzb (norm_nonneg _) (by positivity)
    _ ≤ (Real.exp (1 + ‖z‖)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hexp 2
    _ = Real.exp (2 * (1 + ‖z‖)) := by rw [← Real.exp_natCast_mul]; simp
    _ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := Real.exp_le_exp.mpr (by linarith)

private lemma riemannXiG_order_one : EntireOfOrderAtMost 1 riemannXiG := by
  have hdiff : Differentiable ℂ riemannXiG :=
    ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
      differentiable_completedZeta₀).add (differentiable_const 1)
  refine (entireOfOrderAtMost_iff 1 riemannXiG).mpr ⟨hdiff, fun ε hε => ?_⟩
  obtain ⟨C₀, hC₀, hbound⟩ := Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one ε hε
  refine ⟨C₀ + 3, by linarith, fun z => ?_⟩
  have h1_le : 1 ≤ (1 + ‖z‖) ^ (1 + ε) :=
    Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
  have hpoly : ‖z * (z - 1)‖ ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) := by
    simpa only [sub_zero] using
      norm_sub_mul_sub_le_exp (a := 0) (b := 1) (by simp) (by simp) hε z
  have hprod : ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤
      Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by
    rw [norm_mul]
    calc ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖
        ≤ Real.exp (2 * (1 + ‖z‖) ^ (1 + ε)) * Real.exp (C₀ * (1 + ‖z‖) ^ (1 + ε)) :=
          mul_le_mul hpoly (hbound z) (norm_nonneg _) (by positivity)
      _ = Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by rw [← Real.exp_add]; ring_nf
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) :=
    Real.one_le_exp (mul_nonneg (by positivity) (by positivity))
  have h2_le : (2 : ℝ) ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 + ε)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2e.trans (Real.exp_le_exp.mpr (by linarith))
  calc ‖riemannXiG z‖ ≤ ‖z * (z - 1) * completedRiemannZeta₀ z‖ + 1 := by
        simpa [riemannXiG, norm_one] using norm_add_le (z * (z - 1) * completedRiemannZeta₀ z) 1
    _ ≤ 2 * Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) := by linarith
    _ ≤ Real.exp (1 * (1 + ‖z‖) ^ (1 + ε)) * Real.exp ((C₀ + 2) * (1 + ‖z‖) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_right h2_le (by positivity)
    _ = Real.exp ((C₀ + 3) * (1 + ‖z‖) ^ (1 + ε)) := by rw [← Real.exp_add]; ring_nf

private theorem riemannXiF_pos_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    (riemannXiF (σ : ℂ)).im = 0 ∧ 0 < (riemannXiF (σ : ℂ)).re := by
  have hne1 : (σ : ℂ) ≠ 1 := fun h => by
    have : σ = 1 := by exact_mod_cast h
    linarith
  have hre1 : 1 < (σ : ℂ).re := by simpa using hσ
  have hζ_eq : riemannZeta (σ : ℂ) =
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre1, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have hsm : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ σ) := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)).congr fun n => ?_
    simp [one_div]
  have hζ_pos : 1 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ := by
    simpa using hsm.le_tsum 0 (fun n _ => by positivity)
  rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hne1,
    hζ_eq]
  have hprod : ((σ : ℂ) * (((σ : ℂ) - 1) *
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ))) =
      ((σ * (σ - 1) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hprod, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)⟩

private theorem riemannXiG_zeros_strip {ρ : ℂ} (hρ : riemannXiG ρ = 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hne_ge1 : ∀ z : ℂ, 1 ≤ z.re → riemannXiG z ≠ 0 := fun z hz => by
    have hz_pos : 0 < z.re := by linarith
    rw [riemannXiG_eq_of_re_pos hz_pos, inv_pi_cpow_eq]
    obtain ⟨hpi, hΓ⟩ := pi_cpow_mul_gamma_ne_zero hz_pos
    have hf : riemannXiF z ≠ 0 := by
      rw [riemannXiF]
      refine mul_ne_zero (Complex.ne_zero_of_re_pos hz_pos) ?_
      by_cases hz1 : z = 1
      · subst hz1
        rw [LFunctionTrivChar₁_one_apply_one]
        exact one_ne_zero
      · rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hz1]
        exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hz)
    simpa only [pow_one, pow_zero, mul_one] using mul_ne_zero (mul_ne_zero hpi hΓ) hf
  by_contra hnot
  rw [not_and_or] at hnot
  rcases hnot with hle0 | hge1
  · refine hne_ge1 (1 - ρ) (by simp; linarith) ?_
    rw [riemannXiG, completedRiemannZeta₀_one_sub,
      show (1 - ρ) * (1 - ρ - 1) = ρ * (ρ - 1) by ring]
    exact hρ
  · exact hne_ge1 ρ (le_of_not_gt hge1) hρ

/-- Concrete `CompletedLData` witness for Riemann's `s(s - 1)ζ(s)` with `α = π⁻¹`, `a = 1`,
`b = c = 0`, discharging non-vacuity of `CompletedLData` unconditionally. -/
def riemannCompletedLData : CompletedLData where
  f := riemannXiF
  g := riemannXiG
  α := π⁻¹
  a := 1
  b := 0
  c := 0
  α_pos := inv_pos.mpr Real.pi_pos
  f_entire := differentiable_id.mul (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1)
  f_pos_of_one_lt _ hσ := riemannXiF_pos_of_one_lt hσ
  g_eq_of_re_pos _ hs := riemannXiG_eq_of_re_pos hs
  g_order_one := riemannXiG_order_one
  g_one_sub s := by
    rw [riemannXiG, riemannXiG, completedRiemannZeta₀_one_sub]
    ring
  g_zeros_strip _ hρ := riemannXiG_zeros_strip hρ

/-- Specialization of Stark Lemma 1 ([Stark1974], Eq. (5)) in `HasSum` form to Riemann's
`s(s - 1)ζ(s)` on `{s | 1 ≤ s.re}`, certifying unconditional convergence alongside the value. -/
theorem stark_lemma_one_riemannXi {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (fun p : DivisorZeroIndex₀ riemannXiG Set.univ =>
        (1 / 2 : ℂ) * (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)))
      ((1 / 2 : ℂ) * (Real.log π⁻¹ : ℂ) +
        (1 / 2 : ℂ) * Complex.digamma (s / 2) +
        logDeriv riemannXiF s) := by
  have h := stark_lemma_one riemannCompletedLData
    (riemannCompletedLData.g_ne_zero_of_one_le_re hs)
    (fun _ => half_ne_neg_natCast (by linarith))
    (fun h => False.elim (h rfl))
    (fun h => False.elim (h rfl))
  simpa [riemannCompletedLData] using h

private lemma logDeriv_riemannXiF_re_le {σ : ℝ} (hσ1 : 1 < σ) :
    (logDeriv riemannXiF (σ : ℂ)).re ≤ 1 / σ + 1 / (σ - 1) := by
  have hne1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1.ne'
  have hre1 : 1 < (σ : ℂ).re := by simpa using hσ1
  have hnb : riemannXiF =ᶠ[𝓝 (σ : ℂ)] fun w : ℂ => w * (w - 1) * riemannZeta w :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hne1) fun w hw => by
      rw [riemannXiF, Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hw]
      ring
  have h0 : (σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : σ ≠ 0)
  have hs1' : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hld : logDeriv riemannXiF (σ : ℂ) =
      1 / (σ : ℂ) + 1 / ((σ : ℂ) - 1) + logDeriv riemannZeta (σ : ℂ) := by
    rw [(logDeriv_congr_nhds hnb).eq_of_nhds,
      logDeriv_fun_mul (f := fun w : ℂ => w * (w - 1)) (g := riemannZeta) (σ : ℂ)
        (mul_ne_zero h0 hs1') (riemannZeta_ne_zero_of_one_le_re hre1.le)
        (by fun_prop) (differentiableAt_riemannZeta hne1),
      logDeriv_fun_mul (f := fun w : ℂ => w) (g := fun w : ℂ => w - 1) (σ : ℂ) h0 hs1'
        (by fun_prop) (by fun_prop)]
    simp [logDeriv_apply]
  have hneg_re : (logDeriv riemannZeta (σ : ℂ)).re ≤ 0 := by
    have hld_eq : logDeriv riemannZeta (σ : ℂ) =
        -LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) := by
      rw [logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre1]
      ring
    rw [hld_eq, Complex.neg_re, neg_nonpos, LSeries, ← Complex.reCLM_apply,
      ← (Complex.reCLM.hasSum (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1).hasSum).tsum_eq]
    refine tsum_nonneg fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [Complex.reCLM_apply, LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hr1 : (1 / (σ : ℂ)).re = 1 / σ := by rw [Complex.div_ofReal_re, Complex.one_re]
  have hr2 : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.div_ofReal_re, Complex.ofReal_re]
  rw [hld, Complex.add_re, Complex.add_re, hr1, hr2]
  linarith

/-- Specialization of Stark Lemma 2 ([Stark1974], Eq. (6)) to Riemann's `s(s - 1)ζ(s)`
(non-exceptional case `E = 1`, `c₁ = 0`, `c₂ = 1`) for all sufficiently large `d ≥ d₀ ≥ 3`,
using the zero-free box from `DeLaValleePoussinPNT.exists_zetaOneLogDerivBound`. -/
theorem exists_stark_lemma_two_riemannXi :
    ∃ d₀ : ℝ, 3 ≤ d₀ ∧ ∀ d : ℝ, d₀ ≤ d →
      (starkConst 0 1)⁻¹ * (riemannXiF ((1 + (4 * Real.log d)⁻¹ : ℝ) : ℂ)).re < 1 := by
  obtain ⟨η, _, hB⟩ := Cslib.NumberTheory.DeLaValleePoussinPNT.exists_zetaOneLogDerivBound
  let d₀ : ℝ := max 3 (Real.exp ((Real.log 3) ^ 9 / (4 * η)))
  refine ⟨d₀, le_max_left _ _, fun d hd => ?_⟩
  have hd3 : 3 ≤ d := (le_max_left _ _).trans hd
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinv_le : (4 * Real.log d)⁻¹ ≤ η / (Real.log 3) ^ 9 := by
    have hlog_ge : (Real.log 3) ^ 9 / (4 * η) ≤ Real.log d :=
      (Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hd))
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ 4 * η / (Real.log 3) ^ 9 by
      have := hB.eta_pos
      positivity)
    have h1 : 4 * η / (Real.log 3) ^ 9 * ((Real.log 3) ^ 9 / (4 * η)) = 1 := by
      field_simp [hB.eta_pos.ne']
    have h2 : (4 * η / (Real.log 3) ^ 9) * Real.log d = (η / (Real.log 3) ^ 9) * (4 * Real.log d) :=
      by ring
    linarith
  have hno_zero : ∀ s ∈ starkZeroRegion d, riemannXiF s ≠ 0 := by
    intro s hs hfs
    have hlog3_ge1 : (1 : ℝ) ≤ (Real.log 3) ^ 9 :=
      one_le_pow₀ (Cslib.ForMathlib.Real.one_lt_log_of_three_le le_rfl).le
    have hη_le : η / (Real.log 3) ^ 9 ≤ 1 / 2 :=
      (div_le_self hB.eta_pos.le hlog3_ge1).trans hB.eta_le_half
    have hs_pos : 0 < s.re := by linarith [hs.1, hinv_le, hη_le]
    have hg0 : riemannXiG s = 0 := by
      rw [riemannXiG_eq_of_re_pos hs_pos, hfs, mul_zero]
    have hs_lt1 : s.re < 1 := (riemannXiG_zeros_strip hg0).2
    have hL0 : DirichletCharacter.LFunctionTrivChar₁ 1 s = 0 :=
      (mul_eq_zero.mp hfs).resolve_left (Complex.ne_zero_of_re_pos hs_pos)
    have him3 : |s.im| ≤ 3 := by linarith [hs.2, hinv_le, hη_le]
    have hlo : 1 - η / (Real.log (max 3 |s.im|)) ^ 9 ≤ s.re := by
      rw [max_eq_left him3]
      linarith [hs.1]
    exact hB.ne_zero s hlo (by linarith) hL0
  have hdα : π⁻¹ ≤ d := (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])).trans (by linarith)
  have hL2 := stark_lemma_two riemannCompletedLData (c₁ := 0) (c₂ := 1) (d := d)
    le_rfl zero_lt_one hd3 hdα (by dsimp only [riemannCompletedLData]; norm_num; exact hlog.le)
    (fun σ hσ1 _ => by
      rw [zero_mul, add_zero]
      exact logDeriv_riemannXiF_re_le hσ1)
    (fun s₁ hs₁ _ _ => False.elim (hno_zero s₁ hs₁.1 hs₁.2))
    (fun s hs hfs => False.elim (hno_zero s hs hfs))
  simpa [riemannCompletedLData, starkZeroFactor_eq_one_of_ne_zero hno_zero, riemannXiF] using hL2

private example :
    let f : ℂ → ℂ := fun s => (s - (9 / 10 : ℂ)) * (s - (1 / 10 : ℂ))
    (starkConst 0 1)⁻¹ * ((1 - (9 / 10 : ℝ)) / (1 + (4 * Real.log 3)⁻¹ - (9 / 10 : ℝ))) *
        (f ((1 + (4 * Real.log 3)⁻¹ : ℝ) : ℂ)).re <
      (f 1).re := by
  let f : ℂ → ℂ := fun s => (s - (9 / 10 : ℂ)) * (s - (1 / 10 : ℂ))
  have hf_diff : Differentiable ℂ f :=
    (differentiable_id.sub_const _).mul (differentiable_id.sub_const _)
  have hf_real : ∀ σ : ℝ, f (σ : ℂ) = (((σ - 9 / 10) * (σ - 1 / 10) : ℝ) : ℂ) := fun σ => by
    dsimp [f]
    push_cast
    rfl
  let D : CompletedLData :=
    { f := f, g := f, α := 1, a := 0, b := 0, c := 0, α_pos := one_pos, f_entire := hf_diff
      f_pos_of_one_lt := fun σ hσ => by
        rw [hf_real, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, mul_pos (by linarith) (by linarith)⟩
      g_eq_of_re_pos := fun s _ => by simp [pow_zero]
      g_order_one := (entireOfOrderAtMost_iff 1 f).mpr
        ⟨hf_diff, fun ε hε =>
          ⟨2, by norm_num, norm_sub_mul_sub_le_exp (by norm_num) (by norm_num) hε⟩⟩
      g_one_sub := fun s => show (1 - s - 9 / 10) * (1 - s - 1 / 10) = (s - 9 / 10) * (s - 1 / 10)
        by ring
      g_zeros_strip := fun ρ hρ => by
        rcases mul_eq_zero.mp hρ with h | h <;> rw [sub_eq_zero.mp h] <;> norm_num }
  have hmem9 : ((9 / 10 : ℝ) : ℂ) ∈ starkZeroRegion 3 := by
    have hlog_lt : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)])
    have hlt : (1 / 10 : ℝ) ≤ (4 * Real.log 3)⁻¹ :=
      (le_inv_comm₀ (by norm_num) (by positivity)).mpr (by linarith)
    exact ⟨by simpa using (by linarith : (1 - 9 / 10 : ℝ) ≤ (4 * Real.log 3)⁻¹),
      by simpa using (by positivity : (0 : ℝ) ≤ (4 * Real.log 3)⁻¹)⟩
  have heq9 : ∀ s ∈ starkZeroRegion 3, D.f s = 0 → s = 9 / 10 := fun s hs hfs =>
    (mul_eq_zero.mp hfs).elim sub_eq_zero.mp fun hb => by
      have hs1 := hs.1
      rw [sub_eq_zero.mp hb, show (1 / 10 : ℂ).re = 1 / 10 by norm_num,
        le_inv_comm₀ (by norm_num) (by positivity)] at hs1
      linarith [Cslib.ForMathlib.Real.one_lt_log_of_three_le (x := 3) (by norm_num)]
  have huniq : {s ∈ starkZeroRegion 3 | D.f s = 0}.Subsingleton := fun s₁ hs₁ s₂ hs₂ =>
    (heq9 s₁ hs₁.1 hs₁.2).trans (heq9 s₂ hs₂.1 hs₂.2).symm
  have hf_deriv : ∀ z : ℂ, HasDerivAt f (2 * z - 1) z := fun z =>
    (((hasDerivAt_id' z).sub_const _).mul ((hasDerivAt_id' z).sub_const _)).congr_deriv
      (by ring)
  have hsimp : ∀ s ∈ starkZeroRegion 3, D.f s = 0 → deriv D.f s ≠ 0 := fun s hs hfs => by
    change deriv f s ≠ 0
    rw [heq9 s hs hfs, (hf_deriv _).deriv]
    norm_num
  have hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f (σ : ℂ)).re ≤ 1 / σ + 1 / (σ - 1) + 0 * Real.log 1 := fun σ hσ1 _ => by
    calc (logDeriv D.f (σ : ℂ)).re
        = (deriv f (σ : ℂ) / f (σ : ℂ)).re := rfl
      _ = (2 * σ - 1) / ((σ - 9 / 10) * (σ - 1 / 10)) := by
          rw [(hf_deriv (σ : ℂ)).deriv, hf_real, Complex.div_ofReal_re]
          simp
      _ ≤ (2 * σ - 1) / (σ * (σ - 1)) := div_le_div_of_nonneg_left (by linarith)
          (mul_pos (by linarith) (by linarith)) (by nlinarith)
      _ = 1 / σ + 1 / (σ - 1) + 0 * Real.log 1 := by
          field_simp [show σ ≠ 0 by linarith, show σ - 1 ≠ 0 by linarith]
          ring
  have hL2 := stark_lemma_two D (c₁ := 0) (c₂ := 1) (d := 3) le_rfl zero_lt_one le_rfl (by norm_num)
    (by simpa [D] using
      zero_le_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le (by norm_num)).le)
    hlogDeriv huniq hsimp
  rwa [starkZeroFactor_eq_of_zero huniq hmem9 (by norm_num [D, f])] at hL2

/-- Zero-RHS convergence witness: at the symmetry point `s = 1 / 2` of the quadratic
`CompletedLData` `(s - 9/10)(s - 1/10)`, `stark_lemma_one` yields `HasSum ... 0` and explicit
`Summable` (and `stark_lemma_one_riemannXi` yields `Summable` for Riemann's `s(s - 1)ζ(s)`),
distinguishing genuine convergence from `tsum_eq_zero_of_not_summable`. -/
private example :
    (∃ D : CompletedLData, D.g (1 / 2) ≠ 0 ∧
      HasSum (fun p : DivisorZeroIndex₀ D.g Set.univ =>
        (1 / 2 : ℂ) * (1 / ((1 / 2 : ℂ) - p.val) + 1 / ((1 / 2 : ℂ) - starRingEnd ℂ p.val))) 0 ∧
      Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
        (1 / 2 : ℂ) * (1 / ((1 / 2 : ℂ) - p.val) + 1 / ((1 / 2 : ℂ) - starRingEnd ℂ p.val)))) ∧
    Summable (fun p : DivisorZeroIndex₀ riemannXiG Set.univ =>
      (1 / 2 : ℂ) * (1 / ((2 : ℂ) - p.val) + 1 / ((2 : ℂ) - starRingEnd ℂ p.val))) := by
  let f : ℂ → ℂ := fun s => (s - (9 / 10 : ℂ)) * (s - (1 / 10 : ℂ))
  have hf_diff : Differentiable ℂ f :=
    (differentiable_id.sub_const _).mul (differentiable_id.sub_const _)
  let D : CompletedLData :=
    { f := f, g := f, α := 1, a := 0, b := 0, c := 0, α_pos := one_pos, f_entire := hf_diff
      f_pos_of_one_lt := fun σ hσ => by
        have h : f (σ : ℂ) = (((σ - 9 / 10) * (σ - 1 / 10) : ℝ) : ℂ) := by
          dsimp [f]
          push_cast
          rfl
        rw [h, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, mul_pos (by linarith) (by linarith)⟩
      g_eq_of_re_pos := fun _ _ => by simp [pow_zero]
      g_order_one := (entireOfOrderAtMost_iff 1 f).mpr
        ⟨hf_diff, fun ε hε =>
          ⟨2, by norm_num, norm_sub_mul_sub_le_exp (by norm_num) (by norm_num) hε⟩⟩
      g_one_sub := fun s => show (1 - s - 9 / 10) * (1 - s - 1 / 10) =
        (s - 9 / 10) * (s - 1 / 10) by ring
      g_zeros_strip := fun ρ hρ => by
        rcases mul_eq_zero.mp hρ with h | h <;> rw [sub_eq_zero.mp h] <;> norm_num }
  have hne : D.g (1 / 2) ≠ 0 := by norm_num [D, f]
  have hderiv : deriv f (1 / 2) = 0 := by
    have hd : HasDerivAt f (1 * (1 / 2 - (1 / 10 : ℂ)) + (1 / 2 - (9 / 10 : ℂ)) * 1) (1 / 2) :=
      ((hasDerivAt_id' (1 / 2 : ℂ)).sub_const (9 / 10 : ℂ)).mul
        ((hasDerivAt_id' (1 / 2 : ℂ)).sub_const (1 / 10 : ℂ))
    rw [hd.deriv]
    norm_num
  have h1 := stark_lemma_one D hne (fun h => False.elim (h rfl))
    (fun h => False.elim (h rfl)) (fun h => False.elim (h rfl))
  have hrhs : (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
      ((D.a : ℂ) / 2) * Complex.digamma ((1 / 2 : ℂ) / 2) +
      ((D.b : ℂ) / 2) * Complex.digamma (((1 / 2 : ℂ) + 1) / 2) +
      (D.c : ℂ) * Complex.digamma (1 / 2) + logDeriv D.f (1 / 2) = 0 := by
    rw [logDeriv_apply]
    change (1 / 2 : ℂ) * (Real.log 1 : ℂ) + _ + _ + _ + deriv f (1 / 2) / f (1 / 2) = 0
    rw [hderiv]
    simp
  rw [hrhs] at h1
  exact ⟨⟨D, hne, h1, h1.summable⟩, (stark_lemma_one_riemannXi (s := 2) (by norm_num)).summable⟩

end Cslib.NumberTheory.StarkSiegelZero
