/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField

import CslibFrontier.Foundations.AlgebraicGeometry.WeilHeightAndMahlerMeasure
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.CantorStraus
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.DobrowolskiVoutierFinite
import CslibFrontier.Foundations.NumberTheory.RosserSchoenfeld
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dobrowolski–Voutier Lower Bound on the Weil Height

This file establishes Voutier's explicit lower bound on the absolute logarithmic Weil height
`NumberField.absLogHeight₁` of non-torsion, nonzero algebraic numbers: for such `α` of degree
`d ≥ 2`, `d h(α) ≥ (1/4) (log log d / log d) ^ 3`. This is the unnumbered `THEOREM` of
[Voutier1996] (p. 83, stated there with a strict inequality), in the non-strict form quoted as
eqs. (6.12) and (6.14) of [AkhtariVaaler2022].
-/

open scoped BigOperators Polynomial

namespace Cslib.ForMathlib.NumberTheory.RegulatorLowerBound

section Chebyshev30Estimates

private noncomputable def chebyshevA : ℝ :=
  7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

private lemma chebyshevA_bounds :
    (92129 / 100000 : ℝ) < chebyshevA ∧ chebyshevA < 92130 / 100000 := by
  unfold chebyshevA
  refine ⟨?_, ?_⟩ <;>
    linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, Real.log_three_gt_d9,
      Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma log_two_pow_five_pow_bounds {m : ℝ} {a b : ℕ} (hm : m = (2 : ℝ) ^ a * 5 ^ b)
    (lo hi : ℝ) (hlo : lo < a * 0.6931471803 + b * 1.6094379123)
    (hhi : a * 0.6931471808 + b * 1.6094379126 < hi) :
    lo < Real.log m ∧ Real.log m < hi := by
  rw [hm, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact ⟨by nlinarith [Real.log_two_gt_d9, Real.log_five_gt_d9],
    by nlinarith [Real.log_two_lt_d9, Real.log_five_lt_d9]⟩

private lemma two_lt_log_of_eight_lt {t : ℝ} (ht : 8 < t) : 2 < Real.log t := by
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith [Real.log_lt_log (by norm_num) ht, Real.log_two_gt_d9]

private lemma hasDerivAt_polyLog_div {a b c t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ => (a * Real.log x ^ 2 + b * Real.log x + c) / x)
      ((-(a * Real.log t * (Real.log t - 2) + b * (Real.log t - 1) + c)) / t ^ 2) t := by
  have hlog := Real.hasDerivAt_log ht
  have hf : HasDerivAt (fun x : ℝ => a * Real.log x ^ 2 + b * Real.log x + c)
      (a * (2 * Real.log t ^ 1 * t⁻¹) + b * t⁻¹) t :=
    ((hlog.pow 2).const_mul a).add (hlog.const_mul b) |>.add_const c
  refine (hf.div (hasDerivAt_id t) ht).congr_deriv ?_
  dsimp only [id_eq]
  field_simp
  ring

private lemma antitoneOn_polyLog_div {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    AntitoneOn (fun t : ℝ => (a * Real.log t ^ 2 + b * Real.log t + c) / t) (Set.Ici 8) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 8) ?_ ?_ ?_
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    exact (hasDerivAt_polyLog_div ht0).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp (interior_subset ht)]
    exact (hasDerivAt_polyLog_div ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht8 : (8 : ℝ) < t := by simpa [interior_Ici] using ht
    have ht0 : t ≠ 0 := by linarith
    have hlog2 : 2 < Real.log t := two_lt_log_of_eight_lt ht8
    rw [(hasDerivAt_polyLog_div ht0).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg t)
    have h1 : 0 ≤ a * Real.log t * (Real.log t - 2) :=
      mul_nonneg (mul_nonneg ha (by linarith)) (by linarith)
    have h2 : 0 ≤ b * (Real.log t - 1) := mul_nonneg hb (by linarith)
    linarith

private lemma log_div_le_of_8000_le {x : ℝ} (hx : 8000 ≤ x) :
    Real.log x / x ≤ 89872 / 10000 / 8000 := by
  have hl8000 := log_two_pow_five_pow_bounds (m := 8000) (a := 6) (b := 3) (by norm_num)
    (lo := 898719 / 100000) (hi := 89872 / 10000) (by norm_num) (by norm_num)
  have hanti := antitoneOn_polyLog_div (a := 0) (b := 1) (c := 0)
    le_rfl zero_le_one le_rfl (Set.mem_Ici.mpr (by norm_num : (8 : ℝ) ≤ 8000))
    (Set.mem_Ici.mpr (by linarith)) hx
  have hdiv : Real.log x / x ≤ Real.log 8000 / 8000 := by
    simpa only [zero_mul, zero_add, one_mul, add_zero] using hanti
  exact hdiv.trans (by gcongr; exact hl8000.2.le)

private lemma psi_div_le_of_ge {c0 x : ℝ} (hc0 : 8 ≤ c0) (hx : c0 ≤ x) :
    Chebyshev.psi x / x ≤ 6 / 5 * chebyshevA +
      (3 / 4 * Real.log c0 ^ 2 + 5 / 2 * Real.log c0 + 3) / c0 := by
  have hx1 : 1 ≤ x := by linarith
  have hpsi := Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30 hx1
  have hanti := antitoneOn_polyLog_div (a := 3 / 4) (b := 5 / 2) (c := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr hc0) (Set.mem_Ici.mpr (by linarith)) hx
  rw [div_le_iff₀ (by linarith)]
  have hmul : 3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3 ≤
      (3 / 4 * Real.log c0 ^ 2 + 5 / 2 * Real.log c0 + 3) / c0 * x := by
    rwa [← div_le_iff₀ (by linarith)]
  have hpsi' : Chebyshev.psi x ≤ 6 / 5 * chebyshevA * x +
      (3 / 4 * Real.log x ^ 2 + 5 / 2 * Real.log x + 3) := by
    unfold chebyshevA
    linarith
  nlinarith

private lemma psi_pow_div_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {c0 x : ℝ} (hc0 : 8 ≤ c0) (hca : 1 ≤ c0 ^ α) (hx : c0 ≤ x) :
    Chebyshev.psi (x ^ α) / x ≤ 6 / 5 * chebyshevA * c0 ^ (α - 1) +
      (3 / 4 * α ^ 2 * Real.log c0 ^ 2 + 5 / 2 * α * Real.log c0 + 3) / c0 := by
  have hx_pos : 0 < x := by linarith
  have hc0_pos : 0 < c0 := by linarith
  have hxa1 : 1 ≤ x ^ α := hca.trans (Real.rpow_le_rpow hc0_pos.le hx hα0)
  have hpsi := Cslib.ForMathlib.NumberTheory.chebyshevPsi_le_chebyshev30 hxa1
  rw [Real.log_rpow hx_pos α] at hpsi
  have hmain : x ^ α / x ≤ c0 ^ (α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_nonpos hc0_pos hx (by linarith)
  have hApos : 0 ≤ 6 / 5 * chebyshevA := by linarith [chebyshevA_bounds.1]
  have hanti := antitoneOn_polyLog_div (a := 3 / 4 * α ^ 2) (b := 5 / 2 * α) (c := 3)
    (by positivity) (by positivity) (by norm_num)
    (Set.mem_Ici.mpr hc0) (Set.mem_Ici.mpr (by linarith)) hx
  have herr : (3 / 4 * (α * Real.log x) ^ 2 + 5 / 2 * (α * Real.log x) + 3) / x ≤
      (3 / 4 * α ^ 2 * Real.log c0 ^ 2 + 5 / 2 * α * Real.log c0 + 3) / c0 := by
    simpa only [mul_pow, mul_assoc] using hanti
  have hpsi' : Chebyshev.psi (x ^ α) ≤ 6 / 5 * chebyshevA * x ^ α +
      (3 / 4 * (α * Real.log x) ^ 2 + 5 / 2 * (α * Real.log x) + 3) := by
    unfold chebyshevA
    linarith
  rw [div_le_iff₀ hx_pos] at herr ⊢
  calc Chebyshev.psi (x ^ α) ≤
      6 / 5 * chebyshevA * x ^ α +
        (3 / 4 * (α * Real.log x) ^ 2 + 5 / 2 * (α * Real.log x) + 3) := hpsi'
    _ ≤ 6 / 5 * chebyshevA * (c0 ^ (α - 1) * x) +
        (3 / 4 * α ^ 2 * Real.log c0 ^ 2 + 5 / 2 * α * Real.log c0 + 3) / c0 * x := by
          gcongr
          rwa [← div_le_iff₀ hx_pos]
    _ = _ := by ring

private lemma theta_div_ge_of_ge {c0 x : ℝ} (hc0 : 64 ≤ c0) (hx : c0 ≤ x) :
    chebyshevA - ((5 / 2 * Real.log c0 + 3) / c0 +
      6 / 5 * chebyshevA * c0 ^ (-(1 / 2 : ℝ)) +
      2 * (6 / 5 * chebyshevA * c0 ^ (-(2 / 3 : ℝ))) +
      (3 / 16 * Real.log c0 ^ 2 + 5 / 4 * Real.log c0 + 3) / c0 +
      2 * ((1 / 12 * Real.log c0 ^ 2 + 5 / 6 * Real.log c0 + 3) / c0)) ≤
      Chebyshev.theta x / x := by
  have hx1 : 1 ≤ x := by linarith
  have hc0_8 : 8 ≤ c0 := by linarith
  have hge := Cslib.ForMathlib.NumberTheory.chebyshevPsi_ge_chebyshev30 hx1
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h53 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ Chebyshev.psi (x ^ (3 : ℝ)⁻¹) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have h2 := psi_pow_div_le (α := (2 : ℝ)⁻¹) (by norm_num) (by norm_num) hc0_8
    (Real.one_le_rpow (by linarith) (by norm_num)) hx
  have h3 := psi_pow_div_le (α := (3 : ℝ)⁻¹) (by norm_num) (by norm_num) hc0_8
    (Real.one_le_rpow (by linarith) (by norm_num)) hx
  have hlin := antitoneOn_polyLog_div (a := 0) (b := 5 / 2) (c := 3)
    (le_refl 0) (by norm_num) (by norm_num)
    (Set.mem_Ici.mpr hc0_8) (Set.mem_Ici.mpr (by linarith)) hx
  simp only [zero_mul, zero_add] at hlin
  have hxpos : 0 < x := by linarith
  rw [div_le_iff₀ hxpos] at hlin h2 h3
  have hpsi_x : chebyshevA * x - (5 / 2 * Real.log x + 3) ≤ Chebyshev.psi x := by
    unfold chebyshevA
    linarith
  norm_num at h2 h3
  exact (le_div_iff₀ hxpos).mpr (by linarith)

private lemma rpow_neg_half_le {c0 m : ℝ} (hm : 0 < m) (hc0 : m ^ 2 ≤ c0) :
    c0 ^ (-(1 / 2 : ℝ)) ≤ m⁻¹ := by
  have hc0pos : 0 < c0 := by nlinarith
  rw [Real.rpow_neg hc0pos.le, ← Real.sqrt_eq_rpow]
  exact inv_anti₀ hm (Real.le_sqrt_of_sq_le hc0)

private lemma rpow_neg_two_thirds_le {c0 m : ℝ} (hm : 0 < m) (hc0pos : 0 < c0)
    (hc0 : m ^ 3 ≤ c0 ^ 2) : c0 ^ (-(2 / 3 : ℝ)) ≤ m⁻¹ := by
  rw [show -(2 / 3 : ℝ) = -(2 * (3 : ℝ)⁻¹) by norm_num, Real.rpow_neg hc0pos.le,
    Real.rpow_mul hc0pos.le, Real.rpow_two]
  have hle : m ≤ (c0 ^ 2) ^ (3 : ℝ)⁻¹ := by
    calc m = (m ^ (3 : ℕ)) ^ (3 : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
          norm_num
      _ ≤ (c0 ^ 2) ^ (3 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) hc0 (by norm_num)
  exact inv_anti₀ hm hle

private lemma theta_ge_of_const {c0 x κ hi s q : ℝ} {a b : ℕ} (hc0 : 64 ≤ c0) (hx : c0 ≤ x)
    (hm : c0 = (2 : ℝ) ^ a * 5 ^ b) (hhi : a * 0.6931471808 + b * 1.6094379126 < hi)
    (hs : 0 < s) (hs2 : s ^ 2 ≤ c0) (hq : 0 < q) (hq3 : q ^ 3 ≤ c0 ^ 2)
    (hκ : κ ≤ 92129 / 100000 - ((5 / 2 * hi + 3) / c0 + 6 / 5 * (92130 / 100000) * s⁻¹ +
      2 * (6 / 5 * (92130 / 100000) * q⁻¹) + (3 / 16 * hi ^ 2 + 5 / 4 * hi + 3) / c0 +
      2 * ((1 / 12 * hi ^ 2 + 5 / 6 * hi + 3) / c0))) :
    κ * x ≤ Chebyshev.theta x := by
  have hdiv := theta_div_ge_of_ge hc0 hx
  have hL : Real.log c0 < hi := by
    rw [hm, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    nlinarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hL0 : 0 ≤ Real.log c0 := Real.log_nonneg (by linarith)
  have h1 := rpow_neg_half_le hs hs2
  have h2 := rpow_neg_two_thirds_le hq (by linarith) hq3
  have hA := chebyshevA_bounds
  have hE : (5 / 2 * Real.log c0 + 3) / c0 + 6 / 5 * chebyshevA * c0 ^ (-(1 / 2 : ℝ)) +
      2 * (6 / 5 * chebyshevA * c0 ^ (-(2 / 3 : ℝ))) +
      (3 / 16 * Real.log c0 ^ 2 + 5 / 4 * Real.log c0 + 3) / c0 +
      2 * ((1 / 12 * Real.log c0 ^ 2 + 5 / 6 * Real.log c0 + 3) / c0) ≤
      (5 / 2 * hi + 3) / c0 + 6 / 5 * (92130 / 100000) * s⁻¹ +
      2 * (6 / 5 * (92130 / 100000) * q⁻¹) + (3 / 16 * hi ^ 2 + 5 / 4 * hi + 3) / c0 +
      2 * ((1 / 12 * hi ^ 2 + 5 / 6 * hi + 3) / c0) := by
    gcongr <;> linarith [hA.1, hA.2]
  exact (le_div_iff₀ (by linarith)).mp (by linarith [hA.1])

private lemma theta_ge_1000 {x : ℝ} (hx : 1000 ≤ x) :
    (795 / 1000 : ℝ) * x ≤ Chebyshev.theta x :=
  theta_ge_of_const (a := 3) (b := 3) (hi := 6.90776) (s := 31) (q := 100) (by norm_num) hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma theta_ge_2500 {x : ℝ} (hx : 2500 ≤ x) :
    (855 / 1000 : ℝ) * x ≤ Chebyshev.theta x :=
  theta_ge_of_const (a := 2) (b := 4) (hi := 7.82405) (s := 50) (q := 184) (by norm_num) hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma theta_ge_5000 {x : ℝ} (hx : 5000 ≤ x) :
    (880 / 1000 : ℝ) * x ≤ Chebyshev.theta x :=
  theta_ge_of_const (a := 3) (b := 4) (hi := 8.51720) (s := 70) (q := 292) (by norm_num) hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma theta_ge_8000 {x : ℝ} (hx : 8000 ≤ x) :
    (892 / 1000 : ℝ) * x ≤ Chebyshev.theta x :=
  theta_ge_of_const (a := 6) (b := 3) (hi := 8.98720) (s := 89) (q := 400) (by norm_num) hx
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma integral_one_div_log_sq_le {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤
      (1 / (1 - 2 / Real.log a)) * (b / Real.log b ^ 2 - a / Real.log a ^ 2) := by
  have hlog_ge2 : ∀ t ∈ Set.Icc a b, 2 < Real.log t :=
    fun _ ht => two_lt_log_of_eight_lt (by linarith [ht.1])
  have ha_pos : 0 < a := by linarith
  have hloga : 2 < Real.log a := hlog_ge2 a ⟨le_rfl, hab⟩
  have hden_pos : 0 < 1 - 2 / Real.log a := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hloga
  let F : ℝ → ℝ := fun t => (1 / (1 - 2 / Real.log a)) * (t / Real.log t ^ 2)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F
      ((1 / (1 - 2 / Real.log a)) * ((1 - 2 / Real.log t) / Real.log t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl2 : Real.log t ≠ 0 := by linarith [hlog_ge2 t ht]
    have hq := (hasDerivAt_id t).div ((Real.hasDerivAt_log ht0).pow 2) (pow_ne_zero 2 hl2)
    refine (hq.const_mul _).congr_deriv ?_
    dsimp only [id_eq, Pi.pow_apply]
    field_simp
    ring
  have hint1 : IntervalIntegrable (fun t => 1 / Real.log t ^ 2) MeasureTheory.volume a b :=
    Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)
  have hint2 : IntervalIntegrable
      (fun t => (1 / (1 - 2 / Real.log a)) * ((1 - 2 / Real.log t) / Real.log t ^ 2))
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : Real.log t ≠ 0 := by linarith [hlog_ge2 t ht]
    exact ContinuousAt.continuousWithinAt <|
      ((continuousAt_const.sub (continuousAt_const.div (Real.continuousAt_log ht0) hl0)).div
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl0)).const_mul _
  have hmono : ∫ t in a..b, 1 / Real.log t ^ 2 ≤
      ∫ t in a..b, (1 / (1 - 2 / Real.log a)) * ((1 - 2 / Real.log t) / Real.log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hint1 hint2 fun t ht => ?_
    have hl_t := hlog_ge2 t ht
    have hmono_log : 1 - 2 / Real.log a ≤ 1 - 2 / Real.log t := by
      gcongr
      exact ht.1
    calc 1 / Real.log t ^ 2 =
        (1 / (1 - 2 / Real.log a)) * ((1 - 2 / Real.log a) / Real.log t ^ 2) := by
          field_simp [hden_pos.ne']
      _ ≤ (1 / (1 - 2 / Real.log a)) * ((1 - 2 / Real.log t) / Real.log t ^ 2) := by gcongr
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint2] at hmono
  simpa [F, ← mul_sub] using hmono

private lemma integral_theta_div_le_of_le {a b C : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C)
    (hθ : ∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t) :
    ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      C * (1 / (1 - 2 / Real.log a)) * (b / Real.log b ^ 2 - a / Real.log a ^ 2) := by
  have hint_l : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume a b := by
    have hi := Chebyshev.integrableOn_theta_div_id_mul_log_sq b
    have hsub : Set.Icc a b ⊆ Set.Icc 2 b := Set.Icc_subset_Icc (by linarith) le_rfl
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((hi.mono_set hsub).mono_set Set.Ioc_subset_Icc_self)
  have hint_r : IntervalIntegrable (fun t => C * (1 / Real.log t ^ 2)) MeasureTheory.volume a b :=
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)).const_mul C
  calc ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2)
      ≤ ∫ t in a..b, C * (1 / Real.log t ^ 2) := by
        refine intervalIntegral.integral_mono_on hab hint_l hint_r fun t ht => ?_
        have htpos : 0 < t := by linarith [ht.1]
        calc Chebyshev.theta t / (t * Real.log t ^ 2)
            ≤ (C * t) / (t * Real.log t ^ 2) := by
              gcongr
              exact hθ t ht
          _ = C * (1 / Real.log t ^ 2) := by field_simp [htpos.ne']
    _ = C * ∫ t in a..b, 1 / Real.log t ^ 2 := intervalIntegral.integral_const_mul C _
    _ ≤ C * ((1 / (1 - 2 / Real.log a)) * (b / Real.log b ^ 2 - a / Real.log a ^ 2)) := by
        gcongr
        exact integral_one_div_log_sq_le ha hab
    _ = _ := by ring

private lemma theta_le_of_ge {c0 C t : ℝ} (hc0 : 8 ≤ c0) (ht : c0 ≤ t)
    (hC : 6 / 5 * chebyshevA + (3 / 4 * Real.log c0 ^ 2 + 5 / 2 * Real.log c0 + 3) / c0 ≤ C) :
    Chebyshev.theta t ≤ C * t := by
  have htpos : 0 < t := by linarith
  have h1 := (Chebyshev.theta_le_psi t).trans ((div_le_iff₀ htpos).mp (psi_div_le_of_ge hc0 ht))
  nlinarith

private lemma log_3000_bounds :
    (8.00636 : ℝ) < Real.log 3000 ∧ Real.log 3000 < 8.00637 := by
  rw [show (3000 : ℝ) = 2 ^ 3 * 3 * 5 ^ 3 by norm_num,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  exact ⟨by nlinarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9],
    by nlinarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]⟩

private lemma integral_theta_div_seg_bd {a b C la_lo la_hi lb_lo hi : ℝ}
    (ha : 10 ≤ a) (hab : a ≤ b) (hC : 0 ≤ C) (hθ : ∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t)
    (hla0 : 2 < la_lo) (hla : la_lo ≤ Real.log a ∧ Real.log a ≤ la_hi)
    (hlb0 : 0 < lb_lo) (hlb : lb_lo ≤ Real.log b)
    (hhi : C * (1 / (1 - 2 / la_lo)) * (b / lb_lo ^ 2 - a / la_hi ^ 2) ≤ hi) :
    ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ hi := by
  have h1 := integral_theta_div_le_of_le ha hab hC hθ
  have ha0 : 0 < a := by linarith
  have hden : 0 < 1 - 2 / la_lo := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hla0
  have hinv : 1 / (1 - 2 / Real.log a) ≤ 1 / (1 - 2 / la_lo) := by
    refine one_div_le_one_div_of_le hden ?_
    gcongr
    exact hla.1
  have hbr : b / Real.log b ^ 2 - a / Real.log a ^ 2 ≤ b / lb_lo ^ 2 - a / la_hi ^ 2 := by
    refine sub_le_sub ?_ ?_
    · exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hlb0)
        (pow_le_pow_left₀ hlb0.le hlb 2)
    · exact div_le_div_of_nonneg_left ha0.le (sq_pos_of_pos (by linarith))
        (pow_le_pow_left₀ (by linarith) hla.2 2)
  have hinv_nn : 0 ≤ 1 / (1 - 2 / Real.log a) :=
    div_nonneg zero_le_one (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (hla0.le.trans hla.1)))
  have hI_nn : 0 ≤ ∫ t in a..b, 1 / Real.log t ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ => by positivity
  have hden_pos : 0 < 1 - 2 / Real.log a := by
    rw [sub_pos, div_lt_one (by linarith [hla0, hla.1])]
    linarith [hla0, hla.1]
  have hbr_nn : 0 ≤ b / Real.log b ^ 2 - a / Real.log a ^ 2 := by
    have hI_le := integral_one_div_log_sq_le ha hab
    nlinarith [div_pos zero_lt_one hden_pos, hI_nn.trans hI_le]
  have hmul : C * (1 / (1 - 2 / Real.log a)) * (b / Real.log b ^ 2 - a / Real.log a ^ 2) ≤
      C * (1 / (1 - 2 / la_lo)) * (b / lb_lo ^ 2 - a / la_hi ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hinv hC) hbr hbr_nn (by positivity)
  exact h1.trans (hmul.trans hhi)

private lemma integral_theta_div_2_3000_le :
    ∫ t in (2 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      1015 / 10 + (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) * (3000 / Real.log 3000 ^ 2) -
        70 := by
  have hpi20 := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := 20) (by norm_num)
  have hpc20 : (Nat.primeCounting ⌊(20 : ℝ)⌋₊ : ℝ) = 8 := by
    rw [show ⌊(20 : ℝ)⌋₊ = 20 by norm_num]
    have h : Nat.primeCounting 20 = 8 := by decide
    exact_mod_cast h
  have hI2_20 : ∫ t in (2 : ℝ)..20, Chebyshev.theta t / (t * Real.log t ^ 2) ≤ 8 := by
    have hnn : 0 ≤ Chebyshev.theta 20 / Real.log 20 :=
      div_nonneg (Chebyshev.theta_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  have hi_tot : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 3000 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq 3000).mono_set Set.Ioc_subset_Icc_self)
  have hi_seg (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 3000) :
      IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume u v :=
    hi_tot.mono_set (by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by norm_num)]; exact Set.Icc_subset_Icc hu hv)
  have hsplit : ∫ t in (2 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..20, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (20 : ℝ)..100, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (100 : ℝ)..1000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (1000 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi_seg 2 20 (by norm_num) (by norm_num) (by norm_num))
          (hi_seg 20 3000 (by norm_num) (by norm_num) (by norm_num)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hi_seg 20 100 (by norm_num) (by norm_num) (by norm_num))
          (hi_seg 100 3000 (by norm_num) (by norm_num) (by norm_num)),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hi_seg 100 1000 (by norm_num) (by norm_num) (by norm_num))
          (hi_seg 1000 3000 (by norm_num) (by norm_num) (by norm_num))]
    ring
  have hA := chebyshevA_bounds
  have hl20 := log_two_pow_five_pow_bounds (m := 20) (a := 2) (b := 1) (by norm_num)
    (lo := 2.99573) (hi := 2.99574) (by norm_num) (by norm_num)
  have hl100 := log_two_pow_five_pow_bounds (m := 100) (a := 2) (b := 2) (by norm_num)
    (lo := 4.60517) (hi := 4.60518) (by norm_num) (by norm_num)
  have hl1000 := log_two_pow_five_pow_bounds (m := 1000) (a := 3) (b := 3) (by norm_num)
    (lo := 6.90775) (hi := 6.90776) (by norm_num) (by norm_num)
  have hl3000 := log_3000_bounds
  have hI_20 := integral_theta_div_seg_bd (a := 20) (b := 100) (C := 139 / 100) (hi := 105 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => (Chebyshev.theta_le_log4_mul_x (by linarith [ht.1])).trans (by
      have hl4 : Real.log 4 < 139 / 100 := by
        rw [Real.log_four_eq]
        linarith [Real.log_two_lt_d9]
      nlinarith [ht.1]))
    (by norm_num) ⟨hl20.1.le, hl20.2.le⟩ (by norm_num) hl100.1.le (by norm_num)
  have hI_100 :=
    integral_theta_div_seg_bd (a := 100) (b := 1000) (C := 1410 / 1000) (hi := 405 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => theta_le_of_ge (by norm_num) ht.1 (by nlinarith))
    (by norm_num) ⟨hl100.1.le, hl100.2.le⟩ (by norm_num) hl1000.1.le (by norm_num)
  have hI_1000 :=
    integral_theta_div_seg_bd (a := 1000) (b := 3000) (C := 1162 / 1000) (hi := 423 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      (fun t ht => theta_le_of_ge (by norm_num) ht.1 (by nlinarith))
    (by norm_num) ⟨hl1000.1.le, hl1000.2.le⟩ (by norm_num) hl3000.1.le (by norm_num)
  have hb3 : (70 : ℝ) ≤ (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) *
      (3000 / Real.log 3000 ^ 2) := by
    have hden0 : 0 < 1 - 2 / Real.log 3000 := by
      rw [sub_pos, div_lt_one (by linarith [hl3000.1])]
      linarith [hl3000.1]
    have hinv : 1 / (1 - 2 / 8.00637) ≤ 1 / (1 - 2 / Real.log 3000) :=
      one_div_le_one_div_of_le hden0 (by gcongr; linarith [hl3000.2])
    have hd : (3000 : ℝ) / 8.00637 ^ 2 ≤ 3000 / Real.log 3000 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith [hl3000.1]))
        (pow_le_pow_left₀ (by linarith [hl3000.1]) hl3000.2.le 2)
    have hmul : (1130 / 1000 : ℝ) * (1 / (1 - 2 / 8.00637)) * (3000 / 8.00637 ^ 2) ≤
        (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) * (3000 / Real.log 3000 ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hinv (by norm_num)) hd (by positivity) (by positivity)
    linarith [show (70 : ℝ) ≤ (1130 / 1000 : ℝ) * (1 / (1 - 2 / 8.00637)) * (3000 / 8.00637 ^ 2)
      by norm_num]
  linarith

private lemma primeCounting_le_1327 {x : ℝ} (hx : 8000 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (1327 / 1000 : ℝ) * x / Real.log x := by
  have hx2 : 2 ≤ x := by linarith
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  have hi_tot : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2))
      MeasureTheory.volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx2).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set Set.Ioc_subset_Icc_self)
  have hsplit : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..3000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hi_tot.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le hx2]
        exact Set.Icc_subset_Icc le_rfl (by linarith)))
      (hi_tot.mono_set (by
        rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hx2]
        exact Set.Icc_subset_Icc (by norm_num) le_rfl))).symm
  have hA := chebyshevA_bounds
  have hl3000 := log_3000_bounds
  have hl8000 := log_two_pow_five_pow_bounds (m := 8000) (a := 6) (b := 3) (by norm_num)
    (lo := 8.98719) (hi := 8.98720) (by norm_num) (by norm_num)
  have hI_3000 := integral_theta_div_le_of_le (a := 3000) (b := x) (C := 1130 / 1000)
    (by norm_num) (by linarith) (by norm_num) fun t ht =>
      theta_le_of_ge (by norm_num) ht.1 (by nlinarith)
  have hθx : Chebyshev.theta x ≤ (1117 / 1000 : ℝ) * x :=
    theta_le_of_ge (c0 := 8000) (by norm_num) hx (by nlinarith)
  have hcoeff_hi : (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) ≤ 1507 / 1000 := by
    have h1 : 1 / (1 - 2 / Real.log 3000) ≤ 1 / (1 - 2 / 8.00636) :=
      one_div_le_one_div_of_le (by norm_num) (by gcongr; exact hl3000.1.le)
    linarith [show (1130 / 1000 : ℝ) * (1 / (1 - 2 / 8.00636)) ≤ 1507 / 1000 by norm_num]
  have hlx : (8.98719 : ℝ) ≤ Real.log x := hl8000.1.le.trans (Real.log_le_log (by norm_num) hx)
  have hlx_pos : 0 < Real.log x := by linarith
  have hlogx_div : Real.log x / x ≤ 8.98720 / 8000 :=
    (log_div_le_of_8000_le hx).trans_eq (by norm_num)
  have hI3_clean : ∫ t in (3000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
      (1507 / 1000) * (x / Real.log x ^ 2) -
        (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) * (3000 / Real.log 3000 ^ 2) := by
    have hm : (1130 / 1000 : ℝ) * (1 / (1 - 2 / Real.log 3000)) * (x / Real.log x ^ 2) ≤
        1507 / 1000 * (x / Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff_hi (by positivity)
    linarith
  have hbase : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      1117 / 1000 * (x / Real.log x) + 315 / 10 + 1507 / 1000 * (x / Real.log x ^ 2) := by
    have hθ_div : Chebyshev.theta x / Real.log x ≤ 1117 / 1000 * (x / Real.log x) := by
      calc Chebyshev.theta x / Real.log x ≤ (1117 / 1000 * x) / Real.log x :=
            div_le_div_of_nonneg_right hθx hlx_pos.le
        _ = 1117 / 1000 * (x / Real.log x) := by ring
    linarith [integral_theta_div_2_3000_le]
  rw [le_div_iff₀ hlx_pos]
  have h1 : (1117 / 1000 * (x / Real.log x) + 315 / 10 + 1507 / 1000 * (x / Real.log x ^ 2)) *
      Real.log x = 1117 / 1000 * x + 315 / 10 * Real.log x + 1507 / 1000 * (x / Real.log x) := by
    field_simp [hlx_pos.ne']
  have h2 : Real.log x ≤ 89872 / 10000 / 8000 * x := by
    have htmp := (div_le_iff₀ (by linarith : 0 < x)).mp hlogx_div
    norm_num at htmp ⊢
    exact htmp
  have h3 : x / Real.log x ≤ x / (898719 / 100000) := by
    refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
    norm_num at hlx ⊢
    exact hlx
  have h4 : (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x ≤
      1117 / 1000 * x + 315 / 10 * Real.log x + 1507 / 1000 * (x / Real.log x) :=
    (mul_le_mul_of_nonneg_right hbase hlx_pos.le).trans_eq h1
  linarith

private noncomputable def abelH (t : ℝ) : ℝ :=
  t ^ 2 / (2 * Real.log t) - t ^ 2 / (2 * Real.log t ^ 2)

private lemma integral_sub_log_one_div_log_sq_ge {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) :
    abelH b - abelH a ≤ ∫ t in a..b, (Real.log t - 1) / Real.log t ^ 2 * t := by
  have hlog2 : ∀ t ∈ Set.uIcc a b, 2 < Real.log t := fun _ ht => by
    rw [Set.uIcc_of_le hab] at ht
    exact two_lt_log_of_eight_lt (by linarith [ht.1])
  let g : ℝ → ℝ := fun t =>
    t * (Real.log t - 1) / Real.log t ^ 2 - t * (Real.log t - 2) / (2 * Real.log t ^ 3)
  have hH : ∀ t ∈ Set.uIcc a b, HasDerivAt abelH (g t) t := by
    intro t ht
    have hl : 2 < Real.log t := hlog2 t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : Real.log t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => x ^ 2 / (2 * Real.log x))
        ((2 * t * (2 * Real.log t) - t ^ 2 * (2 * t⁻¹)) / (2 * Real.log t) ^ 2) t :=
      ((hasDerivAt_pow 2 t).congr_deriv (by ring)).div ((Real.hasDerivAt_log ht0).const_mul 2)
        (by positivity)
    have hd2 : HasDerivAt (fun x => x ^ 2 / (2 * Real.log x ^ 2))
        ((2 * t * (2 * Real.log t ^ 2) - t ^ 2 * (2 * (2 * Real.log t ^ 1 * t⁻¹))) /
          (2 * Real.log t ^ 2) ^ 2) t :=
      ((hasDerivAt_pow 2 t).congr_deriv (by ring)).div
        (((Real.hasDerivAt_log ht0).pow 2).const_mul 2) (by positivity)
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [g, pow_one]
    field_simp
    ring
  have hint_g : IntervalIntegrable g MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have hl0 : Real.log t ≠ 0 := by linarith [hlog2 t ht]
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt <|
      ((continuousAt_id.mul ((Real.continuousAt_log ht0).sub continuousAt_const)).div
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl0)).sub
      ((continuousAt_id.mul ((Real.continuousAt_log ht0).sub continuousAt_const)).div
        (((Real.continuousAt_log ht0).pow 3).const_mul 2) (by positivity))
  have hint_r : IntervalIntegrable (fun t => (Real.log t - 1) / Real.log t ^ 2 * t)
      MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have hl0 : Real.log t ≠ 0 := by linarith [hlog2 t ht]
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact ContinuousAt.continuousWithinAt <|
      (((Real.continuousAt_log ht0).sub continuousAt_const).div
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl0)).mul continuousAt_id
  calc abelH b - abelH a = ∫ t in a..b, g t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hH hint_g).symm
    _ ≤ ∫ t in a..b, (Real.log t - 1) / Real.log t ^ 2 * t := by
        refine intervalIntegral.integral_mono_on hab hint_g hint_r fun t ht => ?_
        have hl := hlog2 t (Set.uIcc_of_le hab ▸ ht)
        have ht0 : 0 ≤ t := by linarith [ht.1]
        have hrem : 0 ≤ t * (Real.log t - 2) / (2 * Real.log t ^ 3) := by positivity
        dsimp only [g]
        linarith [show t * (Real.log t - 1) / Real.log t ^ 2 =
          (Real.log t - 1) / Real.log t ^ 2 * t by ring]

private lemma setIntegral_abel_piece_ge {a b B : ℝ} (ha : 10 ≤ a) (hab : a ≤ b) (hB : 0 ≤ B)
    (hi : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2)) (Set.Ioc a b))
    (hθ : ∀ t ∈ Set.Icc a b, B * t ≤ Chebyshev.theta t - Real.log 2) :
    B * (abelH b - abelH a) ≤ ∫ t in Set.Ioc a b,
      (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2) := by
  have hlog1 : ∀ t ∈ Set.Icc a b, 1 ≤ Real.log t := fun t ht =>
    le_of_lt (by linarith [two_lt_log_of_eight_lt (by linarith [ht.1] : (8 : ℝ) < t)])
  have hint_l : MeasureTheory.IntegrableOn (fun t => B * ((Real.log t - 1) / Real.log t ^ 2 * t))
      (Set.Ioc a b) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine (ContinuousOn.intervalIntegrable fun t ht => ?_).const_mul B
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : Real.log t ≠ 0 := by linarith [hlog1 t ht]
    exact ContinuousAt.continuousWithinAt <|
      ((((Real.continuousAt_log ht0).sub continuousAt_const).div
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl0)).mul continuousAt_id)
  calc B * (abelH b - abelH a) ≤ B * ∫ t in a..b, (Real.log t - 1) / Real.log t ^ 2 * t :=
        mul_le_mul_of_nonneg_left (integral_sub_log_one_div_log_sq_ge ha hab) hB
    _ = ∫ t in Set.Ioc a b, B * ((Real.log t - 1) / Real.log t ^ 2 * t) := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab]
    _ ≤ ∫ t in Set.Ioc a b,
        (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2) := by
        refine MeasureTheory.setIntegral_mono_on hint_l hi measurableSet_Ioc fun t ht => ?_
        have hl1 := hlog1 t (Set.Ioc_subset_Icc_self ht)
        have hd_nn : 0 ≤ (Real.log t - 1) / Real.log t ^ 2 := by positivity
        have hle := mul_le_mul_of_nonneg_left (hθ t (Set.Ioc_subset_Icc_self ht)) hd_nn
        linarith

private lemma abelH_bounds {t lo hi a b : ℝ} (hlo : lo ≤ Real.log t)
    (hhi : Real.log t ≤ hi) (hlopos : 0 < lo) (ha : t ^ 2 / (2 * hi) - t ^ 2 / (2 * lo ^ 2) ≥ a)
    (hb : t ^ 2 / (2 * lo) - t ^ 2 / (2 * hi ^ 2) ≤ b) :
    a ≤ abelH t ∧ abelH t ≤ b := by
  have hl : 0 < Real.log t := by linarith
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  refine ⟨ha.trans (sub_le_sub ?_ ?_), (sub_le_sub ?_ ?_).trans hb⟩
  · exact div_le_div_of_nonneg_left ht0 (by positivity) (by gcongr)
  · exact div_le_div_of_nonneg_left ht0 (by positivity) (by gcongr)
  · exact div_le_div_of_nonneg_left ht0 (by positivity) (by gcongr)
  · exact div_le_div_of_nonneg_left ht0 (by positivity) (by gcongr)

private lemma abel_integral_split_ge {x : ℝ} (hx : 8000 ≤ x)
    (hi_clean : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2)) (Set.Ioc 1000 x)) :
    (794 / 1000 : ℝ) * (abelH 2500 - abelH 1000) +
      (854 / 1000) * (abelH 5000 - abelH 2500) +
      (879 / 1000) * (abelH x - abelH 5000) ≤
      ∫ t in Set.Ioc 1000 x,
        (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2) := by
  have hs1 : Set.Ioc (1000 : ℝ) x = Set.Ioc 1000 5000 ∪ Set.Ioc 5000 x :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by linarith)).symm
  have hs2 : Set.Ioc (1000 : ℝ) 5000 = Set.Ioc 1000 2500 ∪ Set.Ioc 2500 5000 :=
    (Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)).symm
  have hdisj1 : Disjoint (Set.Ioc (1000 : ℝ) 5000) (Set.Ioc 5000 x) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Set.Ioc (1000 : ℝ) 2500) (Set.Ioc 2500 5000) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hs1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioc
      (hi_clean.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      (hi_clean.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))),
    hs2, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioc
      (hi_clean.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
      (hi_clean.mono_set (Set.Ioc_subset_Ioc (by norm_num) (by linarith)))]
  have hp1 := setIntegral_abel_piece_ge (a := 1000) (b := 2500) (B := 794 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (hi_clean.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
    fun t ht => by linarith [theta_ge_1000 ht.1, ht.1, Real.log_two_lt_d9]
  have hp2 := setIntegral_abel_piece_ge (a := 2500) (b := 5000) (B := 854 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (hi_clean.mono_set (Set.Ioc_subset_Ioc (by norm_num) (by linarith)))
    fun t ht => by linarith [theta_ge_2500 ht.1, ht.1, Real.log_two_lt_d9]
  have hp3 := setIntegral_abel_piece_ge (a := 5000) (b := x) (B := 879 / 1000)
    (by norm_num) (by linarith) (by norm_num)
    (hi_clean.mono_set (Set.Ioc_subset_Ioc_left (by norm_num)))
    fun t ht => by linarith [theta_ge_5000 ht.1, ht.1, Real.log_two_lt_d9]
  linarith

private lemma abel_fixed_constants_ge :
    -(102600 : ℝ) ≤ (794 / 1000 : ℝ) * (abelH 2500 - abelH 1000) +
      (854 / 1000) * (abelH 5000 - abelH 2500) - (879 / 1000) * abelH 5000 := by
  have hl1000 := log_two_pow_five_pow_bounds (m := 1000) (a := 3) (b := 3) (by norm_num)
    (lo := 690775 / 100000) (hi := 690776 / 100000) (by norm_num) (by norm_num)
  have hl2500 := log_two_pow_five_pow_bounds (m := 2500) (a := 2) (b := 4) (by norm_num)
    (lo := 782404 / 100000) (hi := 782405 / 100000) (by norm_num) (by norm_num)
  have hl5000 := log_two_pow_five_pow_bounds (m := 5000) (a := 3) (b := 4) (by norm_num)
    (lo := 851719 / 100000) (hi := 851720 / 100000) (by norm_num) (by norm_num)
  have hH1 := abelH_bounds (t := 1000) (lo := 690775 / 100000) (hi := 690776 / 100000)
    hl1000.1.le hl1000.2.le (by norm_num) (a := 61880) (b := 61905) (by norm_num) (by norm_num)
  have hH2 := abelH_bounds (t := 2500) (lo := 782404 / 100000) (hi := 782405 / 100000)
    hl2500.1.le hl2500.2.le (by norm_num) (a := 348360) (b := 348390) (by norm_num) (by norm_num)
  have hH5 := abelH_bounds (t := 5000) (lo := 851719 / 100000) (hi := 851720 / 100000)
    hl5000.1.le hl5000.2.le (by norm_num) (a := 1295300) (b := 1295420) (by norm_num) (by norm_num)
  linarith

private lemma sum_abel_coeff_eq_theta {t : ℝ} (ht : 3 ≤ t) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, if 3 ≤ k ∧ k.Prime then Real.log k else 0) =
      Chebyshev.theta t - Real.log 2 := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have h2 : 2 ∈ Finset.Icc 0 ⌊t⌋₊ :=
    Finset.mem_Icc.mpr ⟨Nat.zero_le 2, Nat.le_floor (by norm_num; linarith)⟩
  rw [← Finset.add_sum_erase (Finset.Icc 0 ⌊t⌋₊) _ h2,
    ← Finset.add_sum_erase (Finset.Icc 0 ⌊t⌋₊) _ h2]
  have h2r : (if Nat.Prime 2 then Real.log (2 : ℕ) else 0) = Real.log 2 := by simp [Nat.prime_two]
  simp only [show ¬ 3 ≤ 2 by norm_num, false_and, ↓reduceIte, zero_add, h2r, add_sub_cancel_left]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne2 := (Finset.mem_erase.mp hk).1
  by_cases hkp : k.Prime
  · have hk3 : 3 ≤ k := by
      have := hkp.two_le
      omega
    simp [hk3, hkp]
  · simp [hkp]

private lemma sum_abel_primesLE_eq {x : ℝ} (hx : 3 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) =
      2 + ∑ k ∈ Finset.Icc 0 ⌊x⌋₊,
        (k / Real.log k) * (if 3 ≤ k ∧ k.Prime then Real.log k else 0) := by
  have h2mem : 2 ∈ Nat.primesLE ⌊x⌋₊ :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (by norm_num; linarith), Nat.prime_two⟩
  rw [← Finset.add_sum_erase _ _ h2mem]
  congr 1
  refine Finset.sum_bij_ne_zero (fun p _ _ => p)
    (fun p hp _ => Finset.mem_Icc.mpr
      ⟨Nat.zero_le p, (Nat.mem_primesLE.mp (Finset.erase_subset _ _ hp)).1⟩)
    (fun _ _ _ _ _ _ h => h) ?_ ?_
  · intro k hk hkc
    rw [Finset.mem_Icc] at hk
    simp only [ne_eq, mul_eq_zero, ite_eq_right_iff, not_or, not_forall] at hkc
    obtain ⟨_, ⟨⟨hk3, hkp⟩, _⟩⟩ := hkc
    exact ⟨k, Finset.mem_erase.mpr ⟨by omega, Nat.mem_primesLE.mpr ⟨hk.2, hkp⟩⟩, by positivity, rfl⟩
  · intro p hp _
    have hpe := Finset.mem_erase.mp hp
    have hp_mem := Nat.mem_primesLE.mp hpe.2
    have hp3 : 3 ≤ p := by
      have := hp_mem.2.two_le
      have := hpe.1
      omega
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < p))).ne'
    simp [hp3, hp_mem.2, div_mul_cancel₀ _ hlp]

private lemma abel_sum_primesLE_ge_1000 {x : ℝ} (hx : 8000 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ≤
      1117 / 1000 * (x ^ 2 / Real.log x) - 879 / 1000 * abelH x + 102602 := by
  let c : ℕ → ℝ := fun k => if 3 ≤ k ∧ k.Prime then Real.log k else 0
  let f : ℝ → ℝ := fun t => t / Real.log t
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t := fun t ht =>
    differentiableAt_id.div (Real.differentiableAt_log (by linarith [ht.1]))
      (Real.log_pos (by linarith [ht.1])).ne'
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv f t = (Real.log t - 1) / Real.log t ^ 2 := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd : HasDerivAt f ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hl0
    rw [hd.deriv]
    field_simp
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).congr_fun
      (fun t ht => (hderiv_eq t ht).symm) measurableSet_Icc
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt <|
      ((Real.continuousAt_log ht0).sub continuousAt_const).div
        ((Real.continuousAt_log ht0).pow 2) (pow_ne_zero 2 hl0)
  have habel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) x hdiff hf_int
  have hsum_lhs : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) =
      2 + ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k := sum_abel_primesLE_eq (by linarith)
  have hsum_c_x : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k ≤ Chebyshev.theta x := by
    rw [sum_abel_coeff_eq_theta (by linarith)]
    linarith [Real.log_two_gt_d9]
  have hc_nn : ∀ k, 0 ≤ c k := fun k => by
    dsimp only [c]
    split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast h.1.trans' (by norm_num))
    · exact le_rfl
  have hmono_sum : Monotone (fun t : ℝ => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
      fun k _ _ => hc_nn k
  have hi_prod : MeasureTheory.IntegrableOn
      (fun t : ℝ => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) (Set.Ioc 2 x) := by
    refine (hf_int.mono_set Set.Ioc_subset_Icc_self).mul_bdd (c := Chebyshev.theta x)
      hmono_sum.measurable.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => hc_nn k)]
    exact (hmono_sum ht.2).trans hsum_c_x
  have hnn_int : ∀ t ∈ Set.Ioc (2 : ℝ) x, 0 ≤ deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    intro t ht
    rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
    by_cases ht3 : t < 3
    · have hfl : ⌊t⌋₊ ≤ 2 := Nat.lt_succ_iff.mp ((Nat.floor_lt' (by norm_num)).mpr ht3)
      have h0 : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = 0 := Finset.sum_eq_zero fun k hk => by
        simp only [Finset.mem_Icc] at hk
        simp [c, show ¬ 3 ≤ k by omega]
      simp [h0]
    · have hl1 : 1 ≤ Real.log t :=
        le_trans (by linarith [Real.log_three_gt_d9])
          (Real.log_le_log (by norm_num) (not_lt.mp ht3))
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => hc_nn k)
  have hi_clean : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2)) (Set.Ioc 1000 x) := by
    refine (hi_prod.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))).congr_fun ?_ measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hderiv_eq t ⟨by linarith [ht.1], ht.2⟩, sum_abel_coeff_eq_theta (by linarith [ht.1])]
  have hint_ge : ∫ t in Set.Ioc 1000 x,
      (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2) ≤
      ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
    calc ∫ t in Set.Ioc 1000 x, (Real.log t - 1) / Real.log t ^ 2 * (Chebyshev.theta t - Real.log 2)
        = ∫ t in Set.Ioc 1000 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [hderiv_eq t ⟨by linarith [ht.1], ht.2⟩, sum_abel_coeff_eq_theta (by linarith [ht.1])]
      _ ≤ ∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k :=
          MeasureTheory.setIntegral_mono_set hi_prod
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc hnn_int)
            (Filter.Eventually.of_forall fun _ hy =>
              (Set.Ioc_subset_Ioc_left (by norm_num) : Set.Ioc (1000 : ℝ) x ⊆ Set.Ioc 2 x) hy)
  have hA := chebyshevA_bounds
  have hl8000 := log_two_pow_five_pow_bounds (m := 8000) (a := 6) (b := 3) (by norm_num)
    (lo := 898719 / 100000) (hi := 89872 / 10000) (by norm_num) (by norm_num)
  have hlx_pos : 0 < Real.log x := by
    have := hl8000.1.trans_le (Real.log_le_log (by norm_num) hx)
    linarith
  have hθx : Chebyshev.theta x ≤ (1117 / 1000 : ℝ) * x :=
    theta_le_of_ge (c0 := 8000) (by norm_num) hx (by nlinarith)
  have hsum_bd : f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k ≤ (1117 / 1000 : ℝ) * (x ^ 2 / Real.log x) := by
    have hfx_nn : 0 ≤ f x := div_nonneg (by linarith) hlx_pos.le
    calc f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k ≤ (x / Real.log x) * ((1117 / 1000) * x) :=
          mul_le_mul_of_nonneg_left (hsum_c_x.trans hθx) hfx_nn
      _ = 1117 / 1000 * (x ^ 2 / Real.log x) := by ring
  linarith [abel_integral_split_ge hx hi_clean, abel_fixed_constants_ge]

private lemma sum_primesLE_le_741 {x : ℝ} (hx : 8000 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ) ≤ (741 / 1000 : ℝ) * x ^ 2 / Real.log x := by
  have hl8000 := log_two_pow_five_pow_bounds (m := 8000) (a := 6) (b := 3) (by norm_num)
    (lo := 898719 / 100000) (hi := 89872 / 10000) (by norm_num) (by norm_num)
  have hlx : (898719 / 100000 : ℝ) ≤ Real.log x :=
    hl8000.1.le.trans (Real.log_le_log (by norm_num) hx)
  have hlx_pos : 0 < Real.log x := by linarith
  have hlogx_div2 : Real.log x / x ^ 2 ≤ (89872 / 10000 : ℝ) / 64000000 := by
    calc Real.log x / x ^ 2 = (Real.log x / x) * x⁻¹ := by ring
      _ ≤ (89872 / 10000 / 8000) * (8000 : ℝ)⁻¹ :=
          mul_le_mul (log_div_le_of_8000_le hx) (inv_anti₀ (by norm_num) hx) (by positivity)
            (by positivity)
      _ = (89872 / 10000 : ℝ) / 64000000 := by ring
  have h_abel_main := abel_sum_primesLE_ge_1000 hx
  rw [le_div_iff₀ hlx_pos]
  have h_inv_x2 : x ^ 2 / Real.log x ≤ x ^ 2 / (898719 / 100000) := by gcongr
  have h_x2_mul : 102602 * Real.log x ≤ 102602 * ((89872 / 10000 : ℝ) / 64000000) * x ^ 2 := by
    have := (div_le_iff₀ (by positivity : 0 < x ^ 2)).mp hlogx_div2
    nlinarith
  have hmul : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)) * Real.log x ≤
      (1117 / 1000 * (x ^ 2 / Real.log x) - 879 / 1000 * abelH x + 102602) * Real.log x :=
    mul_le_mul_of_nonneg_right h_abel_main hlx_pos.le
  have h_alg : (1117 / 1000 * (x ^ 2 / Real.log x) - 879 / 1000 * abelH x + 102602) * Real.log x =
      1117 / 1000 * x ^ 2 - 879 / 2000 * x ^ 2 + 879 / 2000 * (x ^ 2 / Real.log x) +
        102602 * Real.log x := by
    unfold abelH
    field_simp [hlx_pos.ne']
    ring
  linarith

end Chebyshev30Estimates

section DobBoundBasics

open _root_.Cslib.ForMathlib.AlgebraicGeometry

private lemma dobBound_of_non_unit {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hnon : ¬ (|(WeilHeightAndMahlerMeasure.primitiveMinPoly α).leadingCoeff| = 1 ∧
      |(WeilHeightAndMahlerMeasure.primitiveMinPoly α).coeff 0| = 1)) :
    dobBound (max 2 (minpoly ℚ α).natDegree) ≤
      (minpoly ℚ α).natDegree * NumberField.absLogHeight₁ α := by
  set P := WeilHeightAndMahlerMeasure.primitiveMinPoly α
  let PC := P.map (Int.castRingHom ℂ)
  have hM_eq :=
    WeilHeightAndMahlerMeasure.mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hα_int
  have hdeg_pos : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα_int
  have hlogM : (minpoly ℚ α).natDegree * NumberField.absLogHeight₁ α =
      Real.log PC.mahlerMeasure := by
    rw [hM_eq, Real.log_pow, NumberField.absLogHeight₁]
  have hlc_nz : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (WeilHeightAndMahlerMeasure.primitiveMinPoly_ne_zero α)
  have hc0_nz : P.coeff 0 ≠ 0 :=
    WeilHeightAndMahlerMeasure.primitiveMinPoly_coeff_zero_ne_zero hα_int hα0
  have h2_le_M : (2 : ℝ) ≤ PC.mahlerMeasure := by
    have h1 : (|P.leadingCoeff| : ℝ) ≤ PC.mahlerMeasure := by
      have hpc : PC.leadingCoeff = (P.leadingCoeff : ℂ) := by
        simpa [PC] using Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Int.castRingHom ℂ)
          (Int.cast_ne_zero.mpr hlc_nz)
      have hn : ‖(P.leadingCoeff : ℂ)‖ = (|P.leadingCoeff| : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      simpa [hpc, hn] using Polynomial.leadingCoeff_le_mahlerMeasure PC
    have h2 : (|P.coeff 0| : ℝ) ≤ PC.mahlerMeasure := by
      rw [← Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure.mahlerMeasure_reverse]
      have htr : PC.natTrailingDegree = 0 :=
        Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (show PC.coeff 0 ≠ 0 by
          simp only [PC, Polynomial.coeff_map, Int.coe_castRingHom]
          exact Int.cast_ne_zero.mpr hc0_nz))
      have hrev_lc : PC.reverse.leadingCoeff = (P.coeff 0 : ℂ) := by
        rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htr]
        simp [PC]
      have hn : ‖(P.coeff 0 : ℂ)‖ = (|P.coeff 0| : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
      simpa [hrev_lc, hn] using Polynomial.leadingCoeff_le_mahlerMeasure PC.reverse
    have hge2 : (2 : ℤ) ≤ |P.leadingCoeff| ∨ (2 : ℤ) ≤ |P.coeff 0| := by
      have h1_pos : (0 : ℤ) < |P.leadingCoeff| := abs_pos.mpr hlc_nz
      have h2_pos : (0 : ℤ) < |P.coeff 0| := abs_pos.mpr hc0_nz
      change ¬ (|P.leadingCoeff| = 1 ∧ |P.coeff 0| = 1) at hnon
      omega
    rcases hge2 with hge | hge
    · exact le_trans (by exact_mod_cast hge) h1
    · exact le_trans (by exact_mod_cast hge) h2
  have hlog2_le : Real.log 2 ≤ (minpoly ℚ α).natDegree * NumberField.absLogHeight₁ α := by
    rw [hlogM]
    exact Real.log_le_log (by norm_num) h2_le_M
  have hdob2 : dobBound 2 ≤ Real.log 2 := by
    have hdob : dobBound 2 = 1 / (4 * Real.exp 3) := by simp [dobBound]
    rw [hdob]
    have hexp3 : (16 : ℝ) ≤ 4 * Real.exp 3 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
          _ = Real.exp 3 := by
            rw [← Real.exp_natCast_mul]
            norm_num
      linarith
    have hdiv : 1 / (4 * Real.exp 3) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hexp3
    linarith [Real.log_two_gt_d9]
  exact (dobBound_antitone (le_max_left _ _)).trans (hdob2.trans hlog2_le)

end DobBoundBasics

section AsymptoticAndMainTheorem

private lemma asymptotic_logP_ge {m : ℕ} (hm : 2 ^ 188 ≤ m) :
    let L := Real.log (m : ℝ)
    let LL := Real.log L
    let P := (5 / 2 : ℝ) * L ^ 2 / LL
    (1303 / 10 : ℝ) ≤ L ∧ (485 / 100 : ℝ) ≤ LL ∧ (265 / 10 : ℝ) * LL ≤ L ∧
      (8000 : ℝ) ≤ P ∧ (53 : ℝ) ≤ 2 * L / LL ∧ (11 / 6 : ℝ) * LL ≤ Real.log P := by
  intro L LL P
  have hm_r : ((2 ^ 188 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hL_ge : (1303 / 10 : ℝ) ≤ L := by
    have hpow : Real.log ((2 ^ 188 : ℕ) : ℝ) = 188 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      norm_num
    have h1 := Real.log_le_log (by positivity) hm_r
    rw [hpow] at h1
    linarith [Real.log_two_gt_d9]
  have hLL_ge : (485 / 100 : ℝ) ≤ LL := by
    have h128 : ((2 ^ 7 : ℕ) : ℝ) ≤ L := by
      norm_num
      linarith
    have hpow : Real.log ((2 ^ 7 : ℕ) : ℝ) = 7 * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      norm_num
    have h1 := Real.log_le_log (by positivity) h128
    rw [hpow] at h1
    linarith [Real.log_two_gt_d9]
  have h265 : (265 / 10 : ℝ) * LL ≤ L := by
    have h135 : 0 < L / 135 := by linarith
    have hlog := Real.log_le_sub_one_of_pos h135
    rw [Real.log_div (by linarith) (by norm_num)] at hlog
    have hlog135 : Real.log 135 = 3 * Real.log 3 + Real.log 5 := by
      rw [show (135 : ℝ) = 3 ^ (3 : ℕ) * 5 by norm_num, Real.log_mul (by positivity) (by norm_num),
        Real.log_pow]; norm_num
    have hLL_ub : LL ≤ L / 135 + 39053 / 10000 := by
      linarith [Real.log_three_lt_d9, Real.log_five_lt_d9]
    nlinarith
  have hP_ge : (8000 : ℝ) ≤ P := by
    have hL_div : (265 / 10 : ℝ) ≤ L / LL := (le_div_iff₀ (by linarith)).mpr h265
    have hmul : (5 / 2 : ℝ) * (1303 / 10) * (265 / 10) ≤ (5 / 2 : ℝ) * L * (L / LL) := by
      nlinarith
    have hP_eq : P = (5 / 2 : ℝ) * L * (L / LL) := by
      simp [P]
      ring
    linarith
  have h2L_ge : (53 : ℝ) ≤ 2 * L / LL := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hlogP_ge : (11 / 6 : ℝ) * LL ≤ Real.log P := by
    have hP_eq : Real.log P = Real.log 5 - Real.log 2 + 2 * LL - LL.log := by
      have h52 : Real.log (5 / 2 : ℝ) = Real.log 5 - Real.log 2 :=
        Real.log_div (by norm_num) (by norm_num)
      simp only [P]
      rw [Real.log_div (by positivity) (by linarith),
        Real.log_mul (by norm_num) (pow_ne_zero 2 (by linarith)),
        Real.log_pow, h52]
      ring
    have hLL6 : Real.log LL ≤ LL / 6 + Real.log 6 - 1 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < LL / 6)
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      linarith
    have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  exact ⟨hL_ge, hLL_ge, h265, hP_ge, h2L_ge, hlogP_ge⟩

private lemma asymptotic_P_div_logP_le {L LL A C : ℝ} (k : ℕ) (hL_pos : 0 < L)
    (hLL_pos : 0 < LL) (hlogP : (11 / 6 : ℝ) * LL ≤ Real.log ((5 / 2 : ℝ) * L ^ 2 / LL))
    (hA : 0 ≤ A) (hC : A * (5 / 2 : ℝ) ^ k / (11 / 6 : ℝ) ≤ C) :
    let P := (5 / 2 : ℝ) * L ^ 2 / LL
    A * P ^ k / Real.log P ≤ C * (L ^ (2 * k) / LL ^ (k + 1)) := by
  intro P
  have h1 : A * P ^ k / Real.log P ≤ A * P ^ k / ((11 / 6 : ℝ) * LL) :=
    div_le_div_of_nonneg_left (mul_nonneg hA (pow_nonneg (by positivity) _))
      (by positivity) hlogP
  have h2 : A * P ^ k / ((11 / 6 : ℝ) * LL) =
      (A * (5 / 2 : ℝ) ^ k / (11 / 6 : ℝ)) * (L ^ (2 * k) / LL ^ (k + 1)) := by
    simp only [P, div_pow, mul_pow, pow_add, pow_one, ← pow_mul, mul_comm 2 k]
    field_simp [hLL_pos.ne']
  exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right hC (by positivity))

private lemma asymptotic_K_bounds {L LL K : ℝ} (hLL1 : 1 ≤ LL) (h25 : 25 * LL ≤ L)
    (hK_le : K ≤ 2 * L / LL) (hK0 : 0 ≤ K) :
    K ^ 2 ≤ 4 * (L ^ 2 / LL ^ 2) ∧ K ≤ (2 / 25 : ℝ) * (L ^ 2 / LL ^ 2) ∧
      K ≤ (5 / 10000 : ℝ) * (L ^ 4 / LL ^ 3) := by
  have hLL_pos : 0 < LL := by linarith
  have hL_pos : 0 < L := by linarith
  refine ⟨?_, hK_le.trans ?_, hK_le.trans ?_⟩
  · nlinarith [pow_le_pow_left₀ hK0 hK_le 2, show (2 * L / LL) ^ 2 = 4 * (L ^ 2 / LL ^ 2) by ring]
  · rw [mul_div_assoc', div_le_div_iff₀ hLL_pos (pow_pos hLL_pos 2)]
    nlinarith [show 0 ≤ L * LL by positivity]
  · have h_pow : (25 : ℝ) ^ 3 * LL ^ 3 ≤ L ^ 3 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) h25 3
    have hL4 : (2 : ℝ) * L * LL ^ 3 ≤ (5 / 10000 : ℝ) * L ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h_pow hL_pos.le, pow_nonneg hL_pos.le 4]
    rw [mul_div_assoc', div_le_div_iff₀ hLL_pos (pow_pos hLL_pos 3)]
    nlinarith [hL4, hLL1, pow_nonneg hL_pos.le 4]

private lemma asymptotic_voutier_of_cantorStraus {m : ℕ} {h : ℝ} (hm : 2 ^ 188 ≤ m)
    (hCS : ∀ (K : ℕ) (ps : Finset ℕ), 1 ≤ K → ps.Nonempty → (∀ p ∈ ps, p.Prime) →
      (K : ℝ) * ∑ p ∈ ps, Real.log p + ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) -
        (1 / 2 : ℝ) * ((K : ℝ) ^ 2 + ps.card) * Real.log (m * ((K : ℝ) + ps.card)) ≤
        (m : ℝ) * ((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ)) * h) :
    dobBound m ≤ m * h := by
  let L := Real.log (m : ℝ)
  let LL := Real.log L
  let P := (5 / 2 : ℝ) * L ^ 2 / LL
  obtain ⟨hL_ge, hLL_ge, h265, hP_ge, h2L_ge, hlogP_ge⟩ := asymptotic_logP_ge hm
  let K : ℕ := ⌊2 * L / LL⌋₊
  let ps : Finset ℕ := Nat.primesLE ⌊P⌋₊
  have hK1 : 1 ≤ K := le_trans (by decide) (Nat.le_floor h2L_ge)
  have hK_le : (K : ℝ) ≤ 2 * L / LL := Nat.floor_le (by positivity)
  have hK_ge : (52 / 53 : ℝ) * (2 * L / LL) ≤ (K : ℝ) := by
    have hfl : 2 * L / LL - 1 < K := Nat.sub_one_lt_floor _
    nlinarith [h2L_ge]
  have hps_prime : ∀ p ∈ ps, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hps_ne : ps.Nonempty :=
    ⟨2, Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_trans (by norm_num) hP_ge), Nat.prime_two⟩⟩
  have hcs := hCS K ps hK1 hps_ne hps_prime
  have hLL_pos : 0 < LL := by linarith
  have hL_pos : 0 < L := by linarith
  have h25 : 25 * LL ≤ L := by linarith
  have hfac_nn : 0 ≤ ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) :=
    Finset.sum_nonneg fun t _ => Real.log_nonneg (by exact_mod_cast Nat.factorial_pos t)
  have hr_rat : (ps.card : ℝ) ≤ (18096 / 10000 : ℝ) * (L ^ 2 / LL ^ 2) := by
    have h0 : (ps.card : ℝ) ≤ (1327 / 1000 : ℝ) * P ^ 1 / Real.log P := by
      simpa [ps, Nat.primesLE_card_eq_primeCounting] using primeCounting_le_1327 hP_ge
    exact h0.trans (asymptotic_P_div_logP_le 1 hL_pos hLL_pos hlogP_ge (by norm_num) (by norm_num))
  obtain ⟨hK_sq, hK_in_L2, hK_in_L4⟩ :=
    asymptotic_K_bounds (by linarith) h25 hK_le (Nat.cast_nonneg K)
  have hKr_rat : (K : ℝ) + (ps.card : ℝ) ≤ (189 / 100 : ℝ) * (L ^ 2 / LL ^ 2) := by linarith
  have hlogN : Real.log ((m : ℝ) * ((K : ℝ) + ps.card)) ≤ (108 / 100 : ℝ) * L := by
    have hpos_Kr : 0 < (K : ℝ) + ps.card := by positivity
    have hle_L2 : (K : ℝ) + (ps.card : ℝ) ≤ L ^ 2 := by
      refine hKr_rat.trans ?_
      rw [mul_div_assoc', div_le_iff₀ (pow_pos hLL_pos 2)]
      exact (mul_le_mul_of_nonneg_right (show (189 / 100 : ℝ) ≤ LL ^ 2 by nlinarith)
        (sq_nonneg L)).trans_eq (mul_comm _ _)
    have hl : Real.log ((K : ℝ) + ps.card) ≤ 2 * LL := by
      simpa [Real.log_pow] using Real.log_le_log hpos_Kr hle_L2
    rw [Real.log_mul (by positivity : (m : ℝ) ≠ 0) hpos_Kr.ne']
    linarith
  have hS_rat : ∑ p ∈ ps, (p : ℝ) ≤ (25265 / 10000 : ℝ) * (L ^ 4 / LL ^ 3) :=
    (sum_primesLE_le_741 hP_ge).trans
      (asymptotic_P_div_logP_le 2 hL_pos hLL_pos hlogP_ge (by norm_num) (by norm_num))
  have hKS_rat : (K : ℝ) + ∑ p ∈ ps, (p : ℝ) ≤ (2527 / 1000 : ℝ) * (L ^ 4 / LL ^ 3) := by
    linarith
  have h_lhs_bd : (1238 / 1000 : ℝ) * (L ^ 3 / LL ^ 2) ≤
      (K : ℝ) * ∑ p ∈ ps, Real.log (p : ℝ) + ∑ t ∈ Finset.range K, Real.log (Nat.factorial t : ℝ) -
        (1 / 2 : ℝ) * ((K : ℝ) ^ 2 + ps.card) * Real.log ((m : ℝ) * ((K : ℝ) + ps.card)) := by
    have hK_theta : (52 / 53 * 2 * 892 / 1000 * 5 / 2 : ℝ) * (L ^ 3 / LL ^ 2) ≤
        (K : ℝ) * ∑ p ∈ ps, Real.log (p : ℝ) := by
      have hth := mul_le_mul hK_ge (theta_ge_8000 hP_ge) (by positivity) (by positivity)
      rw [show (52 / 53 * 2 * 892 / 1000 * 5 / 2 : ℝ) * (L ^ 3 / LL ^ 2) =
          (52 / 53 : ℝ) * (2 * L / LL) * ((892 / 1000 : ℝ) * P) by
        simp only [P]
        field_simp [hLL_pos.ne']]
      simpa [ps, Chebyshev.theta_eq_sum_primesLE] using hth
    have hneg_bd : (1 / 2 : ℝ) * ((K : ℝ) ^ 2 + ps.card) *
        Real.log ((m : ℝ) * ((K : ℝ) + ps.card)) ≤ (31374 / 10000 : ℝ) * (L ^ 3 / LL ^ 2) := by
      have hmKr : (1 : ℝ) ≤ m * ((K : ℝ) + ps.card) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ m))
          (by exact_mod_cast (by omega : 1 ≤ K + ps.card))
      calc _ ≤ (2905 / 1000 : ℝ) * (L ^ 2 / LL ^ 2) * ((108 / 100 : ℝ) * L) :=
            mul_le_mul (by linarith) hlogN (Real.log_nonneg hmKr) (by positivity)
        _ = (31374 / 10000 : ℝ) * (L ^ 3 / LL ^ 2) := by ring
    have hnum : (1238 / 1000 : ℝ) ≤ 52 / 53 * 2 * 892 / 1000 * 5 / 2 - 31374 / 10000 := by norm_num
    linarith [mul_le_mul_of_nonneg_right hnum (show 0 ≤ L ^ 3 / LL ^ 2 by positivity)]
  have hden_bd : ((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ)) ≤
      (478 / 100 : ℝ) * (L ^ 6 / LL ^ 5) := by
    have h1 := mul_le_mul hKr_rat hKS_rat (by positivity) (by positivity)
    rw [show (189 / 100 : ℝ) * (L ^ 2 / LL ^ 2) * ((2527 / 1000 : ℝ) * (L ^ 4 / LL ^ 3)) =
        (189 * 2527 / 100000 : ℝ) * (L ^ 6 / LL ^ 5) by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hm16 : ¬ m ≤ 15 := by
    have : (16 : ℕ) ≤ 2 ^ 188 := by decide
    omega
  simp only [dobBound, hm16, ↓reduceIte, voutierExpr]
  have hden_pos : 0 < ((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ)) := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    have : 0 ≤ ∑ p ∈ ps, (p : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have h_chain : (1 / 4 : ℝ) * (LL / L) ^ 3 *
      (((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ))) ≤
      ((m : ℝ) * h) * (((K : ℝ) + ps.card) * ((K : ℝ) + ∑ p ∈ ps, (p : ℝ))) := by
    have h1 : (1 / 4 : ℝ) * (LL / L) ^ 3 * ((478 / 100 : ℝ) * (L ^ 6 / LL ^ 5)) ≤
        (1238 / 1000 : ℝ) * (L ^ 3 / LL ^ 2) := by
      rw [show (1 / 4 : ℝ) * (LL / L) ^ 3 * ((478 / 100 : ℝ) * (L ^ 6 / LL ^ 5)) =
          (478 / 400 : ℝ) * (L ^ 3 / LL ^ 2) by
        field_simp [hL_pos.ne', hLL_pos.ne']
        ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (mul_le_mul_of_nonneg_left hden_bd (by positivity)).trans
      (h1.trans (h_lhs_bd.trans (hcs.trans_eq (by ring))))
  exact le_of_mul_le_mul_right h_chain hden_pos

open _root_.Cslib.ForMathlib.AlgebraicGeometry in
private lemma primitiveMinPoly_monic_of_abs_lc_one {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α)
    (hlc : |(WeilHeightAndMahlerMeasure.primitiveMinPoly α).leadingCoeff| = 1) :
    ∃ P₀ : ℤ[X], P₀.Monic ∧ P₀.map (Int.castRingHom ℚ) = minpoly ℚ α ∧
      (P₀.map (Int.castRingHom ℂ)).mahlerMeasure =
        NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree ∧
      |P₀.coeff 0| = |(WeilHeightAndMahlerMeasure.primitiveMinPoly α).coeff 0| := by
  let P := WeilHeightAndMahlerMeasure.primitiveMinPoly α
  have hsq : P.leadingCoeff * P.leadingCoeff = 1 := by
    have h1 : P.leadingCoeff ^ 2 = 1 := by
      rw [← sq_abs, hlc]
      norm_num
    linarith [sq P.leadingCoeff]
  refine ⟨Polynomial.C P.leadingCoeff * P, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul' (by
      rw [Polynomial.leadingCoeff_C, hsq]; exact one_ne_zero),
      Polynomial.leadingCoeff_C, hsq]
  · rw [Polynomial.map_mul, Polynomial.map_C,
      WeilHeightAndMahlerMeasure.primitiveMinPoly_map_rat hα_int,
      ← mul_assoc, ← Polynomial.C_mul, Int.coe_castRingHom, ← Int.cast_mul, hsq, Int.cast_one,
      Polynomial.C_1, one_mul]
  · have hmah := WeilHeightAndMahlerMeasure.mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow
      hα_int
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.mahlerMeasure_mul,
      Polynomial.mahlerMeasure_const, Int.coe_castRingHom, ← Complex.ofReal_intCast,
      Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hlc, Int.cast_one, one_mul, hmah]
  · rw [Polynomial.coeff_C_mul, abs_mul, hlc, one_mul]

private lemma dobBound_le_mul_absLogHeight₁ :
    ∀ m : ℕ, ∀ {K : Type*} [Field K] [CharZero K] {α : K},
      IsIntegral ℚ α → α ≠ 0 → (∀ n : ℕ, 0 < n → α ^ n ≠ 1) →
      (minpoly ℚ α).natDegree = m →
      dobBound (max 2 m) ≤ (m : ℝ) * NumberField.absLogHeight₁ α := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K _ _ α hα_int hα0 hnt hm_eq
    let P := Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure.primitiveMinPoly α
    by_cases hunit : |P.leadingCoeff| = 1 ∧ |P.coeff 0| = 1
    · have hm_pos : 0 < m := hm_eq ▸ minpoly.natDegree_pos hα_int
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        obtain ⟨P₀, hP₀_mon, hP₀_rat, _, hP₀_c0_eq⟩ :=
          primitiveMinPoly_monic_of_abs_lc_one hα_int hunit.1
        have hP₀_deg : P₀.natDegree = (minpoly ℚ α).natDegree :=
          (hP₀_mon.natDegree_map (Int.castRingHom ℚ)).symm.trans
            (congrArg Polynomial.natDegree hP₀_rat)
        have hP₀_deg1 : P₀.natDegree = 1 := hP₀_deg.trans (hm_eq.trans hm1)
        have hP₀_c0 : |P₀.coeff 0| = 1 := hP₀_c0_eq.trans hunit.2
        have hP₀_eq : P₀ = Polynomial.X + Polynomial.C (P₀.coeff 0) := by
          conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP₀_deg1.le]
          rw [← hP₀_deg1, Polynomial.coeff_natDegree, hP₀_mon.leadingCoeff,
            Polynomial.C_1, one_mul]
        have haeval : α + (P₀.coeff 0 : K) = 0 := by
          have hm_ae := minpoly.aeval ℚ α
          rw [← hP₀_rat] at hm_ae
          have hm_int : Polynomial.aeval α P₀ = 0 := by
            change Polynomial.aeval α (Polynomial.map (algebraMap ℤ ℚ) P₀) = 0 at hm_ae
            rwa [Polynomial.aeval_map_algebraMap ℚ α P₀] at hm_ae
          rw [hP₀_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at hm_int
          exact hm_int
        have hα_eq : α = -(P₀.coeff 0 : K) := eq_neg_of_add_eq_zero_left haeval
        have hα_sq : α ^ 2 = 1 := by
          rw [hα_eq, neg_sq, ← Int.cast_pow, ← sq_abs, hP₀_c0, one_pow, Int.cast_one]
        exact hnt 2 (by decide) hα_sq
      have hmax : max 2 m = m := max_eq_right hm2
      rw [hmax]
      by_cases hcoll : ∃ p : ℕ, p.Prime ∧
          (IntermediateField.adjoin ℚ ({α ^ p} : Set K) : IntermediateField ℚ K) ≠
            IntermediateField.adjoin ℚ ({α} : Set K)
      · obtain ⟨p, hp, hp_ne⟩ := hcoll
        obtain ⟨c, hc0, hc_int, hc_nt, hdc_pos, hdc_lt, hmul_le⟩ :=
          degree_collapse_of_adjoin_ne hα_int hnt hp.pos hp_ne
        have hih := ih (minpoly ℚ c).natDegree (hm_eq ▸ hdc_lt) hc_int hc0 hc_nt rfl
        have hanti : dobBound m ≤ dobBound (max 2 (minpoly ℚ c).natDegree) :=
          dobBound_antitone (max_le hm2 (hm_eq ▸ hdc_lt.le))
        exact hanti.trans (hih.trans (hm_eq ▸ hmul_le))
      · push Not at hcoll
        obtain ⟨P₀, hP₀_mon, hP₀_rat, -, -⟩ :=
          primitiveMinPoly_monic_of_abs_lc_one hα_int hunit.1
        have hCS : ∀ (Kmul : ℕ) (ps : Finset ℕ),
            1 ≤ Kmul → ps.Nonempty → (∀ p ∈ ps, p.Prime) →
            (Kmul : ℝ) * ∑ p ∈ ps, Real.log p +
              ∑ t ∈ Finset.range Kmul, Real.log (Nat.factorial t : ℝ) -
              (1 / 2 : ℝ) * ((Kmul : ℝ) ^ 2 + ps.card) *
                Real.log (m * ((Kmul : ℝ) + ps.card)) ≤
              (m : ℝ) * ((Kmul : ℝ) + ps.card) * ((Kmul : ℝ) + ∑ p ∈ ps, (p : ℝ)) *
                NumberField.absLogHeight₁ α := fun Kmul ps hK _ hp => by
          rw [← hm_eq]
          exact cantorStraus_ineq hα0 hnt hP₀_mon hP₀_rat hK hp
            fun p hmem => hcoll p (hp p hmem)
        by_cases hm_le : m ≤ 2 ^ 188
        · exact finite_voutier_of_cantorStraus hm2 hm_le hCS
        · exact asymptotic_voutier_of_cantorStraus (by omega) hCS
    · exact hm_eq ▸ dobBound_of_non_unit hα_int hα0 hunit

/-- **Voutier's lower bound** ([Voutier1996], unnumbered `THEOREM`, p. 83): every nonzero
non-torsion algebraic number `α` of degree at most `d` (with `d ≥ 2`) satisfies
`(1/4) (log log d / log d) ^ 3 ≤ d h(α)`. Voutier states the bound with a strict inequality;
the non-strict form here is the one quoted in eqs. (6.12) and (6.14) of [AkhtariVaaler2022]. -/
public theorem absLogHeight₁_ge_voutier {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {d : ℕ}
    (hd : max 2 (minpoly ℚ α).natDegree ≤ d) :
    (1 / 4 : ℝ) * (Real.log (Real.log d) / Real.log d) ^ 3 ≤
      (d : ℝ) * NumberField.absLogHeight₁ α := by
  have hd2 : 2 ≤ d := le_trans (le_max_left _ _) hd
  have hm_le : (minpoly ℚ α).natDegree ≤ d := le_trans (le_max_right _ _) hd
  have h1 : dobBound (max 2 (minpoly ℚ α).natDegree) ≤
      ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α :=
    dobBound_le_mul_absLogHeight₁ (minpoly ℚ α).natDegree hα_int hα0 hnt rfl
  have h2 : voutierExpr d ≤ dobBound d := voutierExpr_le_dobBound hd2
  have h3 : dobBound d ≤ dobBound (max 2 (minpoly ℚ α).natDegree) :=
    dobBound_antitone hd
  have hlog_nn : 0 ≤ NumberField.absLogHeight₁ α :=
    Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure.absLogHeight₁_nonneg α
  have h4 : ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α ≤
      (d : ℝ) * NumberField.absLogHeight₁ α :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le) hlog_nn
  exact h2.trans (h3.trans (h1.trans h4))

/-! ### Non-vacuity witness -/

private example :
    (0 : ℝ) < (1 / 4 : ℝ) * (Real.log (Real.log 3) / Real.log 3) ^ 3 ∧
      (1 / 4 : ℝ) * (Real.log (Real.log 3) / Real.log 3) ^ 3 ≤
        (3 : ℝ) * NumberField.absLogHeight₁ (2 : ℚ) := by
  have hlog3 : 1 < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hll3 : 0 < Real.log (Real.log 3) := Real.log_pos hlog3
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (Real.log (Real.log 3) / Real.log 3) ^ 3 := by
    positivity
  have hdeg : (minpoly ℚ (2 : ℚ)).natDegree ≤ 1 :=
    (minpoly.natDegree_le (2 : ℚ)).trans_eq (Module.finrank_self ℚ)
  have hnt : ∀ n : ℕ, 0 < n → (2 : ℚ) ^ n ≠ 1 := fun _ hn =>
    ne_of_gt (one_lt_pow₀ (by norm_num) hn.ne')
  have hv := absLogHeight₁_ge_voutier (K := ℚ) (α := (2 : ℚ))
    isIntegral_algebraMap two_ne_zero hnt (d := 3) (max_le (by decide) (by omega))
  norm_num at hv
  exact ⟨hpos, hv⟩

end AsymptoticAndMainTheorem

end Cslib.ForMathlib.NumberTheory.RegulatorLowerBound
