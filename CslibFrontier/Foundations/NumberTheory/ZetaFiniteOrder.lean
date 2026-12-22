/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/LSeries/ZetaFiniteOrder.lean`)

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.StripBounds
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Right-half-plane bounds and finite order for the Riemann zeta function

This module proves an explicit right-half-plane bound for `riemannZeta` from the first-order
Euler–Maclaurin continuation and order-one (`≤ 1`) exponential growth bounds for
`completedRiemannZeta₀` (`Λ₀`) and the entire pole-cleared extension
`DirichletCharacter.LFunctionTrivChar₁ 1` (`(s - 1) ζ(s)`).

## Main results

* `Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos`:
  `‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re` for `0 < s.re` and `s ≠ 1` (supporting
  Euler–Maclaurin bound, unregistered under `Hadamard1893`).
* `Cslib.ForMathlib.NumberTheory.norm_cos_pi_half_mul_le_exp`:
  `‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |w.im| / 2)`.
* `Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_order_one`:
  `∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))`.
* `Cslib.ForMathlib.NumberTheory.zeta_minus_pole_entire_growth`:
  `∀ ε > 0, ∃ C > 0, ∀ z : ℂ, ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤`
  `Real.exp (C * (1 + ‖z‖) ^ (1 + ε))`.

## References

* [Hadamard1893], Part III, §§34–38 (pp. 210–215; citing Part II, §33 on p. 209), proving genus
  zero for Riemann's entire function `ξ(x)` (`s = 1 / 2 + i x`, matching
  `(1 + s * (s - 1) * completedRiemannZeta₀ s) / 2` everywhere on `ℂ`, and
  `π ^ (-s / 2) * Complex.Gamma (s / 2 + 1) * DirichletCharacter.LFunctionTrivChar₁ 1 s` away
  from negative even integers) considered as a function of `x²` (order `≤ 1` in `s`) via
  theta-integral Taylor coefficients (eqs. (45)–(53)); here `completedRiemannZeta₀_order_one`
  and `zeta_minus_pole_entire_growth` prove only the order `≤ 1` growth-bound intermediate step
  directly via functional equations, first-order Euler–Maclaurin continuation, and
  right-half-plane Stirling bounds (without constructing the genus-0 product factorization of
  §38), while `norm_riemannZeta_le_of_re_pos` is a derived supporting bound not in Hadamard
  §§33–38.
* [Titchmarsh1986] for classical completed-zeta background.
* Ported and adapted from
  [`ZetaFiniteOrder.lean`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/ZetaFiniteOrder.lean)
  in [`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9)
  (Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`), reusing
  `Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin`,
  `Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one`, and
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma` Stirling bounds, and strengthening the
  `(s - 1) ζ(s)` growth bound from quadratic exponent `2` to sharp order `1 + ε`.
-/

public section

namespace Cslib.ForMathlib.NumberTheory

open Complex Set MeasureTheory
open scoped Real

/-! ### Right-half-plane Euler–Maclaurin bound -/

private lemma norm_integral_fract_Ioi_one_le {s : ℂ} (hs : 0 < s.re) :
    ‖∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
  have hg : Integrable (fun u : ℝ => u ^ (-s.re - 1)) (volume.restrict (Ioi (1 : ℝ))) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have h_ae : ∀ᵐ u ∂volume.restrict (Ioi (1 : ℝ)),
      ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-s.re - 1) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := lt_trans zero_lt_one (mem_Ioi.mp hu)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u),
      Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _) (Int.fract_lt_one u).le
  calc
    ‖∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖
        ≤ ∫ u in Ioi (1 : ℝ), u ^ (-s.re - 1) := norm_integral_le_of_norm_le hg h_ae
    _ = 1 / s.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, show -s.re - 1 + 1 = -s.re by ring,
        Real.one_rpow]
      field_simp [hs.ne']

/-- **First-order Euler–Maclaurin bound for `ζ(s)` on `{s | 0 < s.re}`**:
for every `s : ℂ` with `0 < s.re` and `s ≠ 1`, `‖ζ(s)‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re`. -/
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re := by
  rw [Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin (N := 1) le_rfl hs hs1]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow]
  set I₁ : ℂ := ∫ u in Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)
  have h1 : ‖(1 : ℂ) + 1 / (s - 1)‖ ≤ 1 + ‖s - 1‖⁻¹ := by
    simpa only [one_div, norm_inv, norm_one] using norm_add_le (1 : ℂ) (1 / (s - 1))
  have h2 : ‖s * I₁‖ ≤ ‖s‖ / s.re := by
    rw [norm_mul, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (norm_integral_fract_Ioi_one_le hs)
      (norm_nonneg s)
  exact (norm_sub_le ((1 : ℂ) + 1 / (s - 1)) (s * I₁)).trans (add_le_add h1 h2)

private lemma norm_riemannZeta_le_two_add_two_norm {w : ℂ} (hw_re : (1 / 2 : ℝ) ≤ w.re)
    (hw_sub : (1 : ℝ) ≤ ‖w - 1‖) : ‖riemannZeta w‖ ≤ 2 * (1 + ‖w‖) := by
  have hw_pos : 0 < w.re := by linarith
  have hw1 : w ≠ 1 := fun h => by subst h; norm_num at hw_sub
  have hζ := norm_riemannZeta_le_of_re_pos hw_pos hw1
  have hinv : ‖w - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw_sub
  have hdiv : ‖w‖ / w.re ≤ 2 * ‖w‖ := by
    rw [div_eq_mul_inv]
    have hre_inv : w.re⁻¹ ≤ 2 := by
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / 2)
        hw_re
    nlinarith [norm_nonneg w]
  linarith

private lemma completedRiemannZeta_eq_mul_gammaℝ {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
  have hs0 : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hΓ0 : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hΓ0]

/-! ### Shared finite-order growth helpers -/

private lemma order_one_of_continuous_of_large {f : ℂ → ℂ} (hf : Continuous f)
    (hlarge : ∀ {ε : ℝ}, 0 < ε → ∃ C > 0, ∀ z : ℂ, 3 < ‖z‖ →
      ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))) :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := hlarge hε
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hf.continuousOn
  let M₀ : ℝ := max M 0
  let C : ℝ := max (Real.log (M₀ + 1) + 1) C₀
  refine ⟨C, lt_of_lt_of_le hC₀_pos (le_max_right _ _), fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 3
  · have hfz : ‖f z‖ ≤ M₀ + 1 := by
      have := hM z (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz))
      linarith [le_max_left M 0]
    have hbase : (1 : ℝ) ≤ (1 + ‖z‖) ^ (1 + ε) :=
      Real.one_le_rpow (by linarith [norm_nonneg z]) (by linarith)
    have hlogC : Real.log (M₀ + 1) ≤ C * (1 + ‖z‖) ^ (1 + ε) := by
      have hlog_le_C : Real.log (M₀ + 1) ≤ C := by
        have : Real.log (M₀ + 1) + 1 ≤ C := le_max_left _ _
        linarith
      have hC_nn : 0 ≤ C := (lt_of_lt_of_le hC₀_pos (le_max_right _ _)).le
      nlinarith
    calc
      ‖f z‖ ≤ M₀ + 1 := hfz
      _ = Real.exp (Real.log (M₀ + 1)) := (Real.exp_log (by linarith [le_max_right M 0])).symm
      _ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := Real.exp_le_exp.mpr hlogC
  · have hle := hC₀ z (lt_of_not_ge hz)
    refine hle.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma four_mul_sq_mul_exp_le_exp_rpow {ε d : ℝ} (hε : 0 < ε)
    (hd : 0 ≤ d) (w z : ℂ) (hw : ‖w‖ ≤ 1 + ‖z‖) :
    4 * (1 + ‖w‖) ^ (2 : ℕ) * Real.exp (‖w‖ * Real.log (1 + ‖w‖) + d * ‖w‖) ≤
      Real.exp (2 ^ (1 + ε) * (4 + d + 3 / ε) * (1 + ‖z‖) ^ (1 + ε)) := by
  let R : ℝ := 1 + ‖w‖
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg w]
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hpow1 : (1 : ℝ) ≤ R ^ (1 + ε) := Real.one_le_rpow hR1 (by linarith)
  have hpow_le : R ≤ R ^ (1 + ε) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : 1 ≤ 1 + ε)
  have hlog_part : (2 + ‖w‖) * Real.log R ≤ (3 / ε) * R ^ (1 + ε) := by
    have hl : Real.log R ≤ R ^ ε / ε := Real.log_le_rpow_div hRpos.le hε
    have hw_le : 2 + ‖w‖ ≤ 3 * R := by dsimp [R]; linarith [norm_nonneg w]
    calc
      (2 + ‖w‖) * Real.log R ≤ (3 * R) * (R ^ ε / ε) :=
        mul_le_mul hw_le hl (Real.log_nonneg hR1) (by positivity)
      _ = (3 / ε) * (R * R ^ ε) := by ring
      _ = (3 / ε) * R ^ (1 + ε) := by rw [Real.rpow_add hRpos (1 : ℝ) ε, Real.rpow_one]
  have hexp_arg : Real.log 4 + 2 * Real.log R + (‖w‖ * Real.log R + d * ‖w‖) ≤
      (4 + d + 3 / ε) * R ^ (1 + ε) := by
    have hlog4 : Real.log 4 ≤ 4 * R ^ (1 + ε) := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hwR : ‖w‖ ≤ R ^ (1 + ε) :=
      (by dsimp [R]; linarith [norm_nonneg w] : ‖w‖ ≤ R).trans hpow_le
    have hd_le : d * ‖w‖ ≤ d * R ^ (1 + ε) := mul_le_mul_of_nonneg_left hwR hd
    linarith
  have htransfer : R ^ (1 + ε) ≤ 2 ^ (1 + ε) * (1 + ‖z‖) ^ (1 + ε) := by
    have hR_le : R ≤ 2 * (1 + ‖z‖) := by dsimp [R]; linarith [norm_nonneg z]
    calc
      R ^ (1 + ε) ≤ (2 * (1 + ‖z‖)) ^ (1 + ε) :=
        Real.rpow_le_rpow hRpos.le hR_le (by linarith)
      _ = 2 ^ (1 + ε) * (1 + ‖z‖) ^ (1 + ε) :=
        Real.mul_rpow (by norm_num) (by linarith [norm_nonneg z])
  have hmul4 : 4 * R ^ (2 : ℕ) = Real.exp (Real.log 4 + 2 * Real.log R) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.rpow_natCast,
      Real.rpow_def_of_pos hRpos, Nat.cast_ofNat, mul_comm (Real.log R) 2]
  calc
    4 * R ^ (2 : ℕ) * Real.exp (‖w‖ * Real.log R + d * ‖w‖)
        = Real.exp (Real.log 4 + 2 * Real.log R + (‖w‖ * Real.log R + d * ‖w‖)) := by
          rw [hmul4, ← Real.exp_add]
    _ ≤ Real.exp ((4 + d + 3 / ε) * R ^ (1 + ε)) := Real.exp_le_exp.mpr hexp_arg
    _ ≤ Real.exp (2 ^ (1 + ε) * (4 + d + 3 / ε) * (1 + ‖z‖) ^ (1 + ε)) := by
        refine Real.exp_le_exp.mpr ?_
        have hcoef_nn : 0 ≤ 4 + d + 3 / ε := by positivity
        nlinarith [mul_le_mul_of_nonneg_left htransfer hcoef_nn]

/-! ### Finite order of `completedRiemannZeta₀` and `(s - 1) ζ(s)` -/

/-- The completed zeta function `completedRiemannZeta₀` (`Λ₀`) has order at most one:
for every `ε > 0`, there exists `C > 0` such that
`‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))` for all `z : ℂ`. -/
theorem completedRiemannZeta₀_order_one :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
      ‖completedRiemannZeta₀ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
  refine order_one_of_continuous_of_large differentiable_completedZeta₀.continuous ?_
  intro ε hε
  refine ⟨2 ^ (1 + ε) * (4 + 3 / ε), by positivity, fun z hz_large => ?_⟩
  let w : ℂ := if z.re < (1 / 2 : ℝ) then 1 - z else z
  have hzn1 : (1 : ℝ) ≤ ‖z - 1‖ := by
    have := norm_sub_norm_le z (1 : ℂ); rw [norm_one] at this; linarith
  have ⟨hΛ0_eq, hw_re, hw_norm_le, hw_norm1, hw_sub1⟩ :
      completedRiemannZeta₀ z = completedRiemannZeta₀ w ∧
      (1 / 2 : ℝ) ≤ w.re ∧ ‖w‖ ≤ 1 + ‖z‖ ∧ (1 : ℝ) ≤ ‖w‖ ∧ (1 : ℝ) ≤ ‖w - 1‖ := by
    by_cases hzr : z.re < (1 / 2 : ℝ)
    · simp only [w, hzr, ↓reduceIte, completedRiemannZeta₀_one_sub, Complex.sub_re, Complex.one_re,
        sub_sub_cancel_left, norm_neg]
      exact ⟨trivial, by linarith, by simpa only [norm_one] using norm_sub_le (1 : ℂ) z,
        by rwa [norm_sub_rev], by linarith⟩
    · simp only [w, hzr, ↓reduceIte]
      exact ⟨trivial, le_of_not_gt hzr, by linarith, by linarith, hzn1⟩
  have hΛ : ‖completedRiemannZeta w‖ ≤
      2 * (1 + ‖w‖) * Real.exp (‖w‖ * Real.log (1 + ‖w‖)) := by
    rw [completedRiemannZeta_eq_mul_gammaℝ (by linarith), norm_mul]
    exact mul_le_mul (norm_riemannZeta_le_two_add_two_norm hw_re hw_sub1)
      (Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero
        (by linarith) hw_norm1)
      (norm_nonneg _) (by positivity)
  have hΛ0_bd : ‖completedRiemannZeta₀ w‖ ≤
      4 * (1 + ‖w‖) ^ (2 : ℕ) * Real.exp (‖w‖ * Real.log (1 + ‖w‖) + 0 * ‖w‖) := by
    let E : ℝ := Real.exp (‖w‖ * Real.log (1 + ‖w‖))
    have hdef : completedRiemannZeta₀ w = completedRiemannZeta w + 1 / w + 1 / (1 - w) := by
      rw [completedRiemannZeta_eq w]; ring
    have hinv1 : ‖(1 : ℂ) / w‖ ≤ 1 := by
      simpa only [one_div, norm_inv] using inv_le_one_of_one_le₀ hw_norm1
    have hinv2 : ‖(1 : ℂ) / (1 - w)‖ ≤ 1 := by
      simpa only [one_div, norm_inv, norm_sub_rev] using inv_le_one_of_one_le₀ hw_sub1
    have htri : ‖completedRiemannZeta₀ w‖ ≤ ‖completedRiemannZeta w‖ + 2 := by
      rw [hdef]
      linarith [norm_add_le (completedRiemannZeta w + 1 / w) (1 / (1 - w)),
        norm_add_le (completedRiemannZeta w) (1 / w)]
    have hexp_ge : (1 : ℝ) ≤ E :=
      Real.one_le_exp_iff.mpr (mul_nonneg (norm_nonneg w)
        (Real.log_nonneg (by linarith [norm_nonneg w])))
    have h2_le : (2 : ℝ) ≤ 2 * (1 + ‖w‖) * E := by
      have h1 : (1 : ℝ) ≤ (1 + ‖w‖) * E :=
        one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg w]) hexp_ge
      linarith
    have h4_le : ‖completedRiemannZeta₀ w‖ ≤ 4 * (1 + ‖w‖) * E := by
      have hΛ' : ‖completedRiemannZeta w‖ ≤ 2 * (1 + ‖w‖) * E := hΛ
      linarith
    have hsq : (1 + ‖w‖) ≤ (1 + ‖w‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg w]
    calc
      ‖completedRiemannZeta₀ w‖ ≤ 4 * (1 + ‖w‖) * E := h4_le
      _ ≤ 4 * (1 + ‖w‖) ^ (2 : ℕ) * E := by gcongr
      _ = 4 * (1 + ‖w‖) ^ (2 : ℕ) * Real.exp (‖w‖ * Real.log (1 + ‖w‖) + 0 * ‖w‖) := by
          simp only [E, zero_mul, add_zero]
  rw [hΛ0_eq]
  simpa only [add_zero] using
    hΛ0_bd.trans (four_mul_sq_mul_exp_le_exp_rpow hε le_rfl w z hw_norm_le)

/-- Vertical growth bound `‖cos (π * w / 2)‖ ≤ exp (π * |w.im| / 2)`. -/
theorem norm_cos_pi_half_mul_le_exp (w : ℂ) :
    ‖Complex.cos (Real.pi * w / 2)‖ ≤ Real.exp (Real.pi * |w.im| / 2) := by
  let z : ℂ := Real.pi * w / 2
  have him : |z.im| = Real.pi * |w.im| / 2 := by
    simp only [z, Complex.div_ofNat_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hexp (u : ℂ) (hu : |u.im| = Real.pi * |w.im| / 2) :
      ‖Complex.exp (u * I)‖ ≤ Real.exp (Real.pi * |w.im| / 2) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
    exact Real.exp_le_exp.mpr (by linarith [neg_le_abs u.im])
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I)),
    hexp z him, hexp (-z) (by simpa using him)]

private lemma norm_two_mul_pi_cpow_neg_le_one {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ ≤ 1 := by
  have hcast : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by linarith)

private lemma norm_mul_riemannZeta_reflected_le
    {z : ℂ} (hz_large : 3 < ‖z‖) (hzr : ¬ (1 / 2 : ℝ) ≤ z.re) :
    ‖(z - 1) * riemannZeta z‖ ≤
      4 * (1 + ‖1 - z‖) ^ (2 : ℕ) *
        Real.exp (‖1 - z‖ * Real.log (1 + ‖1 - z‖) + 2 * ‖1 - z‖) := by
  let w : ℂ := 1 - z
  have hw_re : (1 / 2 : ℝ) ≤ w.re := by simp only [w, Complex.sub_re, Complex.one_re]; linarith
  have hw_norm1 : (1 : ℝ) ≤ ‖w‖ := by
    have := norm_sub_norm_le z (1 : ℂ); rw [norm_sub_rev, norm_one] at this; linarith
  have hw_sub1 : (1 : ℝ) ≤ ‖w - 1‖ := by
    rw [show w - 1 = -z by dsimp [w]; ring, norm_neg]; linarith
  have hw_ne_neg : ∀ n : ℕ, w ≠ -n := fun n hn => by
    have hre : w.re = -(n : ℝ) := by simpa using congrArg Complex.re hn
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := riemannZeta_one_sub hw_ne_neg (fun h => by rw [h] at hw_sub1; norm_num at hw_sub1)
  rw [show 1 - w = z by dsimp [w]; ring] at hfe
  calc
    ‖(z - 1) * riemannZeta z‖
        = ‖w‖ * (2 * ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ *
            ‖Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖) := by
          rw [norm_mul, show ‖z - 1‖ = ‖w‖ by rw [show z - 1 = -w by dsimp [w]; ring, norm_neg],
            hfe]
          simp only [norm_mul, Complex.norm_ofNat]
    _ ≤ (1 + ‖w‖) * (2 * 1 * Real.exp (‖w‖ * Real.log (1 + ‖w‖)) * Real.exp (2 * ‖w‖) *
          (2 * (1 + ‖w‖))) := by
        gcongr
        · linarith
        · exact norm_two_mul_pi_cpow_neg_le_one (by linarith)
        · exact Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero
            (by linarith) hw_norm1
        · exact (norm_cos_pi_half_mul_le_exp w).trans (Real.exp_le_exp.mpr (by
            nlinarith [Real.pi_lt_four, Complex.abs_im_le_norm w, abs_nonneg w.im]))
        · exact norm_riemannZeta_le_two_add_two_norm hw_re hw_sub1
    _ = 4 * (1 + ‖w‖) ^ (2 : ℕ) * Real.exp (‖w‖ * Real.log (1 + ‖w‖) + 2 * ‖w‖) := by
        rw [Real.exp_add]; ring

/-- The entire extension `DirichletCharacter.LFunctionTrivChar₁ 1` of `(s - 1) ζ(s)` has order
at most one: for every `ε > 0`, there exists `C > 0` such that
`‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))` for all `z`. -/
theorem zeta_minus_pole_entire_growth :
    ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
      ‖DirichletCharacter.LFunctionTrivChar₁ 1 z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε)) := by
  refine order_one_of_continuous_of_large
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).continuous ?_
  intro ε hε
  refine ⟨2 ^ (1 + ε) * (6 + 3 / ε), by positivity, fun z hz_large => ?_⟩
  rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one
    (fun h => by subst h; norm_num at hz_large)]
  by_cases hzr : (1 / 2 : ℝ) ≤ z.re
  · have hsub1 : (1 : ℝ) ≤ ‖z - 1‖ := by
      linarith [norm_sub_norm_le z (1 : ℂ), norm_one (α := ℂ)]
    have hexp1 : (1 : ℝ) ≤ Real.exp (‖z‖ * Real.log (1 + ‖z‖) + 2 * ‖z‖) :=
      Real.one_le_exp (add_nonneg (mul_nonneg (norm_nonneg z)
        (Real.log_nonneg (by linarith [norm_nonneg z]))) (by positivity))
    have hmul : ‖(z - 1) * riemannZeta z‖ ≤
        4 * (1 + ‖z‖) ^ (2 : ℕ) * Real.exp (‖z‖ * Real.log (1 + ‖z‖) + 2 * ‖z‖) := by
      rw [norm_mul]
      nlinarith [norm_sub_le z (1 : ℂ), norm_one (α := ℂ),
        norm_riemannZeta_le_two_add_two_norm hzr hsub1, norm_nonneg (z - 1),
        norm_nonneg (riemannZeta z), sq_nonneg (1 + ‖z‖)]
    exact hmul.trans (by
      simpa only [show (4 + 2 : ℝ) = 6 by norm_num] using
        four_mul_sq_mul_exp_le_exp_rpow hε (d := 2) (by norm_num) z z (by linarith))
  · have hw_le : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa only [norm_one] using norm_sub_le (1 : ℂ) z
    exact (norm_mul_riemannZeta_reflected_le hz_large hzr).trans
      (by simpa only [show (4 + 2 : ℝ) = 6 by norm_num] using
        four_mul_sq_mul_exp_le_exp_rpow hε (d := 2) (by norm_num) (1 - z) z hw_le)

end Cslib.ForMathlib.NumberTheory
