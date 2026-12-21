/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Foundations.Data.Polynomial.Chebyshev
import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard Three Circles Theorem and Extremal Power Series Bound

This module formalizes Hadamard's Three Circles Theorem on complex annuli (derived from Mathlib's
`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'` via `f ∘ Complex.exp`),
together with the sharp `Θ(1 / (log M)^2)` extremal
`[0, 1]` supremum-norm bound for complex power series with `c 0 = 0`, `c 1 = 1`, and `ℓ₁`
coefficient length `∑' i, ‖c i‖ ≤ M` (`M ≥ 3 / 2`) from De, Nadimpalli, and Servedio
([DeNadimpalliServedio2020]).

Hadamard's original 1896 note ([Hadamard1896]) states log-convexity of the circle maximum
`M(r) = sup_{‖z‖ = r} ‖f z‖` for entire functions; lifting an annularly holomorphic function via
`Complex.exp` on the strip `log r₁ ≤ Re w ≤ log r₂` and applying Hadamard's Three Lines Theorem
extends this to
the pointwise annular formulation (`hadamard_three_circles_rpow`, `hadamard_three_circles`),
matching [DeNadimpalliServedio2020], §2.2, Theorem 12 (conference: Theorem 11).

## Main results

* `Cslib.Analysis.hadamard_three_circles_rpow`, `Cslib.Analysis.hadamard_three_circles`:
  Hadamard's Three Circles Theorem on complex annuli in multiplicative and logarithmic forms
  ([Hadamard1896]; [DeNadimpalliServedio2020], §2.2, Theorem 12 / conference Theorem 11).
* `Cslib.Analysis.power_series_sup_lower_bound_exists`: universal `Ω(1 / (log M)^2)` pointwise
  lower bound on `[0, 1]` for power series with `c 0 = 0`, `c 1 = 1`, and `∑' i, ‖c i‖ ≤ M`
  ([DeNadimpalliServedio2020], §3, Lemma 13 / conference Lemma 12).
* `Cslib.Analysis.best_possible_power_series`: matching `O(1 / (log M)^2)` upper bound from
  products of rescaled Chebyshev polynomials ([DeNadimpalliServedio2020], §3, Claim 14 and
  Appendix A, pp. 33–34 / conference Claim 13).

## References

* [J. Hadamard, *Sur les fonctions entières*, Bull. Soc. Math. France 24, 186–187][Hadamard1896]
* [A. De, S. Nadimpalli, R. A. Servedio, *Quantitative Correlation Inequalities via Semigroup
  Interpolation*, arXiv:2012.12216v1][DeNadimpalliServedio2020]
-/

public section

open Complex Set Filter Real Metric
open scoped Topology

namespace Cslib.Analysis

section ThreeCircles

/-- **Hadamard Three Circles Theorem**:
If `f : ℂ → ℂ` is continuous on the closed annulus `{z | r₁ ≤ ‖z‖ ≤ r₂}` and complex-differentiable
on the open annulus `{z | r₁ < ‖z‖ < r₂}` with `0 < r₁ < r₂`, and `M(t)` is the sup-norm of `f` on
`{z | ‖z‖ = t}` satisfying `‖f z‖ ≤ M₁` on `‖z‖ = r₁` and `‖f z‖ ≤ M₂` on `‖z‖ = r₂`, then for every
`r ∈ [r₁, r₂]` and every `z` with `‖z‖ = r`,
`log (r₂ / r₁) * log ‖f z‖ ≤ log (r₂ / r) * log M₁ + log (r / r₁) * log M₂`
(equivalently, `‖f z‖ ^ log (r₂ / r₁) ≤ M₁ ^ log (r₂ / r) * M₂ ^ log (r / r₁)`).
Here we state both the multiplicative form (which handles `f z = 0` or `Mᵢ = 0` cleanly without
`Real.log 0 = 0` junk values) and the logarithmic form when `0 < M₁`, `0 < M₂`, and `f z ≠ 0`. -/
theorem hadamard_three_circles_rpow {f : ℂ → ℂ} {r₁ r₂ r M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr : r ∈ Set.Icc r₁ r₂)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hf_cont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hb₁ : ∀ z : ℂ, ‖z‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₂ : ∀ z : ℂ, ‖z‖ = r₂ → ‖f z‖ ≤ M₂)
    {z : ℂ} (hz : ‖z‖ = r) :
    ‖f z‖ ≤ M₁ ^ (Real.log (r₂ / r) / Real.log (r₂ / r₁)) *
      M₂ ^ (Real.log (r / r₁) / Real.log (r₂ / r₁)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hr_pos : 0 < r := hr₁.trans_le hr.1
  have hl_lt : Real.log r₁ < Real.log r₂ := Real.log_lt_log hr₁ hr₁₂
  have hmap_open : MapsTo Complex.exp
      (HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₂))
      {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun _ hw ↦
    ⟨by simpa only [Complex.norm_exp, Real.exp_log hr₁] using Real.exp_lt_exp.mpr hw.1,
     by simpa only [Complex.norm_exp, Real.exp_log hr₂] using Real.exp_lt_exp.mpr hw.2⟩
  have hmap_closed : MapsTo Complex.exp
      (HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₂))
      {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := fun _ hw ↦
    ⟨by simpa only [Complex.norm_exp, Real.exp_log hr₁] using Real.exp_le_exp.mpr hw.1,
     by simpa only [Complex.norm_exp, Real.exp_log hr₂] using Real.exp_le_exp.mpr hw.2⟩
  have hcomp : IsCompact {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := by
    convert (isCompact_closedBall (0 : ℂ) r₂).diff (isOpen_ball (x := (0 : ℂ)) (ε := r₁)) using 1
    ext w
    simp [and_comm]
  obtain ⟨C, hC⟩ := (hcomp.image_of_continuousOn hf_cont.norm).bddAbove
  have hdiff : DiffContOnCl ℂ (f ∘ Complex.exp)
      (HadamardThreeLines.verticalStrip (Real.log r₁) (Real.log r₂)) :=
    ⟨hf_diff.comp Complex.differentiable_exp.differentiableOn hmap_open, by
      dsimp only [HadamardThreeLines.verticalStrip]
      rw [Complex.closure_preimage_re, closure_Ioo hl_lt.ne]
      exact hf_cont.comp Complex.continuous_exp.continuousOn hmap_closed⟩
  have hw₀ : Complex.log z ∈
      HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₂) := by
    simp only [HadamardThreeLines.verticalClosedStrip, mem_preimage, Complex.log_re, hz, mem_Icc]
    exact ⟨Real.log_le_log hr₁ hr.1, Real.log_le_log hr_pos hr.2⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ hr_pos)
  have hbound := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f := f ∘ Complex.exp) hl_lt hw₀ hdiff
    ⟨C, by rintro _ ⟨w, hw, rfl⟩; exact hC ⟨_, hmap_closed hw, rfl⟩⟩
    (fun w hw ↦ hb₁ _ (by rw [Complex.norm_exp, mem_singleton_iff.mp hw, Real.exp_log hr₁]))
    (fun w hw ↦ hb₂ _ (by rw [Complex.norm_exp, mem_singleton_iff.mp hw, Real.exp_log hr₂]))
  have hsub : 1 - Real.log (r / r₁) / Real.log (r₂ / r₁) =
      Real.log (r₂ / r) / Real.log (r₂ / r₁) := by
    rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr_pos.ne' hr₁.ne',
      Real.log_div hr₂.ne' hr_pos.ne', one_sub_div (sub_ne_zero.mpr hl_lt.ne')]
    ring
  simpa only [Function.comp_apply, Complex.exp_log hz_ne, Complex.log_re, hz,
    ← Real.log_div hr₂.ne' hr₁.ne', ← Real.log_div hr_pos.ne' hr₁.ne', hsub] using hbound

/-- Logarithmic form of **Hadamard's Three Circles Theorem**:
`log (r₂ / r₁) * log ‖f z‖ ≤ log (r₂ / r) * log M₁ + log (r / r₁) * log M₂`
whenever `0 < M₁`, `0 < M₂`, and `f z ≠ 0`. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {r₁ r₂ r M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr : r ∈ Set.Icc r₁ r₂)
    (hf_diff : DifferentiableOn ℂ f {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (hf_cont : ContinuousOn f {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂})
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hb₁ : ∀ z : ℂ, ‖z‖ = r₁ → ‖f z‖ ≤ M₁)
    (hb₂ : ∀ z : ℂ, ‖z‖ = r₂ → ‖f z‖ ≤ M₂)
    {z : ℂ} (hz : ‖z‖ = r) (hfz : f z ≠ 0) :
    Real.log (r₂ / r₁) * Real.log ‖f z‖ ≤
      Real.log (r₂ / r) * Real.log M₁ + Real.log (r / r₁) * Real.log M₂ := by
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hlog_le := Real.log_le_log (norm_pos_iff.mpr hfz)
    (hadamard_three_circles_rpow hr₁ hr₁₂ hr hf_diff hf_cont hb₁ hb₂ hz)
  rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ _).ne' (Real.rpow_pos_of_pos hM₂ _).ne',
    Real.log_rpow hM₁, Real.log_rpow hM₂] at hlog_le
  refine (mul_le_mul_of_nonneg_left hlog_le hlog_pos.le).trans_eq ?_
  field_simp [hlog_pos.ne']

end ThreeCircles

section MainLemma

/-- Divided power series `q(t) = ∑' n, c (n + 1) * t ^ n`.
When `c 0 = 0`, `p(t) = t * q(t)` on `‖t‖ ≤ 1` and `q(0) = c 1`. -/
private noncomputable def dividedSeries (c : ℕ → ℂ) (t : ℂ) : ℂ :=
  ∑' n : ℕ, c (n + 1) * t ^ n

private lemma norm_term_le (c : ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖c * z ^ n‖ ≤ ‖c‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

private lemma norm_dividedSeries_le {c : ℕ → ℂ} {M : ℝ}
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖dividedSeries c z‖ ≤ M := by
  have hs1 : Summable (fun n ↦ ‖c (n + 1)‖) := (summable_nat_add_iff 1).2 hc_sum
  have hsn : Summable (fun n ↦ ‖c (n + 1) * z ^ n‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_term_le _ hz n) hs1
  refine (norm_tsum_le_tsum_norm hsn).trans
    ((hsn.tsum_le_tsum (fun n ↦ norm_term_le _ hz n) hs1).trans ?_)
  rw [hc_sum.tsum_eq_zero_add] at hc_le
  linarith [norm_nonneg (c 0)]

private lemma mul_dividedSeries_eq {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hc_sum : Summable (fun i ↦ ‖c i‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z * dividedSeries c z = ∑' i : ℕ, c i * z ^ i := by
  have hsumm : Summable (fun i : ℕ ↦ c i * z ^ i) :=
    .of_norm_bounded hc_sum (fun i ↦ norm_term_le _ hz i)
  have hshift : Summable (fun n : ℕ ↦ c (n + 1) * z ^ n) :=
    .of_norm_bounded ((summable_nat_add_iff 1).2 hc_sum) (fun n ↦ norm_term_le _ hz n)
  rw [dividedSeries, ← hshift.tsum_mul_left, hsumm.tsum_eq_zero_add, hc0, zero_mul, zero_add]
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ']
  ring

private lemma dividedSeries_zero (c : ℕ → ℂ) : dividedSeries c 0 = c 1 := by
  unfold dividedSeries
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp

private lemma continuousOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    ContinuousOn (dividedSeries c) (closedBall (0 : ℂ) 1) :=
  continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    ((summable_nat_add_iff 1).2 hc_sum) fun n _ hz ↦
      norm_term_le (c (n + 1)) (mem_closedBall_zero_iff.mp hz) n

private lemma differentiableOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    DifferentiableOn ℂ (dividedSeries c) (ball (0 : ℂ) 1) :=
  differentiableOn_tsum_of_summable_norm ((summable_nat_add_iff 1).2 hc_sum)
    (fun n ↦ (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
    isOpen_ball fun n _ hz ↦ norm_term_le (c (n + 1)) (mem_ball_zero_iff.mp hz).le n

/-- Joukowsky map `h(z) = A * (z + z⁻¹) + B` sending the unit circle to a real interval. -/
private noncomputable def joukowskyMap (δ : ℝ) (z : ℂ) : ℂ :=
  ((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹) + (((8 + 17 * δ) / 25 : ℝ) : ℂ)

private lemma joukowskyMap_differentiableOn (δ : ℝ) :
    DifferentiableOn ℂ (joukowskyMap δ) {z : ℂ | z ≠ 0} :=
  ((differentiableOn_id.add differentiableOn_inv).const_mul _).add_const _

private lemma norm_joukowskyMap_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : ℂ) :
    ‖joukowskyMap δ z‖ ≤ (4 * (1 - δ) / 25) * (‖z‖ + ‖z‖⁻¹) + (8 + 17 * δ) / 25 := by
  have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
  have hB : 0 ≤ (8 + 17 * δ) / 25 := by positivity
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hA, abs_of_nonneg hB]
  gcongr
  exact (norm_add_le z z⁻¹).trans_eq (by rw [norm_inv])

private lemma norm_joukowskyMap_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ ≤ 4) :
    ‖joukowskyMap δ z‖ ≤ 1 := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hr : ‖z‖ + ‖z‖⁻¹ ≤ 17 / 4 := by
    rw [← mul_le_mul_iff_right₀ hzpos, mul_add, mul_inv_cancel₀ hzpos.ne']
    nlinarith
  have := norm_joukowskyMap_le hδ0 hδ1 z
  nlinarith

private lemma norm_joukowskyMap_lt_one_of_lt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ < 4) :
    ‖joukowskyMap δ z‖ < 1 := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hr : ‖z‖ + ‖z‖⁻¹ < 17 / 4 := by
    rw [← mul_lt_mul_iff_right₀ hzpos, mul_add, mul_inv_cancel₀ hzpos.ne']
    nlinarith
  have := norm_joukowskyMap_le hδ0 hδ1.le z
  nlinarith

private lemma joukowskyMap_unit_circle {δ : ℝ} (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, t ∈ Set.Icc δ ((16 + 9 * δ) / 25) ∧ joukowskyMap δ z = (t : ℂ) := by
  have hre : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    apply Complex.ext <;> simp [two_mul]
  refine ⟨4 * (1 - δ) / 25 * (2 * z.re) + (8 + 17 * δ) / 25, ?_, by
    unfold joukowskyMap
    rw [hre]
    push_cast
    ring⟩
  obtain ⟨h1, h2⟩ := abs_le.mp (hz ▸ Complex.abs_re_le_norm z)
  constructor <;> nlinarith

private lemma exists_neg_root_joukowskyMap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 25) :
    ∃ r : ℝ, r ∈ Set.Ioo (1 + Real.sqrt δ) (1 + 4 * Real.sqrt δ) ∧
      joukowskyMap δ (-(r : ℂ)) = 0 := by
  let u : ℝ := Real.sqrt δ
  have hu_pos : 0 < u := Real.sqrt_pos.2 hδ0
  have hu2 : u ^ 2 = δ := Real.sq_sqrt hδ0.le
  let s : ℝ := (8 + 17 * δ) / (8 * (1 - δ))
  have h8s : 8 * (1 - δ) * s = 8 + 17 * δ := mul_div_cancel₀ _ (by linarith)
  have hs_lo : 3 * u ^ 2 < s - 1 := by nlinarith
  have hs_hi : s - 1 < 4 * u ^ 2 := by nlinarith
  let r : ℝ := s + Real.sqrt (s ^ 2 - 1)
  have hsq : Real.sqrt (s ^ 2 - 1) ^ 2 = s ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr_inv : r⁻¹ = s - Real.sqrt (s ^ 2 - 1) := inv_eq_of_mul_eq_one_right (by nlinarith)
  have hlo : u < Real.sqrt (s ^ 2 - 1) := (Real.lt_sqrt hu_pos.le).mpr (by nlinarith)
  have hhi : Real.sqrt (s ^ 2 - 1) < 1 + 4 * u - s :=
    (Real.sqrt_lt' (by nlinarith)).mpr (by nlinarith [sq_pos_of_pos hu_pos])
  refine ⟨r, ⟨by nlinarith, by linarith⟩, ?_⟩
  have hsum : (r : ℂ) + (r : ℂ)⁻¹ = 2 * s := by exact_mod_cast (by linarith : r + r⁻¹ = 2 * s)
  simp only [joukowskyMap, inv_neg, ← neg_add, hsum]
  exact_mod_cast
    (by linear_combination -h8s / 25 : (4 * (1 - δ) / 25) * -(2 * s) + (8 + 17 * δ) / 25 = 0)

/-- **Extremal Power-Series Sup-Norm Lower Bound**:
For any sequence of complex coefficients `c : ℕ → ℂ` with `c 0 = 0`, `c 1 = 1`, and total length
`∑' i, ‖c i‖ ≤ M` where `M ≥ 3 / 2`, there is a universal constant `c₀ > 0` such that some
`t ∈ [0, 1]` satisfies `c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖`. -/
theorem power_series_sup_lower_bound_exists :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℕ → ℂ) (M : ℝ),
      c 0 = 0 → c 1 = 1 → Summable (fun i ↦ ‖c i‖) → ∑' i, ‖c i‖ ≤ M → (3 / 2 : ℝ) ≤ M →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖ := by
  let A_c : ℝ := Real.log (3 / 2) / 25
  have hAc_pos : 0 < A_c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)), by positivity,
    fun c M hc0 hc1 hc_sum hc_le hM ↦ ?_⟩
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  set u : ℝ := A_c / Real.log M
  have hu_pos : 0 < u := div_pos hAc_pos hlogM_pos
  have hu_le : u ≤ 1 / 25 := (div_le_iff₀ hlogM_pos).mpr <| by
    dsimp only [A_c]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2) hM]
  set δ : ℝ := u ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hu_pos
  have hδ_lt_one : δ < 1 := by nlinarith
  obtain ⟨r, hr_Ioo, hroot⟩ := exists_neg_root_joukowskyMap hδ_pos (by nlinarith)
  rw [Real.sqrt_sq hu_pos.le] at hr_Ioo
  have hr_mem : r ∈ Set.Icc (1 : ℝ) 4 := ⟨by linarith [hr_Ioo.1], by linarith [hr_Ioo.2]⟩
  set ψ : ℂ → ℂ := fun w ↦ dividedSeries c (joukowskyMap δ w)
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 4} :=
    (differentiableOn_dividedSeries hc_sum).comp
      ((joukowskyMap_differentiableOn δ).mono fun _ hw ↦ norm_pos_iff.mp (by linarith [hw.1]))
      fun _ hw ↦ mem_ball_zero_iff.mpr
        (norm_joukowskyMap_lt_one_of_lt hδ_pos.le hδ_lt_one hw.1.le hw.2)
  have hψ_cont : ContinuousOn ψ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4} :=
    (continuousOn_dividedSeries hc_sum).comp
      ((joukowskyMap_differentiableOn δ).continuousOn.mono fun _ hw ↦
        norm_pos_iff.mp (zero_lt_one.trans_le hw.1))
      fun _ hw ↦ mem_closedBall_zero_iff.mpr
        (norm_joukowskyMap_le_one hδ_pos.le hδ_lt_one.le hw.1 hw.2)
  have hq_cont : ContinuousOn (fun t : ℝ ↦ ‖dividedSeries c (t : ℂ)‖) (Set.Icc δ 1) :=
    ((continuousOn_dividedSeries hc_sum).comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
      simp [abs_of_nonneg (hδ_pos.le.trans ht.1), ht.2]).norm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨δ, le_rfl, hδ_lt_one.le⟩ hq_cont
  set M₁ : ℝ := ‖dividedSeries c (t₀ : ℂ)‖
  have hb₁ : ∀ w : ℂ, ‖w‖ = 1 → ‖ψ w‖ ≤ M₁ := fun w hw ↦ by
    obtain ⟨t, ht, hjw⟩ := joukowskyMap_unit_circle hδ_lt_one.le hw
    change ‖dividedSeries c (joukowskyMap δ w)‖ ≤ M₁
    exact hjw ▸ ht₀_max ⟨ht.1, ht.2.trans (by linarith)⟩
  have hb₂ : ∀ w : ℂ, ‖w‖ = 4 → ‖ψ w‖ ≤ M := fun _ hw ↦
    norm_dividedSeries_le hc_sum hc_le
      (norm_joukowskyMap_le_one hδ_pos.le hδ_lt_one.le (by linarith) hw.le)
  have h3 := hadamard_three_circles_rpow one_pos (by norm_num) hr_mem hψ_diff hψ_cont hb₁ hb₂
    (by simp [abs_of_pos (by linarith [hr_Ioo.1] : 0 < r)] : ‖-(r : ℂ)‖ = r)
  simp only [ψ, hroot, dividedSeries_zero, hc1, norm_one, div_one] at h3
  have hlog4r_ge : Real.log 2 ≤ Real.log (4 / r) := Real.log_le_log (by norm_num)
    ((le_div_iff₀ (by linarith [hr_Ioo.1])).mpr (by linarith [hr_Ioo.2]))
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hα_pos : 0 < Real.log (4 / r) / Real.log 4 :=
    div_pos ((Real.log_pos (by norm_num)).trans_le hlog4r_ge) hlog4_pos
  have hM₁_lb : Real.exp (-(4 * A_c / Real.log 2)) ≤ M₁ := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < M)] at h3
    have hexp_le : Real.exp (-(Real.log M * (Real.log r / Real.log 4))) ≤
        M₁ ^ (Real.log (4 / r) / Real.log 4) := by
      rw [Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using h3)
    have hpow := (Real.rpow_le_rpow (Real.exp_nonneg _) hexp_le (inv_nonneg.mpr hα_pos.le)).trans_eq
      (Real.rpow_rpow_inv (norm_nonneg _) hα_pos.ne')
    rw [← Real.exp_mul] at hpow
    refine (Real.exp_le_exp.mpr ?_).trans hpow
    have h2 : Real.log r / Real.log (4 / r) ≤ 4 * u / Real.log 2 :=
      div_le_div₀ (by positivity)
        ((Real.log_le_sub_one_of_pos (by linarith [hr_Ioo.1])).trans (by linarith [hr_Ioo.2]))
        (Real.log_pos (by norm_num)) hlog4r_ge
    have heq : -(Real.log M * (Real.log r / Real.log 4)) * (Real.log (4 / r) / Real.log 4)⁻¹ =
        -(Real.log r / Real.log (4 / r) * Real.log M) := by
      field_simp [hlog4_pos.ne', ((Real.log_pos (by norm_num)).trans_le hlog4r_ge).ne']
    rw [heq, neg_le_neg_iff]
    exact (mul_le_mul_of_nonneg_right h2 hlogM_pos.le).trans_eq <| by
      dsimp only [u]
      field_simp [hlogM_pos.ne']
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le.trans ht₀_mem.1, ht₀_mem.2⟩
  refine ⟨t₀, ht₀_Icc, ?_⟩
  rw [← mul_dividedSeries_eq hc0 hc_sum (by simp [abs_of_nonneg ht₀_Icc.1, ht₀_Icc.2]),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀_Icc.1,
    show A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)) / (Real.log M) ^ 2 =
      δ * Real.exp (-(4 * A_c / Real.log 2)) by dsimp only [δ, u]; ring]
  exact mul_le_mul ht₀_mem.1 hM₁_lb (by positivity) ht₀_Icc.1

end MainLemma

section BestPossible

open Polynomial
open Cslib.ForMathlib.Polynomial (sum_C_mul_le_of_submultiplicative sum_X_mul_eq
  sum_comp_le_mul_pow sum_eq_sum_range_of_natDegree_le sum_mul_le_of_submultiplicative
  sum_sub_le_of_subadditive)
open Cslib.ForMathlib.Polynomial.Chebyshev (one_add_sq_mul_le_eval_T)

/-- The `ℓ₁` coefficient length of a real polynomial `∑ i, |coeff p i|`. -/
private noncomputable def polyLength (p : Polynomial ℝ) : ℝ :=
  p.sum fun _ a ↦ |a|

private lemma polyLength_one : polyLength (1 : Polynomial ℝ) = 1 := by
  rw [polyLength, ← C_1, sum_C_index abs_zero, abs_one]

private lemma polyLength_nonneg (p : Polynomial ℝ) : 0 ≤ polyLength p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyLength_sub_le (p q : Polynomial ℝ) :
    polyLength (p - q) ≤ polyLength p + polyLength q :=
  sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le p q

private lemma polyLength_C_mul_le (c : ℝ) (p : Polynomial ℝ) :
    polyLength (C c * p) ≤ |c| * polyLength p :=
  sum_C_mul_le_of_submultiplicative abs_zero abs_add_le (fun a b ↦ (abs_mul a b).le) c p

private lemma polyLength_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyLength (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyLength (f i) :=
  Finset.le_prod_of_submultiplicative_of_nonneg polyLength polyLength_nonneg polyLength_one.le
    (sum_mul_le_of_submultiplicative abs_zero abs_add_le fun a b ↦ (abs_mul a b).le) s f

private lemma polyLength_comp_le_mul_pow {p q : Polynomial ℝ} {B : ℝ} {d : ℕ}
    (hdeg : p.natDegree ≤ d) (hB : 1 ≤ B) (hq : polyLength q ≤ B) :
    polyLength (p.comp q) ≤ polyLength p * B ^ d :=
  sum_comp_le_mul_pow abs_zero abs_one.le abs_nonneg abs_add_le
    (fun a b ↦ (abs_mul a b).le) hdeg hB hq

private lemma polyLength_chebyshevT_le (n : ℕ) :
    polyLength (Chebyshev.T ℝ (n : ℤ)) ≤ (3 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyLength_one]
  | one =>
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Chebyshev.T_one, ← mul_one (X : Polynomial ℝ),
      polyLength, sum_X_mul_eq abs_zero]
    change polyLength 1 ≤ (3 : ℝ) ^ 1
    rw [polyLength_one]
    norm_num
  | more k ih0 ih1 =>
    have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        C 2 * (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) - Chebyshev.T ℝ (k : ℤ) := by
      simp [Nat.cast_add, Chebyshev.T_add_two, mul_assoc, C_ofNat]
    rw [hrec]
    have h1 := polyLength_sub_le (C 2 * (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)))
      (Chebyshev.T ℝ (k : ℤ))
    have h2 := polyLength_C_mul_le 2 (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))
    have h3 : polyLength (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) =
        polyLength (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) := sum_X_mul_eq abs_zero _
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), h3] at h2
    have : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    linarith [show (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k by ring,
      show (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k by ring]

/-- The building-block polynomial `a_j(t) = T_{2^j}(t * (1 + 3 / 4^j)) / T_{2^j}(1 + 3 / 4^j)`. -/
private noncomputable def chebyshevBump (j : ℕ) : Polynomial ℝ :=
  let d : ℕ := 4 ^ j
  let s : ℝ := 1 + 3 / (d : ℝ)
  let c : ℝ := 1 / (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).eval s
  C c * (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).comp (C s * X)

private lemma chebyshevBump_natDegree_le (j : ℕ) : (chebyshevBump j).natDegree ≤ 2 ^ j := by
  unfold chebyshevBump
  have : (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).natDegree = 2 ^ j := by
    simp [Chebyshev.natDegree_T]
  nat_degree

private lemma chebyshevBump_eval_one (j : ℕ) : (chebyshevBump j).eval 1 = 1 := by
  dsimp only [chebyshevBump]
  have hT_pos : 0 < (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).eval (1 + 3 / ((4 ^ j : ℕ) : ℝ)) :=
    zero_lt_one.trans_le (Chebyshev.one_le_eval_T_real _ (le_add_of_nonneg_right (by positivity)))
  simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, one_div]
  exact inv_mul_cancel₀ hT_pos.ne'

private lemma chebyshevBump_eval_abs_le_one (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(chebyshevBump j).eval t| ≤ 1 := by
  dsimp only [chebyshevBump]
  set s : ℝ := 1 + 3 / ((4 ^ j : ℕ) : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hT_pos : 1 ≤ (Chebyshev.T ℝ m).eval s := Chebyshev.one_le_eval_T_real m hs1
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv,
    abs_of_pos (zero_lt_one.trans_le hT_pos)]
  refine inv_mul_le_one_of_le₀ ?_ (by positivity)
  rcases le_or_gt (s * t) 1 with hst | hst
  · exact (Chebyshev.abs_eval_T_real_le_one m
      (by rwa [abs_of_nonneg (mul_nonneg (by linarith) ht.1)])).trans hT_pos
  · rw [abs_of_pos (zero_lt_one.trans_le (Chebyshev.one_le_eval_T_real m hst.le))]
    conv_lhs => rw [← Real.cosh_arcosh hst.le, Chebyshev.T_real_cosh]
    conv_rhs => rw [← Real.cosh_arcosh hs1, Chebyshev.T_real_cosh]
    rw [Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg hst.le)),
      abs_of_nonneg (mul_nonneg (by positivity) (Real.arcosh_nonneg hs1))]
    exact mul_le_mul_of_nonneg_left ((Real.arcosh_le_arcosh (zero_lt_one.trans hst)
      (zero_lt_one.trans_le hs1)).mpr (mul_le_of_le_one_right (by linarith) ht.2)) (by positivity)

private lemma chebyshevBump_eval_small (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - 3 / ((4 ^ j : ℕ) : ℝ))) :
    |(chebyshevBump j).eval t| ≤ 1 / 4 := by
  dsimp only [chebyshevBump]
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  have hst_bound : |s * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
    nlinarith [ht.2, show (0 : ℝ) ≤ 3 / (d : ℝ) by positivity]
  have hden : 4 ≤ (Chebyshev.T ℝ m).eval s := by
    have hsq : ((2 ^ j : ℕ) : ℝ) ^ 2 = d := by
      have : (2 ^ j) ^ 2 = 4 ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]
        rfl
      exact_mod_cast this
    have h := one_add_sq_mul_le_eval_T (2 ^ j) (μ := 3 / d) (by positivity)
    rwa [hsq, mul_div_cancel₀ 3 (by positivity), show (1 : ℝ) + 3 = 4 by norm_num] at h
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv,
    abs_of_pos (by linarith : 0 < (Chebyshev.T ℝ m).eval s)]
  exact (mul_le_mul (inv_anti₀ (by norm_num) hden) (Chebyshev.abs_eval_T_real_le_one m hst_bound)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

private lemma chebyshevBump_polyLength_le (j : ℕ) :
    polyLength (chebyshevBump j) ≤ (12 : ℝ) ^ (2 ^ j) := by
  set s : ℝ := 1 + 3 / ((4 ^ j : ℕ) : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  have hs1 : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs_le : s ≤ 4 := by
    have : (1 : ℝ) ≤ ((4 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j 4 (by norm_num)
    linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 3) this]
  have hc_le : |1 / (Chebyshev.T ℝ m).eval s| ≤ 1 := by
    have hT := Chebyshev.one_le_eval_T_real m hs1
    rw [one_div, abs_inv, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ hT
  have hsX : polyLength (C s * X) ≤ 4 := by
    rw [mul_comm, polyLength, sum_X_mul_eq abs_zero, sum_C_index abs_zero,
      abs_of_pos (by linarith)]
    exact hs_le
  have hcomp := (polyLength_comp_le_mul_pow (by simp [m, Chebyshev.natDegree_T] :
      (Chebyshev.T ℝ m).natDegree ≤ 2 ^ j) (by norm_num) hsX).trans
    (mul_le_mul_of_nonneg_right (polyLength_chebyshevT_le (2 ^ j)) (by positivity))
  refine (polyLength_C_mul_le _ _).trans
    ((mul_le_mul hc_le hcomp (polyLength_nonneg _) zero_le_one).trans_eq ?_)
  rw [one_mul, ← mul_pow]
  norm_num

private lemma chebyshevBump_comp_one_sub_polyLength_le (j : ℕ) :
    polyLength ((chebyshevBump j).comp (1 - X)) ≤ (24 : ℝ) ^ (2 ^ j) := by
  have h1X : polyLength ((1 : Polynomial ℝ) - X) ≤ 2 := by
    have hX : polyLength (X : Polynomial ℝ) = 1 := by
      rw [← mul_one (X : Polynomial ℝ), polyLength, sum_X_mul_eq abs_zero]
      exact polyLength_one
    linarith [polyLength_sub_le (1 : Polynomial ℝ) X, polyLength_one]
  refine (polyLength_comp_le_mul_pow (chebyshevBump_natDegree_le j) (by norm_num) h1X).trans ?_
  refine (mul_le_mul_of_nonneg_right (chebyshevBump_polyLength_le j) (by positivity)).trans_eq ?_
  rw [← mul_pow]
  norm_num

/-- **Matching Upper Bound for Power Series with Bounded Length**
For sufficiently large `M`, there exists a real polynomial `p` with `p(0) = 0`, `p'(0) = 1`,
`∑ |coeff p i| ≤ M`, and `|p(t)| ≤ C / (log M)^2` for all `t ∈ [0, 1]`. -/
theorem best_possible_power_series :
    ∃ (C M₀ : ℝ), 0 < C ∧ (3 / 2 : ℝ) ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∃ p : Polynomial ℝ,
        p.coeff 0 = 0 ∧ p.coeff 1 = 1 ∧
        (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) ≤ M ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ C / (Real.log M) ^ 2 := by
  refine ⟨64 * (Real.log 24) ^ 2, 24 ^ 4, by positivity, by norm_num, fun M hM ↦ ?_⟩
  have hlog24_pos : 0 < Real.log 24 := Real.log_pos (by norm_num)
  set K : ℝ := Real.log M / Real.log 24
  have hK_ge : 4 ≤ K := (le_div_iff₀ hlog24_pos).mpr
    (by simpa [Real.log_pow] using Real.log_le_log (by positivity) hM)
  set N : ℕ := Nat.floor K
  have hN_ge : 4 ≤ N := Nat.le_floor hK_ge
  have hm_ge : 2 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hN_ge
  set k : ℕ := Nat.log 2 N - 1
  have hpow_le : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ K :=
    (Nat.cast_le.mpr ((show k + 1 = Nat.log 2 N by omega) ▸
      Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
  have hK_lt : K < 4 * (2 : ℝ) ^ k := by
    have hlt : N + 1 ≤ 2 ^ (k + 2) := (show Nat.log 2 N + 1 = k + 2 by omega) ▸
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N : N + 1 ≤ 2 ^ (Nat.log 2 N + 1))
    cast_linarith [Nat.lt_floor_add_one K, show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by ring]
  set q : ℕ → Polynomial ℝ := fun j ↦ (chebyshevBump j).comp (1 - X)
  set p : Polynomial ℝ := X * ∏ j ∈ Finset.range (k + 1), q j
  refine ⟨p, by simp [p], ?_, ?_, fun t ht ↦ ?_⟩
  · simp only [p, q, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by simp [chebyshevBump_eval_one]
  · rw [← sum_eq_sum_range_of_natDegree_le abs_zero le_rfl]
    change polyLength p ≤ M
    rw [polyLength, sum_X_mul_eq abs_zero]
    have hsum_le : ∑ j ∈ Finset.range (k + 1), 2 ^ j ≤ 2 ^ (k + 1) := by
      rw [Nat.geomSum_eq (by norm_num : 2 ≤ 2) (k + 1), Nat.div_one]
      exact Nat.sub_le _ _
    refine ((polyLength_prod_le _ _).trans <| (Finset.prod_le_prod₀ (fun _ _ ↦ polyLength_nonneg _)
      fun j _ ↦ chebyshevBump_comp_one_sub_polyLength_le j).trans ?_).trans_eq
        (show (24 : ℝ) ^ K = M by
          rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog24_pos.ne',
            Real.exp_log (by linarith)])
    rw [Finset.prod_pow_eq_pow_sum, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((Nat.cast_le.mpr hsum_le).trans hpow_le)
  · set S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ t ≤ 1 / (4 : ℝ) ^ i
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ht.2⟩
    set i : ℕ := S.max' ⟨0, h0S⟩
    have hiS : i ∈ Finset.range (k + 1) ∧ t ≤ 1 / (4 : ℝ) ^ i :=
      Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have htail : ∀ j ∈ Finset.Icc (i + 2) k, |(q j).eval t| ≤ 1 / 4 := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      have hgt : 1 / (4 : ℝ) ^ (i + 1) < t := not_le.mp fun hle ↦ (by omega : ¬ i + 1 ≤ i) <|
        Finset.le_max' S (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      have h34 : 3 / ((4 ^ j : ℕ) : ℝ) ≤ 1 / (4 : ℝ) ^ (i + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h4 : 3 * 4 ^ (i + 1) ≤ 4 ^ j := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 4)).trans
          ((pow_succ' 4 (i + 1)).symm ▸ Nat.pow_le_pow_right (by omega) hj'.1)
        exact_mod_cast h4
      simpa only [q, eval_comp, eval_sub, eval_one, eval_X] using
        chebyshevBump_eval_small j ⟨by linarith [ht.2], by linarith⟩
    have hprod : ∏ j ∈ Finset.range (k + 1), |(q j).eval t| ≤ (1 / 4 : ℝ) ^ (k - (i + 1)) := by
      refine (Finset.prod_mono_of_subset_of_le_one₀
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ _ ↦ abs_nonneg _) htail fun j _ _ ↦ by
          simpa only [q, eval_comp, eval_sub, eval_one, eval_X] using
            chebyshevBump_eval_abs_le_one j ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_eq ?_
      rw [Finset.prod_const, Nat.card_Icc, show k + 1 - (i + 2) = k - (i + 1) by omega]
    have h4k : (K / 4) ^ 2 ≤ (4 : ℝ) ^ k :=
      (pow_le_pow_left₀ (by positivity) (by linarith : K / 4 ≤ (2 : ℝ) ^ k) 2).trans_eq <| by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    simp only [p, eval_mul, eval_X, eval_prod, abs_mul, abs_of_nonneg ht.1, Finset.abs_prod]
    refine ((mul_le_mul hiS.2 hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (by positivity)).trans_eq (by
        rw [one_div, one_div, inv_pow, ← mul_inv, ← pow_add, pow_succ]
        field_simp)).trans <|
      (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity)
        ((pow_le_pow_right₀ (by norm_num) (by omega : k ≤ i + (k - (i + 1)) + 1)).trans'
          h4k)).trans_eq ?_
    dsimp only [K]
    field_simp [hlog24_pos.ne', (Real.log_pos (by linarith : 1 < M)).ne']
    ring

end BestPossible

end Cslib.Analysis
