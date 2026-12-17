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
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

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
      {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₂} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Complex.norm_exp]
    exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_lt_exp.mpr hw.1,
      by simpa [Real.exp_log hr₂] using Real.exp_lt_exp.mpr hw.2⟩
  have hmap_closed : MapsTo Complex.exp
      (HadamardThreeLines.verticalClosedStrip (Real.log r₁) (Real.log r₂))
      {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, Complex.norm_exp]
    exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_le_exp.mpr hw.1,
      by simpa [Real.exp_log hr₂] using Real.exp_le_exp.mpr hw.2⟩
  have hcomp : IsCompact {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂} := by
    convert (isCompact_closedBall (0 : ℂ) r₂).diff (isOpen_ball (x := (0 : ℂ)) (ε := r₁)) using 1
    ext w; simp [and_comm]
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
      Real.log_div hr₂.ne' hr_pos.ne', one_sub_div (sub_ne_zero.mpr hl_lt.ne')]; ring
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
  have hrpow := hadamard_three_circles_rpow hr₁ hr₁₂ hr hf_diff hf_cont hb₁ hb₂ hz
  have hpos_fz : 0 < ‖f z‖ := norm_pos_iff.mpr hfz
  have hlog_le := Real.log_le_log hpos_fz hrpow
  rw [Real.log_mul (Real.rpow_pos_of_pos hM₁ _).ne' (Real.rpow_pos_of_pos hM₂ _).ne',
    Real.log_rpow hM₁, Real.log_rpow hM₂] at hlog_le
  have hmul := mul_le_mul_of_nonneg_left hlog_le hlog_pos.le
  calc
    Real.log (r₂ / r₁) * Real.log ‖f z‖
      ≤ Real.log (r₂ / r₁) *
          (Real.log (r₂ / r) / Real.log (r₂ / r₁) * Real.log M₁ +
            Real.log (r / r₁) / Real.log (r₂ / r₁) * Real.log M₂) := hmul
    _ = Real.log (r₂ / r) * Real.log M₁ + Real.log (r / r₁) * Real.log M₂ := by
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

private lemma norm_series_le {c : ℕ → ℂ} {M : ℝ}
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑' i : ℕ, c i * z ^ i‖ ≤ M := by
  have hsumm_norm : Summable (fun i ↦ ‖c i * z ^ i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ norm_term_le (c i) hz i) hc_sum
  calc
    ‖∑' i : ℕ, c i * z ^ i‖ ≤ ∑' i : ℕ, ‖c i * z ^ i‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ ≤ ∑' i : ℕ, ‖c i‖ :=
      Summable.tsum_le_tsum (fun i ↦ norm_term_le (c i) hz i) hsumm_norm hc_sum
    _ ≤ M := hc_le

private lemma norm_dividedSeries_le {c : ℕ → ℂ} {M : ℝ}
    (hc_sum : Summable (fun i ↦ ‖c i‖)) (hc_le : ∑' i, ‖c i‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖dividedSeries c z‖ ≤ M := by
  refine norm_series_le ((summable_nat_add_iff 1).2 hc_sum) ?_ hz
  have hle : ∑' n, ‖c (n + 1)‖ ≤ ∑' i, ‖c i‖ := by
    rw [hc_sum.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (norm_nonneg _)
  exact hle.trans hc_le

private lemma mul_dividedSeries_eq {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hc_sum : Summable (fun i ↦ ‖c i‖)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z * dividedSeries c z = ∑' i : ℕ, c i * z ^ i := by
  have hsumm : Summable (fun i : ℕ ↦ c i * z ^ i) :=
    Summable.of_norm_bounded hc_sum (fun i ↦ norm_term_le (c i) hz i)
  have hshift : Summable (fun n : ℕ ↦ c (n + 1) * z ^ n) :=
    Summable.of_norm_bounded ((summable_nat_add_iff 1).2 hc_sum)
      (fun n ↦ norm_term_le (c (n + 1)) hz n)
  rw [dividedSeries, ← hshift.tsum_mul_left, hsumm.tsum_eq_zero_add, hc0, zero_mul, zero_add]
  congr 1
  ext n
  rw [pow_succ']
  ring

private lemma dividedSeries_zero (c : ℕ → ℂ) : dividedSeries c 0 = c 1 := by
  unfold dividedSeries
  have : (fun n : ℕ ↦ c (n + 1) * (0 : ℂ) ^ n) = fun n ↦ if n = 0 then c 1 else 0 := by
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  rw [this, tsum_ite_eq]

private lemma continuousOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    ContinuousOn (dividedSeries c) (closedBall (0 : ℂ) 1) := by
  unfold dividedSeries
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow n)).continuousOn)
    ((summable_nat_add_iff 1).2 hc_sum) fun n z hz ↦
      norm_term_le (c (n + 1)) (mem_closedBall_zero_iff.mp hz) n

private lemma differentiableOn_dividedSeries {c : ℕ → ℂ} (hc_sum : Summable (fun i ↦ ‖c i‖)) :
    DifferentiableOn ℂ (dividedSeries c) (ball (0 : ℂ) 1) := by
  unfold dividedSeries
  refine differentiableOn_tsum_of_summable_norm ((summable_nat_add_iff 1).2 hc_sum)
    (fun n ↦ (differentiable_const _ |>.mul (differentiable_pow n)).differentiableOn)
    isOpen_ball fun n z hz ↦
      norm_term_le (c (n + 1)) (mem_ball_zero_iff.mp hz).le n

/-- Joukowsky map `h(z) = A * (z + z⁻¹) + B` sending the unit circle to a real interval. -/
private noncomputable def joukowskyMap (δ : ℝ) (z : ℂ) : ℂ :=
  ((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹) + (((8 + 17 * δ) / 25 : ℝ) : ℂ)

private lemma joukowskyMap_differentiableOn (δ : ℝ) :
    DifferentiableOn ℂ (joukowskyMap δ) {z : ℂ | z ≠ 0} := by
  unfold joukowskyMap
  refine ((differentiableOn_id.add differentiableOn_inv).const_mul _).add_const _

private lemma joukowskyMap_continuousOn (δ : ℝ) :
    ContinuousOn (joukowskyMap δ) {z : ℂ | z ≠ 0} :=
  (joukowskyMap_differentiableOn δ).continuousOn

private lemma norm_joukowskyMap_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (z : ℂ) :
    ‖joukowskyMap δ z‖ ≤ (4 * (1 - δ) / 25) * (‖z‖ + ‖z‖⁻¹) + (8 + 17 * δ) / 25 := by
  have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
  have hB : 0 ≤ (8 + 17 * δ) / 25 := by positivity
  calc
    ‖joukowskyMap δ z‖
      ≤ ‖((4 * (1 - δ) / 25 : ℝ) : ℂ) * (z + z⁻¹)‖ + ‖(((8 + 17 * δ) / 25 : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ = (4 * (1 - δ) / 25) * ‖z + z⁻¹‖ + (8 + 17 * δ) / 25 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    _ ≤ (4 * (1 - δ) / 25) * (‖z‖ + ‖z‖⁻¹) + (8 + 17 * δ) / 25 := by
        gcongr
        exact (norm_add_le z z⁻¹).trans_eq (by rw [norm_inv])

private lemma four_mul_add_inv_eq {r : ℝ} (hr : 0 < r) :
    4 * r * (r + r⁻¹) = 4 * r ^ 2 + 4 := by
  have : r * (r + r⁻¹) = r ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hr.ne', sq]
  linarith

private lemma norm_joukowskyMap_le_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ ≤ 4) :
    ‖joukowskyMap δ z‖ ≤ 1 := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hr : ‖z‖ + ‖z‖⁻¹ ≤ 17 / 4 :=
    le_of_mul_le_mul_left (by rw [four_mul_add_inv_eq hzpos]; nlinarith)
      (mul_pos (by norm_num) hzpos)
  have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
  calc
    ‖joukowskyMap δ z‖
      ≤ (4 * (1 - δ) / 25) * (‖z‖ + ‖z‖⁻¹) + (8 + 17 * δ) / 25 :=
        norm_joukowskyMap_le hδ0 hδ1 z
    _ ≤ (4 * (1 - δ) / 25) * (17 / 4) + (8 + 17 * δ) / 25 := by gcongr
    _ = 1 := by ring

private lemma norm_joukowskyMap_lt_one_of_lt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {z : ℂ} (hz1 : 1 ≤ ‖z‖) (hz4 : ‖z‖ < 4) :
    ‖joukowskyMap δ z‖ < 1 := by
  have hzpos : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hr : ‖z‖ + ‖z‖⁻¹ < 17 / 4 :=
    lt_of_mul_lt_mul_left (by rw [four_mul_add_inv_eq hzpos]; nlinarith)
      (mul_pos (by norm_num) hzpos).le
  have hA : 0 < (4 * (1 - δ) / 25 : ℝ) := div_pos (by linarith) (by norm_num)
  calc
    ‖joukowskyMap δ z‖
      ≤ (4 * (1 - δ) / 25) * (‖z‖ + ‖z‖⁻¹) + (8 + 17 * δ) / 25 :=
        norm_joukowskyMap_le hδ0 hδ1.le z
    _ < (4 * (1 - δ) / 25) * (17 / 4) + (8 + 17 * δ) / 25 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr hA) le_rfl
    _ = 1 := by ring

private lemma joukowskyMap_unit_circle {δ : ℝ} (hδ1 : δ ≤ 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : ℝ, t ∈ Set.Icc δ ((16 + 9 * δ) / 25) ∧ joukowskyMap δ z = (t : ℂ) := by
  have hz_inv : z⁻¹ = star z := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
    simp
  have hre : z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
    rw [hz_inv]
    apply Complex.ext
    · simp [two_mul]
    · simp
  refine ⟨4 * (1 - δ) / 25 * (2 * z.re) + (8 + 17 * δ) / 25, ?_, ?_⟩
  · have hre_ge : -1 ≤ z.re := by linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
    have hre_le : z.re ≤ 1 := by linarith [le_abs_self z.re, Complex.abs_re_le_norm z]
    have hA : 0 ≤ (4 * (1 - δ) / 25 : ℝ) := by positivity
    constructor <;> nlinarith
  · unfold joukowskyMap
    rw [hre]
    push_cast
    ring

private lemma exists_neg_root_joukowskyMap {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 25) :
    ∃ r : ℝ, r ∈ Set.Ioo (1 + Real.sqrt δ) (1 + 4 * Real.sqrt δ) ∧
      joukowskyMap δ (-(r : ℂ)) = 0 := by
  set u : ℝ := Real.sqrt δ
  have hu_pos : 0 < u := Real.sqrt_pos.2 hδ0
  have hu2 : u ^ 2 = δ := Real.sq_sqrt hδ0.le
  have hu_le : u ≤ 1 / 5 := by nlinarith
  set P : ℝ → ℝ := fun r ↦ 4 * (1 - δ) * (r ^ 2 + 1) - (8 + 17 * δ) * r
  have hP_lo : P (1 + u) < 0 := by
    have : P (1 + u) = -(u ^ 2 * (21 + 25 * u + 4 * u ^ 2)) := by
      dsimp only [P]; rw [← hu2]; ring
    rw [this]; nlinarith [sq_pos_of_pos hu_pos]
  have hP_hi : 0 < P (1 + 4 * u) := by
    have : P (1 + 4 * u) = u ^ 2 * (39 - 100 * u - 64 * u ^ 2) := by
      dsimp only [P]; rw [← hu2]; ring
    rw [this]; nlinarith [sq_pos_of_pos hu_pos]
  obtain ⟨r, hr, hPr⟩ := intermediate_value_Ioo (by linarith : 1 + u ≤ 1 + 4 * u)
    (by fun_prop : ContinuousOn P _) ⟨hP_lo, hP_hi⟩
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr.1])
  refine ⟨r, hr, ?_⟩
  unfold joukowskyMap
  rw [inv_neg]; push_cast
  have hcalc : 4 * (1 - (δ : ℂ)) / 25 * (-(r : ℂ) + -(r : ℂ)⁻¹) + (8 + 17 * (δ : ℂ)) / 25 =
      -((P r : ℝ) : ℂ) / (25 * (r : ℂ)) := by
    dsimp only [P]; push_cast; field_simp [hr_ne]; ring
  rw [hcalc, hPr]; simp

/-- **Extremal Power-Series Sup-Norm Lower Bound**:
For any sequence of complex coefficients `c : ℕ → ℂ` with `c 0 = 0`, `c 1 = 1`, and total length
`∑' i, ‖c i‖ ≤ M` where `M ≥ 3 / 2`, there is a universal constant `c₀ > 0` such that some
`t ∈ [0, 1]` satisfies `c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖`. -/
theorem power_series_sup_lower_bound_exists :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (c : ℕ → ℂ) (M : ℝ),
      c 0 = 0 → c 1 = 1 → Summable (fun i ↦ ‖c i‖) → ∑' i, ‖c i‖ ≤ M → (3 / 2 : ℝ) ≤ M →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, c₀ / (Real.log M) ^ 2 ≤ ‖∑' i : ℕ, c i * (t : ℂ) ^ i‖ := by
  set A_c : ℝ := Real.log (3 / 2) / 25
  have hAc_pos : 0 < A_c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)), by positivity,
    fun c M hc0 hc1 hc_sum hc_le hM ↦ ?_⟩
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  set u : ℝ := A_c / Real.log M
  have hu_pos : 0 < u := div_pos hAc_pos hlogM_pos
  have hu_le : u ≤ 1 / 25 := by
    rw [show u = Real.log (3 / 2) / (25 * Real.log M) by dsimp [u, A_c]; ring,
      div_le_iff₀ (by positivity)]
    linarith [Real.log_le_log (by norm_num) hM]
  set δ : ℝ := u ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos hu_pos
  have hδ_lt_one : δ < 1 := by nlinarith
  obtain ⟨r, hr_Ioo, hroot⟩ := exists_neg_root_joukowskyMap hδ_pos (by nlinarith)
  rw [Real.sqrt_sq hu_pos.le] at hr_Ioo
  have hr1 : 1 < r := by linarith [hr_Ioo.1]
  have hr_lt_two : r < 2 := by linarith [hr_Ioo.2]
  have hr_mem : r ∈ Set.Icc (1 : ℝ) 4 := ⟨hr1.le, by linarith⟩
  have hne : ∀ {w : ℂ}, 1 ≤ ‖w‖ → w ≠ 0 := fun hw h0 ↦ by simp [h0] at hw; linarith
  set ψ : ℂ → ℂ := fun w ↦ dividedSeries c (joukowskyMap δ w)
  have hψ_diff : DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 4} :=
    (differentiableOn_dividedSeries hc_sum).comp
      ((joukowskyMap_differentiableOn δ).mono fun _ hw ↦ hne hw.1.le) fun _ hw ↦
        mem_ball_zero_iff.mpr (norm_joukowskyMap_lt_one_of_lt hδ_pos.le hδ_lt_one hw.1.le hw.2)
  have hψ_cont : ContinuousOn ψ {w : ℂ | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4} :=
    (continuousOn_dividedSeries hc_sum).comp
      ((joukowskyMap_continuousOn δ).mono fun _ hw ↦ hne hw.1) fun _ hw ↦
        mem_closedBall_zero_iff.mpr (norm_joukowskyMap_le_one hδ_pos.le hδ_lt_one.le hw.1 hw.2)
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
  have hz_norm : ‖-(r : ℂ)‖ = r := by simp [abs_of_pos (zero_lt_one.trans hr1)]
  have hψ_root : ψ (-(r : ℂ)) = 1 := by simp [ψ, hroot, dividedSeries_zero, hc1]
  have hM₁_pos : 0 < M₁ := (norm_nonneg _).lt_of_ne' fun h0 ↦ by
    have hα : Real.log (4 / r) / Real.log 4 ≠ 0 :=
      (div_pos (Real.log_pos ((one_lt_div (by linarith)).mpr (by linarith)))
        (Real.log_pos (by norm_num))).ne'
    have h := hadamard_three_circles_rpow one_pos (by norm_num) hr_mem hψ_diff hψ_cont hb₁ hb₂
      hz_norm
    rw [hψ_root, norm_one, show M₁ = 0 from h0, div_one, Real.zero_rpow hα, zero_mul] at h
    linarith
  have hlog := hadamard_three_circles one_pos (by norm_num) hr_mem hψ_diff hψ_cont hM₁_pos
    (by linarith) hb₁ hb₂ hz_norm (by simp [hψ_root])
  simp only [hψ_root, norm_one, Real.log_one, mul_zero, div_one] at hlog
  have hlog4r_ge : Real.log 2 ≤ Real.log (4 / r) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ (by linarith)).mpr (by linarith))
  have hlog4r_pos : 0 < Real.log (4 / r) := (Real.log_pos (by norm_num)).trans_le hlog4r_ge
  have hM₁_lb : Real.exp (-(4 * A_c / Real.log 2)) ≤ M₁ := by
    rw [← Real.exp_log hM₁_pos, Real.exp_le_exp, neg_le]
    have h1 : -(Real.log M₁) ≤ Real.log r / Real.log (4 / r) * Real.log M := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog4r_pos]; linarith
    refine h1.trans ?_
    have h2 : Real.log r / Real.log (4 / r) ≤ 4 * u / Real.log 2 :=
      div_le_div₀ (by positivity)
        ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith [hr_Ioo.2]))
        (Real.log_pos (by norm_num)) hlog4r_ge
    refine (mul_le_mul_of_nonneg_right h2 hlogM_pos.le).trans_eq ?_
    dsimp [u]; field_simp [hlogM_pos.ne']
  have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ_pos.le.trans ht₀_mem.1, ht₀_mem.2⟩
  refine ⟨t₀, ht₀_Icc, ?_⟩
  rw [← mul_dividedSeries_eq hc0 hc_sum (by simp [abs_of_nonneg ht₀_Icc.1, ht₀_Icc.2]),
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀_Icc.1,
    show A_c ^ 2 * Real.exp (-(4 * A_c / Real.log 2)) / (Real.log M) ^ 2 =
      δ * Real.exp (-(4 * A_c / Real.log 2)) by dsimp [δ, u]; ring]
  exact mul_le_mul ht₀_mem.1 hM₁_lb (by positivity) ht₀_Icc.1

end MainLemma

section BestPossible

open Polynomial

/-- The `ℓ₁` coefficient length of a real polynomial `∑ i, |coeff p i|`. -/
private noncomputable def polyLength (p : Polynomial ℝ) : ℝ :=
  p.sum fun _ a ↦ |a|

private lemma polyLength_one : polyLength (1 : Polynomial ℝ) = 1 := by
  rw [polyLength, ← C_1, sum_C_index abs_zero, abs_one]

private lemma polyLength_nonneg (p : Polynomial ℝ) : 0 ≤ polyLength p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma polyLength_sub_le (p q : Polynomial ℝ) :
    polyLength (p - q) ≤ polyLength p + polyLength q :=
  Polynomial.sum_sub_le_of_subadditive abs_zero abs_neg abs_add_le p q

private lemma polyLength_C_mul_le (c : ℝ) (p : Polynomial ℝ) :
    polyLength (C c * p) ≤ |c| * polyLength p :=
  Polynomial.sum_C_mul_le_of_submultiplicative abs_zero abs_add_le
    (fun a b ↦ (abs_mul a b).le) c p

private lemma polyLength_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    polyLength (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyLength (f i) :=
  Finset.le_prod_of_submultiplicative_of_nonneg polyLength polyLength_nonneg polyLength_one.le
    (Polynomial.sum_mul_le_of_submultiplicative abs_zero abs_add_le fun a b ↦ (abs_mul a b).le)
    s f

private lemma polyLength_comp_le_mul_pow {p q : Polynomial ℝ} {B : ℝ} {d : ℕ}
    (hdeg : p.natDegree ≤ d) (hB : 1 ≤ B) (hq : polyLength q ≤ B) :
    polyLength (p.comp q) ≤ polyLength p * B ^ d :=
  Polynomial.sum_comp_le_mul_pow abs_zero abs_one.le abs_nonneg abs_add_le
    (fun a b ↦ (abs_mul a b).le) hdeg hB hq

private lemma polyLength_chebyshevT_le (n : ℕ) :
    polyLength (Chebyshev.T ℝ (n : ℤ)) ≤ (3 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [polyLength_one]
  | one =>
    rw [show ((1 : ℕ) : ℤ) = 1 from rfl, Chebyshev.T_one, polyLength,
      Polynomial.sum_eq_sum_range_of_natDegree_le abs_zero natDegree_X_le,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  | more k ih0 ih1 =>
    have hrec : Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        C 2 * (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) - Chebyshev.T ℝ (k : ℤ) := by
      simp [Nat.cast_add, Chebyshev.T_add_two, mul_assoc, C_ofNat]
    rw [hrec]
    calc
      polyLength (C 2 * (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) - Chebyshev.T ℝ (k : ℤ))
        ≤ polyLength (C 2 * (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ))) +
            polyLength (Chebyshev.T ℝ (k : ℤ)) := polyLength_sub_le _ _
      _ ≤ |2| * polyLength (X * Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) +
            polyLength (Chebyshev.T ℝ (k : ℤ)) :=
          add_le_add (polyLength_C_mul_le _ _) le_rfl
      _ = 2 * polyLength (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)) +
            polyLength (Chebyshev.T ℝ (k : ℤ)) := by
          rw [abs_of_pos (by norm_num), polyLength, Polynomial.sum_X_mul_eq abs_zero]
          rfl
      _ ≤ 2 * (3 : ℝ) ^ (k + 1) + (3 : ℝ) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih1 (by norm_num)) ih0
      _ = 7 * (3 : ℝ) ^ k := by ring
      _ ≤ 9 * (3 : ℝ) ^ k := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
      _ = (3 : ℝ) ^ (k + 2) := by ring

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
  dsimp [chebyshevBump]
  set s : ℝ := 1 + 3 / ((4 ^ j : ℕ) : ℝ)
  have hs : 1 ≤ s := by
    have : 0 ≤ 3 / ((4 ^ j : ℕ) : ℝ) := by positivity
    linarith
  have hT_pos : 0 < (Chebyshev.T ℝ ((2 ^ j : ℕ) : ℤ)).eval s :=
    lt_of_lt_of_le zero_lt_one (Chebyshev.one_le_eval_T_real _ hs)
  simp only [eval_mul, eval_C, eval_comp, eval_X, mul_one, one_div]
  exact inv_mul_cancel₀ hT_pos.ne'

private lemma chebyshevBump_eval_abs_le_one (j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |(chebyshevBump j).eval t| ≤ 1 := by
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  change |(C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X)).eval t| ≤ 1
  have hs1 : 1 ≤ s := by linarith [show 0 ≤ 3 / (d : ℝ) by positivity]
  have hst0 : 0 ≤ s * t := mul_nonneg (by linarith) ht.1
  have hT_pos : 1 ≤ (Chebyshev.T ℝ m).eval s := Chebyshev.one_le_eval_T_real m hs1
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv]
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hT_pos)]
  rcases le_or_gt (s * t) 1 with hst | hst
  · have hT1 := Chebyshev.abs_eval_T_real_le_one m (by rwa [abs_of_nonneg hst0])
    exact inv_mul_le_one_of_le₀ (hT1.trans hT_pos) (by positivity)
  · have hst_le : s * t ≤ s := mul_le_of_le_one_right (by linarith) ht.2
    have hmono : (Chebyshev.T ℝ m).eval (s * t) ≤ (Chebyshev.T ℝ m).eval s :=
      calc (Chebyshev.T ℝ m).eval (s * t)
          = Real.cosh (m * Real.arcosh (s * t)) := by
            rw [← Chebyshev.T_real_cosh, Real.cosh_arcosh hst.le]
        _ ≤ Real.cosh (m * Real.arcosh s) := by
            have hm_nn : (0 : ℝ) ≤ m := by positivity
            rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hm_nn (Real.arcosh_nonneg hst.le)),
              abs_of_nonneg (mul_nonneg hm_nn (Real.arcosh_nonneg hs1))]
            exact mul_le_mul_of_nonneg_left
              ((Real.arcosh_le_arcosh (zero_lt_one.trans hst)
                (zero_lt_one.trans_le hs1)).mpr hst_le) hm_nn
        _ = (Chebyshev.T ℝ m).eval s := by rw [← Chebyshev.T_real_cosh, Real.cosh_arcosh hs1]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one (Chebyshev.one_le_eval_T_real m hst.le))]
    exact inv_mul_le_one_of_le₀ hmono (by positivity)

private lemma chebyshevBump_eval_small (j : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 - 3 / ((4 ^ j : ℕ) : ℝ))) :
    |(chebyshevBump j).eval t| ≤ 1 / 4 := by
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  change |(C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X)).eval t| ≤ 1 / 4
  have hst_bound : |s * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) ht.1)]
    calc
      s * t ≤ (1 + 3 / (d : ℝ)) * (1 - 3 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 1 - (3 / (d : ℝ)) ^ 2 := by ring
      _ ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hnum : |(Chebyshev.T ℝ m).eval (s * t)| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one m hst_bound
  have hden : 4 ≤ (Chebyshev.T ℝ m).eval s := by
    have hd_pos : (0 : ℝ) < d := by positivity
    have hsq : ((2 ^ j : ℕ) : ℝ) ^ 2 = d := by
      dsimp [d]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h := Chebyshev.one_add_sq_mul_le_eval_T (2 ^ j) (μ := 3 / d) (by positivity)
    rwa [hsq, mul_div_cancel₀ 3 hd_pos.ne', show (1 : ℝ) + 3 = 4 by norm_num] at h
  simp only [eval_mul, eval_C, eval_comp, eval_X, one_div, abs_mul, abs_inv]
  rw [abs_of_pos (by linarith : 0 < (Chebyshev.T ℝ m).eval s)]
  calc
    ((Chebyshev.T ℝ m).eval s)⁻¹ * |(Chebyshev.T ℝ m).eval (s * t)|
      ≤ (4 : ℝ)⁻¹ * 1 := mul_le_mul (inv_anti₀ (by norm_num) hden) hnum (abs_nonneg _)
        (by positivity)
    _ = 4⁻¹ := mul_one _

private lemma chebyshevBump_polyLength_le (j : ℕ) :
    polyLength (chebyshevBump j) ≤ (12 : ℝ) ^ (2 ^ j) := by
  dsimp [chebyshevBump]
  set d : ℕ := 4 ^ j
  set s : ℝ := 1 + 3 / (d : ℝ)
  set m : ℤ := ((2 ^ j : ℕ) : ℤ)
  have hd_ge1 : (1 : ℝ) ≤ d := by
    have : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by norm_num)
    exact_mod_cast this
  have hs_le : s ≤ 4 := by
    dsimp [s]
    have : 3 / (d : ℝ) ≤ 3 := div_le_self (by norm_num) hd_ge1
    linarith
  have hs1 : 1 ≤ s := by
    dsimp [s]
    have : 0 ≤ 3 / (d : ℝ) := by positivity
    linarith
  have hc_le : |(Chebyshev.T ℝ m).eval s|⁻¹ ≤ 1 := by
    have := Chebyshev.one_le_eval_T_real m hs1
    rw [abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ this
  have hdeg : (Chebyshev.T ℝ m).natDegree = 2 ^ j := by simp [m, Chebyshev.natDegree_T]
  have hsX : polyLength (C s * X) ≤ 4 := by
    calc
      polyLength (C s * X) = polyLength (C s) := by
        rw [mul_comm, polyLength, Polynomial.sum_X_mul_eq abs_zero]
        rfl
      _ = |s| := by
        rw [polyLength, sum_C_index abs_zero]
      _ = s := abs_of_pos (by linarith)
      _ ≤ 4 := hs_le
  have hcomp : polyLength ((Chebyshev.T ℝ m).comp (C s * X)) ≤
      polyLength (Chebyshev.T ℝ m) * (4 : ℝ) ^ (2 ^ j) :=
    polyLength_comp_le_mul_pow hdeg.le (by norm_num) hsX
  calc
    polyLength (C (1 / (Chebyshev.T ℝ m).eval s) * (Chebyshev.T ℝ m).comp (C s * X))
      ≤ |(1 / (Chebyshev.T ℝ m).eval s)| * polyLength ((Chebyshev.T ℝ m).comp (C s * X)) :=
        polyLength_C_mul_le _ _
    _ ≤ 1 * ((3 : ℝ) ^ (2 ^ j) * (4 : ℝ) ^ (2 ^ j)) := by
        refine mul_le_mul (by simpa [one_div, abs_inv] using hc_le) ?_ (polyLength_nonneg _)
          (by positivity)
        exact hcomp.trans
          (mul_le_mul_of_nonneg_right (polyLength_chebyshevT_le (2 ^ j)) (by positivity))
    _ = (12 : ℝ) ^ (2 ^ j) := by
        rw [one_mul, ← mul_pow]
        norm_num

private lemma chebyshevBump_comp_one_sub_polyLength_le (j : ℕ) :
    polyLength ((chebyshevBump j).comp (1 - X)) ≤ (24 : ℝ) ^ (2 ^ j) := by
  have h1X : polyLength ((1 : Polynomial ℝ) - X) ≤ 2 := by
    have : polyLength ((1 : Polynomial ℝ) - X) ≤ polyLength (1 : Polynomial ℝ) + polyLength X :=
      polyLength_sub_le _ _
    have hX : polyLength X = 1 := by
      rw [← mul_one (X : Polynomial ℝ), polyLength, Polynomial.sum_X_mul_eq abs_zero]
      exact polyLength_one
    linarith [polyLength_one]
  calc
    polyLength ((chebyshevBump j).comp (1 - X))
      ≤ polyLength (chebyshevBump j) * (2 : ℝ) ^ (2 ^ j) :=
        polyLength_comp_le_mul_pow (chebyshevBump_natDegree_le j) (by norm_num) h1X
    _ ≤ (12 : ℝ) ^ (2 ^ j) * (2 : ℝ) ^ (2 ^ j) :=
        mul_le_mul_of_nonneg_right (chebyshevBump_polyLength_le j) (by positivity)
    _ = (24 : ℝ) ^ (2 ^ j) := by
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
  have hk_succ : k + 1 = Nat.log 2 N := by omega
  have hpow_le : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ K :=
    (Nat.cast_le.mpr (hk_succ ▸ Nat.pow_log_le_self 2 (by omega))).trans
      (Nat.floor_le (by linarith))
  have hK_lt : K < 4 * (2 : ℝ) ^ k := by
    have hlt : N + 1 ≤ 2 ^ (k + 2) := (show Nat.log 2 N + 1 = k + 2 by omega) ▸
      (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N : N + 1 ≤ 2 ^ (Nat.log 2 N + 1))
    cast_linarith [Nat.lt_floor_add_one K, show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by ring]
  set q : ℕ → Polynomial ℝ := fun j ↦ (chebyshevBump j).comp (1 - X)
  set p : Polynomial ℝ := X * ∏ j ∈ Finset.range (k + 1), q j
  refine ⟨p, by simp [p], ?_, ?_, fun t ht ↦ ?_⟩
  · simp only [p, q, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_eq_one fun j _ ↦ by simp [chebyshevBump_eval_one]
  · rw [← Polynomial.sum_eq_sum_range_of_natDegree_le abs_zero le_rfl]
    change polyLength p ≤ M
    rw [polyLength, Polynomial.sum_X_mul_eq abs_zero]
    have hsum_le : ∑ j ∈ Finset.range (k + 1), 2 ^ j ≤ 2 ^ (k + 1) := by
      rw [Nat.geomSum_eq (by norm_num : 2 ≤ 2) (k + 1), Nat.div_one]; exact Nat.sub_le _ _
    calc
      polyLength (∏ j ∈ Finset.range (k + 1), q j)
        ≤ ∏ j ∈ Finset.range (k + 1), (24 : ℝ) ^ (2 ^ j) :=
          (polyLength_prod_le _ _).trans <| Finset.prod_le_prod₀ (fun _ _ ↦ polyLength_nonneg _)
            fun j _ ↦ chebyshevBump_comp_one_sub_polyLength_le j
      _ ≤ (24 : ℝ) ^ (2 ^ (k + 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ (by norm_num) hsum_le
      _ ≤ (24 : ℝ) ^ K := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow_le
      _ = M := by
          rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hlog24_pos.ne',
            Real.exp_log (by linarith)]
  · have hb_le : ∀ j ∈ Finset.range (k + 1), |(q j).eval t| ≤ 1 := fun j _ ↦ by
      simp only [q, eval_comp, eval_sub, eval_one, eval_X]
      exact chebyshevBump_eval_abs_le_one j ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set S : Finset ℕ := (Finset.range (k + 1)).filter fun i ↦ t ≤ 1 / (4 : ℝ) ^ i
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using ht.2⟩
    set i : ℕ := S.max' ⟨0, h0S⟩
    have hiS := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
    have htail : ∀ j ∈ Finset.Icc (i + 2) k, |(q j).eval t| ≤ 1 / 4 := fun j hj ↦ by
      have hj' := Finset.mem_Icc.mp hj
      have hgt : 1 / (4 : ℝ) ^ (i + 1) < t := not_le.mp fun hle ↦ (by omega : ¬ i + 1 ≤ i) <|
        Finset.le_max' S (i + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      have h34 : 3 / ((4 ^ j : ℕ) : ℝ) ≤ 1 / (4 : ℝ) ^ (i + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 4 * 4 ^ (i + 1) ≤ 4 ^ j := by
          simpa only [← pow_succ'] using Nat.pow_le_pow_right (by omega) hj'.1
        cast_linarith [show (0 : ℝ) ≤ 4 ^ (i + 1) by positivity]
      simp only [q, eval_comp, eval_sub, eval_one, eval_X]
      exact chebyshevBump_eval_small j ⟨by linarith [ht.2], by linarith⟩
    have hsub : Finset.Icc (i + 2) k ⊆ Finset.range (k + 1) := fun j hj ↦
      Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
    have hprod : ∏ j ∈ Finset.range (k + 1), |(q j).eval t| ≤ (1 / 4 : ℝ) ^ (k - (i + 1)) := by
      refine (Finset.prod_mono_of_subset_of_le_one₀ hsub (fun _ _ ↦ abs_nonneg _) htail
        fun j hj _ ↦ hb_le j hj).trans_eq ?_
      rw [Finset.prod_const, Nat.card_Icc]; congr 1; omega
    have hpeval : |p.eval t| ≤ 4 / (4 : ℝ) ^ k := by
      simp only [p, eval_mul, eval_X, eval_prod, abs_mul, abs_of_nonneg ht.1, Finset.abs_prod]
      calc
        t * ∏ j ∈ Finset.range (k + 1), |(q j).eval t|
          ≤ (1 / (4 : ℝ) ^ i) * (1 / 4 : ℝ) ^ (k - (i + 1)) :=
            mul_le_mul hiS.2 hprod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
        _ = 4 / (4 : ℝ) ^ (i + (k - (i + 1)) + 1) := by
            rw [one_div, one_div, inv_pow, ← mul_inv, ← pow_add, pow_succ]; field_simp
        _ ≤ 4 / (4 : ℝ) ^ k :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (pow_le_pow_right₀ (by norm_num) (by omega))
    refine hpeval.trans ?_
    have h4k : (K / 4) ^ 2 ≤ (4 : ℝ) ^ k := by
      calc (K / 4) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := by gcongr; linarith
        _ = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hlogM_ne : Real.log M ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [show 64 * (Real.log 24) ^ 2 / (Real.log M) ^ 2 = 4 / (K / 4) ^ 2 by
      dsimp only [K]; field_simp [hlog24_pos.ne', hlogM_ne]; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h4k

end BestPossible

end Cslib.Analysis
