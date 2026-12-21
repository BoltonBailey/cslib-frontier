/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PeresBlockMoments.ChainCrossing
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Huygens–Cusa bound, sparse Khintchine, and pairwise negative correlation

Analytic moment estimates for the block sums `blockSum a z π r` in Peres's proof of the exact
asymptotic constant for linear threshold functions [Peres][Peres2004],
[O'Donnell, Section 5.5][ODonnell2014].

## Main results

* `Cslib.BitString.exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos`: Huygens–Cusa exponential
  cosine inequality `exp (-(p u^2 / 2)) ≤ 1 - p (1 - cos u)` for `0 ≤ p ≤ 1 / 3`.
* `Cslib.BitString.expect_blockSum_sq`: exact second moment
  `𝔼 [blockSum a z π r ^ 2] = (∑ i, a i ^ 2) / m`.
* `Cslib.BitString.expect_abs_blockSum_le`: sparse Khintchine upper bound
  `𝔼 |blockSum a z π r| ≤ √(2 / π)` for `m ≥ 3` and `∑ a_i^2 = m`.
* `Cslib.BitString.expect_blockMidSum_le`: expected middle-block sum bound
  `𝔼 [blockMidSum a z π ℓ] ≤ (m - 2 ℓ) √(2 / π)`.
* `Cslib.BitString.expect_abs_blockSum_mul_le`: pairwise negative correlation bound
  `𝔼 [|blockSum a z π r₁| * |blockSum a z π r₂|] ≤ 2 / π` for distinct blocks `r₁ ≠ r₂`.
* `Cslib.BitString.le_expect_blockPairDiffSqSum`: lower bound
  `(1 - 2 / π) (2 ℓ) ≤ 𝔼 [blockPairDiffSqSum a z π ℓ hℓ]`.

## Implementation notes

The absolute-value moments `𝔼 |W_r|` and `𝔼 [|W_{r₁}| |W_{r₂}|]` are expressed via the improper
Fourier identity `|x| = (2 / π) ∫₀^∞ (1 - cos (t x)) / t² dt`, proved by Tonelli's theorem against
the Laplace kernel `s exp (-s u)`. Combining the product formula for `𝔼 [cos (t W_r)]` with the
Huygens–Cusa bound reduces the `L¹` bound directly to the Gaussian integral
`∫₀^∞ (1 - exp (-t² / 2)) / t² dt = √(π / 2)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
-/

public section

namespace Cslib.BitString

open Finset Function Filter Topology
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Huygens–Cusa exponential cosine bound (Lemma 4.3(1)) -/

private theorem nonneg_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ s, HasDerivAt f (f' s) s) (h0 : 0 ≤ f 0) (h' : ∀ s ∈ Set.Icc 0 b, 0 ≤ f' s) :
    ∀ t ∈ Set.Icc 0 b, 0 ≤ f t := fun _ ht =>
  h0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hf s).deriv ▸ h' s (interior_subset hs)) ⟨le_rfl, hb⟩ ht ht.1)

private theorem exp_neg_pi_sq_div_six_le_one_third :
    Real.exp (-(Real.pi ^ 2 / 6)) ≤ 1 / 3 := by
  have h3 : (3 : ℝ) < Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  exact (h3.trans (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_gt_three]))).le

/-- Core Huygens–Cusa inequality `exp (-(x^2 / 6)) ≤ (2 + cos x) / 3` on `[0, π]`. -/
private theorem exp_neg_sq_div_six_le_two_add_cos_div_three {x : ℝ}
    (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi) :
    Real.exp (-(x ^ 2 / 6)) ≤ (2 + Real.cos x) / 3 := by
  have hψ2 := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
    (f := fun s => Real.sin s - s * Real.cos s) (f' := fun s => s * Real.sin s)
    (fun s => by
      convert (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s)) using 1
      ring)
    (by simp) (fun s hs => mul_nonneg hs.1 (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2))
  have hψ1 := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
    (f := fun s => 2 - 2 * Real.cos s - s * Real.sin s)
    (f' := fun s => Real.sin s - s * Real.cos s)
    (fun s => by
      convert (((Real.hasDerivAt_cos s).const_mul 2).const_sub 2).sub
        ((hasDerivAt_id' s).mul (Real.hasDerivAt_sin s)) using 1
      ring)
    (by simp) hψ2
  have hψ0 := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
    (f := fun s => s * (2 + Real.cos s) - 3 * Real.sin s)
    (f' := fun s => 2 - 2 * Real.cos s - s * Real.sin s)
    (fun s => by
      convert ((hasDerivAt_id' s).mul ((Real.hasDerivAt_cos s).const_add 2)).sub
        ((Real.hasDerivAt_sin s).const_mul 3) using 1
      ring)
    (by simp) hψ1
  have h3le := nonneg_of_hasDerivAt_nonneg_Icc Real.pi_pos.le
    (f := fun s => (2 + Real.cos s) * Real.exp (s ^ 2 / 6) - 3)
    (f' := fun s => (s * (2 + Real.cos s) - 3 * Real.sin s) / 3 * Real.exp (s ^ 2 / 6))
    (fun s => by
      convert (((Real.hasDerivAt_cos s).const_add 2).mul
        ((hasDerivAt_pow 2 s).div_const 6).exp).sub_const 3 using 1
      ring)
    (by norm_num)
    (fun s hs => mul_nonneg (div_nonneg (hψ0 s hs) (by norm_num)) (Real.exp_pos _).le)
    x ⟨hx0, hxpi⟩
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), Real.exp_neg, mul_comm _ (3 : ℝ),
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- **Lemma 4.3(1) (Huygens–Cusa exponential cosine bound)**. -/
theorem exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos {p u : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 3) :
    Real.exp (-(p * u ^ 2 / 2)) ≤ 1 - p * (1 - Real.cos u) := by
  suffices ∀ x : ℝ, 0 ≤ x → Real.exp (-(p * x ^ 2 / 2)) ≤ 1 - p * (1 - Real.cos x) by
    simpa only [sq_abs, Real.cos_abs] using this |u| (abs_nonneg u)
  intro x hx
  have hconv (y : ℝ) :
      Real.exp (-(p * y ^ 2 / 2)) ≤ (1 - 3 * p) + (3 * p) * Real.exp (-(y ^ 2 / 6)) := by
    rw [show -(p * y ^ 2 / 2) = (1 - 3 * p) * 0 + (3 * p) * (-(y ^ 2 / 6)) by ring]
    simpa only [smul_eq_mul, Real.exp_zero, mul_one] using
      convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
  by_cases hpi : Real.pi ≤ x
  · have hsq : Real.pi ^ 2 ≤ x ^ 2 := by nlinarith [Real.pi_pos]
    have hmono : Real.exp (-(p * x ^ 2 / 2)) ≤ Real.exp (-(p * Real.pi ^ 2 / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [hconv Real.pi, exp_neg_pi_sq_div_six_le_one_third, Real.neg_one_le_cos x]
  · nlinarith [hconv x, exp_neg_sq_div_six_le_two_add_cos_div_three hx (not_le.mp hpi).le]

/-! ### Improper Fourier and Gaussian integrals -/

private theorem integrableOn_expect {α : Type*} [Fintype α] (g : α → ℝ → ℝ)
    (hg : ∀ a, MeasureTheory.IntegrableOn (g a) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun t => 𝔼 a : α, g a t) (Set.Ioi 0) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun a _ => hg a).div_const _

private theorem integral_expect_comm {α : Type*} [Fintype α] (g : α → ℝ → ℝ)
    (hg : ∀ a, MeasureTheory.IntegrableOn (g a) (Set.Ioi 0)) :
    (𝔼 a : α, ∫ t in Set.Ioi (0 : ℝ), g a t) = ∫ t in Set.Ioi (0 : ℝ), 𝔼 a : α, g a t := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [MeasureTheory.integral_div, MeasureTheory.integral_finsetSum Finset.univ fun a _ => hg a]

private theorem expect2_integral_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ → ℝ)
    (hg : ∀ a b, MeasureTheory.IntegrableOn (g a b) (Set.Ioi 0)) :
    (𝔼 a : α, 𝔼 b : β, ∫ t in Set.Ioi (0 : ℝ), g a b t) =
      ∫ t in Set.Ioi (0 : ℝ), 𝔼 a : α, 𝔼 b : β, g a b t := by
  rw [expect_congr rfl fun a _ => integral_expect_comm (g a) (hg a),
    integral_expect_comm _ fun a => integrableOn_expect (g a) (hg a)]

private theorem integrableOn_one_div_one_add_sq_Ioi :
    MeasureTheory.IntegrableOn (fun s : ℝ => 1 / (1 + s ^ 2)) (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun s _ => Real.hasDerivAt_arctan s)
    (fun _ _ => by positivity) (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)

private theorem integrableOn_Ioi_of_bounds {f : ℝ → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcont : ContinuousOn f (Set.Ioi 0)) (hnn : ∀ t > 0, 0 ≤ f t)
    (hle1 : ∀ t, 0 < t → t ≤ 1 → f t ≤ C₁) (hgt1 : ∀ t, 1 < t → f t ≤ C₂ / t ^ 2) :
    MeasureTheory.IntegrableOn f (Set.Ioi 0) := by
  refine (integrableOn_one_div_one_add_sq_Ioi.const_mul (2 * (C₁ + C₂))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn t ht0), mul_one_div]
  by_cases h1 : t ≤ 1
  · exact (hle1 t ht0 h1).trans ((le_div_iff₀ (by positivity)).mpr
      (by nlinarith [show t ^ 2 ≤ 1 by nlinarith]))
  · exact (hgt1 t (not_le.mp h1)).trans ((div_le_div_iff₀ (sq_pos_of_pos ht0) (by positivity)).mpr
      (by nlinarith [show 1 ≤ t ^ 2 by nlinarith [not_le.mp h1]]))

private theorem integrableOn_one_sub_cos_div_sq_Ioi (x : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.cos (t * x)) / t ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_of_bounds (C₁ := x ^ 2 / 2) (C₂ := 2) (by positivity) (by norm_num)
    (by fun_prop (disch := exact fun _ ht => pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne'))
    (fun t _ => div_nonneg (by linarith [Real.cos_le_one (t * x)]) (sq_nonneg t))
    (fun t ht _ => (div_le_iff₀ (sq_pos_of_pos ht)).mpr <|
      (sub_le_comm.mp (Real.one_sub_sq_div_two_le_cos (x := t * x))).trans_eq (by ring))
    (fun t _ =>
      div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * x)]) (sq_nonneg t))

/-- Laplace integral `∫₀^∞ s exp(-s u) ds = 1 / u²` for `u > 0`. -/
private theorem integrableOn_and_integral_mul_exp_neg_Ioi {u : ℝ} (hu : 0 < u) :
    MeasureTheory.IntegrableOn (fun s : ℝ => s * Real.exp (-(s * u))) (Set.Ioi 0) ∧
      ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(s * u)) = 1 / u ^ 2 := by
  let G : ℝ → ℝ := fun s => -(1 / u ^ 2) * ((u * s) * Real.exp (-(u * s)) + Real.exp (-(u * s)))
  have hG' (s : ℝ) : HasDerivAt G (s * Real.exp (-(s * u))) s := by
    have hexp := (((hasDerivAt_id' s).const_mul u).neg).exp
    convert ((((hasDerivAt_id' s).const_mul u).mul hexp).add hexp).const_mul (-(1 / u ^ 2)) using 1
    have := hu.ne'
    simp only [Pi.neg_apply, mul_comm s u]
    field_simp
    ring
  have hmul : Tendsto (fun s : ℝ => u * s) atTop atTop := tendsto_id.const_mul_atTop hu
  have hGlim : Tendsto G atTop (𝓝 0) := by
    simpa only [G, Function.comp_def, pow_one, add_zero, mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).add
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul)).const_mul (-(1 / u ^ 2))
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ s * Real.exp (-(s * u)) := fun _ hs =>
    mul_nonneg (Set.mem_Ioi.mp hs).le (Real.exp_pos _).le
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hG' s) hnn hGlim, ?_⟩
  simpa only [G, mul_zero, zero_mul, neg_zero, Real.exp_zero, zero_add, mul_one, zero_sub,
    neg_neg] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
      (fun s _ => hG' s) hnn hGlim

/-- Laplace transform `∫₀^∞ (1 - cos u) (s exp(-s u)) du = 1 / (1 + s²)` for `s > 0`. -/
private theorem integrableOn_and_integral_one_sub_cos_mul_exp_neg_Ioi {s : ℝ} (hs : 0 < s) :
    MeasureTheory.IntegrableOn
        (fun u : ℝ => (1 - Real.cos u) * (s * Real.exp (-(s * u)))) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) * (s * Real.exp (-(s * u))) = 1 / (1 + s ^ 2) := by
  let H : ℝ → ℝ := fun u =>
    (-1 + s * (s * Real.cos u - Real.sin u) / (1 + s ^ 2)) * Real.exp (-(s * u))
  have hH' (u : ℝ) : HasDerivAt H ((1 - Real.cos u) * (s * Real.exp (-(s * u)))) u := by
    convert (((((Real.hasDerivAt_cos u).const_mul s).sub (Real.hasDerivAt_sin u)).const_mul s
        |>.div_const (1 + s ^ 2) |>.const_add (-1)).mul
      (((hasDerivAt_id' u).const_mul s).neg).exp) using 1
    have : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
    simp only [Pi.neg_apply, Pi.sub_apply]
    field_simp
    ring
  have hHlim : Tendsto H atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
    refine squeeze_zero_norm' (a := fun u => (1 + s * (s + 1) / (1 + s ^ 2)) * Real.exp (-(s * u)))
      (Eventually.of_forall fun u => ?_)
      (by simpa only [mul_zero, Function.comp_def, id_eq] using hexp.const_mul _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_one, abs_div, abs_mul, abs_of_pos hs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + s ^ 2)]
    gcongr
    exact abs_le.mpr ⟨by nlinarith [Real.neg_one_le_cos u, Real.sin_le_one u],
      by nlinarith [Real.cos_le_one u, Real.neg_one_le_sin u]⟩
  have hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 - Real.cos u) * (s * Real.exp (-(s * u))) := fun u _ =>
    mul_nonneg (by linarith [Real.cos_le_one u]) (mul_nonneg hs.le (Real.exp_pos _).le)
  refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hH' u) hnn hHlim, ?_⟩
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
    (fun u _ => hH' u) hnn hHlim]
  simp only [H, Real.cos_zero, Real.sin_zero, mul_one, sub_zero, mul_zero, neg_zero, Real.exp_zero]
  have : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private theorem integral_one_sub_cos_div_sq_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2 = Real.pi / 2 := by
  let φ : ℝ → ℝ → ℝ := fun u s => (1 - Real.cos u) * (s * Real.exp (-(s * u)))
  have hφ_nn {u s : ℝ} (hs : 0 ≤ s) : 0 ≤ φ u s :=
    mul_nonneg (by linarith [Real.cos_le_one u]) (mul_nonneg hs (Real.exp_pos _).le)
  have hcos_nn (u : ℝ) : 0 ≤ (1 - Real.cos u) / u ^ 2 :=
    div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg u)
  have hL : ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), (1 - Real.cos u) / u ^ 2) =
      ENNReal.ofReal (Real.pi / 2) :=
    calc _ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos u) / u ^ 2) :=
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_one_sub_cos_div_sq_Ioi 1).congr_fun (fun _ _ => by simp)
              measurableSet_Ioi) (Eventually.of_forall hcos_nn)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ u s) :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun u hu => by
            obtain ⟨hint, hval⟩ := integrableOn_and_integral_mul_exp_neg_Ioi hu
            rw [← mul_one_div, ← hval, ← MeasureTheory.integral_const_mul,
              MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
            exact hφ_nn (Set.mem_Ioi.mp hs).le
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ u s) :=
          MeasureTheory.lintegral_lintegral_swap
            (ENNReal.continuous_ofReal.comp
              (by fun_prop : Continuous fun p : ℝ × ℝ => φ p.1 p.2)).measurable.aemeasurable
      _ = ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (1 + s ^ 2)) :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun s hs => by
            obtain ⟨hint, hval⟩ := integrableOn_and_integral_one_sub_cos_mul_exp_neg_Ioi hs
            rw [← hval, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint]
            exact Eventually.of_forall fun _ => hφ_nn (Set.mem_Ioi.mp hs).le
      _ = ENNReal.ofReal (Real.pi / 2) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            integrableOn_one_div_one_add_sq_Ioi (Eventually.of_forall fun _ => by positivity),
            MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ))
              (fun s _ => Real.hasDerivAt_arctan s) (fun _ _ => by positivity)
              (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds),
            Real.arctan_zero, sub_zero]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u _ => hcos_nn u) (by positivity)).mp hL

private theorem abs_eq_two_div_pi_mul_integral (x : ℝ) :
    |x| = (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have habs : 0 < |x| := abs_pos.mpr hx
  have hrew : (∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (t * x)) / t ^ 2) =
      |x| ^ 2 * ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (|x| * t)) / (|x| * t) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [mul_comm t x, ← Real.cos_abs (x * t), abs_mul, abs_of_pos ht]
    have := habs.ne'
    have := (Set.mem_Ioi.mp ht).ne'
    field_simp
  rw [hrew, MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ => (1 - Real.cos u) / u ^ 2) 0 habs,
    mul_zero, smul_eq_mul, integral_one_sub_cos_div_sq_Ioi]
  have := Real.pi_pos.ne'
  field_simp

private theorem integrableOn_one_sub_exp_div_sq_Ioi :
    MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2) (Set.Ioi 0) :=
  integrableOn_Ioi_of_bounds (C₁ := 1 / 2) (C₂ := 1) (by norm_num) zero_le_one
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun _ ht => pow_ne_zero 2 (Set.mem_Ioi.mp ht).ne')
    (fun t _ => div_nonneg
      (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(t ^ 2 / 2) ≤ 0)]) (sq_nonneg t))
    (fun t ht _ => (div_le_iff₀ (sq_pos_of_pos ht)).mpr
      (by linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]))
    (fun t _ =>
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(t ^ 2 / 2))]) (sq_nonneg t))

private theorem integral_one_sub_exp_div_sq_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 = √(Real.pi / 2) := by
  let K : ℝ → ℝ := fun t => -(1 - Real.exp (-(t ^ 2 / 2))) / t
  have he_nn (t : ℝ) : 0 ≤ 1 - Real.exp (-(t ^ 2 / 2)) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -(t ^ 2 / 2) ≤ 0)]
  have hK_cont : ContinuousWithinAt K (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, show K 0 = 0 by simp [K]]
    refine squeeze_zero_norm' (a := fun t => t / 2) ?_
      (by simpa only [ContinuousWithinAt, id_eq, zero_div] using
        (continuous_id.div_const (2 : ℝ)).continuousWithinAt (s := Set.Ici 0) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    rcases (Set.mem_Ici.mp ht).eq_or_lt with rfl | hpos
    · simp [K]
    · simp only [K, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hpos, abs_of_nonneg (he_nn t)]
      exact (div_le_div_iff₀ hpos two_pos).mpr (by linarith [Real.add_one_le_exp (-(t ^ 2 / 2))])
  have hK_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt K ((1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 - Real.exp (-(t ^ 2 / 2))) t :=
    fun t ht => by
      have := (Set.mem_Ioi.mp ht).ne'
      convert (((((hasDerivAt_pow 2 t).div_const 2).neg.exp.const_sub 1).neg).div
        (hasDerivAt_id' t) this) using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
  have hK_lim : Tendsto K atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t => t⁻¹)
      (by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
        have ht0 : 0 < t := ht
        simp only [K, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos ht0, abs_of_nonneg (he_nn t)]
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr ht0.le)
          (by linarith [Real.exp_pos (-(t ^ 2 / 2))]))
      tendsto_inv_atTop_zero
  have hfun : (fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2)) = fun t => Real.exp (-(t ^ 2 / 2)) :=
    funext fun _ => congrArg Real.exp (by ring)
  have hgauss_int :
      MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (Set.Ioi 0) :=
    hfun ▸ (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn
  have hgauss_val : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2 / 2)) = √(Real.pi / 2) := by
    rw [← hfun, integral_gaussian_Ioi (1 / 2)]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hzero := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hK_cont hK_deriv
    (integrableOn_one_sub_exp_div_sq_Ioi.sub hgauss_int) hK_lim
  simp only [K, div_zero, sub_self] at hzero
  rw [MeasureTheory.integral_sub integrableOn_one_sub_exp_div_sq_Ioi hgauss_int,
    hgauss_val] at hzero
  linarith

/-! ### Characteristic function and second moment of block sums -/

private theorem expect_cos_sum_blockSum {m : ℕ} [NeZero m] (a : ι → ℝ) (c : Fin m → ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (∑ r : Fin m, c r * blockSum a z π r) =
      ∏ i, (1 - (∑ r : Fin m, (1 - Real.cos (c r * a i))) / m) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let g : ι → Bool × Fin m → ℂ := fun i q =>
    Complex.exp ((↑(c q.2 * a i * signVal q.1) : ℂ) * Complex.I)
  have hsum (z : ι → Bool) (π : ι → Fin m) :
      ∑ r : Fin m, c r * blockSum a z π r = ∑ i, c (π i) * a i * signVal (z i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun r _ => ?_
    simp only [blockSum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
    ring
  have hC :
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I)) =
      ↑(∏ i, 𝔼 r : Fin m, Real.cos (c r * a i)) := by
    have hprod (z : ι → Bool) (π : ι → Fin m) :
        Complex.exp ((↑(∑ r : Fin m, c r * blockSum a z π r) : ℂ) * Complex.I) =
          ∏ i, g i (z i, π i) := by
      rw [hsum, Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    simp only [hprod]
    rw [← Fintype.expect_prod_type (fun p : (ι → Bool) × (ι → Fin m) => ∏ i, g i (p.1 i, p.2 i)),
      Fintype.expect_equiv
        (Equiv.arrowProdEquivProdArrow (α := ι) (β := fun _ => Bool) (γ := fun _ => Fin m)).symm
        (fun p : (ι → Bool) × (ι → Fin m) => ∏ i, g i (p.1 i, p.2 i))
        (fun f : ι → Bool × Fin m => ∏ i, g i (f i)) fun _ => rfl,
      ← prod_expect g, Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.expect_prod_type, Finset.expect_comm]
    have hbool (r : Fin m) : (𝔼 b : Bool, g i (b, r)) = (Real.cos (c r * a i) : ℂ) := by
      rw [Fintype.expect_bool]
      simp only [g, signVal_false, signVal_true, mul_one, mul_neg_one, Complex.ofReal_neg,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
      ring
    simp only [hbool, Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_natCast]
  have hre : 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (∑ r : Fin m, c r * blockSum a z π r) =
      ∏ i, 𝔼 r : Fin m, Real.cos (c r * a i) := by
    rw [← Complex.ofReal_re (∏ i, 𝔼 r : Fin m, Real.cos (c r * a i)), ← hC]
    simp only [Fintype.expect_eq_sum_div_card, Complex.re_sum, ← Complex.ofReal_natCast,
      Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
  refine hre.trans (prod_congr rfl fun i _ => ?_)
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sub_div, div_self hm, sub_sub_cancel]

private theorem expect_cos_mul_blockSum {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) (t : ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r) =
      ∏ i, (1 - (1 - Real.cos (t * a i)) / m) := by
  have hsum (g : Fin m → ℝ → ℝ) (hg : ∀ r', g r' 0 = 0) :
      ∑ r' : Fin m, g r' (update (0 : Fin m → ℝ) r t r') = g r t := by
    rw [Finset.sum_eq_single r (fun _ _ hne => by simp [update_of_ne hne, hg])
      (fun h => absurd (mem_univ r) h), update_self]
  have h := expect_cos_sum_blockSum a (update (0 : Fin m → ℝ) r t)
  rw [expect_congr rfl fun z _ => expect_congr rfl fun π _ => by
      rw [hsum (fun r' x => x * blockSum a z π r') (fun _ => zero_mul _)]] at h
  exact h.trans (prod_congr rfl fun i _ => by
    rw [hsum (fun _ x => 1 - Real.cos (x * a i)) (fun _ => by simp)])

private theorem expect_cos_mul_cos_blockSum {m : ℕ} [NeZero m] (a : ι → ℝ) {r₁ r₂ : Fin m}
    (hne : r₁ ≠ r₂) (s t : ℝ) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
      Real.cos (s * blockSum a z π r₁) * Real.cos (t * blockSum a z π r₂) =
      ∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (t * a i)) / m) := by
  have hpair (u : ℝ) :
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        Real.cos (s * blockSum a z π r₁ + u * blockSum a z π r₂) =
      ∏ i, (1 - (1 - Real.cos (s * a i)) / m - (1 - Real.cos (u * a i)) / m) := by
    let c : Fin m → ℝ := update (update (0 : Fin m → ℝ) r₁ s) r₂ u
    have hsum (g : Fin m → ℝ → ℝ) (hg : ∀ r', g r' 0 = 0) :
        ∑ r' : Fin m, g r' (c r') = g r₁ s + g r₂ u := by
      rw [← sum_subset (subset_univ ({r₁, r₂} : Finset (Fin m))) fun r' _ hr' => by
          simp only [mem_insert, mem_singleton, not_or] at hr'
          simp [c, hr'.1, hr'.2, hg],
        sum_pair hne]
      simp only [c, update_self, update_of_ne hne]
    have h := expect_cos_sum_blockSum a c
    rw [expect_congr rfl fun z _ => expect_congr rfl fun π _ => by
        rw [hsum (fun r' x => x * blockSum a z π r') (fun _ => zero_mul _)]] at h
    exact h.trans (prod_congr rfl fun i _ => by
      rw [hsum (fun _ x => 1 - Real.cos (x * a i)) (fun _ => by simp), add_div, sub_add_eq_sub_sub])
  have htrig (z : ι → Bool) (π : ι → Fin m) :
      Real.cos (s * blockSum a z π r₁) * Real.cos (t * blockSum a z π r₂) =
      (Real.cos (s * blockSum a z π r₁ + t * blockSum a z π r₂) +
        Real.cos (s * blockSum a z π r₁ + (-t) * blockSum a z π r₂)) / 2 := by
    rw [neg_mul, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
    ring
  simp only [htrig, ← Finset.expect_div, expect_add_distrib]
  rw [hpair t, hpair (-t)]
  simp only [neg_mul, Real.cos_neg]
  ring

/-- Exact second moment of a single block sum: `𝔼 [blockSum a z π r ^ 2] = (∑ i, a i ^ 2) / m`. -/
theorem expect_blockSum_sq {m : ℕ} (a : ι → ℝ) (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockSum a z π r ^ 2 = (∑ i, a i ^ 2) / m := by
  have : NeZero m := ⟨r.pos.ne'⟩
  have hexp (z : ι → Bool) (π : ι → Fin m) : blockSum a z π r ^ 2 = ∑ i, ∑ j,
      (if π i = r ∧ π j = r then a i * a j else 0) * (signVal (z i) * signVal (z j)) := by
    simp only [blockSum, sq, sum_filter, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
    ring
  have hsign (i j : ι) :
      𝔼 z : ι → Bool, signVal (z i) * signVal (z j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      simp [signVal_mul_self]
    · rw [ite_eq_right hij, Fintype.expect_apply_pair (fun b₁ b₂ => signVal b₁ * signVal b₂) hij]
      have h0 : 𝔼 b : Bool, signVal b = 0 := by
        rw [Fintype.expect_bool]
        norm_num [signVal]
      simp only [← mul_expect, h0, mul_zero, expect_const_zero]
  simp only [hexp]
  rw [Finset.expect_comm]
  simp only [expect_sum_comm, ← mul_expect, hsign, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true, and_self, ← sq]
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.expect_expect_update (fun π : ι → Fin m => if π i = r then a i ^ 2 else 0) i]
  have hc : (𝔼 c : Fin m, if c = r then a i ^ 2 else 0) = a i ^ 2 / m := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp
  simp [hc]

/-! ### Sparse Khintchine and negative correlation (Lemma 4.3(2)–(3)) -/

private theorem card_filter_mid_fin {m ℓ : ℕ} (hℓ : 2 * ℓ ≤ m) :
    #{r : Fin m | ℓ ≤ r.val ∧ r.val < m - ℓ} = m - 2 * ℓ := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective,
    show (Finset.univ.filter fun r : Fin m => ℓ ≤ r.val ∧ r.val < m - ℓ).image Fin.val =
      Finset.Ico ℓ (m - ℓ) by
      ext n
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_Ico]
      exact ⟨fun ⟨_, hr, h⟩ => h ▸ hr, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩,
    Nat.card_Ico]
  omega

private theorem expect_abs_blockSum_eq_integral {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r|) =
      (2 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ),
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2 := by
  simp only [abs_eq_two_div_pi_mul_integral, ← mul_expect]
  rw [expect2_integral_comm (fun z π t => (1 - Real.cos (t * blockSum a z π r)) / t ^ 2)
    (fun _ _ => integrableOn_one_sub_cos_div_sq_Ioi _)]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun _ _ => by
    simp only [← Finset.expect_div, expect_sub_distrib, Fintype.expect_const]

private theorem integrableOn_expect_one_sub_cos_div_sq {m : ℕ} [NeZero m] (a : ι → ℝ) (r : Fin m) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ =>
        (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r)) / t ^ 2)
      (Set.Ioi 0) := by
  convert integrableOn_expect _ fun z : ι → Bool =>
    integrableOn_expect _ fun π : ι → Fin m =>
      integrableOn_one_sub_cos_div_sq_Ioi (blockSum a z π r) using 1
  funext _
  simp only [← Finset.expect_div, expect_sub_distrib, Fintype.expect_const]

/-- **Lemma 4.3(2a) (Sparse Khintchine)**: `𝔼 |blockSum a z π r| ≤ √(2 / π)`. -/
theorem expect_abs_blockSum_le {m : ℕ} (hm : 3 ≤ m) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = m)
    (r : Fin m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r| ≤ √(2 / Real.pi) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h13 : (1 : ℝ) / m ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hcos_lb (t : ℝ) :
      Real.exp (-(t ^ 2 / 2)) ≤
        𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r) := by
    rw [expect_cos_mul_blockSum]
    calc Real.exp (-(t ^ 2 / 2))
        = ∏ i, Real.exp (-(1 / (m : ℝ) * (t * a i) ^ 2 / 2)) := by
          rw [← Real.exp_sum, show (∑ i, -(1 / (m : ℝ) * (t * a i) ^ 2 / 2)) =
            -(t ^ 2 / (2 * m) * ∑ i, a i ^ 2) by sum_ring, ha]
          congr 1
          field_simp
      _ ≤ ∏ i, (1 - (1 - Real.cos (t * a i)) / m) :=
          Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
            simpa only [one_div_mul_eq_div] using
              exp_neg_mul_sq_div_two_le_one_sub_mul_one_sub_cos (by positivity) h13
  rw [expect_abs_blockSum_eq_integral]
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on
    (integrableOn_expect_one_sub_cos_div_sq a r) integrableOn_one_sub_exp_div_sq_Ioi
    measurableSet_Ioi fun t _ =>
      div_le_div_of_nonneg_right (by linarith [hcos_lb t]) (sq_nonneg t))
        (by positivity)).trans_eq ?_
  rw [integral_one_sub_exp_div_sq_Ioi]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- **Lemma 4.3(2b)**: `𝔼 [blockMidSum a z π ℓ] ≤ (m - 2 ℓ) √(2 / π)`. -/
theorem expect_blockMidSum_le {m ℓ : ℕ} (hm : 3 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockMidSum a z π ℓ ≤
      ((m - 2 * ℓ : ℕ) : ℝ) * √(2 / Real.pi) := by
  simp only [blockMidSum, expect_sum_comm]
  refine (sum_le_sum fun r _ => expect_abs_blockSum_le hm ha r).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_filter_mid_fin hℓ]

/-- Negative correlation of characteristic functions for distinct blocks `r₁ ≠ r₂` when `m ≥ 4`. -/
private theorem expect_cos_mul_cos_blockSum_le {m : ℕ} (hm : 4 ≤ m) (a : ι → ℝ)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) (s t : ℝ) :
    (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m,
        Real.cos (s * blockSum a z π r₁) * Real.cos (t * blockSum a z π r₂)) ≤
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (s * blockSum a z π r₁)) *
        (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * blockSum a z π r₂)) := by
  have : NeZero m := ⟨by omega⟩
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  rw [expect_cos_mul_cos_blockSum a hne, expect_cos_mul_blockSum, expect_cos_mul_blockSum,
    ← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · have : (1 - Real.cos (s * a i)) / m + (1 - Real.cos (t * a i)) / m ≤ 1 := by
      rw [← add_div, div_le_one hmpos]
      linarith [Real.neg_one_le_cos (s * a i), Real.neg_one_le_cos (t * a i)]
    linarith
  · nlinarith [div_nonneg (sub_nonneg.mpr (Real.cos_le_one (s * a i))) hmpos.le,
      div_nonneg (sub_nonneg.mpr (Real.cos_le_one (t * a i))) hmpos.le]

/-- Pairwise negative correlation for absolute block sums `|W_{r₁}|` and `|W_{r₂}|`. -/
private theorem expect_abs_blockSum_mul_le_mul {m : ℕ} (hm : 4 ≤ m) (a : ι → ℝ)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) :
    (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r₁| * |blockSum a z π r₂|) ≤
      (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r₁|) *
        (𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r₂|) := by
  have : NeZero m := ⟨by omega⟩
  let W : Fin m → (ι → Bool) → (ι → Fin m) → ℝ := fun r z π => blockSum a z π r
  let f : (ι → Bool) → (ι → Fin m) → ℝ → ℝ → ℝ := fun z π s t =>
    ((1 - Real.cos (s * W r₁ z π)) / s ^ 2) * ((1 - Real.cos (t * W r₂ z π)) / t ^ 2)
  have hint_t z π s : MeasureTheory.IntegrableOn (f z π s) (Set.Ioi 0) :=
    (integrableOn_one_sub_cos_div_sq_Ioi _).const_mul _
  have hint_s z π :
      MeasureTheory.IntegrableOn (fun s => ∫ t in Set.Ioi (0 : ℝ), f z π s t) (Set.Ioi 0) := by
    simp only [f, MeasureTheory.integral_const_mul]
    exact (integrableOn_one_sub_cos_div_sq_Ioi _).mul_const _
  let g₁ : ℝ → ℝ := fun s => (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (s * W r₁ z π)) / s ^ 2
  let g₂ : ℝ → ℝ := fun t => (1 - 𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, Real.cos (t * W r₂ z π)) / t ^ 2
  have hprod_int (z : ι → Bool) (π : ι → Fin m) :
      |blockSum a z π r₁| * |blockSum a z π r₂| =
        (4 / Real.pi ^ 2) * ∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), f z π s t := by
    rw [abs_eq_two_div_pi_mul_integral, abs_eq_two_div_pi_mul_integral]
    simp only [f, W, MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
    ring
  simp only [hprod_int, ← mul_expect]
  rw [expect2_integral_comm (fun z π s => ∫ t in Set.Ioi (0 : ℝ), f z π s t) hint_s,
    expect_abs_blockSum_eq_integral a r₁, expect_abs_blockSum_eq_integral a r₂]
  refine (mul_le_mul_of_nonneg_left (MeasureTheory.setIntegral_mono_on
    (integrableOn_expect _ fun z => integrableOn_expect _ (hint_s z))
    ((integrableOn_expect_one_sub_cos_div_sq a r₁).mul_const (∫ t in Set.Ioi (0 : ℝ), g₂ t))
    measurableSet_Ioi fun s _ => ?_) (by positivity)).trans_eq ?_
  · rw [expect2_integral_comm (fun z π t => f z π s t) (fun z π => hint_t z π s),
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (integrableOn_expect _ fun z => integrableOn_expect _ (hint_t z · s))
      ((integrableOn_expect_one_sub_cos_div_sq a r₂).const_mul (g₁ s))
      measurableSet_Ioi fun t _ => ?_
    simp only [f, g₂, div_mul_div_comm, ← Finset.expect_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [sub_mul, mul_sub, one_mul, mul_one, expect_sub_distrib, Fintype.expect_const]
    linarith [expect_cos_mul_cos_blockSum_le hm a hne s t]
  · rw [MeasureTheory.integral_mul_const]
    ring

/-- **Lemma 4.3(3a) (Pairwise negative correlation)**: `𝔼 [|W_{r₁}| * |W_{r₂}|] ≤ 2 / π`. -/
theorem expect_abs_blockSum_mul_le {m : ℕ} (hm : 4 ≤ m) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = m)
    {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) :
    𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, |blockSum a z π r₁| * |blockSum a z π r₂| ≤ 2 / Real.pi :=
  (expect_abs_blockSum_mul_le_mul hm a hne).trans <|
    (mul_le_mul (expect_abs_blockSum_le (by omega) ha r₁)
      (expect_abs_blockSum_le (by omega) ha r₂)
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => abs_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

/-- **Lemma 4.3(3b)**: `(1 - 2 / π) * (2 ℓ) ≤ 𝔼 [blockPairDiffSqSum a z π ℓ hℓ]`. -/
theorem le_expect_blockPairDiffSqSum {m ℓ : ℕ} (hm : 4 ≤ m) (hℓ : 2 * ℓ ≤ m) {a : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = m) :
    (1 - 2 / Real.pi) * (2 * ℓ : ℝ) ≤
      𝔼 z : ι → Bool, 𝔼 π : ι → Fin m, blockPairDiffSqSum a z π ℓ hℓ := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  simp only [blockPairDiffSqSum, expect_sum_comm]
  rw [show (1 - 2 / Real.pi) * (2 * ℓ : ℝ) = ∑ _r : Fin ℓ, 2 * (1 - 2 / Real.pi) by
    sum_ring [Fintype.card_fin]]
  refine sum_le_sum fun r _ => ?_
  have hne : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨m - 1 - r.val, by omega⟩ :=
    mt (congrArg Fin.val) (show r.val ≠ m - 1 - r.val by omega)
  have hsq (z : ι → Bool) (π : ι → Fin m) : blockPairDiff a z π ℓ hℓ r ^ 2 =
      blockSum a z π ⟨r.val, by omega⟩ ^ 2 + blockSum a z π ⟨m - 1 - r.val, by omega⟩ ^ 2 -
        2 * (|blockSum a z π ⟨r.val, by omega⟩| * |blockSum a z π ⟨m - 1 - r.val, by omega⟩|) := by
    simp only [blockPairDiff, sq_abs, sub_sq]
    ring
  simp only [hsq, expect_sub_distrib, expect_add_distrib, ← mul_expect, expect_blockSum_sq,
    ha, div_self hmpos.ne']
  linarith [expect_abs_blockSum_mul_le hm ha hne]

end Cslib.BitString
