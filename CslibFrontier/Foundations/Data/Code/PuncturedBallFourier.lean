/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky
public import CslibFrontier.Foundations.Data.Code.OddCircuitFourier
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier estimates for the punctured Hamming ball

Let `B = {x ∈ 𝔽₂ⁿ | 0 < |x| ≤ w}` have `V` elements and let `μ̂(y) = charSum B y / V` be the
normalized Fourier transform of its indicator. Lemma 3.1 of [Saglam2027] bounds the third moment
`𝔼_y |μ̂(y)| ^ 3 = O(1 / (V n ^ 3))` and the tail
`Pr_y[|μ̂(y)| > 1 / n] ≤ 2 ^ (-n + 2 n (log₂ n / w) log₂ (e w / log₂ n))` for
`log n ≪ w ≤ (1 / 2 - ε) n`. `Cslib.Code.PuncturedBallFourierBounds n w C` states the two bounds
for one `n` and `w` with moment constant `C`; it is the input of the asymptotic code
construction in `CslibFrontier.Foundations.Data.Code.OddCircuitAsymptotic`.

This module proves Lemma 3.1 unconditionally (`Cslib.Code.exists_puncturedBallFourierBounds`,
with explicit moment constant `C = 2`), following [Saglam2027, Appendix A] by applying the
Kirshner–Samorodnitsky third-moment and upper-tail bounds proved in
`CslibFrontier.Foundations.BooleanAnalysis.KirshnerSamorodnitsky`
(`BitString.expect_abs_pow_three_le_of_lowDegree` and
`BitString.dens_gt_le_exp_binEntropy_sub_log_two`) across the coordinate ring isomorphism
`BitString.bitEquiv : ZMod 2 ≃+* Bool`.

The Saglam Appendix A steps proved here are:
* Parseval: `𝔼 μ̂ ^ 2 = 1 / V` (`Cslib.Code.sum_charSum_sq`);
* exponent positivity: `γ(ρ) ≥ c ρ` for `0 < ρ ≤ 1 / 2 - ε` (`Cslib.Code.exists_mul_le_ksGamma`),
  via `(1 - ρ) ^ 4 < ρ (2 - 3 ρ) ^ 3` on `(3 / 20, 1 / 2)` (so `γ` strictly decreases to
  `γ(1 / 2) = 0`) and elementary logarithm bounds on `(0, 3 / 20]`;
* tail-integrand bound: `T(ρ, y) ≤ h(ρ) - 2 ρ y` (`Cslib.Code.ksTailExponent_le`);
* combination with `exp (n h(w / n)) ≤ (n + 1) V` (`Cslib.exp_mul_binEntropy_le_succ_mul_choose`)
  and `h(y) ≤ y log (e / y)` (`Cslib.binEntropy_le_mul_log_exp_one_div`).

## Main definitions

* `Cslib.Code.PuncturedBallFourierBounds`: the moment and tail bounds of Lemma 3.1 of
  [Saglam2027] for one `n` and `w`.

## Main results

* `Cslib.Code.sum_charSum_sq`: Parseval, `∑_y charSum B y ^ 2 = 2 ^ n |B|`.
* `Cslib.Code.exists_mul_le_ksGamma`: `γ(ρ) ≥ c ρ` on `(0, 1 / 2 - ε]`.
* `Cslib.Code.ksTailExponent_le`: `T(ρ, y) ≤ h(ρ) - 2 ρ y`.
* `Cslib.Code.moment_le_puncturedBall`, `Cslib.Code.tail_le_puncturedBall`: the individual moment
  and tail estimates of Lemma 3.1.
* `Cslib.Code.exists_puncturedBallFourierBounds`: unconditional Lemma 3.1 of [Saglam2027].

## References

* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Lemma 3.1 and Appendix A.
* [N. Kirshner and A. Samorodnitsky, *A moment ratio bound for polynomials and some extremal
  properties of Krawtchouk polynomials and Hamming spheres*][KirshnerSamorodnitsky2021],
  arXiv:1909.11929v1, Corollary 1.4 and Theorem 1.5.
-/

public section

namespace Cslib.Code

open Finset Matrix Real Set
open BitString (ksGamma ksTailIntegrand ksTailExponent)

section Parseval

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Parseval for `charSum`**: `∑_y charSum B y ^ 2 = 2 ^ n |B|`, so `𝔼_y μ̂(y) ^ 2 = 1 / |B|` for
`μ̂ = charSum B / |B|`. -/
theorem sum_charSum_sq (B : Finset (ι → ZMod 2)) :
    ∑ y, charSum B y ^ 2 = 2 ^ Fintype.card ι * #B := by
  have hsq (y) : charSum B y ^ 2 = ∑ x ∈ B, ∑ x' ∈ B, (-1 : ℝ) ^ (y ⬝ᵥ (x + x')).val := by
    rw [sq, charSum, sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by
      rw [dotProduct_add, ZMod.neg_one_pow_val_add]
  simp_rw [hsq]
  rw [sum_comm]
  refine (sum_congr rfl fun x hx => ?_).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])
  rw [sum_comm]
  simp_rw [sum_neg_one_pow_val_dotProduct]
  have heq (x' : ι → ZMod 2) : x + x' = 0 ↔ x = x' := by
    have hneg : -x' = x' := funext fun i => ZMod.neg_eq_self_mod_two _
    rw [← sub_eq_zero (a := x), sub_eq_add_neg, hneg]
  simp [heq, hx]

end Parseval

/-- **Lemma 3.1 of [Saglam2027]** for one `n` and `w`, with moment constant `C`. Let
`B = {x ∈ 𝔽₂ⁿ | x ≠ 0, |x| < w + 1}` and `μ̂ = charSum B / |B|`. Then
`𝔼_y |μ̂(y)| ^ 3 ≤ C / (|B| n ^ 3)` and
`Pr_y[|μ̂(y)| > 1 / n] ≤ 2 ^ (-n + 2 n (log₂ n / w) log₂ (e w / log₂ n))`, with expectations and
probabilities over uniform `y ∈ 𝔽₂ⁿ`. Saglam states the moment bound as `O(1 / (V n ^ 3))`. -/
@[expose] def PuncturedBallFourierBounds (n w : ℕ) (C : ℝ) : Prop :=
  let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
  (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ C / (#B * n ^ 3) ∧
    (#{y | 1 / (n : ℝ) < |charSum B y / #B|} : ℝ) / 2 ^ n ≤
      (2 : ℝ) ^ (-(n : ℝ) + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n))

section Exponents

/-- The exponent vanishes at the end of the range: `γ(1 / 2) = 0`. -/
theorem ksGamma_half : ksGamma (1 / 2) = 0 := by
  norm_num [ksGamma]
  simp only [one_div, log_inv]; ring

/-- The derivative `γ'(ρ) = (4 log (1 - ρ) - log ρ - 3 log (2 - 3 ρ)) / 2`. -/
private theorem hasDerivAt_ksGamma {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1 / 2) :
    HasDerivAt ksGamma ((4 * log (1 - ρ) - log ρ - 3 * log (2 - 3 * ρ)) / 2) ρ := by
  have ha : 0 < 1 - ρ := by linarith
  have hb : 0 < 2 - 3 * ρ := by linarith
  have e1 := ((hasDerivAt_id ρ).div_const 2).mul (hasDerivAt_log h0.ne')
  have e2 := (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul 2).mul
    (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).log ha.ne')
  have e3 := ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).const_mul 3 |>.div_const 2)).mul
    (((hasDerivAt_const ρ (2 : ℝ)).sub ((hasDerivAt_id ρ).const_mul 3)).log hb.ne')
  convert ((e1.neg.sub e2).sub (hasDerivAt_const ρ (log 2))).add e3 using 1
  · ext x; simp [ksGamma]
  · simp only [id, Pi.sub_apply]
    have hb' : 0 < 2 - ρ * 3 := by linarith
    field_simp
    ring

/-- `(1 - ρ) ^ 4 < ρ (2 - 3 ρ) ^ 3` on `(3 / 20, 1 / 2)`: the difference is
`(2 ρ - 1) (14 ρ ^ 3 - 22 ρ ^ 2 + 10 ρ - 1)` and the cubic is positive there. -/
private theorem pow_four_lt {ρ : ℝ} (h0 : 3 / 20 < ρ) (h1 : ρ < 1 / 2) :
    (1 - ρ) ^ 4 < ρ * (2 - 3 * ρ) ^ 3 := by
  set t := 1 / 2 - ρ
  have ht0 : 0 < t := sub_pos.2 h1
  have hs0 : 0 < ρ - 3 / 20 := sub_pos.2 h0
  have hpos : 0 < 2 * t * ((ρ - 3 / 20) * (56000 * t ^ 2 + 23600 * t + 2260) + 209) := by positivity
  have hdiff : 4000 * (ρ * (2 - 3 * ρ) ^ 3 - (1 - ρ) ^ 4) =
      2 * t * ((ρ - 3 / 20) * (56000 * t ^ 2 + 23600 * t + 2260) + 209) := by simp only [t]; ring
  linarith only [hpos, hdiff]

/-- `γ` is strictly decreasing on `[3 / 20, 1 / 2]`, because
`γ'(ρ) = log ((1 - ρ) ^ 4 / (ρ (2 - 3 ρ) ^ 3)) / 2` is negative there. -/
theorem strictAntiOn_ksGamma : StrictAntiOn ksGamma (Icc (3 / 20) (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro x hx
    unfold ksGamma
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := linarith [hx.1, hx.2]))
  · intro x hx
    rw [interior_Icc] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have hp1 : 0 < 1 - x := by linarith [hx.2]
    have hp2 : 0 < 2 - 3 * x := by linarith [hx.2]
    have hpow := pow_four_lt hx.1 hx.2
    rw [(hasDerivAt_ksGamma h0 hx.2).deriv]
    real_log [hpow]

/-- For `0 < ρ ≤ 3 / 20`, `ρ / 20 ≤ γ(ρ)`. -/
private theorem div_le_ksGamma_of_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 3 / 20) :
    ρ / 20 ≤ ksGamma ρ := by
  have hρ1 : 0 < 1 - ρ := by linarith only [h1]
  have ha : 0 < 1 - 3 * ρ / 2 := by linarith only [h1]
  have l1 : log (1 - ρ) ≤ -ρ := by linarith only [log_le_sub_one_of_pos hρ1]
  have l2 : -(3 * ρ / 2) ≤ (1 - 3 * ρ / 2) * log (1 - 3 * ρ / 2) := by
    have e : (1 - 3 * ρ / 2) * (1 - (1 - 3 * ρ / 2)⁻¹) = -(3 * ρ / 2) := by
      rw [mul_sub, mul_inv_cancel₀ ha.ne']; ring
    exact e ▸ mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos ha) ha.le
  have hsplit : log (2 - 3 * ρ) = log 2 + log (1 - 3 * ρ / 2) := by
    rw [← log_mul two_ne_zero ha.ne']; ring_nf
  have l3 : 3 * log 2 - 1 / 5 ≤ -log ρ := by
    have h56 : -(1 / 5 : ℝ) ≤ log (5 / 6) :=
      (by norm_num : -(1 / 5 : ℝ) ≤ 1 - (5 / 6 : ℝ)⁻¹).trans
        (one_sub_inv_le_log_of_pos (by norm_num))
    real_log [h1, h56]
  have hm1 : 2 * (1 - ρ) * log (1 - ρ) ≤ 2 * (1 - ρ) * (-ρ) :=
    mul_le_mul_of_nonneg_left l1 (mul_nonneg zero_le_two hρ1.le)
  have hm3 : ρ / 2 * (3 * log 2 - 1 / 5) ≤ ρ / 2 * (-log ρ) :=
    mul_le_mul_of_nonneg_left l3 (div_nonneg h0.le zero_le_two)
  have hρ2 : ρ * ρ ≤ 3 / 20 * ρ := mul_le_mul_of_nonneg_right h1 h0.le
  rw [ksGamma, hsplit]
  linarith only [hm1, hm3, l2, hρ2, h0]

/-- **Positivity of the exponent** [Saglam2027, Appendix A]: for every `ε > 0` there is `c > 0` with
`c ρ ≤ γ(ρ)` for `0 < ρ ≤ 1 / 2 - ε`. -/
theorem exists_mul_le_ksGamma {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ ρ, 0 < ρ → ρ ≤ 1 / 2 - ε → c * ρ ≤ ksGamma ρ := by
  set ρ₀ := max (1 / 2 - ε) (3 / 20) with hρ₀
  have hρ₀m : ρ₀ ∈ Icc (3 / 20 : ℝ) (1 / 2) :=
    ⟨le_max_right _ _, max_le (sub_le_self _ hε.le) (by norm_num)⟩
  have hρ₀lt : ρ₀ < 1 / 2 := max_lt (sub_lt_self _ hε) (by norm_num)
  have hpos : 0 < ksGamma ρ₀ := by
    have := strictAntiOn_ksGamma hρ₀m ⟨by norm_num, le_rfl⟩ hρ₀lt
    rwa [ksGamma_half] at this
  refine ⟨min (1 / 20) (2 * ksGamma ρ₀), lt_min (by norm_num) (mul_pos two_pos hpos),
    fun ρ h0 h1 => ?_⟩
  rcases le_total ρ (3 / 20) with hs | hl
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left (1 / 20) (2 * ksGamma ρ₀)) h0.le,
      div_le_ksGamma_of_le h0 hs]
  · have hρhalf : ρ ≤ 1 / 2 := h1.trans (sub_le_self _ hε.le)
    linarith only [mul_le_mul_of_nonneg_right (min_le_right (1 / 20) (2 * ksGamma ρ₀)) h0.le,
      mul_le_mul_of_nonneg_left hρhalf (mul_nonneg zero_le_two hpos.le),
      strictAntiOn_ksGamma.antitoneOn ⟨hl, hρhalf⟩ hρ₀m (h1.trans (le_max_left _ _))]

/-- The argument of the logarithm in the tail integrand lies in `(0, 1 - 2 ρ]` for
`0 ≤ z ≤ 1 / 2`. -/
private theorem ksTailIntegrand_arg {ρ z : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2) :
    0 < (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)) ∧
      (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)) ≤ 1 - 2 * ρ := by
  have h1ρ : 0 < 1 - 2 * ρ := sub_pos.mpr ((lt_div_iff₀' two_pos).mp hρ)
  have h1z : 0 ≤ 1 - 2 * z := sub_nonneg.mpr ((le_div_iff₀' two_pos).mp hz)
  have hd : 0 < 2 * (1 - z) := mul_pos two_pos (sub_pos.mpr (hz.trans_lt (by norm_num)))
  constructor
  · exact div_pos (add_pos_of_pos_of_nonneg h1ρ (sqrt_nonneg _)) hd
  · rw [div_le_iff₀ hd]
    have hs : √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) ≤ (1 - 2 * ρ) * (1 - 2 * z) := by
      rw [sqrt_le_left (mul_nonneg h1ρ.le h1z)]
      have h1 := pow_le_one₀ (n := 2) h1ρ.le (sub_le_self _ (mul_nonneg zero_le_two hρ0))
      have h2 := mul_nonneg hz0 (sub_nonneg.mpr (hz.trans (half_le_self zero_le_one)))
      linarith only [mul_le_mul_of_nonneg_right h1 h2]
    linarith only [hs]

/-- **The tail exponent bound** [Saglam2027, Appendix A]: the integrand is at most
`log (1 - 2 ρ) ≤ -2 ρ`, so `T(ρ, y) ≤ h(ρ) - 2 ρ y` for `0 ≤ y ≤ 1 / 2`. -/
theorem ksTailExponent_le {ρ y : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    ksTailExponent ρ y ≤ binEntropy ρ - 2 * ρ * y := by
  have hcont : ContinuousOn (ksTailIntegrand ρ) (Icc 0 y) := by
    refine ContinuousOn.log ?_ fun z hz => (ksTailIntegrand_arg hρ0 hρ hz.1 (hz.2.trans hy)).1.ne'
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact (mul_pos two_pos (sub_pos.mpr ((hz.2.trans hy).trans_lt (by norm_num)))).ne'
  have hint : IntervalIntegrable (ksTailIntegrand ρ) MeasureTheory.volume 0 y :=
    (hcont.mono (by rw [uIcc_of_le hy0])).intervalIntegrable
  have hle : ∫ z in (0 : ℝ)..y, ksTailIntegrand ρ z ≤ ∫ _ in (0 : ℝ)..y, (-2 * ρ) := by
    refine intervalIntegral.integral_mono_on hy0 hint intervalIntegrable_const fun z hz => ?_
    obtain ⟨hpos, hle⟩ := ksTailIntegrand_arg hρ0 hρ hz.1 (hz.2.trans hy)
    calc ksTailIntegrand ρ z ≤ log (1 - 2 * ρ) := log_le_log hpos hle
      _ ≤ 1 - 2 * ρ - 1 := log_le_sub_one_of_pos (sub_pos.mpr ((lt_div_iff₀' two_pos).mp hρ))
      _ = -2 * ρ := by ring
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  rw [ksTailExponent]
  linarith only [hle]

/-- `ε ^ 2 ≤ 1 / 2 - √(ρ (1 - ρ))` for `0 ≤ ρ ≤ 1 / 2 - ε`. -/
theorem sq_le_half_sub_sqrt {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 - ε) :
    ε ^ 2 ≤ 1 / 2 - √(ρ * (1 - ρ)) := by
  have hεsq : ε ^ 2 ≤ 1 / 2 :=
    (pow_le_pow_left₀ hε ((le_sub_comm.mp hρ).trans (sub_le_self _ hρ0)) 2).trans (by norm_num)
  rw [le_sub_comm, sqrt_le_left (sub_nonneg.mpr hεsq)]
  linarith only [pow_le_pow_left₀ hε (le_sub_comm.mp hρ) 2, sq_nonneg (ε ^ 2)]

end Exponents

/-! ### `ZMod 2` ↔ `Bool` Fourier bridge and Lemma 3.1 -/

section Lemma31

variable {n w : ℕ}

/-- Reading a bit string as a `ZMod 2` vector turns `(-1) ^ (y' ⬝ᵥ x)` into the Walsh character
`BitString.chi ℝ {i | x i ≠ 0} y`. -/
private theorem neg_one_pow_dotProduct_bitEquiv (x : Fin n → ZMod 2) (y : Fin n → Bool) :
    (-1 : ℝ) ^ ((fun i => BitString.bitEquiv.symm (y i)) ⬝ᵥ x).val =
      BitString.chi ℝ (univ.filter fun i => x i ≠ 0) y := by
  rw [ForMathlib.dotProduct_zmodTwo_eq_sum_filter, ZMod.neg_one_pow_val_sum, BitString.chi]
  refine prod_congr rfl fun i _ => ?_
  cases y i <;> rfl

/-- For any `B ⊆ {x | hammingNorm x ≤ w}`, the Boolean-cube pullback of `charSum B / |B|` has
Fourier degree at most `w`. -/
private theorem charSum_div_card_comp_mem_lowDegree {B : Finset (Fin n → ZMod 2)}
    (hB : ∀ x ∈ B, hammingNorm x ≤ w) :
    (fun y : Fin n → Bool => charSum B (fun i => BitString.bitEquiv.symm (y i)) / #B) ∈
      BitString.lowDegree ℝ (Fin n) w := by
  have heq : (fun y : Fin n → Bool => charSum B (fun i => BitString.bitEquiv.symm (y i)) / #B) =
      ∑ x ∈ B, (#B : ℝ)⁻¹ • BitString.chi ℝ (univ.filter fun i => x i ≠ 0) := by
    funext y
    simp only [charSum, sum_div, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← neg_one_pow_dotProduct_bitEquiv]
    refine sum_congr rfl fun x _ => by ring
  rw [heq]
  refine BitString.sum_mem_lowDegree B fun x hx => Submodule.smul_mem _ _ ?_
  have hcard : #(univ.filter fun i => x i ≠ 0) ≤ w := hB x hx
  exact BitString.lowDegree_mono hcard (BitString.chi_mem_lowDegree _)

/-- Pullback of uniform sums from `Fin n → ZMod 2` to `Fin n → Bool` via `bitEquiv`. -/
private theorem sum_zmodTwo_eq_sum_bool (g : (Fin n → ZMod 2) → ℝ) :
    ∑ y : Fin n → ZMod 2, g y = ∑ y : Fin n → Bool, g (fun i => BitString.bitEquiv.symm (y i)) :=
  (Fintype.sum_equiv (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm.toEquiv) _ _
    fun _ => rfl).symm

/-- Facts about the punctured ball used by both estimates: positivity of `|B|`, Fourier degree
at most `w`, Parseval `𝔼 μ̂ ^ 2 = 1 / V`, and `√(exp (n h(w / n)) / V) ≤ √(n + 1)`. -/
private theorem puncturedBall_facts (hw0 : 0 < w) (hwn : w ≤ n) :
    let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
    (0 : ℝ) < #B ∧
    (∀ x ∈ B, hammingNorm x ≤ w) ∧
    (∑ y, (charSum B y / #B) ^ 2) / 2 ^ n = (#B : ℝ)⁻¹ ∧
    √((#B : ℝ)⁻¹) * √(exp (n * binEntropy (w / n))) ≤ √(n + 1) := by
  intro B
  have hchoose : (n.choose w : ℝ) ≤ #B := by
    simp only [B, card_filter_ne_zero_hammingNorm_lt, Nat.cast_sum]
    exact single_le_sum (f := fun i => (n.choose i : ℝ)) (fun i _ => by positivity)
      (mem_Ico.2 ⟨hw0, by omega⟩)
  have hpos : (0 : ℝ) < #B :=
    lt_of_lt_of_le (by exact_mod_cast Nat.choose_pos hwn) hchoose
  refine ⟨hpos, fun x hx => ?_, ?_, ?_⟩
  · have := (mem_filter.1 hx).2.2
    omega
  · simp_rw [div_pow, ← sum_div, sum_charSum_sq B, Fintype.card_fin]
    field_simp
  · rw [← sqrt_mul (inv_nonneg.2 hpos.le)]
    refine sqrt_le_sqrt ?_
    rw [inv_mul_le_iff₀ hpos]
    calc exp (n * binEntropy (w / n)) ≤ (n + 1) * n.choose w :=
          exp_mul_binEntropy_le_succ_mul_choose hwn
      _ ≤ #B * (n + 1) := by rw [mul_comm]; gcongr

/-- `log n ≤ log₂ n` for `n ≥ 1`. -/
private theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : log x ≤ logb 2 x := by
  rw [logb, le_div_iff₀ (log_pos one_lt_two)]
  exact mul_le_of_le_one_right (log_nonneg hx) (log_two_lt_d9.le.trans (by norm_num))

/-- **The moment estimate of Lemma 3.1** [Saglam2027, Appendix A]: if `0 < w`, `2 w < n`,
`γ(ρ) ≥ c ρ` at `ρ = w / n`, and `w ≥ K log₂ n` with `c K ≥ 4`, then
`𝔼|μ̂| ^ 3 ≤ 2 / (V n ^ 3)`. -/
theorem moment_le_puncturedBall (hw0 : 0 < w) (hwn : 2 * w < n) {c K : ℝ} (hc0 : 0 < c)
    (hc : c * (w / n) ≤ ksGamma (w / n)) (hcK : 4 ≤ c * K) (hK : K * logb 2 n ≤ w) :
    let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
    (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ 2 / (#B * n ^ 3) := by
  intro B
  obtain ⟨hV, hdegB, hpar, hsq⟩ := puncturedBall_facts (n := n) hw0 (by omega)
  let f : (Fin n → Bool) → ℝ := fun y => charSum B (fun i => BitString.bitEquiv.symm (y i)) / #B
  have hKS := BitString.expect_abs_pow_three_le_of_lowDegree (ι := Fin n) (by simpa using hwn.le)
    (charSum_div_card_comp_mem_lowDegree hdegB)
  have hcardB : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have hE3 : (Finset.univ.expect fun y => |f y| ^ 3) = (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n := by
    dsimp only [f]
    rw [Fintype.expect_eq_sum_div_card, hcardB,
      ← sum_zmodTwo_eq_sum_bool (fun y => |charSum B y / #B| ^ 3)]
  have hE2 : (Finset.univ.expect fun y => f y ^ 2) = (#B : ℝ)⁻¹ := by
    dsimp only [f]
    rw [Fintype.expect_eq_sum_div_card, hcardB,
      ← sum_zmodTwo_eq_sum_bool (fun y => (charSum B y / #B) ^ 2), hpar]
  rw [hE3, hE2, Fintype.card_fin] at hKS
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hr : ((#B : ℝ)⁻¹) ^ (3 / 2 : ℝ) = (#B : ℝ)⁻¹ * √((#B : ℝ)⁻¹) := by real_log
  have hγ : 4 * log n ≤ n * ksGamma (w / n) := by
    rw [← mul_div_assoc, div_le_iff₀ hnpos] at hc
    have hlog := log_le_logb_two hn
    linarith only [hlog, hc, mul_le_mul_of_nonneg_right hcK ((log_nonneg hn).trans hlog),
      mul_le_mul_of_nonneg_left hK hc0.le]
  have hexp : exp (-(n * ksGamma (w / n))) ≤ ((n : ℝ) ^ 4)⁻¹ := by real_log [hγ]
  have hsplit : exp (n * (binEntropy (w / n) / 2 - ksGamma (w / n))) =
      √(exp (n * binEntropy (w / n))) * exp (-(n * ksGamma (w / n))) := by real_log
  rw [hr, hsplit] at hKS
  have hsqn : √((n : ℝ) + 1) ≤ 2 * n := by
    rw [sqrt_le_left (mul_nonneg zero_le_two hnpos.le), sq, mul_mul_mul_comm]
    linarith only [hn, le_mul_of_one_le_right hnpos.le hn]
  calc (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n
      ≤ (#B : ℝ)⁻¹ * (√((#B : ℝ)⁻¹) * √(exp (n * binEntropy (w / n)))) *
          exp (-(n * ksGamma (w / n))) := hKS.trans_eq (by ring)
    _ ≤ (#B : ℝ)⁻¹ * (2 * n) * ((n : ℝ) ^ 4)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hsq.trans hsqn) (inv_nonneg.2 hV.le)) hexp
          (exp_pos _).le (mul_nonneg (inv_nonneg.2 hV.le) (mul_nonneg zero_le_two hnpos.le))
    _ = 2 / (#B * n ^ 3) := by field_simp

/-- The tail bound of Lemma 3.1 in nats: for `1 < n` and `0 < w`, with `u = log₂ n / w`,
`2 ^ (-n + 2 n u log₂ (e w / log₂ n)) = exp (n (2 u log (e / u) - log 2))`. -/
theorem two_rpow_tail_eq {n w : ℝ} (hn : 1 < n) (hw : 0 < w) :
    (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) =
      exp (n * (2 * (logb 2 n / w) * log (exp 1 / (logb 2 n / w)) - log 2)) := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have hlg : 0 < logb 2 n := logb_pos one_lt_two hn
  have harg : exp 1 * w / logb 2 n = exp 1 / (logb 2 n / w) := by
    field_simp [hlg.ne', hw.ne']
  rw [harg, rpow_def_of_pos two_pos]
  congr 1
  generalize logb 2 n / w = u
  rw [logb]
  field_simp
  ring

/-- The threshold of the tail bound is at most `1 / n`: with `T(ρ, y) ≤ h(ρ) - 2 ρ y`,
`√(1 / V) exp (n (T(ρ, y) - h(ρ) / 2)) ≤ √(1 / V) √(exp (n h(ρ))) exp (-2 w y)`, and
`w y ≥ log n`. -/
private theorem threshold_le {n w y V : ℝ} (hn : 2 ≤ n) (hρ0 : 0 ≤ w / n)
    (hρ : w / n < 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hwy : log n ≤ w * y)
    (hsq : √V⁻¹ * √(exp (n * binEntropy (w / n))) ≤ √(n + 1)) :
    √V⁻¹ * exp (n * (ksTailExponent (w / n) y - binEntropy (w / n) / 2)) ≤ 1 / n := by
  have hnpos : 0 < n := two_pos.trans_le hn
  have hT := ksTailExponent_le hρ0 hρ hy0 hy
  have hexp : exp (n * (ksTailExponent (w / n) y - binEntropy (w / n) / 2)) ≤
      √(exp (n * binEntropy (w / n))) * (n ^ 2)⁻¹ := by real_log [hT, hwy]
  have hsqn : √(n + 1) ≤ n := (sqrt_le_left hnpos.le).2 (by nlinarith only [hn])
  calc √V⁻¹ * exp (n * (ksTailExponent (w / n) y - binEntropy (w / n) / 2))
      ≤ √V⁻¹ * (√(exp (n * binEntropy (w / n))) * (n ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hexp (sqrt_nonneg _)
    _ = √V⁻¹ * √(exp (n * binEntropy (w / n))) * (n ^ 2)⁻¹ := by ring
    _ ≤ n * (n ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (hsq.trans hsqn) (inv_nonneg.2 (sq_nonneg n))
    _ = 1 / n := by field_simp

/-- The tail probability of Lemma 3.1: with `u = log₂ n / w ≤ 1` and `u ≤ y ≤ 2 u < 1`,
`exp (n (h(y) - log 2)) ≤ 2 ^ (-n + 2 n u log₂ (e w / log₂ n))`, since
`h(y) ≤ y log (e / y) ≤ 2 u log (e / u)`. -/
private theorem exp_binEntropy_le_rpow {n w y : ℝ} (hw : 0 < w) (hlg : 0 < logb 2 n)
    (hu1 : logb 2 n / w ≤ 1) (hy1 : logb 2 n / w ≤ y) (hy2 : y ≤ 2 * (logb 2 n / w))
    (hy : y < 1) (hn : 0 ≤ n) :
    exp (n * (binEntropy y - log 2)) ≤
      (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) := by
  set u := logb 2 n / w with hu
  have hu0 : 0 < u := div_pos hlg hw
  have hy0 : 0 < y := hu0.trans_le hy1
  have hlog0 : 0 ≤ log (exp 1 / u) := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hu0, one_mul]
    exact hu1.trans (by linarith only [add_one_le_exp (1 : ℝ)])
  have hent : binEntropy y ≤ 2 * u * log (exp 1 / u) := by
    calc binEntropy y ≤ y * log (exp 1 / y) := binEntropy_le_mul_log_exp_one_div hy0 hy
      _ ≤ y * log (exp 1 / u) :=
        mul_le_mul_of_nonneg_left (log_le_log (div_pos (exp_pos 1) hy0)
          (div_le_div_of_nonneg_left (exp_pos 1).le hu0 hy1)) hy0.le
      _ ≤ 2 * u * log (exp 1 / u) := mul_le_mul_of_nonneg_right hy2 hlog0
  have hn1 : 1 < n := (log_pos_iff hn).1 <| by
    rwa [logb, div_pos_iff_of_pos_right (log_pos one_lt_two)] at hlg
  rw [two_rpow_tail_eq hn1 hw, ← hu]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (sub_le_sub_right hent (log 2)) hn)

/-- **The tail estimate of Lemma 3.1** [Saglam2027, Appendix A]: with `k = ⌈n log₂ n / w⌉` and
`y = k / n`, if `0 < w`, `ρ = w / n ≤ 1 / 2 - ε`, `w ≥ K log₂ n` with `K ≥ 2 / ε ^ 2`, and
`n ≥ 2 / ε ^ 2`, then
`Pr[|μ̂| > 1 / n] ≤ 2 ^ (-n + 2 n (log₂ n / w) log₂ (e w / log₂ n))`. -/
theorem tail_le_puncturedBall (hw0 : 0 < w) {ε K : ℝ} (hε : 0 < ε)
    (hρ : (w : ℝ) ≤ (1 / 2 - ε) * n) (hK : 2 / ε ^ 2 ≤ K) (hnε : 2 / ε ^ 2 ≤ n)
    (hKw : K * logb 2 n ≤ w) :
    let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
    (#{y | 1 / (n : ℝ) < |charSum B y / #B|} : ℝ) / 2 ^ n ≤
      (2 : ℝ) ^ (-(n : ℝ) + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) := by
  intro B
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw0
  have hε2pos : 0 < 2 / ε ^ 2 := div_pos two_pos (sq_pos_of_pos hε)
  have hnpos : (0 : ℝ) < n := hε2pos.trans_le hnε
  have hwn' : (2 * w : ℝ) < n := by linarith only [hρ, mul_pos hε hnpos]
  have hwn : 2 * w < n := by exact_mod_cast hwn'
  obtain ⟨-, hdegB, hpar, hsq⟩ := puncturedBall_facts (n := n) hw0 (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hlg : 1 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two hnpos, rpow_one]
    exact hn2
  have hwpos : (0 : ℝ) < w := zero_lt_one.trans_le hw1
  have hlgpos : 0 < logb 2 n := zero_lt_one.trans_le hlg
  have huK : logb 2 n / w ≤ ε ^ 2 / 2 := by
    have h1 : logb 2 n / w ≤ 1 / K := by
      rw [div_le_div_iff₀ hwpos (hε2pos.trans_le hK), one_mul, mul_comm]
      exact hKw
    exact h1.trans ((one_div_le_one_div_of_le hε2pos hK).trans_eq (one_div_div _ _))
  have hnu : 1 / (n : ℝ) ≤ logb 2 n / w := by
    rw [div_le_div_iff₀ hnpos hwpos, one_mul]
    linarith only [hwn', hw1, mul_le_mul_of_nonneg_right hlg hnpos.le]
  have hε1 : ε ^ 2 < 1 / 4 :=
    (pow_lt_pow_left₀ (sub_pos.mp (pos_of_mul_pos_left (hwpos.trans_le hρ) hnpos.le)) hε.le
      two_ne_zero).trans_eq (by norm_num)
  set y : ℝ := (⌈n * (logb 2 n / w)⌉₊ : ℝ) / n
  have hky1 : logb 2 n / w ≤ y := by
    rw [le_div_iff₀ hnpos, mul_comm]
    exact Nat.le_ceil _
  have hky2 : y ≤ 2 * (logb 2 n / w) := by
    rw [div_le_iff₀ hnpos]
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hnpos.le (div_pos hlgpos hwpos).le)
    rw [div_le_iff₀ hnpos] at hnu
    linarith only [hceil, hnu]
  have hy0 : 0 < y := (div_pos hlgpos hwpos).trans_le hky1
  have hyε : y ≤ ε ^ 2 :=
    hky2.trans
      ((mul_le_mul_of_nonneg_left huK zero_le_two).trans_eq (mul_div_cancel₀ _ two_ne_zero))
  have hρε : (w : ℝ) / n ≤ 1 / 2 - ε := by
    rw [div_le_iff₀ hnpos]
    exact hρ
  let f : (Fin n → Bool) → ℝ := fun z => charSum B (fun i => BitString.bitEquiv.symm (z i)) / #B
  have hKS := BitString.dens_gt_le_exp_binEntropy_sub_log_two (ι := Fin n) (by simpa using hwn.le)
    (charSum_div_card_comp_mem_lowDegree hdegB) hy0.le
    (by
      simpa only [Fintype.card_fin] using
        hyε.trans (sq_le_half_sub_sqrt hε.le (by positivity) hρε))
  have hcardB : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  have hnormf : lpNorm 2 f = √((#B : ℝ)⁻¹) := by
    dsimp only [f]
    rw [lpNorm_two, Fintype.expect_eq_sum_div_card, hcardB,
      ← sum_zmodTwo_eq_sum_bool (fun y => (charSum B y / #B) ^ 2), hpar]
  rw [hnormf, Fintype.card_fin] at hKS
  have hwy : log n ≤ w * y :=
    (log_le_logb_two (one_le_two.trans hn2)).trans ((mul_div_cancel₀ _ hwpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hky1 hwpos.le))
  have hthr := threshold_le hn2 (by positivity) (hρε.trans_lt (sub_lt_self _ hε)) hy0.le
    (hyε.trans (hε1.le.trans (by norm_num))) hwy hsq
  refine le_trans (le_trans ?_ hKS) (exp_binEntropy_le_rpow hwpos hlgpos
    (huK.trans ((div_le_iff₀ two_pos).mpr (hε1.le.trans (by norm_num)))) hky1 hky2
    (hyε.trans_lt (hε1.trans (by norm_num))) hnpos.le)
  have hcard_eq : #{z : Fin n → ZMod 2 | 1 / (n : ℝ) < |charSum B z / #B|} =
      #{z : Fin n → Bool | 1 / (n : ℝ) < |f z|} :=
    card_equiv (Equiv.piCongrRight fun _ => BitString.bitEquiv.toEquiv) fun z => by simp [f]
  rw [hcard_eq, show ((#{z : Fin n → Bool | 1 / (n : ℝ) < |f z|} : ℝ) / 2 ^ n) =
      (dens ({z : Fin n → Bool | 1 / (n : ℝ) < |f z|} : Finset _) : ℝ) by
        rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, hcardB]]
  exact_mod_cast dens_le_dens fun z hz => by
    simp only [mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hthr.trans_lt hz

/-- **Lemma 3.1 of [Saglam2027]** (unconditional): for every `ε > 0` there are `K` and `N` such
that for all `n ≥ N` and `K log₂ n ≤ w ≤ (1 / 2 - ε) n`, the punctured Hamming ball
`B = {x ∈ 𝔽₂ⁿ | 0 < |x| ≤ w}` satisfies `PuncturedBallFourierBounds n w 2`. -/
theorem exists_puncturedBallFourierBounds {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 2 - ε) * n →
      PuncturedBallFourierBounds n w 2 := by
  obtain ⟨c, hc, hγ⟩ := exists_mul_le_ksGamma hε
  refine ⟨max (4 / c) (2 / ε ^ 2), max 2 ⌈2 / ε ^ 2⌉₊, fun n hn w hKw hρ => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_left hn
  have hnε : 2 / ε ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlg : 1 ≤ logb 2 n := by
    rw [le_logb_iff_rpow_le one_lt_two hnpos, rpow_one]; exact_mod_cast hn2
  have hK4 : 4 / c ≤ max (4 / c) (2 / ε ^ 2) := le_max_left _ _
  have hKε : 2 / ε ^ 2 ≤ max (4 / c) (2 / ε ^ 2) := le_max_right _ _
  have hw0 : 0 < w := by
    have hKpos := (div_pos two_pos (sq_pos_of_pos hε)).trans_le hKε
    exact_mod_cast (mul_pos hKpos (zero_lt_one.trans_le hlg)).trans_le hKw
  have hwn : 2 * w < n := by
    exact_mod_cast (by linarith only [hρ, mul_pos hε hnpos] : (2 * w : ℝ) < n)
  exact ⟨moment_le_puncturedBall hw0 hwn hc
      (hγ _ (div_pos (mod_cast hw0) hnpos) ((div_le_iff₀ hnpos).2 hρ))
      (((div_le_iff₀ hc).1 hK4).trans_eq (mul_comm _ _)) hKw,
    tail_le_puncturedBall hw0 hε hρ hKε hnε hKw⟩

end Lemma31

/-! ### Checked nonvacuous instances -/

/-- Nonvacuous client of unconditional Lemma 3.1 at `ε = 1 / 4`. -/
private example :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 4 : ℝ) * n →
      PuncturedBallFourierBounds n w 2 := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
    exists_puncturedBallFourierBounds (by norm_num : (0 : ℝ) < 1 / 4)

end Cslib.Code
