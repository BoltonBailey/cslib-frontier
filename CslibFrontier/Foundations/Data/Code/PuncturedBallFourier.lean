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
import CslibFrontier.Foundations.Data.Code.BallVolume
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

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
  calc ∑ y, charSum B y ^ 2
      = ∑ x ∈ B, ∑ x' ∈ B, ∑ y, (-1 : ℝ) ^ (y ⬝ᵥ (x + x')).val := by
        simp_rw [sq, charSum, sum_mul_sum, ← ZMod.neg_one_pow_val_add, ← dotProduct_add]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
    _ = 2 ^ Fintype.card ι * #B := by
        simp_rw [sum_neg_one_pow_val_dotProduct,
          show ∀ x x' : ι → ZMod 2, x + x' = 0 ↔ x = x' from fun x x' => by
            rw [add_eq_zero_iff_eq_neg,
              show -x' = x' from funext fun i => ZMod.neg_eq_self_mod_two _]]
        simp [mul_comm]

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
  have e1 := ((hasDerivAt_id' ρ).div_const 2).mul (hasDerivAt_log h0.ne')
  have e2 := (((hasDerivAt_id' ρ).const_sub 1).const_mul 2).mul
    (((hasDerivAt_id' ρ).const_sub 1).log (by linarith))
  have e3 := ((((hasDerivAt_id' ρ).const_mul 3).div_const 2).const_sub 1).mul
    ((((hasDerivAt_id' ρ).const_mul 3).const_sub 2).log (by linarith))
  convert ((e1.neg.sub e2).sub_const (log 2)).add e3 using 1
  · ext x
    simp [ksGamma]
  · have : 2 - ρ * 3 ≠ 0 := by linarith
    have : 1 - ρ ≠ 0 := by linarith
    field_simp
    ring

/-- `(1 - ρ) ^ 4 < ρ (2 - 3 ρ) ^ 3` on `(3 / 20, 1 / 2)`: the difference is
`(2 ρ - 1) (14 ρ ^ 3 - 22 ρ ^ 2 + 10 ρ - 1)` and the cubic is positive there. -/
private theorem pow_four_lt {ρ : ℝ} (h0 : 3 / 20 < ρ) (h1 : ρ < 1 / 2) :
    (1 - ρ) ^ 4 < ρ * (2 - 3 * ρ) ^ 3 := by
  set t := 1 / 2 - ρ
  have ht : 0 < t := sub_pos.2 h1
  have hs : 0 < ρ - 3 / 20 := sub_pos.2 h0
  have hpos : 0 < 2 * t * ((ρ - 3 / 20) * (56000 * t ^ 2 + 23600 * t + 2260) + 209) := by positivity
  linarith [show 4000 * (ρ * (2 - 3 * ρ) ^ 3 - (1 - ρ) ^ 4) =
      2 * t * ((ρ - 3 / 20) * (56000 * t ^ 2 + 23600 * t + 2260) + 209) by simp only [t]; ring]

/-- `γ` is strictly decreasing on `[3 / 20, 1 / 2]`, because
`γ'(ρ) = log ((1 - ρ) ^ 4 / (ρ (2 - 3 ρ) ^ 3)) / 2` is negative there. -/
theorem strictAntiOn_ksGamma : StrictAntiOn ksGamma (Icc (3 / 20) (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx => ?_) fun x hx => ?_
  · unfold ksGamma
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := linarith [hx.1, hx.2]))
  · rw [interior_Icc] at hx
    have h0 : 0 < x := by linarith [hx.1]
    have hp1 : 0 < 1 - x := by linarith [hx.2]
    have hp2 : 0 < 2 - 3 * x := by linarith [hx.2]
    rw [(hasDerivAt_ksGamma h0 hx.2).deriv]
    real_log [pow_four_lt hx.1 hx.2]

/-- For `0 < ρ ≤ 3 / 20`, `ρ / 20 ≤ γ(ρ)`. -/
private theorem div_le_ksGamma_of_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 3 / 20) :
    ρ / 20 ≤ ksGamma ρ := by
  have ha : 0 < 1 - 3 * ρ / 2 := by linarith
  have hsplit : log (2 - 3 * ρ) = log 2 + log (1 - 3 * ρ / 2) := by
    rw [show 2 - 3 * ρ = 2 * (1 - 3 * ρ / 2) by ring, log_mul two_ne_zero ha.ne']
  have l3 : 3 * log 2 - 1 / 5 ≤ -log ρ := by
    real_log [h1, one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 6 by norm_num)]
  rw [ksGamma, hsplit]
  nlinarith [log_le_sub_one_of_pos (show 0 < 1 - ρ by linarith),
    one_sub_inv_le_log_of_pos ha, mul_inv_cancel₀ ha.ne', l3]

/-- **Positivity of the exponent** [Saglam2027, Appendix A]: for every `ε > 0` there is `c > 0` with
`c ρ ≤ γ(ρ)` for `0 < ρ ≤ 1 / 2 - ε`. -/
theorem exists_mul_le_ksGamma {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ ρ, 0 < ρ → ρ ≤ 1 / 2 - ε → c * ρ ≤ ksGamma ρ := by
  set ρ₀ := max (1 / 2 - ε) (3 / 20)
  have hρ₀m : ρ₀ ∈ Icc (3 / 20 : ℝ) (1 / 2) :=
    ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
  have hpos : 0 < ksGamma ρ₀ := by
    simpa only [ksGamma_half] using
      strictAntiOn_ksGamma hρ₀m ⟨by norm_num, le_rfl⟩ (max_lt (by linarith) (by norm_num))
  refine ⟨min (1 / 20) (2 * ksGamma ρ₀), lt_min (by norm_num) (by positivity), fun ρ h0 h1 => ?_⟩
  rcases le_total ρ (3 / 20) with hs | hl
  · nlinarith [min_le_left (1 / 20) (2 * ksGamma ρ₀), div_le_ksGamma_of_le h0 hs]
  · nlinarith [min_le_right (1 / 20) (2 * ksGamma ρ₀),
      strictAntiOn_ksGamma.antitoneOn ⟨hl, by linarith⟩ hρ₀m (h1.trans (le_max_left _ _))]

/-- The argument of the logarithm in the tail integrand lies in `(0, 1 - 2 ρ]` for
`0 ≤ z ≤ 1 / 2`. -/
private theorem ksTailIntegrand_arg {ρ z : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2) :
    0 < (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)) ∧
      (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)) ≤ 1 - 2 * ρ := by
  have hd : 0 < 2 * (1 - z) := by linarith
  refine ⟨div_pos (add_pos_of_pos_of_nonneg (by linarith) (sqrt_nonneg _)) hd,
    (div_le_iff₀ hd).2 ?_⟩
  linarith [show √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) ≤ (1 - 2 * ρ) * (1 - 2 * z) from
    (sqrt_le_left (by nlinarith)).2 <| by
      nlinarith [mul_nonneg (mul_nonneg hz0 (show 0 ≤ 1 - z by linarith))
        (mul_nonneg hρ0 (show 0 ≤ 1 - ρ by linarith))]]

/-- **The tail exponent bound** [Saglam2027, Appendix A]: the integrand is at most
`log (1 - 2 ρ) ≤ -2 ρ`, so `T(ρ, y) ≤ h(ρ) - 2 ρ y` for `0 ≤ y ≤ 1 / 2`. -/
theorem ksTailExponent_le {ρ y : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    ksTailExponent ρ y ≤ binEntropy ρ - 2 * ρ * y := by
  have hcont : ContinuousOn (ksTailIntegrand ρ) (Icc 0 y) :=
    ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by
      linarith [hz.2]) fun z hz => (ksTailIntegrand_arg hρ0 hρ hz.1 (hz.2.trans hy)).1.ne'
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hy0
    ((hcont.mono (by rw [uIcc_of_le hy0])).intervalIntegrable)
    (intervalIntegrable_const (c := -2 * ρ))
    fun z hz => by
      obtain ⟨hpos, hle⟩ := ksTailIntegrand_arg hρ0 hρ hz.1 (hz.2.trans hy)
      rw [ksTailIntegrand]
      linarith [log_le_log hpos hle, log_le_sub_one_of_pos (show 0 < 1 - 2 * ρ by linarith)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  rw [ksTailExponent]
  linarith

/-- `ε ^ 2 ≤ 1 / 2 - √(ρ (1 - ρ))` for `0 ≤ ρ ≤ 1 / 2 - ε`. -/
theorem sq_le_half_sub_sqrt {ε ρ : ℝ} (hε : 0 ≤ ε) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 - ε) :
    ε ^ 2 ≤ 1 / 2 - √(ρ * (1 - ρ)) := by
  rw [le_sub_comm, sqrt_le_left (by nlinarith)]
  nlinarith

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
    ext y
    simp only [charSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← neg_one_pow_dotProduct_bitEquiv, div_eq_inv_mul, mul_sum]
  rw [heq]
  exact BitString.sum_mem_lowDegree B fun x hx =>
    Submodule.smul_mem _ _ (BitString.lowDegree_mono (hB x hx) (BitString.chi_mem_lowDegree _))

/-- Pullback of uniform expectations from `Fin n → ZMod 2` to `Fin n → Bool` via `bitEquiv`. -/
private theorem expect_bool_eq_sum_div (g : (Fin n → ZMod 2) → ℝ) :
    (Finset.univ.expect fun y : Fin n → Bool => g (fun i => BitString.bitEquiv.symm (y i))) =
      (∑ y : Fin n → ZMod 2, g y) / 2 ^ n := by
  rw [Fintype.expect_eq_sum_div_card,
    Fintype.sum_equiv (Equiv.piCongrRight fun _ => BitString.bitEquiv.symm.toEquiv)
      (fun y => g (fun i => BitString.bitEquiv.symm (y i))) g fun _ => rfl]
  simp

/-- Facts about the punctured ball used by both estimates: positivity of `|B|`, Fourier degree
at most `w` of its Boolean-cube pullback `f`, Parseval `𝔼 f ^ 2 = 1 / V`, and
`√(exp (n h(w / n)) / V) ≤ √(n + 1)`. -/
private theorem puncturedBall_facts (hw0 : 0 < w) (hwn : w ≤ n) :
    let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
    let f : (Fin n → Bool) → ℝ := fun y => charSum B (fun i => BitString.bitEquiv.symm (y i)) / #B
    (0 : ℝ) < #B ∧
    f ∈ BitString.lowDegree ℝ (Fin n) w ∧
    (Finset.univ.expect fun y => f y ^ 2) = (#B : ℝ)⁻¹ ∧
    √((#B : ℝ)⁻¹) * √(exp (n * binEntropy (w / n))) ≤ √(n + 1) := by
  intro B f
  have hchoose : (n.choose w : ℝ) ≤ #B := by
    simp only [B, card_filter_ne_zero_hammingNorm_lt, Nat.cast_sum]
    exact single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
      (mem_Ico.2 ⟨hw0, by omega⟩)
  have hch0 : (0 : ℝ) < n.choose w := Nat.cast_pos.2 (Nat.choose_pos hwn)
  have hpos : (0 : ℝ) < #B := hch0.trans_le hchoose
  refine ⟨hpos,
    charSum_div_card_comp_mem_lowDegree fun x hx => Nat.lt_succ_iff.1 (mem_filter.1 hx).2.2, ?_,
    by real_log [hchoose, exp_mul_binEntropy_le_succ_mul_choose hwn]⟩
  rw [expect_bool_eq_sum_div (fun y => (charSum B y / #B) ^ 2)]
  simp_rw [div_pow, ← sum_div, sum_charSum_sq B, Fintype.card_fin]
  field_simp

/-- `log n ≤ log₂ n` for `n ≥ 1`. -/
private theorem log_le_logb_two {x : ℝ} (hx : 1 ≤ x) : log x ≤ logb 2 x :=
  (le_div_iff₀ (log_pos one_lt_two)).2 <|
    mul_le_of_le_one_right (log_nonneg hx) (log_two_lt_d9.le.trans (by norm_num))

/-- **The moment estimate of Lemma 3.1** [Saglam2027, Appendix A]: if `0 < w`, `2 w < n`,
`γ(ρ) ≥ c ρ` at `ρ = w / n`, and `w ≥ K log₂ n` with `c K ≥ 4`, then
`𝔼|μ̂| ^ 3 ≤ 2 / (V n ^ 3)`. -/
theorem moment_le_puncturedBall (hw0 : 0 < w) (hwn : 2 * w < n) {c K : ℝ} (hc0 : 0 < c)
    (hc : c * (w / n) ≤ ksGamma (w / n)) (hcK : 4 ≤ c * K) (hK : K * logb 2 n ≤ w) :
    let B : Finset (Fin n → ZMod 2) := {x | x ≠ 0 ∧ hammingNorm x < w + 1}
    (∑ y, |charSum B y / #B| ^ 3) / 2 ^ n ≤ 2 / (#B * n ^ 3) := by
  intro B
  obtain ⟨hV, hdegf, hparf, hsq⟩ := puncturedBall_facts (n := n) hw0 (by omega)
  have hKS := BitString.expect_abs_pow_three_le_of_lowDegree (ι := Fin n) (by simpa using hwn.le)
    hdegf
  rw [hparf, expect_bool_eq_sum_div (fun y => |charSum B y / #B| ^ 3), Fintype.card_fin] at hKS
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hγ : 4 * log n ≤ n * ksGamma (w / n) := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at hc
    nlinarith [log_le_logb_two hn, log_nonneg hn, hc, hcK, hK]
  exact hKS.trans (by real_log [hsq, hγ, (by nlinarith : (n : ℝ) + 1 ≤ (2 * n) ^ 2)])

/-- The tail bound of Lemma 3.1 in nats: for `1 < n` and `0 < w`, with `u = log₂ n / w`,
`2 ^ (-n + 2 n u log₂ (e w / log₂ n)) = exp (n (2 u log (e / u) - log 2))`. -/
theorem two_rpow_tail_eq {n w : ℝ} (hn : 1 < n) (hw : 0 < w) :
    (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) =
      exp (n * (2 * (logb 2 n / w) * log (exp 1 / (logb 2 n / w)) - log 2)) := by
  have hl : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  have hlg : 0 < logb 2 n := logb_pos one_lt_two hn
  rw [show exp 1 * w / logb 2 n = exp 1 / (logb 2 n / w) by field_simp, rpow_def_of_pos two_pos]
  congr 1
  generalize logb 2 n / w = u
  rw [logb]
  field_simp
  ring

/-- The threshold of the tail bound is at most `1 / n`: with `T(ρ, y) ≤ h(ρ) - 2 ρ y`,
`√(1 / V) exp (n (T(ρ, y) - h(ρ) / 2)) ≤ √(1 / V) √(exp (n h(ρ))) exp (-2 w y)`, and
`w y ≥ log n`. -/
private theorem threshold_le {n w y V : ℝ} (hV : 0 < V) (hn : 2 ≤ n) (hρ0 : 0 ≤ w / n)
    (hρ : w / n < 1 / 2) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hwy : log n ≤ w * y)
    (hsq : √V⁻¹ * √(exp (n * binEntropy (w / n))) ≤ √(n + 1)) :
    √V⁻¹ * exp (n * (ksTailExponent (w / n) y - binEntropy (w / n) / 2)) ≤ 1 / n := by
  real_log [ksTailExponent_le hρ0 hρ hy0 hy, hwy, hsq, (by nlinarith : n + 1 ≤ n ^ 2)]

/-- The tail probability of Lemma 3.1: with `u = log₂ n / w ≤ 1` and `u ≤ y ≤ 2 u < 1`,
`exp (n (h(y) - log 2)) ≤ 2 ^ (-n + 2 n u log₂ (e w / log₂ n))`, since
`h(y) ≤ y log (e / y) ≤ 2 u log (e / u)`. -/
private theorem exp_binEntropy_le_rpow {n w y : ℝ} (hw : 0 < w) (hlg : 0 < logb 2 n)
    (hy1 : logb 2 n / w ≤ y) (hy2 : y ≤ 2 * (logb 2 n / w))
    (hy : y < 1) (hn : 0 ≤ n) :
    exp (n * (binEntropy y - log 2)) ≤
      (2 : ℝ) ^ (-n + 2 * n * (logb 2 n / w) * logb 2 (exp 1 * w / logb 2 n)) := by
  set u := logb 2 n / w
  have hu0 : 0 < u := div_pos hlg hw
  have hy0 : 0 < y := hu0.trans_le hy1
  have hent : binEntropy y ≤ 2 * u * log (exp 1 / u) :=
    (binEntropy_le_mul_log_exp_one_div hy0 hy).trans <|
      (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by gcongr)) hy0.le).trans
        (mul_le_mul_of_nonneg_right hy2 <| log_nonneg <| (le_div_iff₀ hu0).2 <| by
          linarith [add_one_le_exp (1 : ℝ)])
  rw [two_rpow_tail_eq ((log_pos_iff hn).1 <| by
    rwa [logb, div_pos_iff_of_pos_right (log_pos one_lt_two)] at hlg) hw]
  exact exp_le_exp.2 (by gcongr)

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
  have hwpos : (0 : ℝ) < w := by exact_mod_cast hw0
  have hnpos : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 / ε ^ 2).trans_le hnε
  have hwn : 2 * w < n := by exact_mod_cast (by nlinarith : (2 * w : ℝ) < n)
  obtain ⟨hV, hdegf, hparf, hsq⟩ := puncturedBall_facts (n := n) hw0 (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlg : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two hnpos).2 (by simpa using hn2)
  have huK : logb 2 n / w ≤ ε ^ 2 / 2 :=
    (div_le_div_iff₀ hwpos two_pos).2 (by nlinarith [(div_le_iff₀ (sq_pos_of_pos hε)).1 hK])
  have hε1 : ε ^ 2 < 1 / 4 := by nlinarith
  set y : ℝ := (⌈n * (logb 2 n / w)⌉₊ : ℝ) / n
  have hky1 : logb 2 n / w ≤ y :=
    (le_div_iff₀ hnpos).2 (by simpa [mul_comm] using Nat.le_ceil (n * (logb 2 n / w)))
  have hky2 : y ≤ 2 * (logb 2 n / w) := (div_le_iff₀ hnpos).2 <| by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ n * (logb 2 n / w)),
      (one_le_div hwpos).2 (by nlinarith : (w : ℝ) ≤ n * logb 2 n),
      show n * (logb 2 n / w) = n * logb 2 n / w by ring]
  have hρε : (w : ℝ) / n ≤ 1 / 2 - ε := (div_le_iff₀ hnpos).2 hρ
  have hKS := BitString.dens_gt_le_exp_binEntropy_sub_log_two (ι := Fin n) (y := y)
    (by simpa using hwn.le) hdegf (by positivity)
    (by simpa only [Fintype.card_fin] using
      (by linarith : y ≤ ε ^ 2).trans (sq_le_half_sub_sqrt hε.le (by positivity) hρε))
  rw [lpNorm_two, hparf, Fintype.card_fin] at hKS
  have hthr := threshold_le hV hn2 (by positivity) (by linarith) (by positivity) (by linarith)
    ((log_le_logb_two (by linarith)).trans ((div_le_iff₀' hwpos).1 hky1)) hsq
  refine le_trans (le_trans ?_ hKS) (exp_binEntropy_le_rpow hwpos (by linarith)
    hky1 hky2 (by linarith) hnpos.le)
  rw [Finset.dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  refine card_le_card_of_injOn (fun z i => BitString.bitEquiv (z i)) (fun z hz => ?_)
    fun _ _ _ _ h => funext fun i => BitString.bitEquiv.injective (congr_fun h i)
  simpa [B] using hthr.trans_lt (mem_filter.1 hz).2

/-- **Lemma 3.1 of [Saglam2027]** (unconditional): for every `ε > 0` there are `K` and `N` such
that for all `n ≥ N` and `K log₂ n ≤ w ≤ (1 / 2 - ε) n`, the punctured Hamming ball
`B = {x ∈ 𝔽₂ⁿ | 0 < |x| ≤ w}` satisfies `PuncturedBallFourierBounds n w 2`. -/
theorem exists_puncturedBallFourierBounds {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 2 - ε) * n →
      PuncturedBallFourierBounds n w 2 := by
  obtain ⟨c, hc, hγ⟩ := exists_mul_le_ksGamma hε
  refine ⟨max (4 / c) (2 / ε ^ 2), max 2 ⌈2 / ε ^ 2⌉₊, fun n hn w hKw hρ => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hnε : 2 / ε ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hlg : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two (by linarith)).2 (by simpa using hn2)
  have hw0 : 0 < w := by
    exact_mod_cast (by nlinarith [le_max_right (4 / c) (2 / ε ^ 2),
      show 0 < 2 / ε ^ 2 by positivity] : (0 : ℝ) < w)
  have hwn : 2 * w < n := by exact_mod_cast (by nlinarith : (2 * w : ℝ) < n)
  exact ⟨moment_le_puncturedBall hw0 hwn hc
      (hγ _ (div_pos (mod_cast hw0) (by linarith)) ((div_le_iff₀ (by linarith)).2 hρ))
      ((div_le_iff₀' hc).1 (le_max_left _ _)) hKw,
    tail_le_puncturedBall hw0 hε hρ (le_max_right _ _) hnε hKw⟩

end Lemma31

/-! ### Checked nonvacuous instances -/

/-- Nonvacuous client of unconditional Lemma 3.1 at `ε = 1 / 4`. -/
private example :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ w : ℕ, K * logb 2 n ≤ w → (w : ℝ) ≤ (1 / 4 : ℝ) * n →
      PuncturedBallFourierBounds n w 2 := by
  simpa only [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num] using
    exists_puncturedBallFourierBounds (by norm_num : (0 : ℝ) < 1 / 4)

end Cslib.Code
