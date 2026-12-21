/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedFourier
public import CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import Mathlib.Tactic.LinearCombination

/-!
# `p`-Biased Oleszkiewicz `(2, 4)` Hypercontractivity

For `0 < p < 1`, the `p`-biased Bonami–Beckner noise operator is
`T_ρ^{(p)} f = ∑_S ρ ^ |S| f̂_p(S) φ_S` (`BitString.biasedNoiseOp`), and the Oleszkiewicz `(2, 4)`
squared threshold is `ρ₄(p)² = √(p (1 - p)) / (1 + √(p (1 - p)))`
(`BitString.oleszkiewiczRho4Sq`) [O'Donnell, Chapter 10][ODonnell2014].

Unlike the uniform case `p = 1/2`, the biased basis function `φ_p` has nonzero third moment
`𝔼_p[φ_p³] = (2p - 1) / √(p (1 - p))`, blocking arguments that assume symmetry. Here the one-bit
quartic defect satisfies an exact sum-of-squares identity in `t = √(p (1 - p))`:
`(1 - 3ρ²)[(a² + b²)² - 𝔼_p[(a + ρ b φ_p)⁴]] = 2((1 - 3ρ²)ab - ρ³((2p - 1)/t)b²)² +`
`(1 - ρ²)(t - (1 + t)ρ²)(t + (1 - t)ρ²) / t² · b⁴`.
This proves both one-bit `(2, 4)` hypercontractivity for every signed `ρ² ≤ ρ₄(p)²`
(`BitString.biasedTwoPoint_pow_four_le`) and its exact sharpness for every `ρ² > ρ₄(p)²`
(`BitString.biasedTwoPoint_pow_four_sharp`).

Coordinate induction on `Fin n` with weighted Cauchy–Schwarz tensorizes the inequality
unconditionally to every finite cube (`BitString.bernoulliAverage_biasedNoiseOp_pow_four_le`),
yielding the `p`-biased Bonami `(2, 4)` lemma (`BitString.bernoulliAverage_pow_four_le_of_degree_le`
and `BitString.bernoulliAverage_pow_four_le_of_mem_lowDegree`) and `p`-biased low-degree
anticoncentration (`BitString.sq_one_sub_sq_div_le_bernoulliAverage_lt_abs_sub`). At `p = 1/4`
and `ρ = 1/√3`, `1 - φ_{1/4}` violates `(2, 4)` with `112/27 > 4`
(`BitString.biasedTwoPoint_pow_four_quarter_witness`), while an exact sum-of-squares certificate
bounds the one-bit ratio by `10577 / 10000` (`BitString.biasedTwoPoint_pow_four_quarter_le_sos`).

## Main definitions

* `Cslib.BitString.oleszkiewiczRho4Sq`: the squared `(2, 4)` threshold `ρ₄(p)²` (reusing
  `Cslib.BitString.biasedNoiseOp` from `BiasedGlobalHypercontractivity`).

## Main results

* `Cslib.BitString.biasedTwoPoint_pow_four_le`, `Cslib.BitString.biasedTwoPoint_pow_four_sharp`,
  `Cslib.BitString.biasedTwoPoint_pow_four_le_iff`: one-bit `p`-biased `(2, 4)` hypercontractivity
  and its exact sharpness for every `0 < p < 1`.
* `Cslib.BitString.bernoulliAverage_biasedNoiseOp_pow_four_le`: unconditional `p`-biased `(2, 4)`
  hypercontractivity on every finite cube.
* `Cslib.BitString.mem_lowDegree_iff_biasedFourierCoeff_eq_zero`: `lowDegree ℝ ι k` coincides with
  vanishing of `p`-biased Fourier coefficients above degree `k`.
* `Cslib.BitString.bernoulliAverage_pow_four_le_of_degree_le`,
  `Cslib.BitString.bernoulliAverage_pow_four_le_of_mem_lowDegree`: the `p`-biased Bonami `(2, 4)`
  lemma.
* `Cslib.BitString.sq_one_sub_sq_div_le_bernoulliAverage_lt_abs_sub`: `p`-biased Paley–Zygmund
  anticoncentration for low-degree functions.
* `Cslib.BitString.biasedTwoPoint_pow_four_quarter_witness`,
  `Cslib.BitString.biasedTwoPoint_pow_four_quarter_le_sos`: exact failure witness and SOS ratio
  certificate at `p = 1/4, ρ = 1/√3`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

/-! ### Definitions and basic properties -/

/-- Oleszkiewicz `(2, 4)` squared threshold `ρ₄(p)² = √(p (1 - p)) / (1 + √(p (1 - p)))`
[ODonnell2014, Chapter 10]. -/
@[expose] noncomputable def oleszkiewiczRho4Sq (p : ℝ) : ℝ :=
  √(p * (1 - p)) / (1 + √(p * (1 - p)))

/-- `oleszkiewiczRho4Sq p` is strictly positive for `0 < p < 1`. -/
theorem oleszkiewiczRho4Sq_pos {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < oleszkiewiczRho4Sq p := by
  have ht : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  exact div_pos ht (by linarith)

/-- `oleszkiewiczRho4Sq p` is symmetric under `p ↦ 1 - p`. -/
theorem oleszkiewiczRho4Sq_one_sub (p : ℝ) :
    oleszkiewiczRho4Sq (1 - p) = oleszkiewiczRho4Sq p := by
  simp only [oleszkiewiczRho4Sq, sub_sub_cancel, mul_comm (1 - p) p]

/-- At `p = 1/2`, the Oleszkiewicz squared threshold reduces to `1/3`. -/
theorem oleszkiewiczRho4Sq_one_half : oleszkiewiczRho4Sq (1 / 2) = 1 / 3 := by
  rw [oleszkiewiczRho4Sq, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Basic positivity, square, and upper bound for `√(p (1 - p))` on `0 < p < 1`. -/
private theorem sqrt_mul_one_sub_bounds {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 < √(p * (1 - p)) ∧ √(p * (1 - p)) ^ 2 = p * (1 - p) ∧ √(p * (1 - p)) ≤ 1 / 2 := by
  have ht : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  have ht2 : √(p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  exact ⟨ht, ht2, by nlinarith [sq_nonneg (1 - 2 * p), ht, ht2]⟩

/-- For `0 < p < 1`, the Oleszkiewicz squared threshold is at most `1/3`. -/
theorem oleszkiewiczRho4Sq_le_one_third {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    oleszkiewiczRho4Sq p ≤ 1 / 3 := by
  obtain ⟨ht, _, ht_le⟩ := sqrt_mul_one_sub_bounds hp hp1
  rw [oleszkiewiczRho4Sq, div_le_iff₀ (by linarith)]
  linarith

/-- Semigroup property of the `p`-biased noise operator for `0 < p < 1`. -/
theorem biasedNoiseOp_biasedNoiseOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (ρ σ : ℝ) (f : (ι → Bool) → ℝ) :
    biasedNoiseOp p ρ (biasedNoiseOp p σ f) = biasedNoiseOp p (ρ * σ) f := by
  funext x
  simp only [biasedNoiseOp, biasedFourierCoeff_biasedNoiseOp hp hp1, mul_pow]
  exact sum_congr rfl fun S _ => by ring

/-- The `p`-biased noise operator commutes with coordinate reindexing. -/
theorem biasedNoiseOp_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (p ρ : ℝ) (f : (κ → Bool) → ℝ) (x : ι → Bool) :
    biasedNoiseOp p ρ (fun z => f fun j => z (e.symm j)) x =
      biasedNoiseOp p ρ f (fun j => x (e.symm j)) :=
  biasedNoiseOp_comp_arrowCongr e p ρ f x

/-! ### One-bit `p`-biased Oleszkiewicz `(2, 4)` inequality and exact sharpness -/

/-- Exact polynomial expansion of the one-bit quartic `(2, 4)` defect in `t = √(p (1 - p))`. -/
private theorem biasedTwoPoint_pow_four_sub_eq {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    (a ^ 2 + b ^ 2) ^ 2 -
      ((1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4) =
      2 * (1 - 3 * ρ ^ 2) * a ^ 2 * b ^ 2 -
        4 * ρ ^ 3 * ((2 * p - 1) / √(p * (1 - p))) * a * b ^ 3 +
        (1 - ρ ^ 4 * (1 - 3 * √(p * (1 - p)) ^ 2) / √(p * (1 - p)) ^ 2) * b ^ 4 := by
  obtain ⟨ht, ht2, _⟩ := sqrt_mul_one_sub_bounds hp hp1
  rw [biasedTwoPoint_pow_four_eq hp hp1 a (ρ * b), biasedSkew]
  field_simp [ht.ne']
  linear_combination -4 * b ^ 4 * ρ ^ 4 * ht2

/-- Exact sum-of-squares identity for the scaled one-bit quartic `(2, 4)` defect. -/
private theorem biasedTwoPoint_pow_four_sos_eq {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    (1 - 3 * ρ ^ 2) *
        ((a ^ 2 + b ^ 2) ^ 2 -
          ((1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
            p * (a + ρ * b * biasedBasis p true) ^ 4)) =
      2 * ((1 - 3 * ρ ^ 2) * a * b - ρ ^ 3 * ((2 * p - 1) / √(p * (1 - p))) * b ^ 2) ^ 2 +
        (1 - ρ ^ 2) * (√(p * (1 - p)) - (1 + √(p * (1 - p))) * ρ ^ 2) *
          (√(p * (1 - p)) + (1 - √(p * (1 - p))) * ρ ^ 2) / √(p * (1 - p)) ^ 2 * b ^ 4 := by
  obtain ⟨ht, ht2, _⟩ := sqrt_mul_one_sub_bounds hp hp1
  rw [biasedTwoPoint_pow_four_sub_eq hp hp1 a b]
  field_simp [ht.ne']
  linear_combination -8 * b ^ 4 * ρ ^ 6 * ht2

/-- **One-bit `p`-biased Oleszkiewicz `(2, 4)` inequality**: for `0 < p < 1` and signed
`ρ² ≤ √(p (1 - p)) / (1 + √(p (1 - p)))`, `𝔼_p[(a + ρ b φ_p)⁴] ≤ (a² + b²)²`
[ODonnell2014, Chapter 10]. -/
theorem biasedTwoPoint_pow_four_le {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : ρ ^ 2 ≤ oleszkiewiczRho4Sq p) (a b : ℝ) :
    (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
      p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
  set t := √(p * (1 - p))
  obtain ⟨ht, ht2, ht_le⟩ := sqrt_mul_one_sub_bounds hp hp1
  have hρt : (1 + t) * ρ ^ 2 ≤ t := by
    rw [oleszkiewiczRho4Sq, le_div_iff₀ (by linarith)] at hρ; linarith
  have h3 : 0 ≤ 1 - 3 * ρ ^ 2 := by nlinarith [ht, ht_le, hρt]
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_nonneg ρ, h3]
  rcases h3.eq_or_lt with h30 | h3pos
  · have ht_half : t = 1 / 2 := by nlinarith [ht, ht_le, hρt, h30]
    have hp_half : 2 * p - 1 = 0 := by nlinarith [sq_nonneg (2 * p - 1), ht2, ht_half]
    have hρ4 : ρ ^ 4 = 1 / 9 := by nlinarith [h30]
    have hdiff := biasedTwoPoint_pow_four_sub_eq (ρ := ρ) hp hp1 a b
    rw [← h30, hp_half, show √(p * (1 - p)) = 1 / 2 from ht_half, hρ4] at hdiff
    norm_num at hdiff
    nlinarith [pow_nonneg (sq_nonneg b) 2]
  · have hsos := biasedTwoPoint_pow_four_sos_eq (ρ := ρ) hp hp1 a b
    have hrem : 0 ≤ (1 - ρ ^ 2) * (t - (1 + t) * ρ ^ 2) *
        (t + (1 - t) * ρ ^ 2) / t ^ 2 * b ^ 4 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg h1 (by linarith))
        (by nlinarith [sq_nonneg ρ, ht, ht_le])) (sq_nonneg t)) (by positivity)
    linarith [nonneg_of_mul_nonneg_right (by rw [hsos]; positivity) h3pos]

/-- Sharpness case `1 - 3ρ² < 0`: large `a` with `b = 1` makes the `a²` term dominate. -/
private theorem biasedTwoPoint_pow_four_sharp_of_gt_one_third {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hneg : 1 - 3 * ρ ^ 2 < 0) :
    ∃ a b : ℝ, (a ^ 2 + b ^ 2) ^ 2 <
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 := by
  set t := √(p * (1 - p))
  set M1 := 4 * ρ ^ 3 * ((2 * p - 1) / t)
  set M2 := 1 - ρ ^ 4 * (1 - 3 * t ^ 2) / t ^ 2
  set C := |M1| + |M2| + 1 with hC_def
  have hC : 0 < C := by positivity
  set a := C / (3 * ρ ^ 2 - 1) + 1
  refine ⟨a, 1, ?_⟩
  have ha : 1 < a := by have : 0 < C / (3 * ρ ^ 2 - 1) := div_pos hC (by linarith); linarith
  have ha_mul : C < (3 * ρ ^ 2 - 1) * a := by
    have hpos3 : 0 < 3 * ρ ^ 2 - 1 := by linarith
    calc C = (3 * ρ ^ 2 - 1) * (C / (3 * ρ ^ 2 - 1)) := by field_simp
      _ < (3 * ρ ^ 2 - 1) * a := by nlinarith
  have hdiff := biasedTwoPoint_pow_four_sub_eq (ρ := ρ) hp hp1 a 1
  have h1a : -|M1| * a ≤ M1 * a := mul_le_mul_of_nonneg_right (neg_abs_le M1) (by linarith)
  have h2 := le_abs_self M2
  have h2a : |M2| ≤ |M2| * a := le_mul_of_one_le_right (abs_nonneg _) ha.le
  have hCa : C * a < (3 * ρ ^ 2 - 1) * a ^ 2 := by nlinarith [ha, ha_mul]
  have hCa_pos : 0 < C * a := mul_pos hC (by linarith)
  have hCa_exp : |M1| * a + |M2| * a + a = C * a := by rw [hC_def]; ring
  have hsimp : 2 * (1 - 3 * ρ ^ 2) * a ^ 2 * 1 ^ 2 - M1 * a * 1 ^ 3 + M2 * 1 ^ 4 =
      -2 * ((3 * ρ ^ 2 - 1) * a ^ 2) - M1 * a + M2 := by ring
  linarith only [hdiff, hsimp, hCa, hCa_pos, hCa_exp, h1a, h2, h2a, ha]

/-- Sharpness case `1 - 3ρ² = 0` with `p ≠ 1/2`: the linear term in `a` dominates. -/
private theorem biasedTwoPoint_pow_four_sharp_of_eq_one_third {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : oleszkiewiczRho4Sq p < ρ ^ 2) (hzero : 1 - 3 * ρ ^ 2 = 0) :
    ∃ a b : ℝ, (a ^ 2 + b ^ 2) ^ 2 <
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 := by
  set t := √(p * (1 - p))
  have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  have ht2 : t ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp.le (by linarith))
  have hρt : t < (1 + t) * ρ ^ 2 := by
    rw [oleszkiewiczRho4Sq, div_lt_iff₀ (by linarith)] at hρ; linarith
  have ht_lt : t < 1 / 2 := by nlinarith [hρt, hzero]
  have hp_ne : 2 * p - 1 ≠ 0 := by
    intro h0
    have : t ^ 2 = 1 / 4 := by nlinarith [ht2, h0]
    nlinarith [ht, ht_lt]
  have hρ_ne : ρ ≠ 0 := by intro h0; rw [h0] at hzero; norm_num at hzero
  set K := 4 * ρ ^ 3 * ((2 * p - 1) / t)
  have hK : K ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hρ_ne)) (div_ne_zero hp_ne ht.ne')
  set D0 := 1 - ρ ^ 4 * (1 - 3 * t ^ 2) / t ^ 2
  refine ⟨(D0 + 1) / K, 1, ?_⟩
  have hdiff := biasedTwoPoint_pow_four_sub_eq (ρ := ρ) hp hp1 ((D0 + 1) / K) 1
  have hmul : K * ((D0 + 1) / K) = D0 + 1 := mul_div_cancel₀ _ hK
  rw [hzero] at hdiff
  change ((D0 + 1) / K) ^ 2 + 1 ^ 2 |> fun u => u ^ 2 -
      ((1 - p) * ((D0 + 1) / K + ρ * 1 * biasedBasis p false) ^ 4 +
        p * ((D0 + 1) / K + ρ * 1 * biasedBasis p true) ^ 4) =
      2 * 0 * ((D0 + 1) / K) ^ 2 * 1 ^ 2 - K * ((D0 + 1) / K) * 1 ^ 3 + D0 * 1 ^ 4 at hdiff
  linarith

/-- Sharpness case `ρ₄(p)² < ρ² < 1/3`: choosing `a = ρ³(2p - 1)/t`, `b = 1 - 3ρ²` kills the
square in the SOS identity and exposes the negative discriminant. -/
private theorem biasedTwoPoint_pow_four_sharp_of_lt_one_third {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : oleszkiewiczRho4Sq p < ρ ^ 2) (hpos : 0 < 1 - 3 * ρ ^ 2) :
    ∃ a b : ℝ, (a ^ 2 + b ^ 2) ^ 2 <
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 := by
  set t := √(p * (1 - p))
  obtain ⟨ht, ht2, ht_le⟩ := sqrt_mul_one_sub_bounds hp hp1
  have hρt : t < (1 + t) * ρ ^ 2 := by
    rw [oleszkiewiczRho4Sq, div_lt_iff₀ (by linarith)] at hρ; linarith
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hpos, sq_nonneg ρ]
  set a := ρ ^ 3 * ((2 * p - 1) / t)
  set b := 1 - 3 * ρ ^ 2
  refine ⟨a, b, ?_⟩
  have hsos := biasedTwoPoint_pow_four_sos_eq (ρ := ρ) hp hp1 a b
  have hzero_sq : (1 - 3 * ρ ^ 2) * a * b - ρ ^ 3 * ((2 * p - 1) / t) * b ^ 2 = 0 := by ring
  have hsum : 0 < t + (1 - t) * ρ ^ 2 := by nlinarith [ht, ht_le, sq_nonneg ρ]
  have hnum : (1 - ρ ^ 2) * (t - (1 + t) * ρ ^ 2) * (t + (1 - t) * ρ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 (by linarith)) hsum
  have hneg_rhs : (1 - ρ ^ 2) * (t - (1 + t) * ρ ^ 2) * (t + (1 - t) * ρ ^ 2) / t ^ 2 *
      b ^ 4 < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum (sq_pos_of_pos ht)) (pow_pos hpos 4)
  have hprod_neg : (1 - 3 * ρ ^ 2) *
      ((a ^ 2 + b ^ 2) ^ 2 -
        ((1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
          p * (a + ρ * b * biasedBasis p true) ^ 4)) < 0 := by
    rw [hsos, hzero_sq]; linarith
  linarith [neg_of_mul_neg_right hprod_neg hpos.le]

/-- **Universal sharpness of `oleszkiewiczRho4Sq`**: for every `0 < p < 1` and every
`ρ² > ρ₄(p)²`, one-bit `(2, 4)` hypercontractivity fails for some `a, b ∈ ℝ`
[ODonnell2014, Chapter 10]. -/
theorem biasedTwoPoint_pow_four_sharp {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hρ : oleszkiewiczRho4Sq p < ρ ^ 2) :
    ∃ a b : ℝ, (a ^ 2 + b ^ 2) ^ 2 <
      (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 := by
  rcases lt_trichotomy (1 - 3 * ρ ^ 2) 0 with hneg | hzero | hpos
  · exact biasedTwoPoint_pow_four_sharp_of_gt_one_third hp hp1 hneg
  · exact biasedTwoPoint_pow_four_sharp_of_eq_one_third hp hp1 hρ hzero
  · exact biasedTwoPoint_pow_four_sharp_of_lt_one_third hp hp1 hρ hpos

/-- **Exact characterization of one-bit `p`-biased `(2, 4)` hypercontractivity**: for `0 < p < 1`,
`𝔼_p[(a + ρ b φ_p)⁴] ≤ (a² + b²)²` holds for all `a, b ∈ ℝ` if and only if
`ρ² ≤ oleszkiewiczRho4Sq p`. -/
theorem biasedTwoPoint_pow_four_le_iff {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∀ a b : ℝ, (1 - p) * (a + ρ * b * biasedBasis p false) ^ 4 +
        p * (a + ρ * b * biasedBasis p true) ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2) ↔
      ρ ^ 2 ≤ oleszkiewiczRho4Sq p := by
  refine ⟨fun h => ?_, fun hρ => biasedTwoPoint_pow_four_le hp hp1 hρ⟩
  by_contra hlt
  obtain ⟨a, b, hab⟩ := biasedTwoPoint_pow_four_sharp hp hp1 (not_le.1 hlt)
  exact not_lt_of_ge (h a b) hab

/-! ### Unconditional coordinate tensorization -/

/-- **Unconditional `p`-Biased Oleszkiewicz `(2, 4)` Hypercontractivity**: for every `0 < p < 1`,
every signed `ρ` with `ρ² ≤ √(p (1 - p)) / (1 + √(p (1 - p)))`, and every real function `f` on a
finite Boolean cube, `𝔼_p[(T_ρ^{(p)} f)⁴] ≤ (𝔼_p[f²])²` [ODonnell2014, Chapter 10]. -/
theorem bernoulliAverage_biasedNoiseOp_pow_four_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p ρ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : ρ ^ 2 ≤ oleszkiewiczRho4Sq p)
    (f : (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ f x ^ 4) ≤
      bernoulliAverage p (fun x => f x ^ 2) ^ 2 :=
  bernoulliAverage_biasedNoiseOp_pow_four_le_of_twoPoint hp.le hp1.le
    (biasedTwoPoint_pow_four_le hp hp1 hρ) f

/-! ### `p`-Biased Bonami `(2, 4)` Lemma, `lowDegree` bridge, and anticoncentration -/

/-- A biased character of `S` has degree at most `#S`. -/
theorem biasedChi_mem_lowDegree {ι : Type*} (p : ℝ) (S : Finset ι) :
    biasedChi p S ∈ lowDegree ℝ ι #S := by
  have h : biasedChi p S =
      ∏ i ∈ S, ((fun _ : ι → Bool => 2 * p / biasedStd p) +
        (-2 / biasedStd p) • fun x : ι → Bool => bitVal ℝ (x i)) := by
    funext x
    simp only [biasedChi, Finset.prod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      biasedBasis, signVal, bitVal]
    refine prod_congr rfl fun i _ => ?_
    cases x i <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  rw [h]
  simpa using prod_mem_lowDegree S (a := 1) fun i _ =>
    Submodule.add_mem _ (const_mem_lowDegree 1 _)
      (Submodule.smul_mem _ (-2 / biasedStd p) (bitVal_mem_lowDegree (R := ℝ) i))

/-- Every `p`-biased Fourier coefficient of `chi ℝ T` on a set `S ⊈ T` vanishes. -/
private theorem biasedFourierCoeff_chi_eq_zero_of_not_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) {S T : Finset ι} (hST : ¬ S ⊆ T) :
    biasedFourierCoeff p (chi ℝ T) S = 0 := by
  obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 hST
  have hprod : (fun x : ι → Bool => chi ℝ T x * biasedChi p S x) =
      fun x => ∏ j, (if j ∈ T then signVal (x j) else 1) *
        (if j ∈ S then biasedBasis p (x j) else 1) := by
    funext x
    rw [chi_eq_prod_signVal, ← Fintype.prod_ite_mem T, biasedChi_eq_prod_univ, ← prod_mul_distrib]
  rw [biasedFourierCoeff, hprod,
    bernoulliAverage_prod p fun j b =>
      (if j ∈ T then signVal b else 1) * (if j ∈ S then biasedBasis p b else 1)]
  refine prod_eq_zero (mem_univ i) ?_
  simp only [hiT, hiS, ite_false, ite_true, one_mul]
  exact biasedBasis_mean p

/-- **Degree equivalence**: for `0 < p < 1`, a function lies in `lowDegree ℝ ι k` if and only if
its `p`-biased Fourier coefficients vanish above degree `k`. -/
theorem mem_lowDegree_iff_biasedFourierCoeff_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {k : ℕ} {f : (ι → Bool) → ℝ} :
    f ∈ lowDegree ℝ ι k ↔ ∀ S : Finset ι, k < #S → biasedFourierCoeff p f S = 0 := by
  constructor
  · intro hf S hS
    have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [lowDegree_eq_signSpan] at hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨T, hT, rfl⟩
      exact biasedFourierCoeff_chi_eq_zero_of_not_subset p fun hST =>
        not_le_of_gt hS ((card_le_card hST).trans hT)
    · simp only [biasedFourierCoeff, Pi.zero_apply, zero_mul, bernoulliAverage_const]
    · intro g₁ g₂ _ _ hg₁ hg₂
      simp only [biasedFourierCoeff, Pi.add_apply, add_mul, bernoulliAverage_add] at hg₁ hg₂ ⊢
      linarith
    · intro c g _ hg
      simp only [biasedFourierCoeff, Pi.smul_apply, smul_eq_mul, mul_assoc,
        bernoulliAverage_const_mul] at hg ⊢
      rw [hg, mul_zero]
  · intro hf
    have hexp : f = ∑ S with #S ≤ k, biasedFourierCoeff p f S • biasedChi p S := by
      funext x
      rw [← sum_biasedFourierCoeff_mul_biasedChi hp hp1 f x, Finset.sum_apply, sum_filter]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : #S ≤ k
      · simp only [hS, ite_true, Pi.smul_apply, smul_eq_mul]
      · simp only [hS, ite_false, hf S (not_le.1 hS), zero_mul]
    rw [hexp]
    refine Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _ ?_
    exact lowDegree_mono (mem_filter.1 hS).2 (biasedChi_mem_lowDegree p S)

/-- **`p`-Biased Bonami `(2, 4)` Lemma** (Fourier-coefficient form): for `0 < p < 1` and any `f`
whose `p`-biased Fourier coefficients vanish above degree `k`,
`𝔼_p[f⁴] ≤ ((1 + √(p (1 - p))) / √(p (1 - p))) ^ (2k) · (𝔼_p[f²])²`
[ODonnell2014, Chapter 10]. -/
theorem bernoulliAverage_pow_four_le_of_degree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : ∀ S : Finset ι, k < #S → biasedFourierCoeff p f S = 0) :
    bernoulliAverage p (fun x => f x ^ 4) ≤
      ((1 + √(p * (1 - p))) / √(p * (1 - p))) ^ (2 * k) *
        bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
  set t := √(p * (1 - p)); have ht : 0 < t := Real.sqrt_pos.2 (mul_pos hp (by linarith))
  set r := oleszkiewiczRho4Sq p with hr_def; have hr : 0 < r := div_pos ht (by linarith)
  set ρ := √r; have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr.le
  have hρ0 : ρ ≠ 0 := (Real.sqrt_pos.2 hr).ne'
  let g : (ι → Bool) → ℝ := biasedNoiseOp p ρ⁻¹ f
  have hTg : biasedNoiseOp p ρ g = f := by
    rw [biasedNoiseOp_biasedNoiseOp hp hp1, mul_inv_cancel₀ hρ0, biasedNoiseOp_one hp hp1]
  have hbase := bernoulliAverage_biasedNoiseOp_pow_four_le hp hp1 hρ2.le g
  rw [hTg] at hbase
  have hr_inv : r⁻¹ = (1 + t) / t := by rw [hr_def, oleszkiewiczRho4Sq, inv_div]
  have hr1 : 1 ≤ r⁻¹ := by rw [hr_inv, one_le_div ht]; linarith
  have hg2 : bernoulliAverage p (fun x => g x ^ 2) ≤
      r⁻¹ ^ k * bernoulliAverage p (fun x => f x ^ 2) := by
    rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
      bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1, mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [biasedFourierCoeff_biasedNoiseOp hp hp1, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul,
      inv_pow, hρ2]
    by_cases hS : #S ≤ k
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr1 hS) (sq_nonneg _)
    · rw [hf S (not_le.1 hS)]; simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_rfl]
  have hnn : 0 ≤ bernoulliAverage p fun x => g x ^ 2 :=
    bernoulliAverage_nonneg hp.le hp1.le fun _ => sq_nonneg _
  calc bernoulliAverage p (fun x => f x ^ 4) ≤ bernoulliAverage p (fun x => g x ^ 2) ^ 2 := hbase
    _ ≤ (r⁻¹ ^ k * bernoulliAverage p (fun x => f x ^ 2)) ^ 2 := pow_le_pow_left₀ hnn hg2 2
    _ = ((1 + t) / t) ^ (2 * k) * bernoulliAverage p (fun x => f x ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, hr_inv]

/-- **`p`-Biased Bonami `(2, 4)` Lemma** (`lowDegree` form): for `0 < p < 1` and
`f ∈ lowDegree ℝ ι k`, `𝔼_p[f⁴] ≤ ((1 + √(p (1 - p))) / √(p (1 - p))) ^ (2k) · (𝔼_p[f²])²`
[ODonnell2014, Chapter 10]. -/
theorem bernoulliAverage_pow_four_le_of_mem_lowDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k) :
    bernoulliAverage p (fun x => f x ^ 4) ≤
      ((1 + √(p * (1 - p))) / √(p * (1 - p))) ^ (2 * k) *
        bernoulliAverage p (fun x => f x ^ 2) ^ 2 :=
  bernoulliAverage_pow_four_le_of_degree_le hp hp1
    ((mem_lowDegree_iff_biasedFourierCoeff_eq_zero hp hp1).1 hf)

/-- **`p`-Biased Paley–Zygmund anticoncentration for low-degree functions**: if `0 < p < 1`,
`f ∈ lowDegree ℝ ι k`, `σ² = Var_p[f] > 0`, and `0 ≤ t ≤ 1`, then
`Pr_p[|f - 𝔼_p f| > t σ] ≥ (1 - t²)² / ((1 + √(p (1 - p))) / √(p (1 - p))) ^ (2k)`
[ODonnell2014, Chapter 10]. -/
theorem sq_one_sub_sq_div_le_bernoulliAverage_lt_abs_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {k : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι k)
    (hV : 0 < bernoulliAverage p fun x => (f x - bernoulliAverage p f) ^ 2)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 - t ^ 2) ^ 2 / ((1 + √(p * (1 - p))) / √(p * (1 - p))) ^ (2 * k) ≤
      bernoulliAverage p (fun x =>
        if t * √(bernoulliAverage p fun z => (f z - bernoulliAverage p f) ^ 2) <
          |f x - bernoulliAverage p f| then 1 else 0) := by
  set g : (ι → Bool) → ℝ := fun x => f x - bernoulliAverage p f
  set V := bernoulliAverage p fun z => g z ^ 2
  set C := ((1 + √(p * (1 - p))) / √(p * (1 - p))) ^ (2 * k)
  set I : (ι → Bool) → ℝ := fun x => if t * √V < |g x| then 1 else 0
  have hC : 0 < C := by
    have ht : 0 < √(p * (1 - p)) := Real.sqrt_pos.2 (mul_pos hp (by linarith))
    exact pow_pos (div_pos (by linarith) ht) _
  have hg : g ∈ lowDegree ℝ ι k := Submodule.sub_mem _ hf (const_mem_lowDegree k _)
  have h4 : bernoulliAverage p (fun x => g x ^ 4) ≤ C * V ^ 2 :=
    bernoulliAverage_pow_four_le_of_mem_lowDegree hp hp1 hg
  have hsplit : (1 - t ^ 2) * V ≤ bernoulliAverage p fun x => g x ^ 2 * I x := by
    have hpt (x : ι → Bool) : g x ^ 2 ≤ t ^ 2 * V + g x ^ 2 * I x := by
      simp only [I]; split_ifs with h
      · linarith [mul_nonneg (sq_nonneg t) hV.le]
      · have hle := not_lt.1 h
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hV.le] at hsq
        linarith
    have hmono := bernoulliAverage_mono hp.le hp1.le hpt
    rw [bernoulliAverage_add, bernoulliAverage_const] at hmono
    linarith
  have hcs := bernoulliAverage_mul_sq_le hp.le hp1.le (fun x => g x ^ 2) I
  have hI2 : (fun x => I x ^ 2) = I := funext fun x => by
    simp only [I]; split_ifs <;> norm_num
  have hg4 : (fun x => (g x ^ 2) ^ 2) = fun x => g x ^ 4 := funext fun x => by ring
  rw [hI2, hg4] at hcs
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq_le : ((1 - t ^ 2) * V) ^ 2 ≤ C * V ^ 2 * bernoulliAverage p I := by
    have hI0 : 0 ≤ bernoulliAverage p I :=
      bernoulliAverage_nonneg hp.le hp1.le fun _ => by simp only [I]; split_ifs <;> norm_num
    calc ((1 - t ^ 2) * V) ^ 2 ≤ (bernoulliAverage p fun x => g x ^ 2 * I x) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg h1t hV.le) hsplit 2
      _ ≤ bernoulliAverage p (fun x => g x ^ 4) * bernoulliAverage p I := hcs
      _ ≤ C * V ^ 2 * bernoulliAverage p I := mul_le_mul_of_nonneg_right h4 hI0
  rw [div_le_iff₀ hC]
  nlinarith [sq_pos_of_pos hV]

/-! ### Exact `p = 1/4, ρ = 1/√3` failure witness and sum-of-squares ratio bound -/

/-- Exact values of `biasedBasis (1 / 4)` on `false` and `true`. -/
private theorem biasedBasis_quarter :
    biasedBasis (1 / 4) false = (√3)⁻¹ ∧ biasedBasis (1 / 4) true = -√3 := by
  refine ⟨?_, ?_⟩
  · rw [biasedBasis_false (by norm_num) (by norm_num),
      show (1 / 4 : ℝ) / (1 - 1 / 4) = 3⁻¹ by norm_num, Real.sqrt_inv]
  · rw [biasedBasis_true (by norm_num) (by norm_num),
      show (1 - (1 / 4 : ℝ)) / (1 / 4) = 3 by norm_num]

/-- Exact failure of the uniform `ρ = 1/√3` threshold at `p = 1/4` on `1 - φ_{1/4}`:
`𝔼_{1/4}[(1 - (1/√3) φ_{1/4})⁴] = 112 / 27 > 4 = (1² + (-1)²)²`. -/
theorem biasedTwoPoint_pow_four_quarter_witness :
    (1 - (1 / 4 : ℝ)) * (1 + (√3)⁻¹ * (-1) * biasedBasis (1 / 4) false) ^ 4 +
      (1 / 4 : ℝ) * (1 + (√3)⁻¹ * (-1) * biasedBasis (1 / 4) true) ^ 4 = 112 / 27 ∧
    ((1 : ℝ) ^ 2 + (-1) ^ 2) ^ 2 < 112 / 27 := by
  obtain ⟨hbf, hbt⟩ := biasedBasis_quarter
  have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hterm1 : (1 : ℝ) + (√3)⁻¹ * (-1) * (√3)⁻¹ = 2 / 3 := by field_simp [h3ne]; linarith
  have hterm2 : (1 : ℝ) + (√3)⁻¹ * (-1) * (-√3) = 2 := by field_simp [h3ne]; ring
  refine ⟨?_, by norm_num⟩
  rw [hbf, hbt, hterm1, hterm2]; norm_num

/-- Exact sum-of-squares certificate bounding the one-bit `p = 1/4, ρ = ±1/√3` `(2, 4)`
ratio by `10577 / 10000` for all `a, b ∈ ℝ` (equality at `a = b = 0`, strict for
`(a, b) ≠ (0, 0)`). -/
theorem biasedTwoPoint_pow_four_quarter_le_sos (s : ℝ) (hs : s ^ 2 = 1 / 3) (a b : ℝ) :
    (1 - (1 / 4 : ℝ)) * (a + s * b * biasedBasis (1 / 4) false) ^ 4 +
      (1 / 4 : ℝ) * (a + s * b * biasedBasis (1 / 4) true) ^ 4 ≤
      (10577 / 10000 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 := by
  obtain ⟨hbf, hbt⟩ := biasedBasis_quarter
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hs_cases : s = (√3)⁻¹ ∨ s = -(√3)⁻¹ := by
    have hsq : s ^ 2 = ((√3)⁻¹) ^ 2 := by rw [hs, inv_pow, h3, one_div]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq
  have hcore (u v : ℝ) :
      (3 / 4 : ℝ) * (u + v / 3) ^ 4 + (1 / 4 : ℝ) * (u - v) ^ 4 ≤
        (10577 / 10000 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 := by
    have hdiff : (10577 / 10000 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 -
        ((3 / 4 : ℝ) * (u + v / 3) ^ 4 + (1 / 4 : ℝ) * (u - v) ^ 4) =
        ((464 * v ^ 2 + 258 * u * v - 62 * u ^ 2) ^ 2 +
          (16 * v ^ 2 + 18 * u * v + 4 * u ^ 2) ^ 2 +
          (147 * u * v + 108 * u ^ 2) ^ 2 +
          (8 * u * v + 6 * u ^ 2) ^ 2 +
          27 * v ^ 4 + 5 * u ^ 2 * v ^ 2 + 19 * u ^ 4) / 270000 := by ring
    have hnn : 0 ≤ (10577 / 10000 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 -
        ((3 / 4 : ℝ) * (u + v / 3) ^ 4 + (1 / 4 : ℝ) * (u - v) ^ 4) := by
      rw [hdiff]; positivity
    linarith
  rw [hbf, hbt]
  rcases hs_cases with rfl | rfl
  · have h1 : a + (√3)⁻¹ * b * (√3)⁻¹ = a + b / 3 := by field_simp [h3ne]; rw [h3]; ring
    have h2 : a + (√3)⁻¹ * b * (-√3) = a - b := by field_simp [h3ne]; ring
    rw [h1, h2]; norm_num; exact hcore a b
  · have h1 : a + -(√3)⁻¹ * b * (√3)⁻¹ = a + (-b) / 3 := by field_simp [h3ne]; rw [h3]; ring
    have h2 : a + -(√3)⁻¹ * b * (-√3) = a - (-b) := by field_simp [h3ne]; ring
    rw [h1, h2]; norm_num; simpa only [neg_sq, sub_neg_eq_add] using hcore a (-b)

end Cslib.BitString
