/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Base-2 Binary Entropy and Elementary Bernoulli Pinsker Bounds

This module provides the base-2 binary entropy `Cslib.Probability.binaryEntropy` and an elementary
real-analysis proof of Bernoulli Pinsker's inequality
`2 * (q - p) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))`, together with
its symmetric corollaries bounding `Real.binEntropy` (in nats) and `binaryEntropy` (in bits) away
from their maxima at `1 / 2`. Keeping these inequalities in `Foundations/Probability` avoids
measure-theoretic or `PMF` dependencies so both foundational modules (such as
`CslibFrontier.Foundations.Quantum.DensityMatrix.SubsetQRAC`) and downstream `Probability` modules
(`CslibFrontier.Probability.BinaryKL`, `CslibFrontier.Probability.UniformCoupling`) can share a
single proof.

## Main definitions

* `Cslib.Probability.binaryEntropy`: base-2 binary entropy `Real.binEntropy p / Real.log 2`.

## Main results

* `Cslib.Probability.binaryEntropy_zero`, `Cslib.Probability.binaryEntropy_one`,
  `Cslib.Probability.binaryEntropy_two_inv`, `Cslib.Probability.binaryEntropy_symm`: normalization
  and reflection symmetry of base-2 binary entropy.
* `Cslib.Probability.two_mul_sq_le_mul_log_div`: elementary Bernoulli Pinsker inequality in nats.
* `Cslib.Probability.two_mul_sub_half_sq_le_log_two_sub_binEntropy`: quadratic lower bound on the
  binary entropy gap `Real.log 2 - Real.binEntropy p` in nats.
* `Cslib.Probability.binaryEntropy_le_one_sub_sq_div_four`: elementary base-2 quadratic bound
  `binaryEntropy p ≤ 1 - (2 * p - 1) ^ 2 / 4`.
-/

public section

namespace Cslib.Probability

/-- Base-2 binary entropy `H₂(p) = (-p log₂ p - (1 - p) log₂ (1 - p))`. -/
@[expose] noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- `binaryEntropy 0 = 0`. -/
@[simp, scoped grind =]
theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp only [binaryEntropy, Real.binEntropy_zero, zero_div]

/-- `binaryEntropy 1 = 0`. -/
@[simp, scoped grind =]
theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  simp only [binaryEntropy, Real.binEntropy_one, zero_div]

/-- `binaryEntropy 2⁻¹ = 1`. -/
@[simp, scoped grind =]
theorem binaryEntropy_two_inv : binaryEntropy (2 : ℝ)⁻¹ = 1 := by
  rw [binaryEntropy, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']

/-- Symmetry of base-2 binary entropy: `binaryEntropy (1 - p) = binaryEntropy p`. -/
theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  simp only [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel,
    add_comm]

/-- Elementary Bernoulli Pinsker inequality on the half-region `0 ≤ q ≤ p < 1`. -/
private theorem two_mul_sq_le_mul_log_div_of_le {q p : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp0 : 0 < p) (hp1 : p < 1) :
    2 * (q - p) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  rcases hq0.eq_or_lt with rfl | hqpos
  · have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) p) :
        HasDerivAt (fun s => -Real.log (1 - s) - 2 * s ^ 2) ((1 - 2 * t) ^ 2 / (1 - t)) t := by
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
      have hd1 := (((hasDerivAt_id' t).const_sub 1).log h1t).neg
      have hd2 := (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
      refine (hd1.sub hd2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [h1t]
      ring
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 p)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => div_nonneg (sq_nonneg _) (by linarith [(interior_subset ht).2]))
      ⟨le_rfl, hp0.le⟩ ⟨hp0.le, le_rfl⟩ hp0.le
    simp only [sub_zero, Real.log_one, neg_zero, zero_pow two_ne_zero, mul_zero,
      zero_div, one_div, Real.log_inv, zero_mul, zero_add, one_mul, zero_sub, neg_sq] at hmono ⊢
    linarith
  · let f : ℝ → ℝ := fun t =>
      q * Real.log (q / t) + (1 - q) * Real.log ((1 - q) / (1 - t)) - 2 * (q - t) ^ 2
    have h1q : (1 - q : ℝ) ≠ 0 := (sub_pos.mpr (hqp.trans_lt hp1)).ne'
    have hd (t : ℝ) (ht : t ∈ Set.Icc q p) :
        HasDerivAt f ((t - q) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
      have ht0 : t ≠ 0 := (hqpos.trans_le ht.1).ne'
      have h1t : (1 - t : ℝ) ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hp1)).ne'
      have hd1 := (((hasDerivAt_const t q).div (hasDerivAt_id' t) ht0).log
        (div_ne_zero hqpos.ne' ht0)).const_mul q
      have hd2 := (((hasDerivAt_const t (1 - q)).div ((hasDerivAt_id' t).const_sub 1) h1t).log
        (div_ne_zero h1q h1t)).const_mul (1 - q)
      have hd3 := (((hasDerivAt_id' t).const_sub q).pow 2).const_mul (2 : ℝ)
      refine ((hd1.add hd2).sub hd3).congr_deriv ?_
      simp only [Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp [ht0, h1t, hqpos.ne', h1q]
      ring
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc q p)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have hden : 0 < t * (1 - t) :=
          mul_pos (hqpos.trans_le ht'.1) (sub_pos.mpr (ht'.2.trans_lt hp1))
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr ht'.1) (sq_nonneg _)) hden.le)
      ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
    have hfq : f q = 0 := by
      simp only [f, div_self hqpos.ne', div_self h1q, Real.log_one, mul_zero, add_zero, sub_self,
        zero_pow two_ne_zero]
    linarith

/-- **Elementary Bernoulli Pinsker inequality (in nats)**: for `q ∈ [0, 1]` and `p ∈ (0, 1)`,
`2 * (q - p) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p))`. -/
theorem two_mul_sq_le_mul_log_div {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    2 * (q - p) ^ 2 ≤ q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  rcases le_total q p with hqp | hpq
  · exact two_mul_sq_le_mul_log_div_of_le hq0 hqp hp0 hp1
  · have h := two_mul_sq_le_mul_log_div_of_le (sub_nonneg.mpr hq1) (sub_le_sub_left hpq 1)
      (sub_pos.mpr hp1) (sub_lt_self 1 hp0)
    simp only [sub_sub_cancel] at h
    linarith [show (1 - q - (1 - p)) ^ 2 = (q - p) ^ 2 by ring]

/-- **Pinsker quadratic lower bound on the binary entropy gap (in nats)**: for `p ∈ [0, 1]`,
`2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - Real.binEntropy p`. -/
theorem two_mul_sub_half_sq_le_log_two_sub_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    2 * (p - 1 / 2) ^ 2 ≤ Real.log 2 - Real.binEntropy p := by
  have h := two_mul_sq_le_mul_log_div hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hterm (t : ℝ) : t * Real.log (t / (1 / 2)) = t * Real.log 2 - Real.negMulLog t := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [show t / (1 / 2 : ℝ) = t * 2 by ring, Real.log_mul ht two_ne_zero, Real.negMulLog]
      ring
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hterm p, hterm (1 - p)] at h
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith

/-- **Elementary quadratic upper bound on base-2 binary entropy**: for `p ∈ [0, 1]`,
`binaryEntropy p ≤ 1 - (2 * p - 1) ^ 2 / 4`. -/
theorem binaryEntropy_le_one_sub_sq_div_four {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 - (2 * p - 1) ^ 2 / 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
  have hnat := two_mul_sub_half_sq_le_log_two_sub_binEntropy hp0 hp1
  rw [binaryEntropy, div_le_iff₀ hlog2_pos]
  nlinarith [sq_nonneg (2 * p - 1)]

/-! ### Non-vacuity and boundary witnesses -/

/-- Exact tightness at `p = 2⁻¹` and strict slack at `p = 3 / 4` and `p = 0`. -/
private example :
    binaryEntropy 0 = 0 ∧
    binaryEntropy (2 : ℝ)⁻¹ = 1 ∧
    binaryEntropy 1 = 0 ∧
    binaryEntropy (3 / 4 : ℝ) ≤ 15 / 16 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  have h := binaryEntropy_le_one_sub_sq_div_four (p := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  linarith

end Cslib.Probability
