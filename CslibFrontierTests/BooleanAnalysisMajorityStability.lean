/-
Copyright (c) 2026 Vincent Liew, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.BooleanAnalysis.MajorityStability
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Limits of the spectrum and noise stability of majority

The degree-one weight of majority tends to `2/π` and the degree-three weight to `1/(3π)`, the
first two coefficients of `(2/π) arcsin ρ = (2/π)(ρ + ρ³/6 + ⋯)`. Majority of three bits has
degree-one weight `3/4`, above its limit `2/π`, and majority of five bits has degree-one weight
at most `7/5` times its limit. At `ρ = 1/2` the noise stability of majority tends to
`(2/π) arcsin(1/2) = 1/3`, and at `δ = 1/2` its noise sensitivity tends to `1/2`. At `ρ = 0` the
upper bound of Theorem 5.18 holds, and the spectrum of majority is `1/2`-concentrated up to degree
`6`. At `z = 1` the Maclaurin series of `arcsin` sums to `π/2`.
-/

public section

namespace CslibFrontierTests.BooleanAnalysisMajorityStability

open Cslib Cslib.BitString Filter Topology Real Finset

/-- The degree-one weight of majority tends to `2/π`. -/
example :
    Tendsto (fun m : ℕ => levelWeight 1 (fun x => signVal (majority (2 * m + 1) x))) atTop
      (𝓝 (2 / π)) := by
  simpa using tendsto_levelWeight_signVal_majority 0

/-- The degree-three weight of majority tends to `1/(3π)`. -/
example :
    Tendsto (fun m : ℕ => levelWeight 3 (fun x => signVal (majority (2 * m + 1) x))) atTop
      (𝓝 (1 / (3 * π))) := by
  have h := tendsto_levelWeight_signVal_majority 1
  convert h using 2
  simp only [Nat.centralBinom, Nat.choose]
  field_simp
  norm_num

/-- Majority of three bits has degree-one weight at least `2/π`. -/
example : 2 / π ≤ levelWeight 1 (fun x => signVal (majority 3 x)) := by
  simpa using le_levelWeight_signVal_majority (m := 1) (j := 0) (by norm_num)

/-- Majority of five bits has degree-one weight at most `7/5` times its limit `2/π`, by the upper
half of (5.15) with `k = 1 < 5/2`. -/
example : levelWeight 1 (fun x => signVal (majority 5 x)) ≤ 7 / 5 * (2 / π) := by
  have h := levelWeight_signVal_majority_le (m := 2) (j := 0) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Corollary 5.23 at `k = 1`, `n = 3`: `(2/π)^(3/2) ≤ W^1[Maj₃] = 3/4 ≤ 4 (2/π)^(3/2)`. -/
example : 2 / π * √(2 / π) ≤ levelWeight 1 (fun x => signVal (majority (2 * 1 + 1) x)) ∧
    levelWeight 1 (fun x => signVal (majority (2 * 1 + 1) x)) ≤ 2 / π * √(2 / π) * 4 := by
  have h := levelWeight_signVal_majority_mem_Icc (m := 1) (j := 0) (by norm_num)
  simp only [CharP.cast_eq_zero, mul_zero, zero_add, Real.sqrt_one, mul_one, div_one,
    show (1 + 1 : ℝ) ^ 2 = 4 by norm_num] at h
  exact h

/-- The spectrum of majority is `1/2`-concentrated up to degree `6`, since
`8 / (π³ (1/2)²) + 4 = 32/π³ + 4 ≤ 6`. -/
example (m : ℕ) :
    ∑ S with 6 < #S, fourierCoeff (fun x => signVal (majority (2 * m + 1) x)) S ^ 2 ≤ 1 / 2 := by
  refine sum_fourierCoeff_sq_signVal_majority_le (by norm_num) ?_ m
  have h3 := pi_gt_three
  have : (27 : ℝ) < π ^ 3 := by nlinarith [sq_nonneg π, pi_pos]
  rw [show (8 : ℝ) / (π ^ 3 * (1 / 2) ^ 2) = 32 / π ^ 3 by field_simp; norm_num]
  have : 32 / π ^ 3 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  push_cast
  linarith

/-- At `ρ = 1/2` the noise stability of majority tends to `1/3`. -/
example :
    Tendsto (fun m : ℕ => noiseStability (1 / 2) (fun x => signVal (majority (2 * m + 1) x)))
      atTop (𝓝 (1 / 3)) := by
  have h := tendsto_noiseStability_signVal_majority (ρ := 1 / 2) (by norm_num) (by norm_num)
  convert h using 2
  rw [show (1 / 2 : ℝ) = sin (π / 6) by rw [sin_pi_div_six],
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp
  norm_num

/-- At `ρ = 0` the upper bound of Theorem 5.18 holds with room to spare: majority is unbiased, so
`Stab_0 = 0`, and the bound is `3 / √n`. -/
example (m : ℕ) : noiseStability 0 (fun x => signVal (majority (2 * m + 1) x)) ≤
    3 / √(2 * m + 1) := by
  simpa using noiseStability_signVal_majority_le le_rfl zero_lt_one m

/-- At `δ = 1/2` the noise sensitivity of majority tends to `1/2`. -/
example :
    Tendsto (fun m : ℕ => noiseSensitivity (1 / 2) (majority (2 * m + 1))) atTop
      (𝓝 (1 / 2)) := by
  have h := tendsto_noiseSensitivity_majority (δ := 1 / 2) (by norm_num) (by norm_num)
  convert h using 2
  norm_num [arccos_zero]
  field_simp

/-- At `z = 1` the Maclaurin series of `arcsin` gives `∑_n C(2n, n) / (4ⁿ (2n + 1)) = π/2`. -/
example : HasSum (fun n => (Nat.centralBinom n : ℝ) / 4 ^ n / (2 * n + 1)) (π / 2) := by
  simpa [arcsin_one] using hasSum_arcsin (x := 1) (by norm_num)

/-- Proposition 2.58 applies to odd majority as a pure Fourier client (without importing
`CondorcetElection` or `CondorcetLimits`). -/
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, levelWeight 1 (fun x => signVal (majority (2 * m + 1) x)) ≤ 2 / π + ε := by
  have h := eventually_levelWeight_one_le_of_fourierCoeff_singleton_eq hε
  filter_upwards [(tendsto_atTop_mono (fun m : ℕ => show m ≤ 2 * m + 1 by omega)
    tendsto_id).eventually h] with m hm
  exact hm (majority (2 * m + 1)) fun i j => by
    rw [fourierCoeff_signVal_majority_singleton, fourierCoeff_signVal_majority_singleton]

end CslibFrontierTests.BooleanAnalysisMajorityStability
