/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.NumberTheory.ZetaValues

/-!
# The Fourier coefficients of the square wave, and `∑ 1 / (2k+1)² = π² / 8`

The **square wave** `Cslib.Fourier.squareWave` is `+1` on `[0, π]` and `-1` on `(π, 2π]`, one
period of a `2π`-periodic `±1` wave. Its Fourier sine coefficients
`b_n = (1/π) ∫₀^{2π} s(t) sin (n t) dt` (`Cslib.Fourier.squareWaveSinCoeff`) are
`2 (1 - (-1)ⁿ) / (π n)` for `n ≠ 0`, that is `4 / (π n)` for odd `n` and `0` for even `n`, and all
its cosine coefficients, the mean included, vanish. The sum of the squares of the odd reciprocals is
`∑_{k ≥ 0} 1 / (2k+1)² = π² / 8`, from the Basel sum `hasSum_zeta_two` with the even terms
`π² / 24` removed.

## Main definitions

* `Cslib.Fourier.squareWave`, `Cslib.Fourier.squareWaveSinCoeff`.

## Main results

* `Cslib.Fourier.squareWaveSinCoeff_eq`, `Cslib.Fourier.squareWaveSinCoeff_odd`,
  `Cslib.Fourier.squareWaveSinCoeff_even`: the sine coefficients.
* `Cslib.Fourier.integral_squareWave_mul_cos`: the cosine coefficients vanish.
* `Cslib.Fourier.hasSum_one_div_odd_sq`: `∑ 1 / (2k+1)² = π² / 8`.

The proofs are direct computations and do not follow a source.
-/

public section

open Real MeasureTheory intervalIntegral

namespace Cslib.Fourier

/-- The **square wave** on one period `[0, 2π]`: `1` on `[0, π]`, `-1` after. -/
noncomputable def squareWave (t : ℝ) : ℝ := if t ≤ π then 1 else -1

/-- Integrating against the square wave: the integral over the first half minus the integral over
the second half. -/
private theorem integral_squareWave_mul {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in (0 : ℝ)..2 * π, squareWave t * g t =
      (∫ t in (0 : ℝ)..π, g t) - ∫ t in π..2 * π, g t := by
  have hπ := pi_pos
  have e1 : Set.EqOn (fun t => squareWave t * g t) g (Set.uIoc 0 π) := by
    intro t ht
    rw [Set.uIoc_of_le hπ.le] at ht
    simp [squareWave, ht.2]
  have e2 : Set.EqOn (fun t => squareWave t * g t) (fun t => -g t) (Set.uIoc π (2 * π)) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    simp [squareWave, not_le.2 ht.1]
  have i1 : IntervalIntegrable (fun t => squareWave t * g t) volume 0 π :=
    (intervalIntegrable_congr e1).2 (hg.intervalIntegrable 0 π)
  have i2 : IntervalIntegrable (fun t => squareWave t * g t) volume π (2 * π) :=
    (intervalIntegrable_congr e2).2 (hg.neg.intervalIntegrable π (2 * π))
  rw [← integral_add_adjacent_intervals i1 i2,
    integral_congr_ae (Filter.Eventually.of_forall fun t ht => e1 ht),
    integral_congr_ae (Filter.Eventually.of_forall fun t ht => e2 ht),
    intervalIntegral.integral_neg]
  ring

private theorem integral_sin_nat_mul {n : ℕ} (hn : n ≠ 0) (a b : ℝ) :
    ∫ t in a..b, sin (n * t) = (cos (n * a) - cos (n * b)) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [intervalIntegral.integral_comp_mul_left Real.sin hn', integral_sin, smul_eq_mul]
  field_simp

/-- The **Fourier sine coefficient** `b_n = (1/π) ∫₀^{2π} s(t) sin (n t) dt` of the square
wave. -/
noncomputable def squareWaveSinCoeff (n : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π, squareWave t * sin (n * t)) / π

/-- **The sine coefficients of the square wave**: `b_n = 2 (1 - (-1)ⁿ) / (π n)` for `n ≠ 0`. -/
theorem squareWaveSinCoeff_eq {n : ℕ} (hn : n ≠ 0) :
    squareWaveSinCoeff n = 2 * (1 - (-1) ^ n) / (π * n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hπ := pi_pos.ne'
  rw [squareWaveSinCoeff, integral_squareWave_mul (by fun_prop), integral_sin_nat_mul hn,
    integral_sin_nat_mul hn, mul_zero, cos_zero, cos_nat_mul_pi, cos_nat_mul_two_pi]
  field_simp
  ring

/-- The odd sine coefficients: `b_{2k+1} = 4 / (π (2k+1))`. -/
theorem squareWaveSinCoeff_odd (k : ℕ) :
    squareWaveSinCoeff (2 * k + 1) = 4 / (π * (2 * k + 1)) := by
  rw [squareWaveSinCoeff_eq (by omega), pow_succ, pow_mul]
  push_cast
  norm_num

/-- The even sine coefficients vanish: `b_{2k} = 0`. -/
theorem squareWaveSinCoeff_even (k : ℕ) : squareWaveSinCoeff (2 * k) = 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [squareWaveSinCoeff]
  rw [squareWaveSinCoeff_eq (by omega), pow_mul]
  norm_num

/-- **The cosine coefficients of the square wave vanish**, the mean (`n = 0`) included. -/
theorem integral_squareWave_mul_cos (n : ℕ) :
    ∫ t in (0 : ℝ)..2 * π, squareWave t * cos (n * t) = 0 := by
  rw [integral_squareWave_mul (by fun_prop)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, cos_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    ring
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h1 : sin (n * π) = 0 := sin_nat_mul_pi n
    have h2 : sin (n * (2 * π)) = 0 := by
      rw [show (n : ℝ) * (2 * π) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]
      exact sin_nat_mul_pi _
    rw [intervalIntegral.integral_comp_mul_left Real.cos hn',
      intervalIntegral.integral_comp_mul_left Real.cos hn', integral_cos, integral_cos]
    simp [h1, h2]

/-- **The sum over the odd squares**: `∑_{k ≥ 0} 1 / (2k+1)² = π² / 8`, the Basel sum
`hasSum_zeta_two` without its even terms, which sum to `π² / 24`. -/
theorem hasSum_one_div_odd_sq :
    HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have hz : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have e : (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) = fun k : ℕ => 1 / 4 * (1 / (k : ℝ) ^ 2) := by
      funext k
      push_cast
      ring
    rw [e, show π ^ 2 / 24 = 1 / 4 * (π ^ 2 / 6) by ring]
    exact hz.mul_left (1 / 4)
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by
    simp only at h
    omega
  have ho : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) :=
    hz.summable.comp_injective hinj
  have hs := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho.hasSum).unique hz
  have h8 : ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  rw [← h8]
  exact ho.hasSum

end Cslib.Fourier
