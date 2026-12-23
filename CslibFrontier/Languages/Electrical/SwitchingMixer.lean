/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.SquareWave
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The response weights of an ideal switching mixer

An ideal hard-switching mixer multiplies its input by the `2π`-periodic extension of the
local-oscillator square wave `s(t) = ±1` (`Cslib.Fourier.squareWave`, taking `+1` on `[0, π]` and
`-1` on `(π, 2π]`). That periodic extension has Fourier sine coefficients `b_n`
(`Cslib.Fourier.squareWaveSinCoeff`, with `b_n = 4 / (π n)` for odd `n` and `0` for even `n`)
and vanishing cosine coefficients (`Cslib.Fourier.integral_squareWave_mul_cos`), so away from its
jump discontinuities at integer multiples of `π` it is represented by the Fourier sine series
`∑ b_n sin (n t)` (at the jumps, e.g. `t = 0`, every sine term vanishes while `squareWave 0 = 1`).

In the assumed ideal distinct-sideband regime (`0 < f_IF < f_LO / 2`, so the sideband frequencies
`n f_LO ± f_IF` for `n ≥ 1` are strictly positive and pairwise distinct, avoiding DC or
overlapping-sideband folding), multiplying an input tone at `n f_LO ± f_IF` by the `n`-th LO
harmonic `b_n sin (n ω_LO t)` produces an output component at `f_IF` with amplitude `|b_n| / 2`
times its own. Relative to the wanted response (`n = 1`, one sideband), its power weight is
`(b_n / b_1)²`: `1 / n²` for odd `n` and `0` for even `n`.

Under this ideal model, noise at the input reaches the output through every one of these responses,
and a spur or noise budget through the mixer needs their total. Counting both sidebands of every
odd harmonic, the weights sum to `2 ∑_{k ≥ 0} 1 / (2k+1)² = π² / 4`
(`Cslib.Electrical.hasSum_switchingMixer_weights`): the wanted response and its image weigh `1`
each, and the LO harmonics `n ≥ 3` together weigh `π² / 4 - 2 ≈ 0.467`
(`Cslib.Electrical.hasSum_switchingMixer_harmonicWeights`).

That a real mixer behaves as an ideal switch in this distinct-sideband model, up to a stated
weight, is a port model for the client to declare; this file only proves the Fourier-coefficient
sums of the ideal switch.

## Main results

* `Cslib.Electrical.hasSum_switchingMixer_weights`: the weights of all responses sum to
  `π² / 4`.
* `Cslib.Electrical.hasSum_switchingMixer_harmonicWeights`: the LO-harmonic responses sum to
  `π² / 4 - 2`.

The proofs do not follow a source.
-/

public section

open Real Cslib.Fourier

namespace Cslib.Electrical

private theorem squareWaveSinCoeff_one : squareWaveSinCoeff 1 = 4 / π := by
  simpa using squareWaveSinCoeff_odd 0

/-- **The total response weight of an ideal switching mixer**: in the assumed distinct-sideband
regime (`0 < f_IF < f_LO / 2`), the responses at `(2k+1) f_LO ± f_IF`, two sidebands each with
power weight `(b_{2k+1} / b_1)²` relative to the wanted response, sum to `π² / 4`. -/
theorem hasSum_switchingMixer_weights :
    HasSum (fun k : ℕ => 2 * (squareWaveSinCoeff (2 * k + 1) / squareWaveSinCoeff 1) ^ 2)
      (π ^ 2 / 4) := by
  have hπ := pi_pos.ne'
  convert hasSum_one_div_odd_sq.mul_left 2 using 1
  · funext k
    rw [squareWaveSinCoeff_odd, squareWaveSinCoeff_one]
    push_cast
    field_simp
  · ring

/-- **The LO-harmonic responses of an ideal switching mixer** (`n ≥ 3`, both sidebands in the
assumed distinct-sideband regime) sum to `π² / 4 - 2`: the wanted response and its image weigh `1`
each. -/
theorem hasSum_switchingMixer_harmonicWeights :
    HasSum (fun k : ℕ => 2 * (squareWaveSinCoeff (2 * (k + 1) + 1) / squareWaveSinCoeff 1) ^ 2)
      (π ^ 2 / 4 - 2) := by
  have hne : squareWaveSinCoeff 1 ≠ 0 := by
    rw [squareWaveSinCoeff_one]
    exact div_ne_zero (by norm_num) pi_pos.ne'
  convert (hasSum_nat_add_iff' 1).2 hasSum_switchingMixer_weights using 1
  simp [div_self hne]

/-- A budget that allows a total response weight of `5 / 2` covers the ideal switch, and one
that allows `1 / 2` for the LO harmonics covers them: `π² / 4 ≤ 5 / 2` and
`π² / 4 - 2 ≤ 1 / 2`, from `π < 3.15`. -/
private example :
    ∑' k : ℕ, 2 * (squareWaveSinCoeff (2 * k + 1) / squareWaveSinCoeff 1) ^ 2 ≤ 5 / 2 ∧
      ∑' k : ℕ, 2 * (squareWaveSinCoeff (2 * (k + 1) + 1) / squareWaveSinCoeff 1) ^ 2 ≤ 1 / 2 := by
  rw [hasSum_switchingMixer_weights.tsum_eq, hasSum_switchingMixer_harmonicWeights.tsum_eq]
  have := pi_lt_d2
  have := pi_pos
  constructor <;> nlinarith

/-- Even harmonics give no response: `b_{2k} = 0`, so the weight `(b_{2k} / b_1)²` is
`0`; there is also no feedthrough of the input at its own frequency, since the mean of the
square wave vanishes. -/
private example (k : ℕ) :
    (squareWaveSinCoeff (2 * k) / squareWaveSinCoeff 1) ^ 2 = 0 ∧
      ∫ t in (0 : ℝ)..2 * π, squareWave t * cos ((0 : ℕ) * t) = 0 := by
  rw [squareWaveSinCoeff_even k]
  exact ⟨by simp, integral_squareWave_mul_cos 0⟩

end Cslib.Electrical
