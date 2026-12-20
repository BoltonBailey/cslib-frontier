/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
public import CslibFrontierTests.TIDA060021
import Mathlib.Analysis.Real.Pi.Bounds

/-! # TIDA-060021: order 3 suffices for the normalized magnitude bands

The client item "Order 3 is attained" of #10482, milestone 6. An explicit third-order low-pass
transfer function with rational coefficients meets the **normalized magnitude targets** of TI's
TIDA-060021 board, TIDUEH7B Table 1 (p. 2): a pass band up to `1.04 MHz` with ripple below
`1 dB`, and `40 dB` of attenuation from `4.53 MHz` on, both relative to the design's own
reference level. This proves that **order 3 suffices** for those normalized bands, under each of
the three readings below. TI's board itself is a fourth-order filter
(`CslibFrontierTests.TIDA060021Board`).

Table 1 lists more for the fourth-order board than these bands: an absolute gain of `40 dB` and
an input impedance of `412 ohms`. They are not targets here. This design has unity DC gain, and the
file has no impedance model. Nor is `1.04 MHz` placed as the half-power frequency: the
half-power reading below only bounds the half-power frequency from below (and `passband_ripple`
certifies a loss of at most `0.51 dB` at `1.04 MHz`).

The other half of milestone 6, that **no real-rational transfer function of order at most 2
meets these normalized bands** under these readings, is planned in #10482 (the item
"Order ≤ 2 is impossible"). Together the two halves would give that the minimum order for the
normalized magnitude bands is exactly `3`. They say nothing about the minimum order for the full
board specification, with its absolute gain and input impedance.

## The design

`ellipLTI` realizes, in controllable canonical form with three states,

  `H (s) = K (s² + d) / ((s + a) (s² + b s + c))`,

with `a = 4428000`, `b = 4189000`, `c = 54660000000000`, `d = 1011000000000000` (in rad/s and
rad²/s²) and `K = a c / d = 80678160 / 337`, so that `H (0) = 1`. It is an order-3 elliptic
(Cauer) low-pass, designed by an untrusted script for a `0.5 dB` ripple up to `1.1 MHz` and a
stop band from `4.4 MHz` on (selectivity `4`), whose four parameters were then rounded to four
significant digits. The real pole is at `-a`, the complex pair has natural frequency
`sqrt c / (2π)`, about `1.18 MHz`, and the transmission zero is at `sqrt d / (2π)`, about
`5.06 MHz`. Nothing about the design method is used: every statement below is checked on the
rounded coefficients.

## How the bands are read

The table does not say relative to which level the ripple and the attenuation are measured; the
readings are those of `CslibFrontierTests.TIDA060021Board`. Here the gain has its maximum `1` at
DC (`gain_le_gain_zero`), so the passband maximum and the DC gain are the same reference level,
and the stop-band statements below use it.

* `meets_ripple_reading`: the gain on `[0, 1.04 MHz]` stays within `1 dB` below its maximum, the
  DC gain, and is at least `40 dB` below that maximum on `[4.53 MHz, ∞)`.
* `meets_dc_reading`: the gain on `[0, 1.04 MHz]` is within `1 dB` of the DC gain (above or
  below), and `40 dB` below the DC gain on `[4.53 MHz, ∞)`.
* `meets_halfPower_reading`: `1.04 MHz` is a lower bound on the half-power frequency: the
  squared gain on `[0, 1.04 MHz]` is at least half of its maximum. This does not place the
  half-power crossing at `1.04 MHz`: the squared gain on that interval is at least `0.8893`, so
  any crossing lies above. The stop band is as above.

## What is certified, and what is rejected

| | certified | rejected (exact witness) |
|---|---|---|
| ripple on `[0, 1.04 MHz]` | at most `0.51 dB` (`passband_ripple`) | `0.5 dB` |
| attenuation on `[4.53 MHz, ∞)` | at least `50.65 dB` (`stopband_attenuation`) | `50.66 dB` |

The rejections, `not_ripple_le_half_dB` and `not_attenuation_ge`, are violation witnesses in
the sense of #8991: at the rational angular frequencies `3497819 rad/s` (about `556.70 kHz`) and
`54632013 rad/s` (about `8.695 MHz`) the squared gain is an exact rational number
(`RatLTI.pointOk`, `RatLTI.sqGainAt`) beyond the claimed level. The design thus meets the
normalized bands with a margin of about `0.49 dB` in ripple and `10.65 dB` in attenuation.

The realization is also exponentially stable (`ellip_isExponentiallyStable`), by a Lyapunov
certificate (`Cslib.LinearAlgebra.LyapunovCert`) whose matrix `P` solves `Aᵀ P + P A = -1`.

The frequency checks use the bands `[0, 6534528]` and `[28461990, ∞)` in rad/s, which contain
`[0, 2π · 1.04 MHz]` and `[2π · 4.53 MHz, ∞)` since `3.1415 < π < 3.1416`.

## Kernel cost (`decide +kernel`, one thread)

Measured with `LEAN_NUM_THREADS=1`, two runs on a shared machine: each of the eight checks
(coefficients, DC gain, `|H| ≤ 1`, pass band, stop band, the two witnesses, the Lyapunov
certificate) takes between `0.02 s` and `0.25 s`, about `1.2 s` of type checking for the file.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TIDA060021Order3

open Real Polynomial Cslib.LinearAlgebra
open CslibFrontierTests.TIDA060021

/-! ### The design and its kernel checks -/

/-- The order-3 elliptic low-pass `H (s) = K (s² + d) / (s³ + α₂ s² + α₁ s + α₀)` in controllable
canonical form, with `α₀ = a c = 242034480000000000000`, `α₁ = a b + c = 73208892000000`,
`α₂ = a + b = 8617000`, `K = 80678160 / 337` and `K d = α₀` (so `H (0) = 1`). -/
def ellipLTI : RatLTI 3 1 1 where
  A := [[0, 1, 0], [0, 0, 1], [-242034480000000000000, -73208892000000, -8617000]]
  B := [[0], [0], [1]]
  C := [[242034480000000000000, 0, 80678160 / 337]]
  D := [[0]]

/-- The coefficients, from `s⁰` up, of the denominator `(s + a) (s² + b s + c)`. -/
def ellipChi : List ℚ := [242034480000000000000, 73208892000000, 8617000, 1]

/-- The coefficients, from `s⁰` up, of the numerator `K (s² + d)`. -/
def ellipNum : List ℚ := [242034480000000000000, 0, 80678160 / 337]

/-- The whole frequency axis. -/
def allBand : FreqBand := ⟨0, none⟩

/-- The pass band in rad/s, `[0, 6534528]`, which contains `[0, 2π · 1.04 MHz]`. -/
def passBand : FreqBand := ⟨0, some 6534528⟩

/-- The stop band in rad/s, `[28461990, ∞)`, which contains `[2π · 4.53 MHz, ∞)`. -/
def stopBand : FreqBand := ⟨28461990, none⟩

/-- The resolvent check of `ellipLTI`, its characteristic polynomial and its numerator. -/
theorem ellip_coeffs :
    ellipLTI.resolventOk = true ∧ ellipLTI.charCoeffs = ellipChi ∧
      ellipLTI.numCoeffs 0 0 = ellipNum := by
  decide +kernel

/-- The DC-gain check of `ellipLTI`: `H (0) = 1`. -/
theorem ellip_dc : ellipLTI.dcCheck = true ∧ ellipLTI.dcGain = [[1]] := by
  decide +kernel

/-- `|H|² ≤ 1` on the whole frequency axis. -/
theorem ellip_le_one : ellipLTI.gainLe 0 0 allBand 1 = true := by
  decide +kernel

/-- `|H|² ≥ 8893 / 10000 ≥ 10 ^ (-0.51 / 10)` on the pass band. -/
theorem ellip_pass_check :
    ellipLTI.gainGe 0 0 passBand (8893 / 10000) = true ∧
      dbGe (8893 / 10000) (-(51 / 100)) = true ∧ dbGe (8893 / 10000) (-1) = true := by
  decide +kernel

/-- `|H| ≤ 10 ^ (-50.65 / 20)` on the stop band, by the upper decibel verdict with
`|H|² ≤ 8609 / 10 ^ 9`. -/
theorem ellip_stop_check :
    ellipLTI.dbLeVerdict 0 0 stopBand (8609 / 1000000000) (-(5065 / 100)) = .proved := by
  decide +kernel

/-- The pass-band witness: at `ω = 3497819 rad/s` the squared gain is below
`89124 / 100000 ≤ 10 ^ (-0.5 / 10)`. -/
theorem ellip_ripple_witness :
    ellipLTI.pointOk allBand 3497819 = true ∧ ellipLTI.sqGainAt 0 0 3497819 < 89124 / 100000 ∧
      dbLe (89124 / 100000) (-(1 / 2)) = true := by
  decide +kernel

/-- The stop-band witness: at `ω = 54632013 rad/s` the squared gain is above
`8595 / 10 ^ 9 ≥ 10 ^ (-50.66 / 10)`. -/
theorem ellip_stop_witness :
    ellipLTI.pointOk allBand 54632013 = true ∧
      8595 / 1000000000 < ellipLTI.sqGainAt 0 0 54632013 ∧
      dbGe (8595 / 1000000000) (-(5066 / 100)) = true := by
  decide +kernel

/-- The matrix `P` solving `Aᵀ P + P A = -1` for the state matrix of `ellipLTI`. -/
def ellipP : List (List ℚ) :=
  [[98462130023065329452732624879670882913445977 / 1307008184745398760000000,
      357385614295040394690525739652996424142549 / 15684098216944785120000000000,
      1 / 484068960000000000000],
    [357385614295040394690525739652996424142549 / 15684098216944785120000000000,
      1801983730525550692641797313761869901113 / 188209178603337421440000000000000,
      58580689508872485611114160074252689 / 188209178603337421440000000000000000],
    [1 / 484068960000000000000,
      58580689508872485611114160074252689 / 188209178603337421440000000000000000,
      17719076106596402034480000008617 / 188209178603337421440000000000000000000]]

/-- The Lyapunov certificate: an `LDLᵀ` witness for `ellipP ≻ 0`, and the identity as the witness
for the residual `-(Aᵀ P + P A) = 1`. -/
def ellipLyap : LyapunovCert where
  P := ⟨[[1],
    [357385614295040394690525739652996424142549 /
      1181545560276783953432791498556050594961351724000, 1],
    [32400545197 / 1181545560276783953432791498556050594961351724000000,
      3431697183334922899434513721645615248251610552511054386392650319730721 /
      29570934628798698070807021134644786402860800232723964108685826420315706749000, 1]],
    [98462130023065329452732624879670882913445977 / 1307008184745398760000000,
      29570934628798698070807021134644786402860800232723964108685826420315706749 /
      11025423454482036378145009224242691131480836896482650452864000000000,
      3431697183335236865092585105879618086086765905925549576328074727653933670473000001 /
      59141869257597396141614042269289572805721600465447928217371652840631413498000000000000000]⟩
  Q := ⟨[[1], [0, 1], [0, 0, 1]], [1, 1, 1]⟩

/-- The kernel accepts the Lyapunov certificate. -/
theorem ellip_lyap_check : ellipLyap.check 3 ellipLTI.A ellipP = true := by
  decide +kernel

/-! ### The realization -/

/-- **The realization is exponentially stable**: `ẋ = A x` for the state matrix of `ellipLTI`
has `‖x t‖ ≤ M exp (-α t) ‖x 0‖` with `α > 0`. -/
theorem ellip_isExponentiallyStable :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) ellipLTI.toSystem.A).IsExponentiallyStable :=
  LyapunovCert.isExponentiallyStable_of_check ellip_lyap_check

/-- The state matrix of the realization is Hurwitz. -/
theorem ellip_isHurwitz : Cslib.ForMathlib.Matrix.IsHurwitz ellipLTI.toSystem.A :=
  Matrix.isHurwitz_of_isExponentiallyStable ellip_isExponentiallyStable

/-- **The transfer function has order 3**: it is `K (s² + d) / ((s + a) (s² + b s + c))` with the
rational coefficient lists `ellipNum` and `ellipChi`, at every `s` with `χ (s) ≠ 0`. -/
theorem ellip_transferFunction {s : ℂ} (hs : aeval s (ofCoeffList ellipChi) ≠ 0) :
    ellipLTI.toSystem.transferFunction s 0 0 =
      aeval s (ofCoeffList ellipNum) / aeval s (ofCoeffList ellipChi) := by
  obtain ⟨hc, hχ, hn⟩ := ellip_coeffs
  rw [ellipLTI.transferFunction_apply_eq hc (by rwa [hχ]), hχ]
  exact congrArg (fun l => aeval s (ofCoeffList l) / _) hn

/-! ### Gains in hertz -/

/-- The gain `‖H (2π f i)‖` of the design at the frequency `f` in hertz. -/
noncomputable def gain (f : ℝ) : ℝ := ‖hzGain ellipLTI.toSystem 0 f‖

/-- Every angular frequency lies in `allBand`. -/
theorem mem_allBand (ω : ℝ) : allBand.Mem ω :=
  ⟨by simp [allBand], by simp [allBand]⟩

/-- `[0, 1.04 MHz]` maps into `passBand`. -/
theorem mem_passBand {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 1040000) : passBand.Mem (2 * π * f) := by
  have := Real.pi_lt_d4
  refine ⟨by simp only [passBand, Rat.cast_zero]; positivity, fun b hb => ?_⟩
  simp only [passBand, Option.mem_def, Option.some.injEq] at hb
  subst hb
  rw [abs_of_nonneg (by positivity)]
  push_cast
  nlinarith [Real.pi_pos]

/-- `[4.53 MHz, ∞)` maps into `stopBand`. -/
theorem mem_stopBand {f : ℝ} (h : 4530000 ≤ f) : stopBand.Mem (2 * π * f) := by
  have := Real.pi_gt_d4
  refine ⟨?_, by simp [stopBand]⟩
  rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]
  simp only [stopBand]
  push_cast
  nlinarith

/-- The squared gain at the frequency `ω / (2π)` of an accepted witness point. -/
theorem sq_gain_of_pointOk {ω : ℚ} (h : ellipLTI.pointOk allBand ω = true) :
    gain ((ω : ℝ) / (2 * π)) ^ 2 = ellipLTI.sqGainAt 0 0 ω := by
  have h2 : (2 * π * ((ω : ℝ) / (2 * π)) : ℝ) = ω := by field_simp
  rw [gain, hzGain, h2]
  exact (ellipLTI.sq_norm_eq_sqGainAt h 0 0).2.2

/-- **The DC gain is `1`.** -/
theorem gain_zero : gain 0 = 1 := by
  have h := ellipLTI.transferFunction_zero_eq ellip_dc.1
  rw [ellip_dc.2] at h
  simp only [gain, hzGain, mul_zero, Complex.ofReal_zero, zero_mul, h]
  norm_num [Mathlib.Tactic.Matrix.ofLists_apply, Mathlib.Tactic.Matrix.ofList_apply]

/-- **The DC gain is the maximum of the gain** over all frequencies. -/
theorem gain_le_gain_zero (f : ℝ) : gain f ≤ gain 0 := by
  rw [gain_zero]
  have := ellipLTI.norm_le_of_gainLe (i := 0) (j := 0) (γ := 1) zero_le_one
    (by rw [one_pow]; exact ellip_le_one) (mem_allBand (2 * π * f))
  simpa [gain, hzGain] using this

/-- A lower decibel level on the pass band from `ellip_pass_check`. -/
private theorem rpow_le_gain {L : ℚ} (hL : dbGe (8893 / 10000) L = true) {f : ℝ} (h₀ : 0 ≤ f)
    (h₁ : f ≤ 1040000) : (10 : ℝ) ^ ((L : ℝ) / 20) * gain 0 ≤ gain f := by
  rw [gain_zero, mul_one]
  exact ellipLTI.rpow_le_norm_of_gainGe ellip_pass_check.1 hL (mem_passBand h₀ h₁)

/-- **The certified pass-band ripple**: on `[0, 1.04 MHz]` the gain is at most `0.51 dB` below
the DC gain, which is its maximum. -/
theorem passband_ripple {f : ℝ} (h₀ : 0 ≤ f) (h₁ : f ≤ 1040000) :
    (10 : ℝ) ^ (((-(51 / 100) : ℚ) : ℝ) / 20) * gain 0 ≤ gain f :=
  rpow_le_gain ellip_pass_check.2.1 h₀ h₁

/-- **The certified stop-band attenuation**: on `[4.53 MHz, ∞)` the gain is at least `50.65 dB`
below the DC gain. -/
theorem stopband_attenuation {f : ℝ} (h : 4530000 ≤ f) :
    gain f ≤ (10 : ℝ) ^ (((-(5065 / 100) : ℚ) : ℝ) / 20) * gain 0 := by
  rw [gain_zero, mul_one]
  have := ellipLTI.dbLeVerdict_holds 0 0 stopBand (8609 / 1000000000) (-(5065 / 100))
  rw [ellip_stop_check] at this
  exact this _ (mem_stopBand h)

/-- `40 dB` below the DC gain, from the certified `50.65 dB`. -/
private theorem stopband_40 {f : ℝ} (h : 4530000 ≤ f) : gain f ≤ gain 0 / 100 := by
  refine (stopband_attenuation h).trans ?_
  rw [gain_zero, mul_one]
  calc (10 : ℝ) ^ (((-(5065 / 100) : ℚ) : ℝ) / 20) ≤ (10 : ℝ) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; norm_num)
    _ = 1 / 100 := by rw [Real.rpow_neg (by norm_num)]; norm_num

/-! ### The three readings of the normalized bands -/

/-- **Order 3 suffices: ripple relative to the pass-band maximum.** The gain of the order-3
design has its maximum at DC, stays within `1 dB` of that maximum on `[0, 1.04 MHz]`, and is at
least `40 dB` below it on `[4.53 MHz, ∞)`. -/
theorem meets_ripple_reading :
    (∀ f : ℝ, gain f ≤ gain 0) ∧
      (∀ f : ℝ, 0 ≤ f → f ≤ 1040000 → (10 : ℝ) ^ (-1 / 20 : ℝ) * gain 0 ≤ gain f) ∧
      (∀ f : ℝ, 4530000 ≤ f → gain f ≤ gain 0 / 100) := by
  refine ⟨gain_le_gain_zero, fun f h₀ h₁ => ?_, fun f h => stopband_40 h⟩
  have := rpow_le_gain ellip_pass_check.2.2 h₀ h₁
  push_cast at this
  convert this using 3

/-- **Order 3 suffices: within `1 dB` of the DC gain.** On `[0, 1.04 MHz]` the gain of the order-3
design is within `1 dB` of its DC gain, and on `[4.53 MHz, ∞)` it is at least `40 dB` below the
DC gain. -/
theorem meets_dc_reading :
    (∀ f : ℝ, 0 ≤ f → f ≤ 1040000 →
      (10 : ℝ) ^ (-1 / 20 : ℝ) * gain 0 ≤ gain f ∧ gain f ≤ (10 : ℝ) ^ (1 / 20 : ℝ) * gain 0) ∧
      (∀ f : ℝ, 4530000 ≤ f → gain f ≤ gain 0 / 100) := by
  refine ⟨fun f h₀ h₁ => ⟨meets_ripple_reading.2.1 f h₀ h₁, ?_⟩, meets_ripple_reading.2.2⟩
  refine (gain_le_gain_zero f).trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
  exact Real.one_le_rpow (by norm_num) (by norm_num)

/-- **Order 3 suffices: `1.04 MHz` as a lower bound on the half-power frequency.** The gain of
the order-3 design has its maximum at DC, its square on `[0, 1.04 MHz]` is at least half of the
maximum's square, and on `[4.53 MHz, ∞)` it is at least `40 dB` below the maximum. This does not
place the half-power crossing at `1.04 MHz`. -/
theorem meets_halfPower_reading :
    (∀ f : ℝ, gain f ≤ gain 0) ∧
      (∀ f : ℝ, 0 ≤ f → f ≤ 1040000 → gain 0 ^ 2 ≤ 2 * gain f ^ 2) ∧
      (∀ f : ℝ, 4530000 ≤ f → gain f ≤ gain 0 / 100) := by
  refine ⟨gain_le_gain_zero, fun f h₀ h₁ => ?_, fun f h => stopband_40 h⟩
  have h := ellipLTI.le_sq_norm_of_gainGe ellip_pass_check.1 (mem_passBand h₀ h₁)
  rw [gain_zero]
  change ((8893 / 10000 : ℚ) : ℝ) ≤ gain f ^ 2 at h
  push_cast at h
  linarith

/-! ### Rejections: what the design does not meet -/

/-- **A ripple of `0.5 dB` is not met**: at the exact frequency `3497819 / (2π) Hz`, about
`556.70 kHz`, the gain is more than `0.5 dB` below the DC gain. -/
theorem not_ripple_le_half_dB :
    ¬ ∀ f : ℝ, 0 ≤ f → f ≤ 1040000 →
      (10 : ℝ) ^ (((-(1 / 2) : ℚ) : ℝ) / 20) * gain 0 ≤ gain f := by
  intro hall
  obtain ⟨hp, hlt, hdb⟩ := ellip_ripple_witness
  have hf₀ : (0 : ℝ) ≤ ((3497819 : ℚ) : ℝ) / (2 * π) := by positivity
  have hf₁ : ((3497819 : ℚ) : ℝ) / (2 * π) ≤ 1040000 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_gt_three]
  have h := hall _ hf₀ hf₁
  rw [gain_zero, mul_one] at h
  have hsq := sq_gain_of_pointOk hp
  have h2 := (dbLe_eq_true_iff.1 hdb).2
  rw [← sq_ten_rpow] at h2
  have : gain (((3497819 : ℚ) : ℝ) / (2 * π)) ^ 2 < ((10 : ℝ) ^ (((-(1 / 2) : ℚ) : ℝ) / 20)) ^ 2 :=
    hsq ▸ (by exact_mod_cast hlt : ((ellipLTI.sqGainAt 0 0 3497819 : ℚ) : ℝ) < _).trans_le h2
  exact absurd (pow_le_pow_left₀ (by positivity) h 2) (not_le.2 this)

/-- **An attenuation of `50.66 dB` is not met**: at the exact frequency
`54632013 / (2π) Hz`, about `8.695 MHz`, the gain is less than `50.66 dB` below the DC gain. -/
theorem not_attenuation_ge :
    ¬ ∀ f : ℝ, 4530000 ≤ f → gain f ≤ (10 : ℝ) ^ (((-(5066 / 100) : ℚ) : ℝ) / 20) * gain 0 := by
  intro hall
  obtain ⟨hp, hlt, hdb⟩ := ellip_stop_witness
  have hf : (4530000 : ℝ) ≤ ((54632013 : ℚ) : ℝ) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith [Real.pi_lt_d4]
  have h := hall _ hf
  rw [gain_zero, mul_one] at h
  have hsq := sq_gain_of_pointOk hp
  have h2 := (dbGe_eq_true_iff.1 hdb).2
  rw [← sq_ten_rpow] at h2
  have : ((10 : ℝ) ^ (((-(5066 / 100) : ℚ) : ℝ) / 20)) ^ 2 <
      gain (((54632013 : ℚ) : ℝ) / (2 * π)) ^ 2 :=
    hsq ▸ h2.trans_lt (by exact_mod_cast hlt)
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) h 2) (not_le.2 this)

end CslibFrontierTests.TIDA060021Order3
