/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.SpectralDensity
public import Mathlib.Probability.HasLaw
import CslibFrontier.Foundations.Analysis.Fourier.MatchedFilter
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# White Gaussian noise

The noise in a receiver is often modelled as a stationary Gaussian process whose power spectral
density is constant. No process has a nonzero constant density at all frequencies, because the
density is integrable. So white noise is defined here with respect to a bandwidth `W`, as in the
source: the density is `N₀ / 2` at the frequencies up to `W`, and it is not specified above `W`.

A receiver only sees integrals of the noise against signals. For signals that are bandlimited to
`W`, these integrals are jointly Gaussian, and their covariances are `N₀ / 2` times the inner
products of the signals. So the noise at the output of a filter has the power that
`Cslib.Nyquist.outputSNR` assumes, and the matched filter bound holds for a noise process.

## Main definitions

* `Cslib.IsWhiteNoise`: white Gaussian noise with respect to a bandwidth.
* `Cslib.IsBandlimited`: integrable signals that are bandlimited.

## Main results

* `Cslib.exists_isWhiteNoise`: white noise exists for every bandwidth.
* `Cslib.exists_isBandlimited_ne_zero`: there are nonzero signals that are bandlimited to `W > 0`.
* `Cslib.IsWhiteNoise.isGaussianProcess_integral`,
  `Cslib.IsWhiteNoise.covariance_integral`: the integrals of white noise are jointly
  Gaussian, with covariances `N₀ / 2` times the inner products of the signals.
* `Cslib.IsWhiteNoise.hasLaw_integral`: the law of one integral.
* `Cslib.IsWhiteNoise.ae_integrable_mul`: the integrals exist almost surely.
* `Cslib.IsWhiteNoise.iIndepFun_integral`: the integrals against orthogonal signals are
  independent.
* `Cslib.IsWhiteNoise.variance_filter`: the variance of the noise at the output of a filter.
* `Cslib.IsWhiteNoise.sq_norm_div_variance_le`: the matched filter bound for this ratio.

## Implementation notes

`IsWhiteNoise` does not ask for stationarity in law. This follows from the other conditions, because
the process is Gaussian and centered and its covariances depend only on the time difference, but it
is not proved here.

## References

* [A. Lapidoth, *A Foundation in Digital Communication*, second edition][Lapidoth2017],
  Section 25.15.1, pp. 603-606: Definition 25.15.1 (white Gaussian noise) and Proposition 25.15.2
  (its integrals); Proposition 6.4.10, p. 89 (bandlimited signals).
-/

public section

open MeasureTheory ProbabilityTheory Set Function
open scoped FourierTransform ComplexConjugate ENNReal SchwartzMap

namespace Cslib

open ForMathlib.ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X N : ℝ → Ω → ℝ}
  {S s s₁ s₂ h : ℝ → ℝ} {N₀ W : ℝ}

/-- `N` is white Gaussian noise of double-sided power spectral density `N₀ / 2` with respect to the
bandwidth `W`: a jointly measurable centered Gaussian process with a power spectral density that is
`N₀ / 2` at the frequencies up to `W`. -/
structure IsWhiteNoise (N : ℝ → Ω → ℝ) (N₀ W : ℝ) (P : Measure Ω) : Prop where
  /-- The process is Gaussian. -/
  isGaussianProcess : IsGaussianProcess N P
  /-- The process is jointly measurable. -/
  measurable : Measurable (uncurry N)
  /-- The process is centered. -/
  integral_eq_zero : ∀ t, ∫ ω, N t ω ∂P = 0
  /-- The process has a power spectral density that is `N₀ / 2` up to `W`. -/
  exists_density : ∃ S, HasPowerSpectralDensity N S P ∧ ∀ f, |f| ≤ W → S f = N₀ / 2

/-- White noise exists for every nonnegative `N₀` and every bandwidth `W`. -/
theorem exists_isWhiteNoise (h₀ : 0 ≤ N₀) (W : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ → Ω → ℝ),
      IsWhiteNoise N N₀ W P := by
  let S : ℝ → ℝ := (Icc (-W) W).indicator fun _ => N₀ / 2
  have hS (f : ℝ) : S f = if |f| ≤ W then N₀ / 2 else 0 := by
    simp [S, indicator_apply, abs_le]
  obtain ⟨Ω, _, P, N, hN, hm, h, hd⟩ := exists_hasPowerSpectralDensity (S := S)
    (fun f => by rw [hS]; split_ifs <;> positivity) (fun f => by simp only [hS, abs_neg])
    ((integrable_indicator_iff measurableSet_Icc).2 (by simp))
  exact ⟨Ω, _, P, N, hN, hm, h, S, hd, fun f hf => by rw [hS, ite_eq_left hf]⟩

/-- `s` is an integrable signal that is bandlimited to `W`: it is continuous, and its Fourier
transform is zero at the frequencies above `W`. -/
structure IsBandlimited (s : ℝ → ℝ) (W : ℝ) : Prop where
  /-- The signal is continuous. -/
  continuous : Continuous s
  /-- The signal is integrable. -/
  integrable : Integrable s
  /-- The Fourier transform is zero above `W`. -/
  fourier_eq_zero : ∀ f, W < |f| → 𝓕 (fun t => (s t : ℂ)) f = 0

/-- There are nonzero signals that are bandlimited to `W`: the inverse Fourier transform of a smooth
bump on `[-W, W]`, which is real because it is an autocovariance function. -/
theorem exists_isBandlimited_ne_zero (hW : 0 < W) : ∃ s, IsBandlimited s W ∧ s ≠ 0 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨W / 2, W, by positivity, by linarith⟩
  have hφ : HasCompactSupport fun f => (φ f : ℂ) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  let g : 𝓢(ℝ, ℂ) := hφ.toSchwartzMap (Complex.ofRealCLM.contDiff.comp φ.contDiff)
  have hg (f : ℝ) : g f = φ f := rfl
  obtain ⟨Ω, _, P, X, -, -, -, hX⟩ := exists_hasPowerSpectralDensity (S := φ) (fun _ => φ.nonneg)
    φ.neg (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
  have hs (t : ℝ) : (cov[X t, X 0; P] : ℂ) = (𝓕⁻ g) t := by
    rw [hX.covariance_eq, sub_zero, SchwartzMap.fourierInv_coe]
    rfl
  have hF : 𝓕 (fun t => (cov[X t, X 0; P] : ℂ)) = g := by
    simp only [hs]
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have hre : (fun t => cov[X t, X 0; P]) = fun t => ((𝓕⁻ g) t).re :=
    funext fun t => by rw [← hs, Complex.ofReal_re]
  refine ⟨fun t => cov[X t, X 0; P], ⟨?_, ?_, fun f hf => ?_⟩, fun h => ?_⟩
  · rw [hre]
    exact Complex.continuous_re.comp (𝓕⁻ g).continuous
  · rw [hre]
    exact (𝓕⁻ g).integrable.re
  · rw [hF]
    have : f ∉ support φ := by simpa [φ.support_eq, φ] using hf.le
    rw [hg, notMem_support.1 this, Complex.ofReal_zero]
  · have h' := congrFun hF 0
    simp only [show ∀ t, cov[X t, X 0; P] = 0 from congrFun h] at h'
    rw [hg, φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)] at h'
    simp [Real.fourier_eq] at h'

namespace IsBandlimited

/-- A bandlimited signal that is reversed and delayed is bandlimited. -/
theorem comp_sub_left (hs : IsBandlimited s W) (a : ℝ) :
    IsBandlimited (fun t => s (a - t)) W where
  continuous := by have := hs.continuous; fun_prop
  integrable := hs.integrable.comp_sub_left a
  fourier_eq_zero f hf := by
    have h : 𝓕 (fun t => (s (a - t) : ℂ)) f =
        (𝐞 (-(a * f)) : ℂ) * 𝓕 (fun t => (s t : ℂ)) (-f) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
        ← integral_sub_left_eq_self _ volume a]
      congr 1 with t
      simp only [sub_sub_cancel, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ← mul_assoc,
        ← Complex.exp_add]
      congr 2
      simp
      ring
    rw [h, hs.fourier_eq_zero _ (by rwa [abs_neg]), mul_zero]

private theorem continuous_fourier_and_hasCompactSupport (hs : IsBandlimited s W) :
    Continuous (𝓕 fun t => (s t : ℂ)) ∧ HasCompactSupport (𝓕 fun t => (s t : ℂ)) := by
  refine ⟨VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hs.integrable.ofReal, .intro (isCompact_Icc (a := -W) (b := W))
    fun f hf => hs.fourier_eq_zero f ?_⟩
  contrapose! hf
  exact abs_le.1 hf

private theorem integrable_fourier (hs : IsBandlimited s W) :
    Integrable (𝓕 fun t => (s t : ℂ)) :=
  let ⟨h, h'⟩ := hs.continuous_fourier_and_hasCompactSupport
  h.integrable_of_hasCompactSupport h'

/-- The Fourier transform of a bandlimited signal is square integrable. -/
theorem memLp_fourier (hs : IsBandlimited s W) : MemLp (𝓕 fun t => (s t : ℂ)) 2 :=
  let ⟨h, h'⟩ := hs.continuous_fourier_and_hasCompactSupport
  h.memLp_of_hasCompactSupport h'

/-- Parseval's theorem for bandlimited signals. -/
private theorem integral_fourier_mul_conj (hs₁ : IsBandlimited s₁ W) (hs₂ : IsBandlimited s₂ W) :
    ∫ f, 𝓕 (fun t => (s₁ t : ℂ)) f * conj (𝓕 (fun t => (s₂ t : ℂ)) f) =
      ((∫ t, s₁ t * s₂ t : ℝ) : ℂ) := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner (hs₁.integrable.ofReal (𝕜 := ℂ))
    (g := fun f => conj (𝓕 (fun t => (s₂ t : ℂ)) f))
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hs₂.integrable_fourier)
  have inv : 𝓕⁻ (𝓕 fun t => (s₂ t : ℂ)) = fun t => (s₂ t : ℂ) :=
    (Complex.continuous_ofReal.comp hs₂.continuous).fourierInv_fourier_eq
      hs₂.integrable.ofReal hs₂.integrable_fourier
  refine h.trans ?_
  rw [← integral_complex_ofReal]
  congr 1 with t
  have : VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ).flip
      (fun f => conj (𝓕 (fun t => (s₂ t : ℂ)) f)) t = conj (𝓕⁻ (𝓕 fun t => (s₂ t : ℂ)) t) := by
    rw [Real.fourierInv_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun f => ?_)
    simp [Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, Complex.conj_ofNat, mul_comm]
  rw [this, inv]
  simp

/-- The product of a bandlimited signal and an integrable signal is integrable. -/
theorem integrable_mul (hs₁ : IsBandlimited s₁ W) (hs₂ : Integrable s₂) :
    Integrable fun t => s₁ t * s₂ t := by
  refine hs₂.bdd_mul (c := ∫ f, ‖𝓕 (fun t => (s₁ t : ℂ)) f‖)
    hs₁.continuous.aestronglyMeasurable (.of_forall fun t => ?_)
  have inv := congrFun ((Complex.continuous_ofReal.comp hs₁.continuous).fourierInv_fourier_eq
    hs₁.integrable.ofReal hs₁.integrable_fourier) t
  rw [← Complex.norm_real, ← show _ = (s₁ t : ℂ) from inv,
    Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- The difference of two bandlimited signals is bandlimited. -/
theorem sub (hs₁ : IsBandlimited s₁ W) (hs₂ : IsBandlimited s₂ W) :
    IsBandlimited (fun t => s₁ t - s₂ t) W where
  continuous := hs₁.continuous.sub hs₂.continuous
  integrable := hs₁.integrable.sub hs₂.integrable
  fourier_eq_zero f hf := by
    have h₁ := hs₁.fourier_eq_zero f hf
    have h₂ := hs₂.fourier_eq_zero f hf
    rw [Real.fourier_eq] at h₁ h₂ ⊢
    simp only [Complex.ofReal_sub, smul_sub]
    rw [integral_sub, h₁, h₂, sub_zero]
    · exact (Real.fourierIntegral_convergent_iff f).2 hs₁.integrable.ofReal
    · exact (Real.fourierIntegral_convergent_iff f).2 hs₂.integrable.ofReal

/-- A nonzero bandlimited signal has positive energy. -/
theorem integral_sq_pos (hs : IsBandlimited s W) (h : s ≠ 0) : 0 < ∫ t, s t ^ 2 := by
  obtain ⟨t, ht⟩ := Function.ne_iff.1 h
  exact integral_pos_of_integrable_nonneg_ne_zero (hs.continuous.pow 2)
    (by simpa only [sq] using hs.integrable_mul hs.integrable) (fun t => sq_nonneg (s t))
    (pow_ne_zero 2 ht)

end IsBandlimited

namespace IsWhiteNoise

/-- The integral of white noise against an integrable signal exists almost surely. -/
theorem ae_integrable_mul (hN : IsWhiteNoise N N₀ W P) (hs : Integrable s) :
    ∀ᵐ ω ∂P, Integrable fun t => s t * N t ω := by
  obtain ⟨S, hS, -⟩ := hN.exists_density
  have := hN.isGaussianProcess.isProbabilityMeasure
  have hlaw (t : ℝ) : P.map (N t) = gaussianReal 0 (∫ ω, N 0 ω ^ 2 ∂P).toNNReal := by
    rw [(hN.isGaussianProcess.hasGaussianLaw_eval t).map_eq_gaussianReal, hN.integral_eq_zero,
      variance_of_integral_eq_zero (hS.memLp t).aemeasurable (hN.integral_eq_zero t),
      hS.integral_sq_eq t 0]
  refine ae_integrable_mul_process
    (C := ∫ x, |x| ∂gaussianReal 0 (∫ ω, N 0 ω ^ 2 ∂P).toNNReal)
    hN.measurable.aestronglyMeasurable (fun t => (hS.memLp t).integrable one_le_two)
    (fun t => le_of_eq ?_) hs
  rw [← hlaw t, integral_map (hS.memLp t).aemeasurable (by fun_prop)]

/-- The integrals of white noise against bandlimited signals have covariance `N₀ / 2` times the
inner product of the signals. -/
theorem covariance_integral (hN : IsWhiteNoise N N₀ W P) (hs₁ : IsBandlimited s₁ W)
    (hs₂ : IsBandlimited s₂ W) :
    cov[fun ω => ∫ t, s₁ t * N t ω, fun ω => ∫ t, s₂ t * N t ω; P] =
      N₀ / 2 * ∫ t, s₁ t * s₂ t := by
  obtain ⟨S, hS, hW⟩ := hN.exists_density
  have := hN.isGaussianProcess.isProbabilityMeasure
  apply Complex.ofReal_injective
  rw [hS.covariance_integral hN.measurable hs₁.integrable hs₂.integrable, Complex.ofReal_mul,
    ← hs₁.integral_fourier_mul_conj hs₂, ← integral_const_mul]
  congr 1 with f
  rcases le_or_gt |f| W with hf | hf
  · rw [hW f hf, mul_assoc]
  · simp [hs₁.fourier_eq_zero f hf]

/-- The integrals of white noise against integrable signals are jointly Gaussian. -/
theorem isGaussianProcess_integral (hN : IsWhiteNoise N N₀ W P) {s : ι → ℝ → ℝ}
    (hs : ∀ i, Integrable (s i)) : IsGaussianProcess (fun i ω => ∫ t, s i t * N t ω) P := by
  obtain ⟨S, hS, -⟩ := hN.exists_density
  have := hN.isGaussianProcess.isProbabilityMeasure
  exact (IsGaussianProcess.sumElim_integral hN.isGaussianProcess hN.measurable
    (fun t => (hS.integral_sq_eq t 0).le) hs).comp_right Sum.inr

/-- **The law of a white noise functional.** The integral of white noise against a bandlimited
signal is a centered Gaussian random variable. Its variance is `N₀ / 2` times the energy of the
signal. -/
theorem hasLaw_integral (hN : IsWhiteNoise N N₀ W P) (hs : IsBandlimited s W) :
    HasLaw (fun ω => ∫ t, s t * N t ω) (gaussianReal 0 (N₀ / 2 * ∫ t, s t ^ 2).toNNReal) P := by
  have h := (hN.isGaussianProcess_integral fun _ : Unit => hs.integrable).hasGaussianLaw_eval ()
  refine ⟨h.aemeasurable, ?_⟩
  obtain ⟨S, hS, -⟩ := hN.exists_density
  have := hN.isGaussianProcess.isProbabilityMeasure
  rw [h.map_eq_gaussianReal, integral_integral_process hS.memLp hN.measurable
    (fun t => (hS.integral_sq_eq t 0).le) hs.integrable, ← covariance_self h.aemeasurable,
    hN.covariance_integral hs hs]
  simp [hN.integral_eq_zero, sq]

/-- **White noise in orthogonal coordinates.** The integrals of white noise against orthogonal
bandlimited signals are independent. If the signals are orthonormal, then each integral has variance
`N₀ / 2`, by `hasLaw_integral`. -/
theorem iIndepFun_integral (hN : IsWhiteNoise N N₀ W P) {s : ι → ℝ → ℝ}
    (hs : ∀ i, IsBandlimited (s i) W) (ho : ∀ i j, i ≠ j → ∫ t, s i t * s j t = 0) :
    iIndepFun (fun i ω => ∫ t, s i t * N t ω) P := by
  rw [iIndepFun_iff_finset]
  intro I
  refine ((hN.isGaussianProcess_integral fun i => (hs i).integrable).hasGaussianLaw
    I).iIndepFun_of_covariance_eq_zero fun i j hij => ?_
  refine (hN.covariance_integral (hs i) (hs j)).trans ?_
  rw [ho i j (Subtype.coe_injective.ne hij), mul_zero]

/-- The noise at the output of a bandlimited filter with impulse response `h` has variance `N₀ / 2`
times the energy of the frequency response, at every time. -/
theorem variance_filter (hN : IsWhiteNoise N N₀ W P) (hh : IsBandlimited h W) (t : ℝ) :
    Var[fun ω => ∫ u, h (t - u) * N u ω; P] =
      N₀ / 2 * ∫ f, ‖𝓕 (fun u => (h u : ℂ)) f‖ ^ 2 := by
  have hr := hh.comp_sub_left t
  have hae := ((hN.isGaussianProcess_integral fun _ : Unit => hr.integrable).hasGaussianLaw_eval
    ()).aemeasurable
  rw [← covariance_self hae, hN.covariance_integral hr hr,
    integral_sub_left_eq_self (fun u => h u * h u) volume t]
  congr 1
  apply Complex.ofReal_injective
  rw [← hh.integral_fourier_mul_conj hh, ← integral_complex_ofReal]
  congr 1 with f
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **The signal-to-noise ratio in white noise.** For a filter with a bandlimited impulse response
`h`, `Cslib.Nyquist.outputSNR` is the squared magnitude of the filtered signal at time `t` over the
variance of the filtered noise. Here `A` is the spectrum of the signal. -/
private theorem outputSNR_eq (hN : IsWhiteNoise N N₀ W P) (hh : IsBandlimited h W) (A : ℝ → ℂ)
    (t : ℝ) :
    Cslib.Nyquist.outputSNR N₀ A (𝓕 fun u => (h u : ℂ)) t =
      ‖𝓕⁻ (fun f => 𝓕 (fun u => (h u : ℂ)) f * A f) t‖ ^ 2 /
        Var[fun ω => ∫ u, h (t - u) * N u ω; P] := by
  rw [hN.variance_filter hh, Cslib.Nyquist.outputSNR]

/-- **The matched filter bound in white noise.** For every filter with a bandlimited impulse
response, the squared magnitude of the filtered signal over the variance of the filtered noise is at
most `2 E / N₀`, where `E` is the energy of the signal. -/
theorem sq_norm_div_variance_le (hN : IsWhiteNoise N N₀ W P) (h₀ : 0 < N₀)
    (hh : IsBandlimited h W) {A : ℝ → ℂ} (hA : MemLp A 2) (t : ℝ) :
    ‖𝓕⁻ (fun f => 𝓕 (fun u => (h u : ℂ)) f * A f) t‖ ^ 2 /
        Var[fun ω => ∫ u, h (t - u) * N u ω; P] ≤ 2 * (∫ f, ‖A f‖ ^ 2) / N₀ := by
  rw [← hN.outputSNR_eq hh]
  exact Nyquist.outputSNR_le h₀ hA hh.memLp_fourier t

end IsWhiteNoise

end Cslib
