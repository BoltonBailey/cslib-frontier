/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.NyquistCriterion
public import Mathlib.Analysis.Fourier.LpSpace
import CslibFrontier.Foundations.Analysis.Fourier.InverseIntegral
import Mathlib.MeasureTheory.Function.Holder

/-!
# Matched filters and orthonormal pulses

A transmitter sends each symbol on a copy of a pulse, one symbol period `T` after the last. The
receiver passes the signal through a filter and samples it once per symbol. This file is about the
filter matched to the pulse, whose frequency response is the conjugate of the pulse's spectrum. It
gives the largest signal-to-noise ratio of all filters. It also causes no interference between
symbols exactly when the delayed copies of the pulse are orthonormal, which happens exactly when the
squared magnitude of the spectrum satisfies Nyquist's criterion. The square root raised cosine
pulses are examples.

Pulses and filters are square integrable, and the Fourier transform of a pulse is the one on `L²`.
There is no noise process here: `outputSNR` takes the noise power at the output of the filter to be
`N₀ / 2` times the energy of its frequency response, as for white noise of density `N₀ / 2`.

## Main definitions

* `Cslib.Nyquist.delay`: a square-integrable pulse delayed in time.
* `Cslib.Nyquist.matchedFilter`: the frequency response of the matched filter.
* `Cslib.Nyquist.outputSNR`: the signal-to-noise ratio at the output of a filter.

## Main results

* `Cslib.Nyquist.orthonormal_delay_iff_isNyquistPulse`: the delays of a pulse by the multiples of
  `T` are orthonormal exactly when the pulse followed by its matched filter has zero intersymbol
  interference.
* `Cslib.Nyquist.orthonormal_delay_iff`: they are orthonormal exactly when the copies of the squared
  magnitude of the spectrum, shifted by the multiples of `1 / T`, add up to `T`.
* `Cslib.Nyquist.outputSNR_le`: no filter has a signal-to-noise ratio above `2 E / N₀`, where `E` is
  the energy of the signal.
* `Cslib.Nyquist.outputSNR_eq_iff`: exactly the nonzero multiples of the matched filter attain it.
* `Cslib.Nyquist.orthonormal_delay_sqrt_raisedCosine`: the square root raised cosine pulses have
  orthonormal delays for every roll-off factor from `0` to `1`.

## References

* [R. Gallager, *Principles of Digital Communications I*, lecture notes][Gallager2006],
  Section 6.3.2, pp. 178-179: Theorem 6.3.2 on orthonormal shifts.
* [J. G. Proakis and M. Salehi, *Digital Communications*, fifth edition][ProakisSalehi2008],
  Section 4.2-2, pp. 179-181: the matched filter (4.2-50) and its signal-to-noise ratio (4.2-51) to
  (4.2-55); Section 9.2-1, pp. 608-609: the square root raised cosine filters (9.2-28) and (9.2-29).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped FourierTransform ComplexConjugate ENNReal SchwartzMap

namespace Cslib.Nyquist

local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

variable {S H : ℝ → ℂ} {T β N₀ : ℝ}

/-- The square-integrable pulse `p` delayed by `a`. It is Mathlib's translation action on `Lp`, at
`-a`. -/
noncomputable def delay (a : ℝ) (p : L²) : L² :=
  Lp.compMeasurePreserving (· - a) (measurePreserving_sub_right volume a) p

/-- The frequency response of the filter matched to a signal with spectrum `S`, for sampling at time
`t`: the conjugate of `S`, delayed by `t`. -/
noncomputable def matchedFilter (S : ℝ → ℂ) (t f : ℝ) : ℂ := 𝐞 (-(t * f)) • conj (S f)

/-- The signal-to-noise ratio at time `t` when a signal with spectrum `S` in white noise of density
`N₀ / 2` passes through a filter with frequency response `H`: the squared magnitude of the filtered
signal at `t`, over the noise power `N₀ / 2 * ∫ ‖H f‖ ^ 2`. It is `0` when the noise power is `0`,
as for the zero filter. -/
noncomputable def outputSNR (N₀ : ℝ) (S H : ℝ → ℂ) (t : ℝ) : ℝ :=
  ‖𝓕⁻ (fun f => H f * S f) t‖ ^ 2 / (N₀ / 2 * ∫ f, ‖H f‖ ^ 2)

/-- The matched filter of `S` at time `t` is the spectrum of `s ↦ conj (x (t - s))`, where `x` is
the signal with spectrum `S`. -/
theorem conj_fourierInv_matchedFilter (S : ℝ → ℂ) (t s : ℝ) :
    conj (𝓕⁻ (matchedFilter S t) s) = 𝓕⁻ S (t - s) := by
  rw [ForMathlib.Analysis.Fourier.fourierInv_apply, ForMathlib.Analysis.Fourier.fourierInv_apply,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp only [matchedFilter, Circle.smul_def, smul_eq_mul, map_mul, Complex.conj_conj,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul]
  congr 3
  ring

private theorem fourierInv_matchedFilter_mul (S : ℝ → ℂ) (t s : ℝ) :
    𝓕⁻ (fun f => matchedFilter S t f * S f) (t + s) = 𝓕⁻ (fun f => ((‖S f‖ ^ 2 : ℝ) : ℂ)) s := by
  simp only [Real.fourierInv_eq', matchedFilter, Circle.smul_def, smul_eq_mul]
  congr 1 with f
  rw [Real.fourierChar_apply, Complex.ofReal_pow, ← Complex.conj_mul', mul_assoc, mul_assoc,
    ← mul_assoc (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
  congr 2
  simp
  ring

/-- Delaying a pulse multiplies its spectrum by a phase. -/
private theorem fourier_delay (a : ℝ) (p : L²) :
    𝓕 (delay a p) =ᵐ[volume] fun f => 𝐞 (-(a * f)) • 𝓕 p f := by
  have hφ : MemLp (fun f : ℝ => (𝐞 (-(a * f)) : ℂ)) ∞ :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun f => by simp)
  have key : 𝓕 (delay a p) = (hφ.toLp _ • 𝓕 p : L²) := by
    refine DenseRange.induction_on (p := fun p => 𝓕 (delay a p) =
      (hφ.toLp _ • 𝓕 p : L²))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) p (isClosed_eq ?_ ?_) ?_
    · exact (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp
        (Lp.isometry_compMeasurePreserving _).continuous
    · exact (((ContinuousLinearMap.lsmul ℂ ℂ).holderL volume ∞ 2 2) (hφ.toLp _)).continuous.comp
        (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
    · intro g
      have h₁ : delay a (g.toLp 2) = (g.compSubConstCLM ℂ a).toLp 2 := by
        refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ _).trans ?_)
        refine ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
          (g.coeFn_toLp two_ne_zero)).trans ?_
        exact ((g.compSubConstCLM ℂ a).coeFn_toLp two_ne_zero).symm
      change 𝓕 (delay a (g.toLp 2)) = (hφ.toLp _ • 𝓕 (g.toLp 2) : L²)
      rw [h₁, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hφ.toLp _) ((𝓕 g).toLp 2), hφ.coeFn_toLp,
        (𝓕 g).coeFn_toLp two_ne_zero, (𝓕 (g.compSubConstCLM ℂ a)).coeFn_toLp two_ne_zero]
        with f h₂ h₃ h₄ h₅
      rw [h₂, h₅, Pi.smul_apply', h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      have := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume
        (innerₗ ℝ) (g : ℝ → ℂ) (-a)) f
      simpa [Real.fourier_eq, VectorFourier.fourierIntegral, sub_eq_add_neg, Function.comp_def,
        Circle.smul_def, mul_comm] using this
  rw [key]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hφ.toLp _) (𝓕 p), hφ.coeFn_toLp] with f h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]
  rfl

private theorem inner_delay (a b : ℝ) (p : L²) :
    inner ℂ (delay a p) (delay b p) = 𝓕⁻ (fun f => ((‖(𝓕 p : L²) f‖ ^ 2 : ℝ) : ℂ)) (a - b) := by
  rw [← Lp.inner_fourier_eq, L2.inner_def, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [fourier_delay a p, fourier_delay b p] with f h₁ h₂
  rw [h₁, h₂, Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, RCLike.inner_apply, map_mul,
    ← Complex.exp_conj]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 1
  · congr 1
    simp [Complex.conj_ofNat]
    ring
  · ring

/-- **Orthonormal shifts and intersymbol interference.** The delays of a pulse by the multiples of
`T` are orthonormal exactly when the pulse, received through its matched filter and sampled from
time `t` on, has zero intersymbol interference. -/
theorem orthonormal_delay_iff_isNyquistPulse (p : L²) (T t : ℝ) :
    Orthonormal ℂ (fun k : ℤ => delay (k * T) p) ↔
      IsNyquistPulse T fun s =>
        𝓕⁻ (fun f => matchedFilter (𝓕 p : L²) t f * (𝓕 p : L²) f) (t + s) := by
  simp only [fourierInv_matchedFilter_mul, orthonormal_iff_ite, inner_delay, IsNyquistPulse]
  have shift (n k : ℤ) : (n * T - k * T : ℝ) = (n - k : ℤ) * T := by push_cast; ring
  simp only [shift]
  refine ⟨fun h k => by simpa using h k 0, fun h i j => ?_⟩
  simp only [h, sub_eq_zero]

/-- **Orthonormal shifts and the spectrum.** The delays of a pulse by the multiples of `T` are
orthonormal exactly when the squared magnitude of its spectrum satisfies Nyquist's criterion. -/
theorem orthonormal_delay_iff (p : L²) (hT : 0 < T) :
    Orthonormal ℂ (fun k : ℤ => delay (k * T) p) ↔
      ∀ᵐ f : ℝ, ∑' m : ℤ, ‖(𝓕 p : L²) (f + m / T)‖ ^ 2 = T := by
  have hp : Integrable fun f => ((‖(𝓕 p : L²) f‖ ^ 2 : ℝ) : ℂ) :=
    ((Lp.memLp (𝓕 p : L²)).integrable_norm_pow two_ne_zero).ofReal
  rw [orthonormal_delay_iff_isNyquistPulse p T 0]
  simp only [fourierInv_matchedFilter_mul]
  rw [isNyquistPulse_fourierInv_iff hp hT]
  norm_cast

/-- The matched filter of a square-integrable signal is square integrable, so `outputSNR_eq_iff`
applies to it. -/
theorem memLp_matchedFilter (hS : MemLp S 2) (t : ℝ) : MemLp (matchedFilter S t) 2 := by
  refine hS.of_le ?_ (.of_forall fun f => by simp [matchedFilter, Circle.norm_smul])
  have phase : AEStronglyMeasurable fun f : ℝ => (𝐞 (-(t * f)) : ℂ) := by fun_prop
  exact phase.smul (Complex.continuous_conj.comp_aestronglyMeasurable hS.aestronglyMeasurable)

private theorem integral_norm_sq_eq {G : ℝ → ℂ} (hG : MemLp G 2) :
    ∫ f, ‖G f‖ ^ 2 = ‖hG.toLp G‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with f h
  rw [h, inner_self_eq_norm_sq]

private theorem fourierInv_eq_inner (hS : MemLp S 2) (hH : MemLp H 2) (t : ℝ) :
    𝓕⁻ (fun f => H f * S f) t =
      inner ℂ ((memLp_matchedFilter hS t).toLp _) (hH.toLp H) := by
  rw [L2.inner_def, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [hH.coeFn_toLp, (memLp_matchedFilter hS t).coeFn_toLp] with f h₁ h₂
  rw [h₁, h₂]
  simp only [matchedFilter, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul,
    RCLike.inner_apply, map_mul, ← Complex.exp_conj, Complex.conj_conj]
  rw [mul_left_comm]
  congr 2
  simp [Complex.conj_ofNat]

private theorem outputSNR_eq (hS : MemLp S 2) (hH : MemLp H 2) (t : ℝ) :
    outputSNR N₀ S H t =
      ‖inner ℂ ((memLp_matchedFilter hS t).toLp _) (hH.toLp H)‖ ^ 2 /
        (N₀ / 2 * ‖hH.toLp H‖ ^ 2) := by
  rw [outputSNR, fourierInv_eq_inner hS hH, integral_norm_sq_eq hH]

private theorem integral_eq (hS : MemLp S 2) (t : ℝ) :
    ∫ f, ‖S f‖ ^ 2 = ‖(memLp_matchedFilter hS t).toLp _‖ ^ 2 := by
  rw [← integral_norm_sq_eq]
  simp [matchedFilter, Circle.norm_smul]

/-- **The matched filter bound.** No square-integrable filter has a signal-to-noise ratio
above `2 E / N₀`, where `E = ∫ ‖S f‖ ^ 2` is the energy of the signal. -/
theorem outputSNR_le (hN : 0 < N₀) (hS : MemLp S 2) (hH : MemLp H 2) (t : ℝ) :
    outputSNR N₀ S H t ≤ 2 * (∫ f, ‖S f‖ ^ 2) / N₀ := by
  rw [outputSNR_eq hS hH, integral_eq hS t]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  calc
    _ ≤ (‖(memLp_matchedFilter hS t).toLp _‖ * ‖hH.toLp H‖) ^ 2 := by
      gcongr
      exact norm_inner_le_norm _ _
    _ = _ := by field_simp

/-- **The matched filter is optimal, and it is the only optimal filter up to a factor.** -/
theorem outputSNR_eq_iff (hN : 0 < N₀) (hS : MemLp S 2) (hH : MemLp H 2)
    (h₀ : ¬ S =ᵐ[volume] 0) (t : ℝ) :
    outputSNR N₀ S H t = 2 * (∫ f, ‖S f‖ ^ 2) / N₀ ↔
      ∃ α : ℂ, α ≠ 0 ∧ H =ᵐ[volume] α • matchedFilter S t := by
  have hM := memLp_matchedFilter hS t
  have hu : hM.toLp _ ≠ 0 := by
    refine fun h => h₀ (((Lp.eq_zero_iff_ae_eq_zero.mp h).symm.trans hM.coeFn_toLp).symm.mono
      fun f hf => ?_)
    simpa [matchedFilter, Circle.smul_def] using hf
  have hα (α : ℂ) : H =ᵐ[volume] α • matchedFilter S t ↔ hH.toLp H = α • hM.toLp _ := by
    rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
  simp only [hα, outputSNR_eq hS hH, integral_eq hS t]
  rcases eq_or_ne (hH.toLp H) 0 with hv | hv
  · have := norm_pos_iff.mpr hu
    have : 0 < 2 * ‖hM.toLp _‖ ^ 2 / N₀ := by positivity
    simp only [hv, inner_zero_right, norm_zero]
    refine iff_of_false (by simpa using this.ne) ?_
    rintro ⟨α, h, h'⟩
    exact (smul_ne_zero h hu) h'.symm
  · rw [← norm_inner_eq_norm_iff hu hv, ← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
    have := norm_pos_iff.mpr hv
    rw [div_eq_iff (by positivity)]
    refine Eq.congr_right ?_
    field_simp

/-- The square root of the raised cosine spectrum is square integrable. -/
theorem memLp_sqrt_raisedCosine (β T : ℝ) :
    MemLp (fun f => (√(raisedCosine β T f) : ℂ)) 2 := by
  have h := integrable_raisedCosine β T
  have meas : AEStronglyMeasurable fun f => (√(raisedCosine β T f) : ℂ) :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      h.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm meas).mpr (h.pos_part.congr (.of_forall fun f => ?_))
  rcases le_total 0 (raisedCosine β T f) with h | h
  · simp [Real.sq_sqrt h, h]
  · simp [Real.sqrt_eq_zero_of_nonpos h, h]

/-- **Square root raised cosine pulses.** The pulse whose spectrum is the square root of the raised
cosine has orthonormal delays by the multiples of `T`. So a transmitter with this pulse and a
receiver with its matched filter have zero intersymbol interference together. -/
theorem orthonormal_delay_sqrt_raisedCosine (hT : 0 < T) (h₀ : 0 ≤ β) (h₁ : β ≤ 1) :
    Orthonormal ℂ fun k : ℤ =>
      delay (k * T) (𝓕⁻ ((memLp_sqrt_raisedCosine β T).toLp _ : L²)) := by
  have nonneg (f : ℝ) : 0 ≤ raisedCosine β T f := by
    have h := Real.neg_one_le_cos (Real.pi * T / β * (|f| - (1 - β) / (2 * T)))
    rw [raisedCosine]
    split_ifs
    · exact hT.le
    · exact mul_nonneg (by positivity) (by linarith)
    · rfl
  rw [orthonormal_delay_iff_isNyquistPulse _ T 0]
  simp only [fourierInv_matchedFilter_mul, FourierTransform.fourier_fourierInv_eq]
  convert isNyquistPulse_raisedCosine hT h₀ h₁ using 1
  funext s
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_sqrt_raisedCosine β T).coeFn_toLp] with f h
  rw [h]
  simp [Real.sq_sqrt (nonneg f)]

end Cslib.Nyquist
