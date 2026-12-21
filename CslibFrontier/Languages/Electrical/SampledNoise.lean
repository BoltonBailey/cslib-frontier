/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NoiseFloor
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Probability.Distinguishing.CovarianceFloor

/-!
# From a floor on the noise spectrum to a floor on the covariance of the samples

An analog-to-digital converter samples a noise voltage `d` times at the rate `f_s`. If the noise
is a stationary process with one-sided power spectral density `S`, the covariance of the samples
`i` and `j` is `K i j = ∫_{f ≥ 0} S f cos (2 π f (i - j) / f_s) df` (Wiener–Khinchin). We take
that formula, with `S ≥ 0` integrable on `[0, ∞)`, as the **sampling model**
(`Cslib.Electrical.WienerKhinchin`): ideal point samples, and no theory of stochastic processes.
The samples of one trace are the vector that the attacker records at the tap; quantization by the
converter is a function of that vector, so it is post-processing.

If `S ≥ s` on `(0, f_s / 2]`, then `K - (s f_s / 2) I` is positive semidefinite
(`Cslib.Electrical.WienerKhinchin.posSemidef_sub`). For `x ∈ ℝ^d`, with `w = 2 π f / f_s`,
`Σ_{i,j} x_i K i j x_j = ∫_{f ≥ 0} S f q f df`, where
`q f = Σ_{i,j} x_i x_j cos (w (i - j)) = (Σ_i x_i cos (w i))² + (Σ_i x_i sin (w i))² ≥ 0`.
Dropping the frequencies above `f_s / 2` and bounding `S` below by `s` leaves
`s Σ_{i,j} x_i x_j ∫_0^{f_s / 2} cos (2 π f (i - j) / f_s) df = s (f_s / 2) ‖x‖²`: the integral
is `f_s / 2` for `i = j` and `0` otherwise, since `sin (π (i - j)) = 0`.

## Conventions

The densities are one-sided, as in `CslibFrontier.Languages.Electrical.NoiseFloor`. A floor of
level `s` on the one-sided band `[0, f_s / 2]` gives the variance floor `σ²_min = s f_s / 2`; for
the two-sided density `s / 2` on `[-f_s / 2, f_s / 2]`, the same number is `(s / 2) f_s`. The band
must reach `f_s / 2`: a floor on a narrower band bounds nothing for the raw samples, since the
attacker need not filter them.

## Main definitions

* `Cslib.Electrical.WienerKhinchin`: the sampling model, a hypothesis.

## Main results

* `Cslib.Electrical.WienerKhinchin.bandLimited`: band-limited white noise of density `s` on
  `|f| ≤ f_s / 2` is a model, with the covariance `(s f_s / 2) I`, so the floor of
  `posSemidef_sub` is attained; the same density satisfies a `Cslib.Electrical.PsdFloor` of level
  `s` on the band `[0, f_s / 2]`, so the hypotheses of `PsdFloor.posSemidef_sub` hold together.
* `Cslib.Electrical.WienerKhinchin.posSemidef_sub`: a spectral floor on `(0, f_s / 2]` is a
  covariance floor.
* `Cslib.Electrical.PsdFloor.posSemidef_sub`: the same for a `Cslib.Electrical.PsdFloor` whose
  band contains `[0, f_s / 2]`.
* `Cslib.Electrical.PsdFloor.abs_measureReal_pi_multivariateGaussian_sub_le`: Gaussian noise with
  such a floor in every trace leaves every test with advantage at most `√(N a² / (2 s f_s))`
  (`Cslib.Probability.abs_measureReal_pi_multivariateGaussian_sub_le` with `σ² = s f_s / 2`).
-/

public section

open MeasureTheory Set Matrix Real

namespace Cslib.Electrical

variable {d : ℕ}

/-- **The sampling model (Wiener–Khinchin)**, a hypothesis: the samples `0` to `d - 1` at the rate
`fs` of a stationary noise process with the one-sided power spectral density `S`, nonnegative and
integrable on `[0, ∞)`, have the covariance matrix
`K i j = ∫_{f ≥ 0} S f cos (2 π f / fs · (i - j)) df`. -/
structure WienerKhinchin (S : ℝ → ℝ) (fs : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- The density is nonnegative at nonnegative frequencies. -/
  nonneg : ∀ f, 0 ≤ f → 0 ≤ S f
  /-- The density is integrable on `[0, ∞)`: the process has finite variance. -/
  integrableOn : IntegrableOn S (Ici 0)
  /-- The covariance of the samples `i` and `j`. -/
  cov : ∀ i j : Fin d,
    K i j = ∫ f in Ici 0, S f * cos (2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ)))

/-- The quadratic form of the matrix `cos (a (i - j))` is nonnegative: it is
`(Σ_i x_i cos (a i))² + (Σ_i x_i sin (a i))²`. -/
private theorem quad_cos_nonneg (x : Fin d → ℝ) (a : ℝ) :
    0 ≤ ∑ i : Fin d, ∑ j : Fin d, x i * x j * cos (a * (((i : ℕ) : ℝ) - (j : ℕ))) := by
  have h : ∑ i : Fin d, ∑ j : Fin d, x i * x j * cos (a * (((i : ℕ) : ℝ) - (j : ℕ))) =
      (∑ i : Fin d, x i * cos (a * (i : ℕ))) ^ 2 + (∑ i : Fin d, x i * sin (a * (i : ℕ))) ^ 2 := by
    simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_sub, cos_sub]
    ring
  rw [h]
  positivity

/-- **Orthogonality over half a period**: `∫_0^{fs/2} cos (2 π f / fs · (i - j)) df` is `fs / 2`
for `i = j` and `0` otherwise. -/
private theorem integral_cos_sample {fs : ℝ} (hfs : 0 < fs) (i j : Fin d) :
    ∫ f in (0 : ℝ)..fs / 2, cos (2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ))) =
      if i = j then fs / 2 else 0 := by
  split_ifs with h
  · subst h
    simp
  have hn : (((i : ℕ) : ℝ) - (j : ℕ)) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast Fin.val_injective.ne h)
  have hc : 2 * π * (((i : ℕ) : ℝ) - (j : ℕ)) / fs ≠ 0 := by positivity
  have he : ∀ f : ℝ, 2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ)) =
      2 * π * (((i : ℕ) : ℝ) - (j : ℕ)) / fs * f := fun f => by ring
  simp_rw [he]
  rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos, mul_zero,
    sin_zero, sub_zero]
  have hπ : 2 * π * (((i : ℕ) : ℝ) - (j : ℕ)) / fs * (fs / 2) =
      (((i : ℕ) - (j : ℕ) : ℤ) : ℝ) * π := by
    push_cast
    field_simp
  rw [hπ, sin_int_mul_pi, smul_zero]

/-- **A spectral floor is a covariance floor.** Under the sampling model at the rate `fs > 0`, if
the density is at least `s` on `(0, fs / 2]`, then `K - (s fs / 2) I` is positive semidefinite:
the samples carry white noise of variance `s fs / 2` plus independent noise. -/
theorem WienerKhinchin.posSemidef_sub {S : ℝ → ℝ} {fs s : ℝ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : WienerKhinchin S fs K) (hfs : 0 < fs) (hS : ∀ f ∈ Ioc 0 (fs / 2), s ≤ S f) :
    (K - (s * fs / 2) • 1).PosSemidef := by
  have hsymm : ∀ i j, K j i = K i j := fun i j => by
    rw [hK.cov, hK.cov]
    congr 1
    ext f
    rw [← cos_neg]
    congr 2
    ring
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun i j => ?_) fun x => ?_
  · by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, hsymm]
  let c : Fin d → Fin d → ℝ → ℝ := fun i j f => cos (2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ)))
  let q : ℝ → ℝ := fun f => ∑ i, ∑ j, x i * x j * c i j f
  have hq : ∀ f, 0 ≤ q f := fun f => quad_cos_nonneg x (2 * π * f / fs)
  have hcont : ∀ i j, Continuous (c i j) := fun i j => by fun_prop
  have hint : ∀ i j, IntegrableOn (fun f => S f * c i j f) (Ici 0) := fun i j =>
    hK.integrableOn.mul_bdd (hcont i j).aestronglyMeasurable
      (ae_of_all _ fun f => by simpa only [norm_eq_abs] using abs_cos_le_one _)
  let g : ℝ → ℝ := fun f => ∑ i, ∑ j, x i * x j * (S f * c i j f)
  have hg : ∀ f, g f = S f * q f := fun f => by
    simp only [g, q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hgi : IntegrableOn g (Ici 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
  have h1 : ∫ f in Ici 0, g f = ∑ i, ∑ j, x i * x j * K i j := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hK.cov]
  have hsub : Ioc 0 (fs / 2) ⊆ Ici 0 := Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self
  have h2 : ∫ f in Ioc 0 (fs / 2), g f ≤ ∫ f in Ici 0, g f :=
    setIntegral_mono_set hgi (ae_restrict_of_forall_mem measurableSet_Ici fun f hf => by
      rw [hg]; exact mul_nonneg (hK.nonneg f hf) (hq f)) (ae_of_all _ hsub)
  have hqc : Continuous fun f => s * q f := by fun_prop
  have h3 : ∫ f in Ioc 0 (fs / 2), s * q f ≤ ∫ f in Ioc 0 (fs / 2), g f :=
    setIntegral_mono_on (hqc.integrableOn_Ioc) (hgi.mono_set hsub) measurableSet_Ioc
      fun f hf => by rw [hg]; exact mul_le_mul_of_nonneg_right (hS f hf) (hq f)
  have h4 : ∫ f in Ioc 0 (fs / 2), s * q f = s * fs / 2 * ∑ i, x i * x i := by
    rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ => ?_]
    · simp_rw [intervalIntegral.integral_finsetSum fun j _ =>
        ((hcont _ j).const_mul _).intervalIntegrable 0 (fs / 2),
        intervalIntegral.integral_const_mul, c, integral_cos_sample hfs, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · exact (continuous_finsetSum _ fun j _ => (hcont i j).const_mul _).intervalIntegrable _ _
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hx : x ⬝ᵥ (K *ᵥ x) = ∑ i, ∑ j, x i * x j * K i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hx, dotProduct, ← h1, ← h4]
  exact h3.trans h2

/-- **Band-limited white noise is a model.** The density `s ≥ 0` on `|f| ≤ fs / 2` and `0`
elsewhere has the covariance `(s fs / 2) I` at the rate `fs > 0`: the samples are white. Then
`K - (s fs / 2) I = 0`, so the floor of `WienerKhinchin.posSemidef_sub` is attained. The band is
even, so the density is also at least `s` on the band `[0, fs / 2]` of a `PsdFloor`, at `f = 0`
included. -/
theorem WienerKhinchin.bandLimited {s fs : ℝ} (hs : 0 ≤ s) (hfs : 0 < fs) :
    WienerKhinchin ((Icc (-(fs / 2)) (fs / 2)).indicator fun _ => s) fs
      ((s * fs / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) where
  nonneg _ _ := indicator_nonneg (fun _ _ => hs) _
  integrableOn :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).integrableOn
  cov i j := by
    have h : ∫ f in Ici 0, (Icc (-(fs / 2)) (fs / 2)).indicator (fun _ => s) f *
        cos (2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ))) = s * if i = j then fs / 2 else 0 := by
      let c : ℝ → ℝ := fun f => cos (2 * π * f / fs * (((i : ℕ) : ℝ) - (j : ℕ)))
      rw [show (fun f => (Icc (-(fs / 2)) (fs / 2)).indicator (fun _ => s) f * c f) =
          (Icc (-(fs / 2)) (fs / 2)).indicator (fun f => s * c f) from
        funext fun f => by by_cases hf : f ∈ Icc (-(fs / 2)) (fs / 2) <;> simp [hf]]
      have hI : Ici (0 : ℝ) ∩ Icc (-(fs / 2)) (fs / 2) = Icc 0 (fs / 2) := by
        ext f
        simp only [mem_inter_iff, mem_Ici, mem_Icc]
        constructor
        · rintro ⟨h0, -, h2⟩
          exact ⟨h0, h2⟩
        · rintro ⟨h0, h2⟩
          exact ⟨h0, by linarith, h2⟩
      rw [setIntegral_indicator measurableSet_Icc, hI, integral_Icc_eq_integral_Ioc,
        integral_const_mul, ← intervalIntegral.integral_of_le (by positivity),
        integral_cos_sample hfs]
    rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring

/-- Band-limited white noise satisfies the floor of its level on `[0, fs / 2]` and the sampling
model together, so the hypotheses of `PsdFloor.posSemidef_sub` (with `hlo` and `hhi`) hold at
once. -/
private example {d : ℕ} {b l : ℚ} (hb : 0 < b) (hl : 0 ≤ l) :
    (⟨⟨0, some b⟩, l⟩ : PsdFloor).Holds
        ((Icc (-((2 * b : ℚ) / 2 : ℝ)) ((2 * b : ℚ) / 2)).indicator fun _ => (l : ℝ)) ∧
      WienerKhinchin (d := d)
        ((Icc (-((2 * b : ℚ) / 2 : ℝ)) ((2 * b : ℚ) / 2)).indicator fun _ => (l : ℝ))
        ((2 * b : ℚ) : ℝ) (((l : ℝ) * ((2 * b : ℚ) : ℝ) / 2) • 1) := by
  refine ⟨fun f hf => ?_, WienerKhinchin.bandLimited (by exact_mod_cast hl)
    (by exact_mod_cast mul_pos two_pos hb)⟩
  have hf' : |f| ≤ ((2 * b : ℚ) : ℝ) / 2 := by
    have := hf.2 b rfl
    push_cast
    linarith
  rw [indicator_of_mem (abs_le.1 hf')]

/-- **The covariance floor from a `PsdFloor`.** Under the sampling model at the rate `fs > 0`, if
the density `S` satisfies the floor `F` and the band of `F` contains `[0, fs / 2]` (its lower edge
is at most `0` and its upper edge, if any, at least `fs / 2`), then `K - (level · fs / 2) I` is
positive semidefinite. -/
theorem PsdFloor.posSemidef_sub {F : PsdFloor} {S : ℝ → ℝ} (hF : F.Holds S) {fs : ℝ}
    (hfs : 0 < fs) (hlo : F.band.lo ≤ 0) (hhi : ∀ b ∈ F.band.hi, fs / 2 ≤ (b : ℝ))
    {K : Matrix (Fin d) (Fin d) ℝ} (hK : WienerKhinchin S fs K) :
    (K - ((F.level : ℝ) * fs / 2) • 1).PosSemidef :=
  hK.posSemidef_sub hfs fun f hf => hF f
    ⟨by rw [abs_of_pos hf.1]; exact (Rat.cast_nonpos.2 hlo).trans hf.1.le,
      fun b hb => by rw [abs_of_pos hf.1]; exact hf.2.trans (hhi b hb)⟩

open ProbabilityTheory WithLp in
/-- **The advantage bound from a spectral floor.** Let `N` traces of `d` samples at the rate
`fs > 0` be the signal `s_b j` plus Gaussian noise with covariance `K j`, independent across
traces, where each `K j` follows the sampling model from a density `S j` that satisfies the floor
`F` of level `> 0`, on a band containing `[0, fs / 2]`. If the signals differ by at most `a` per
trace in Euclidean norm, every test has advantage at most `√(N a² / (2 · level · fs))`. -/
theorem PsdFloor.abs_measureReal_pi_multivariateGaussian_sub_le {N : ℕ} {F : PsdFloor}
    (hl : 0 < F.level) {fs : ℝ} (hfs : 0 < fs) (hlo : F.band.lo ≤ 0)
    (hhi : ∀ b ∈ F.band.hi, fs / 2 ≤ (b : ℝ)) {S : Fin N → ℝ → ℝ} (hF : ∀ j, F.Holds (S j))
    {K : Fin N → Matrix (Fin d) (Fin d) ℝ} (hK : ∀ j, WienerKhinchin (S j) fs (K j))
    {s₀ s₁ : Fin N → Fin d → ℝ} {a : ℝ} (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2)
    (A : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => (multivariateGaussian (toLp 2 (s₀ j)) (K j)).map ofLp).real A -
        (Measure.pi fun j => (multivariateGaussian (toLp 2 (s₁ j)) (K j)).map ofLp).real A| ≤
      √(N * a ^ 2 / (2 * F.level * fs)) := by
  have hl' : (0 : ℝ) < F.level := by exact_mod_cast hl
  have h := Probability.abs_measureReal_pi_multivariateGaussian_sub_le (A := A)
    (by positivity : 0 < (F.level : ℝ) * fs / 2)
    (fun j => PsdFloor.posSemidef_sub (hF j) hfs hlo hhi (hK j)) hs
  convert h using 3
  ring

end Cslib.Electrical
