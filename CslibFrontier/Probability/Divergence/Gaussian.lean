/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Distributions/Gaussian/KullbackLeibler.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Tactic.RealLog

/-!
# Kullback–Leibler divergence between Gaussians

The log-likelihood ratio of two real Gaussians is a quadratic polynomial, so the divergence of
`𝓝(m₀, v₀)` from `𝓝(m₁, v₁)` is a combination of the first two moments of `𝓝(m₀, v₀)`:
`(log (v₁ / v₀) + (v₀ + (m₀ - m₁)²) / v₁ - 1) / 2` (`Cslib.Probability.klDiv_gaussianReal`). For
equal variances `v` it is `(m₀ - m₁)² / (2 v)`. With the tensorization
`Cslib.Probability.klDiv_pi`, the divergence between Gaussian vectors with
independent coordinates of common variance `v`, is `∑ i, (m₀ i - m₁ i)² / (2 v)`
(`Cslib.Probability.klDiv_pi_gaussianReal`).

## Main results

* `Cslib.Probability.gaussianReal_tilted_mul`: exponential tilting of a real Gaussian.
* `Cslib.Probability.klDiv_gaussianReal`: the divergence between real Gaussians.
* `Cslib.Probability.sq_lintegral_gaussianReal_le`: a mean under one Gaussian bounded by a mean
  square under another.
* `Cslib.Probability.klDiv_pi_gaussianReal`: the divergence between Gaussian vectors with
  independent coordinates of a common variance.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal NNReal

/-- **Exponential tilting** of a real Gaussian: tilting `𝓝(m, v)` by `x ↦ t x` gives
`𝓝(m + v t, v)`. -/
theorem gaussianReal_tilted_mul (m t : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal m v).tilted (fun x => t * x) = gaussianReal (m + v * t) v := by
  have hZ : ∫ x, exp (t * x) ∂gaussianReal m v = exp (m * t + v * t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := m) (v := v)) t
  rw [Measure.tilted, hZ, gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hv' : (0 : ℝ) < v := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  real_log

/-- The **Kullback–Leibler divergence between real Gaussians** of variances `v₀, v₁ ≠ 0`, in nats.
For equal variances it is `(m₀ - m₁)² / (2 v)`. -/
theorem klDiv_gaussianReal (m₀ m₁ : ℝ) {v₀ v₁ : ℝ≥0} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) :
    klDiv (gaussianReal m₀ v₀) (gaussianReal m₁ v₁) =
      ENNReal.ofReal ((log (v₁ / v₀) + (v₀ + (m₀ - m₁) ^ 2) / v₁ - 1) / 2) := by
  have h₀ : (0 : ℝ) < v₀ := by positivity
  have h₁ : (0 : ℝ) < v₁ := by positivity
  have hvol := gaussianReal_absolutelyContinuous m₀ hv₀
  have hac := hvol.trans (gaussianReal_absolutelyContinuous' m₁ hv₁)
  have hll : llr (gaussianReal m₀ v₀) (gaussianReal m₁ v₁) =ᵐ[gaussianReal m₀ v₀] fun x =>
      (x - m₀) ^ 2 * (1 / (2 * v₁) - 1 / (2 * v₀)) + (x - m₀) * ((m₀ - m₁) / v₁) +
        ((m₀ - m₁) ^ 2 / v₁ + log (v₁ / v₀)) / 2 := by
    filter_upwards [hac.ae_le (Measure.rnDeriv_eq_div hvol
        (gaussianReal_absolutelyContinuous m₁ hv₁)), hvol (rnDeriv_gaussianReal m₀ v₀),
      hvol (rnDeriv_gaussianReal m₁ v₁)] with x h h₂ h₃
    rw [llr, h, h₂, h₃, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
      gaussianPDFReal, gaussianPDFReal]
    have hpi := Real.pi_pos
    real_log
  have hid : Integrable (fun x => x) (gaussianReal m₀ v₀) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
  have hsq : Integrable (fun x => (x - m₀) ^ 2) (gaussianReal m₀ v₀) :=
    ((memLp_id_gaussianReal' 2 (by norm_num)).sub (memLp_const m₀)).integrable_sq
  have hlin : ∫ x, (x - m₀) ∂gaussianReal m₀ v₀ = 0 := by
    rw [integral_sub hid (integrable_const _), integral_id_gaussianReal]
    simp
  have hvar : ∫ x, (x - m₀) ^ 2 ∂gaussianReal m₀ v₀ = v₀ := by
    simpa [integral_id_gaussianReal] using
      (variance_eq_integral (μ := gaussianReal m₀ v₀) aemeasurable_id).symm.trans
        variance_id_gaussianReal
  have hi₁ := hsq.mul_const (1 / (2 * v₁) - 1 / (2 * v₀) : ℝ)
  have hi₂ : Integrable (fun x => (x - m₀) * ((m₀ - m₁) / v₁)) (gaussianReal m₀ v₀) :=
    (hid.sub (integrable_const m₀)).mul_const _
  rw [klDiv_of_ac_of_integrable hac
      (((hi₁.add hi₂).add (integrable_const _)).congr hll.symm), integral_congr_ae hll,
    integral_add (f := fun x => _ + _) (hi₁.add hi₂) (integrable_const _), integral_add hi₁ hi₂,
    integral_mul_const, integral_mul_const, hvar, hlin]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  congr 1
  field_simp
  ring

/-- **Changing the law of a Gaussian expectation.** For `v < 2 w`, the square of a mean under
`𝓝(x, v)` is at most the mean square under `𝓝(0, w)` times the second moment of the density of
`𝓝(x, v)` with respect to `𝓝(0, w)`, which is `w / √(v (2 w - v)) · exp (x² / (2 w - v))`. -/
theorem sq_lintegral_gaussianReal_le {v w : ℝ≥0} (hv : v ≠ 0) (hvw : v < 2 * w) (x : ℝ)
    (F : ℝ → ℝ≥0∞) :
    (∫⁻ y, F y ∂gaussianReal x v) ^ 2 ≤
      ENNReal.ofReal (exp (x ^ 2 / (2 * w - v)) * (w / √(v * (2 * w - v)))) *
        ∫⁻ y, F y ^ 2 ∂gaussianReal 0 w := by
  obtain ⟨f, hf, hfF, hfi⟩ := exists_measurable_le_lintegral_eq (gaussianReal x v) F
  rw [hfi]
  refine le_trans ?_ (mul_le_mul_right
    (lintegral_mono fun y => pow_le_pow_left₀ zero_le (hfF y) 2) _)
  have hw : w ≠ 0 := fun h => by simp [h] at hvw
  have hv' : (0 : ℝ) < v := by positivity
  have hw' : (0 : ℝ) < w := by positivity
  have hu : 0 < 2 * (w : ℝ) - v := by
    have : (v : ℝ) < 2 * w := by exact_mod_cast hvw
    linarith
  set u : ℝ := 2 * w - v with hudef
  let t : ℝ≥0 := ⟨v * w / u, by positivity⟩
  have ht' : (t : ℝ) = v * w / u := rfl
  have ht : t ≠ 0 := by
    intro h
    have : (t : ℝ) = 0 := by rw [h]; rfl
    rw [ht'] at this
    exact (by positivity : v * w / u ≠ (0:ℝ)) this
  -- the square of the density of `𝓝(x, v)` over the density of `𝓝(0, w)`
  have key : ∀ y, gaussianPDF x v y ^ 2 / gaussianPDF 0 w y =
      ENNReal.ofReal (exp (x ^ 2 / u) * (w / √(v * u))) * gaussianPDF (2 * w * x / u) t y := by
    intro y
    have hp := gaussianPDFReal_pos 0 w y hw
    rw [gaussianPDF, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_pow (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_div_of_pos hp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have he : 2 * (-(y - x) ^ 2 / (2 * v)) - -(y - 0) ^ 2 / (2 * w) =
        x ^ 2 / u + -(y - 2 * w * x / u) ^ 2 / (2 * (v * w / u)) := by
      have hwu : (w : ℝ) = (u + v) / 2 := by rw [hudef]; ring
      rw [hwu]
      field_simp
      ring
    have hpi := Real.pi_pos
    simp only [gaussianPDFReal, ht']
    generalize hE₁ : -(y - x) ^ 2 / (2 * (v : ℝ)) = E₁ at he ⊢
    generalize hE₂ : -(y - 0) ^ 2 / (2 * (w : ℝ)) = E₂ at he ⊢
    generalize hE₃ : -(y - 2 * w * x / u) ^ 2 / (2 * (v * w / u)) = E₃ at he ⊢
    generalize hE₄ : x ^ 2 / u = E₄ at he ⊢
    obtain rfl : E₄ = 2 * E₁ - E₂ - E₃ := by linarith
    clear_value u
    clear he hE₁ hE₂ hE₃ hE₄ hp
    real_log
  have hr : Measurable fun y => gaussianPDF x v y / gaussianPDF 0 w y :=
    (measurable_gaussianPDF _ _).div (measurable_gaussianPDF _ _)
  have h0 : ∀ y, gaussianPDF 0 w y ≠ 0 := fun y => (gaussianPDF_pos _ hw y).ne'
  have h1 : ∀ y, gaussianPDF 0 w y ≠ ⊤ := fun y => ENNReal.ofReal_ne_top
  have hd : ∫⁻ y, f y ∂gaussianReal x v =
      ∫⁻ y, (gaussianPDF x v y / gaussianPDF 0 w y) * f y ∂gaussianReal 0 w := by
    rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hw,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
      lintegral_withDensity_eq_lintegral_mul (g := fun y => _ * _) _ (measurable_gaussianPDF _ _)
        (hr.mul hf)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ENNReal.mul_div_cancel (h0 y) (h1 y)]
  have hsq : ∫⁻ y, (gaussianPDF x v y / gaussianPDF 0 w y) ^ 2 ∂gaussianReal 0 w =
      ENNReal.ofReal (exp (x ^ 2 / u) * (w / √(v * u))) := by
    rw [gaussianReal_of_var_ne_zero _ hw,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (hr.pow_const 2)]
    have e : ∀ y, (gaussianPDF 0 w * fun y => (gaussianPDF x v y / gaussianPDF 0 w y) ^ 2) y =
        ENNReal.ofReal (exp (x ^ 2 / u) * (w / √(v * u))) * gaussianPDF (2 * w * x / u) t y := by
      intro y
      rw [← key y, Pi.mul_apply, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_pow, sq (_)⁻¹,
        ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (h0 y) (h1 y), one_mul]
    rw [lintegral_congr e, lintegral_const_mul _ (measurable_gaussianPDF _ _),
      lintegral_gaussianPDF_eq_one _ ht, mul_one]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (gaussianReal 0 w) Real.HolderConjugate.two_two
    hr.aemeasurable hf.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at hcs
  rw [hd, ← hsq]
  calc _ ≤ _ := pow_le_pow_left₀ zero_le hcs 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]
      norm_num

/-- The **Kullback–Leibler divergence between Gaussian vectors** with independent coordinates of
a common variance `v ≠ 0` (covariance `v • 1`) is `∑ i, (m₀ i - m₁ i)² / (2 v)`, in nats. -/
theorem klDiv_pi_gaussianReal {n : ℕ} (m₀ m₁ : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (Measure.pi fun i => gaussianReal (m₀ i) v) (Measure.pi fun i => gaussianReal (m₁ i) v) =
      ENNReal.ofReal (∑ i, (m₀ i - m₁ i) ^ 2 / (2 * v)) := by
  rw [klDiv_pi, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [klDiv_gaussianReal _ _ hv hv, div_self hv', log_one]
  congr 1
  field_simp
  ring

end Cslib.Probability
