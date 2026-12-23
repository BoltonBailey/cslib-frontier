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
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (exp_pos _).ne',
      log_mul (by positivity) (exp_pos _).ne', log_exp, log_exp, log_inv, log_inv,
      log_sqrt (by positivity), log_sqrt (by positivity), log_mul (by positivity) h₀.ne',
      log_mul (by positivity) h₁.ne', log_div h₁.ne' h₀.ne']
    field_simp
    ring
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
