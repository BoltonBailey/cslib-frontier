/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Smoothing
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

import CslibFrontier.Foundations.MeasureTheory.Group.QuotientDensity
import CslibFrontier.Foundations.Probability.Gaussian.Measure

/-!
# Adding a continuous Gaussian to a coset discrete Gaussian

## Main results

* `Cslib.ForMathlib.ZLattice.conv_discreteGaussian_eq_withDensity`: the exact relative density
  after adding continuous Gaussian noise to a coset discrete Gaussian.
* `Cslib.ForMathlib.ZLattice.tvDist_conv_discreteGaussian_le`: an unconditional full-L1 bound
  using the actual nonzero dual masses and the strictly positive input-coset normalizer.
* `Cslib.ForMathlib.ZLattice.tvDist_conv_discreteGaussian_le_of_dual_mass_le`: the source's `4ε`
  bound.
* `Cslib.ForMathlib.ZLattice.tvDist_conv_discreteGaussian_le_of_gap`: a quantitative sufficient
  width criterion.
* `Cslib.ForMathlib.ZLattice.tvDist_conv_discreteGaussian_le_of_smoothingParameter_le`:
  smoothing-parameter conversion of `tvDist_conv_discreteGaussian_le_of_dual_mass_le` via
  `smoothingParameter_le_iff`.

The convolution uses the actual discrete Gaussian on `L + u`: sample the lattice at center
`-u`, then add `u`. The continuous Gaussian has density `gaussianWeight s / s ^ dim` with
respect to canonical volume. Both measures are normalized before applying total variation.
The positive combined width `t` satisfies `t² = r² + s²`, equivalently `t = √(r² + s²)`.

## References

[Regev2009], Claim 3.9 and equation (11), printed pages 22–23 of the May 2, 2009 author
version, with its full-L1 statistical-distance convention from printed page 13 (range `[0, 2]`).
The core theorem uses the actual nonzero dual mass bound from the source's proof; the final
theorems discharge that bound using an explicit dual gap or convert it from
`ZLattice.smoothingParameter` ([MicciancioRegev2007], Definition 3.1, p. 10 of the December 27,
2005 author's copy). These are analytic probability statements. The actual scalar and mod-one
distribution bounds of Corollary 3.10 are proved in `Gaussian.Projection`. The
periodic-density-series formula, the LWE experiment in Lemma 3.11, efficient sampling, finite
precision and the quantum reduction remain separate.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module ZLattice
open scoped ENNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Completing the square for the product of two Gaussian weights. -/
theorem gaussianWeight_mul_complete_square (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (x y : E) :
    gaussianWeight r y * gaussianWeight s (x - y) =
      gaussianWeight t x * gaussianWeight (r * s / t) (y - (r / t) ^ 2 • x) := by
  unfold gaussianWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_smul_right, real_inner_comm y x]
  field_simp
  rw [ht2]
  ring

variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

private theorem lintegral_gaussianWeight_discreteGaussian (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2)
    (u x : E) :
    (∫⁻ y, ENNReal.ofReal (gaussianWeight s (-y + x) / s ^ finrank ℝ E)
      ∂((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))) =
      ENNReal.ofReal (gaussianWeight t x *
        gaussianMass L (r * s / t) ((r / t) ^ 2 • x - u) /
          (s ^ finrank ℝ E * gaussianMass L r (-u))) := by
  have := continuous_gaussianWeight (E := E) s
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_countable']
  have hmass := gaussianMass_pos L r hr (-u)
  have hh : 0 < r * s / t := by positivity
  have hsum := (summable_gaussianWeight L (r * s / t) hh
    ((r / t) ^ 2 • x - u)).mul_left (gaussianWeight t x)
  rw [gaussianMass, ← tsum_mul_left, ← tsum_div_const,
    ENNReal.ofReal_tsum_of_nonneg (fun z ↦ by
      have := gaussianWeight_pos t x
      have := gaussianWeight_pos (r * s / t) ((z : E) - ((r / t) ^ 2 • x - u))
      positivity) (hsum.div_const _)]
  refine tsum_congr fun z => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    discreteGaussian_apply, ← ENNReal.ofReal_div_of_pos hmass,
    ← ENNReal.ofReal_mul (div_nonneg (gaussianWeight_pos _ _).le (by positivity))]
  congr 1
  rw [sub_neg_eq_add, neg_add_eq_sub, div_mul_div_comm,
    mul_comm (gaussianWeight s _) (gaussianWeight r _),
    gaussianWeight_mul_complete_square r s t hr hs ht ht2 x ((z : E) + u)]
  congr 3
  abel

/-- The actual coset discrete Gaussian convolved with a normalized continuous Gaussian has
an exact density relative to the continuous Gaussian of combined width. The positive `t`
satisfying `t² = r² + s²` is `√(r² + s²)`. No smoothing assumption is used. -/
theorem conv_discreteGaussian_eq_withDensity (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (u : E) :
    Measure.conv ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) =
    (volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))).withDensity
      (fun x ↦ ENNReal.ofReal
        ((covolume L / (r * s / t) ^ finrank ℝ E *
          gaussianMass L (r * s / t) ((r / t) ^ 2 • x - u)) /
          (covolume L / r ^ finrank ℝ E * gaussianMass L r (-u)))) := by
  have hc := covolume_pos L volume
  have hm := gaussianMass_pos L r hr (-u)
  have hh : 0 < r * s / t := by positivity
  have := continuous_gaussianWeight (E := E) s
  have := continuous_gaussianWeight (E := E) t
  have := continuous_gaussianMass L (r * s / t) hh
  rw [conv_withDensity_eq_withDensity_lintegral (by fun_prop),
    ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  rw [lintegral_gaussianWeight_discreteGaussian L r s t hr hs ht ht2 u x, Pi.mul_apply,
    ← ENNReal.ofReal_mul (div_nonneg (gaussianWeight_pos _ _).le (by positivity))]
  congr 1
  simp only [div_pow, mul_pow]
  field_simp

/-- The full-L1 distance of the actual coset Gaussian convolution is bounded by its two
actual nonzero dual masses, divided by the positive normalized mass of the input coset. -/
theorem tvDist_conv_discreteGaussian_le (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (u : E) :
    tvDist
      (Measure.conv ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))) ≤
    ((gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / (r * s / t)) 0 - 1) +
      (gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / r) 0 - 1)) /
      (covolume L / r ^ finrank ℝ E * gaussianMass L r (-u)) := by
  let A (w : ℝ) (c : E) := covolume L / w ^ finrank ℝ E * gaussianMass L w c
  let h := r * s / t
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let δ (w : ℝ) := gaussianMass D (1 / w) 0 - 1
  let ν := volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))
  let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (A h ((r / t) ^ 2 • x - u) / A r (-u))
  have hh : 0 < h := by positivity
  have hA : 0 < A r (-u) := mul_pos (div_pos (covolume_pos L volume) (by positivity))
    (gaussianMass_pos L r hr (-u))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_gaussianWeight t ht
  have : IsProbabilityMeasure
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) :=
    isProbabilityMeasure_gaussianWeight s hs
  have hconv : Measure.conv
      ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))) =
      ν.withDensity f := conv_discreteGaussian_eq_withDensity L r s t hr hs ht ht2 u
  have : IsProbabilityMeasure (ν.withDensity f) := hconv ▸ inferInstance
  have hf : Measurable f := by
    have := continuous_gaussianMass L h hh
    fun_prop
  have hlin : ∫⁻ x, f x ∂ν = 1 := by
    simpa only [withDensity_apply f MeasurableSet.univ, Measure.restrict_univ] using
      (measure_univ (μ := ν.withDensity f))
  have hfi : Integrable f ν :=
    ⟨hf.aestronglyMeasurable, by simp [hasFiniteIntegral_iff_eNorm, hlin]⟩
  rw [hconv, tvDist_withDensity_self_eq_integral hfi]
  refine (integral_mono ((integrable_const (1 : ℝ)).sub
    (integrable_toReal_of_lintegral_ne_top hf.aemeasurable (by simp [hlin]))).abs
    (integrable_const ((δ h + δ r) / A r (-u))) fun x => ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  have hnum : 0 < A h ((r / t) ^ 2 • x - u) :=
    mul_pos (div_pos (covolume_pos L volume) (by positivity)) (gaussianMass_pos L h hh _)
  dsimp only [Pi.sub_apply, f]
  rw [ENNReal.toReal_ofReal (by positivity), one_sub_div hA.ne', abs_div, abs_of_pos hA]
  gcongr
  linarith [abs_sub_le (A r (-u)) 1 (A h ((r / t) ^ 2 • x - u)),
    abs_sub_comm 1 (A h ((r / t) ^ 2 • x - u)),
    abs_gaussianMass_normalized_sub_one_le L r hr (-u),
    abs_gaussianMass_normalized_sub_one_le L h hh ((r / t) ^ 2 • x - u)]

/-- The source's `4ε` full-L1 bound follows from an actual nonzero dual mass bound at width
`r * s / t`. The premise is a checkable sum bound, not a smoothing or sampling assertion. -/
theorem tvDist_conv_discreteGaussian_le_of_dual_mass_le (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (u : E)
    (ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε < 1 / 2)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
      (1 / (r * s / t)) 0 - 1 ≤ ε) :
    tvDist
      (Measure.conv ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))) ≤
      4 * ε := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hh : 0 < r * s / t := by positivity
  have hst : s ≤ t := by nlinarith
  have hm := gaussianMass_le_of_le D (one_div_pos.mpr hr)
    (one_div_le_one_div_of_le hh ((div_le_iff₀ ht).mpr (by nlinarith))) 0
  have hA := (abs_le.mp ((abs_gaussianMass_normalized_sub_one_le L r hr (-u)).trans
    (by linarith : gaussianMass D (1 / r) 0 - 1 ≤ ε))).1
  have hpos : 0 < covolume L / r ^ finrank ℝ E * gaussianMass L r (-u) :=
    mul_pos (div_pos (covolume_pos L volume) (by positivity)) (gaussianMass_pos L r hr (-u))
  refine (tvDist_conv_discreteGaussian_le L r s t hr hs ht ht2 u).trans ((div_le_iff₀ hpos).mpr ?_)
  nlinarith

/-- A positive dual gap and the explicit Gaussian tail criterion suffice for the actual
coset convolution bound. This discharges the small-dual-mass premise quantitatively. -/
theorem tvDist_conv_discreteGaussian_le_of_gap (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (u : E)
    (a : ℝ) (ha : 0 < a)
    (hgap : ∀ w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      w ≠ 0 → a ≤ ‖(w : E)‖)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hnum : 2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * (r * s / t) ^ 2 * a ^ 2 / 4) ≤
      ε / (1 + ε)) :
    tvDist
      (Measure.conv ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))) ≤
      4 * ε :=
  tvDist_conv_discreteGaussian_le_of_dual_mass_le L r s t hr hs ht ht2 u ε hε.le hεhalf
    (gaussianMass_dual_sub_one_le_of_gap L (r * s / t) (div_pos (mul_pos hr hs) ht)
      a ha hgap ε hε hnum)

/-- Smoothing-parameter conversion of `tvDist_conv_discreteGaussian_le_of_dual_mass_le`: adding
continuous Gaussian noise of width `s` to a coset discrete Gaussian of width `r` is within
full-`L¹` distance `4ε` of the continuous Gaussian of width `t = √(r² + s²)` whenever
`η_ε(L) ≤ r * s / t` ([Regev2009], Claim 3.9, pp. 22–23). -/
theorem tvDist_conv_discreteGaussian_le_of_smoothingParameter_le (r s t : ℝ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (ht2 : t ^ 2 = r ^ 2 + s ^ 2) (u : E)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε < 1 / 2)
    (hη : smoothingParameter L ε ≤ r * s / t) :
    tvDist
      (Measure.conv ((discreteGaussian L r hr (-u)).toMeasure.map (fun z : L ↦ (z : E) + u))
        (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))))
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight t x / t ^ finrank ℝ E))) ≤
      4 * ε :=
  tvDist_conv_discreteGaussian_le_of_dual_mass_le L r s t hr hs ht ht2 u ε hε.le hεhalf
    ((smoothingParameter_le_iff L (div_pos (mul_pos hr hs) ht) hε).mp hη)

end Cslib.ForMathlib.ZLattice
