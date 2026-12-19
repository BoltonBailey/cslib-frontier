/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.Probability.Gaussian.Convolution
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous-Plus-Discrete Gaussian Coupling (Peikert's Lemma)

This module formalizes Peikert's continuous-plus-discrete Gaussian coupling
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.10, p. 7, citing Peikert 2010, Theorem 3.1)
for arbitrary discrete `ℤ`-lattices `L` in finite-dimensional real inner product spaces `E`,
together with the coordinate-product characterization of `continuousGaussianMeasure` on
`EuclideanSpace ℝ (Fin n)`.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.continuousGaussianMeasure`: continuous spherical Gaussian
  measure `volume.withDensity (gaussianWeight r / r ^ finrank ℝ E)` on `E`.
* `Cslib.ForMathlib.ZLattice.gaussianAddDiscreteMeasure`: the `Measure L` formed by sampling
  continuous `x ~ D_r` and then `z ~ discreteGaussian L s x` (equivalently `x + y` with
  `y ← D_{L - x, s}`).

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.continuousGaussianMeasure_eq_map_toLp`: identifies
  `continuousGaussianMeasure` on `EuclideanSpace ℝ (Fin n)` as the `WithLp.toLp 2` pushforward of
  `n` independent centered `gaussianReal` variables of variance `α² / (2π)`.
* `Cslib.ForMathlib.ZLattice.measurable_discreteGaussian_toMeasure` and
  `Cslib.ForMathlib.ZLattice.isProbabilityMeasure_gaussianAddDiscreteMeasure`: measurability and
  probability-measure instance for `gaussianAddDiscreteMeasure`.
* `Cslib.ForMathlib.ZLattice.tvDist_gaussianAddDiscreteMeasure_le`: for `0 < r`, `0 < s`,
  `0 < ε`, and `smoothingParameter L ε ≤ s`, `gaussianAddDiscreteMeasure L r s hs` is within
  full-L¹ total variation distance `4 * ε` of `(discreteGaussian L √(r² + s²) ht 0).toMeasure`
  (where `tvDist ∈ [0, 2]`, so the bound is nontrivial for `ε < 1 / 2`; BLPRS13 Lemma 2.10 states
  the weaker `8 * ε` half-L¹ / `16 * ε` full-L¹ bound).

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.10 (p. 7, citing Peikert 2010, Theorem 3.1).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module ZLattice
open scoped BigOperators ENNReal RealInnerProductSpace

namespace Cslib.ForMathlib.ProbabilityTheory

section ContinuousGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Continuous spherical Gaussian measure with parameter `r` on `E`. -/
@[expose] def continuousGaussianMeasure (r : ℝ) : Measure E :=
  volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E))

/-- On `EuclideanSpace ℝ (Fin n)`, `continuousGaussianMeasure α` (`0 < α`) is the `WithLp.toLp 2`
pushforward of `n` i.i.d. centered real Gaussians of variance `α² / (2π)`. -/
theorem continuousGaussianMeasure_eq_map_toLp (n : ℕ) {α : ℝ} (hα : 0 < α) :
    continuousGaussianMeasure (E := EuclideanSpace ℝ (Fin n)) α =
      Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)) := by
  have htoLp : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hmul : Measurable (fun (x : Fin n → ℝ) (i : Fin n) ↦ (α / √(2 * Real.pi)) * x i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i)
  rw [continuousGaussianMeasure, gaussianWeight_withDensity_eq_map_stdGaussian α hα,
    ← (measurePreserving_toLp_pi_gaussianReal (Fin n)).map_eq,
    Measure.map_map (continuous_const_smul _).measurable htoLp,
    show ((α / √(2 * Real.pi)) • ·) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ fun (x : Fin n → ℝ) i ↦ (α / √(2 * Real.pi)) * x i from
      funext fun _ ↦ by ext; simp,
    ← Measure.map_map htoLp hmul,
    Measure.pi_map_pi (f := fun _ (t : ℝ) ↦ (α / √(2 * Real.pi)) * t)
      fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
  congr 2
  funext _
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [div_pow, mul_pow, Real.pi_nonneg,
    max_eq_left (by positivity : (0 : ℝ) ≤ α ^ 2 / (2 * Real.pi))]

end ContinuousGaussian

end Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.ForMathlib.ZLattice

open Cslib.ForMathlib.ProbabilityTheory (continuousGaussianMeasure)

section PeikertCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Sampling `x ~ ν_r` continuously and then `z ~ discreteGaussian L s x` yields `x + y ∈ L`
for `y ← D_{L - x, s}` ([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.10, p. 7;
citing Peikert 2010, Theorem 3.1). -/
@[expose] def gaussianAddDiscreteMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hs : 0 < s) : Measure L :=
  (continuousGaussianMeasure r).bind (fun x ↦ (discreteGaussian L s hs x).toMeasure)

private instance countable_discreteSubmodule (L : Submodule ℤ E) [DiscreteTopology L] :
    Countable L :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- Measurability of the map `x ↦ (discreteGaussian L s hs x).toMeasure` into `Measure L`. -/
lemma measurable_discreteGaussian_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (s : ℝ) (hs : 0 < s) :
    Measurable (fun x : E ↦ (discreteGaussian L s hs x).toMeasure) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hdisj (x : E) : (discreteGaussian L s hs x).toMeasure A =
      ∑' z : L, if z ∈ A then discreteGaussian L s hs x z else 0 := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, PMF.toOuterMeasure_apply]
    exact tsum_congr fun z ↦ Set.indicator_apply A _ z
  simp_rw [hdisj]
  refine Measurable.tsum fun z ↦ ?_
  by_cases hz : z ∈ A
  · simp only [hz, ↓reduceIte, discreteGaussian_apply]
    exact (((continuous_gaussianWeight s).comp
      (continuous_const.sub continuous_id)).measurable.ennreal_ofReal).div
      (continuous_gaussianMass L s hs).measurable.ennreal_ofReal
  · simp [hz]

/-- `gaussianAddDiscreteMeasure` is a probability measure whenever `0 < r` and `0 < s`. -/
theorem isProbabilityMeasure_gaussianAddDiscreteMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    IsProbabilityMeasure (gaussianAddDiscreteMeasure L r s hs) := by
  have : IsProbabilityMeasure (continuousGaussianMeasure (E := E) r) :=
    isProbabilityMeasure_gaussianWeight (E := E) r hr
  exact isProbabilityMeasure_bind
    (measurable_discreteGaussian_toMeasure L s hs).aemeasurable (.of_forall fun _ ↦ inferInstance)

private lemma lintegral_gaussianWeight_shifted (h : ℝ) (hh : 0 < h) (c : E) :
    (∫⁻ x : E, ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E) ∂volume) = 1 := by
  have : IsProbabilityMeasure
      (volume.withDensity
        (fun x : E ↦ ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E))) := by
    rw [← map_add_gaussianWeight_withDensity h c]
    have := isProbabilityMeasure_gaussianWeight (E := E) h hh
    exact Measure.isProbabilityMeasure_of_map (measurable_add_const c).aemeasurable
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
    (measure_univ (μ := volume.withDensity
      (fun x : E ↦ ENNReal.ofReal (gaussianWeight h (x - c) / h ^ finrank ℝ E))))

private lemma gaussianAddDiscreteMeasure_singleton_eq
    (L : Submodule ℤ E) [DiscreteTopology L] (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (z : L) :
    gaussianAddDiscreteMeasure L r s hs {z} =
      ∫⁻ x : E, ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
        (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) ∂volume := by
  rw [gaussianAddDiscreteMeasure, Measure.bind_apply (measurableSet_singleton z)
    (measurable_discreteGaussian_toMeasure L s hs).aemeasurable]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z), discreteGaussian_apply,
    ← ENNReal.ofReal_div_of_pos (gaussianMass_pos L s hs _), continuousGaussianMeasure]
  have hf : Measurable fun x : E ↦ ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E) :=
    ((continuous_gaussianWeight r).div_const _).measurable.ennreal_ofReal
  have hg : Measurable fun x : E ↦
      ENNReal.ofReal (gaussianWeight s ((z : E) - x) / gaussianMass L s x) :=
    (((continuous_gaussianWeight s).comp (continuous_const.sub continuous_id)).div
      (continuous_gaussianMass L s hs)
      fun x ↦ (gaussianMass_pos L s hs x).ne').measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hf hg]
  exact lintegral_congr fun x ↦
    (ENNReal.ofReal_mul (div_nonneg (gaussianWeight_pos _ _).le (pow_pos hr _).le)).symm

private lemma gaussianAddDiscreteMeasure_singleton_ge (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hη : smoothingParameter L ε ≤ s) (z : L) :
    ((1 - ε) / (1 + ε)) * (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0 z).toReal ≤
      (gaussianAddDiscreteMeasure L r s hs {z}).toReal := by
  set t := Real.sqrt (r ^ 2 + s ^ 2)
  set h := r * s / t
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hh : 0 < h := by positivity
  have ht2 : t ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hc : 0 < covolume L := covolume_pos L volume
  set c : E := (r / t) ^ 2 • (z : E)
  set wL : ℝ := covolume L / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E)
  have hwL_nn : 0 ≤ wL := mul_nonneg (by positivity) (gaussianWeight_pos _ _).le
  set k : E → ℝ := fun x ↦ gaussianWeight h (x - c) / h ^ finrank ℝ E
  have hk_meas : Measurable (fun x : E ↦ ENNReal.ofReal (k x)) :=
    (((continuous_gaussianWeight h).comp
      (continuous_id.sub continuous_const)).div_const _).measurable.ennreal_ofReal
  have hpt (x : E) : ENNReal.ofReal (wL * k x) ≤
      ENNReal.ofReal (gaussianWeight r x / r ^ finrank ℝ E *
        (gaussianWeight s ((z : E) - x) / gaussianMass L s x)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hms' : gaussianMass L s x * covolume L ≤ s ^ finrank ℝ E * (1 + ε) := by
      have := (gaussianMass_mem_Icc_of_smoothingParameter_le L s hs ε hε hη x).2
      rwa [div_mul_eq_mul_div, le_div_iff₀ hc] at this
    have hpow : h ^ finrank ℝ E = r ^ finrank ℝ E * s ^ finrank ℝ E / t ^ finrank ℝ E := by
      simp [h, div_pow, mul_pow]
    dsimp only [wL, k]
    rw [hpow, ← mul_div_mul_comm, gaussianWeight_mul_complete_square r s t hr hs ht ht2 (z : E) x]
    have hgm := gaussianMass_pos L s hs x
    have hlhs : covolume L volume / (t ^ finrank ℝ E * (1 + ε)) * gaussianWeight t (z : E) *
        (gaussianWeight h (x - c) / (r ^ finrank ℝ E * s ^ finrank ℝ E / t ^ finrank ℝ E)) =
        gaussianWeight t (z : E) * gaussianWeight h (x - c) * covolume L volume /
          (r ^ finrank ℝ E * (s ^ finrank ℝ E * (1 + ε))) := by field_simp
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    have hw : 0 ≤ gaussianWeight t (z : E) * gaussianWeight h (x - c) * r ^ finrank ℝ E :=
      mul_nonneg (mul_nonneg (gaussianWeight_pos _ _).le (gaussianWeight_pos _ _).le)
        (by positivity)
    linarith [mul_le_mul_of_nonneg_left hms' hw]
  have _ := isProbabilityMeasure_gaussianAddDiscreteMeasure L r s hr hs
  have hL : ENNReal.ofReal wL ≤ gaussianAddDiscreteMeasure L r s hs {z} := by
    rw [gaussianAddDiscreteMeasure_singleton_eq L r s hr hs z, ← mul_one (ENNReal.ofReal wL),
      ← lintegral_gaussianWeight_shifted h hh c, ← lintegral_const_mul _ hk_meas]
    exact lintegral_mono fun x ↦ (ENNReal.ofReal_mul hwL_nn).symm ▸ hpt x
  have hL_real : wL ≤ (gaussianAddDiscreteMeasure L r s hs {z}).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hL
  have hmt := (gaussianMass_mem_Icc_of_smoothingParameter_le L t ht ε hε
    (hη.trans (Real.le_sqrt_of_sq_le (by nlinarith))) 0).1
  rw [discreteGaussian_apply_toReal, sub_zero, mul_div_assoc']
  refine (div_le_iff₀ (gaussianMass_pos L t ht 0)).mpr ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL_real (gaussianMass_pos L t ht 0).le)
  refine (mul_le_mul_of_nonneg_left hmt hwL_nn).trans' (le_of_eq ?_)
  dsimp only [wL]
  change (1 - ε) / (1 + ε) * gaussianWeight t (z : E) = _
  field_simp

private lemma measureReal_eq_tsum_singleton (L : Type*) [Countable L] [MeasurableSpace L]
    [MeasurableSingletonClass L] (μ : Measure L) [IsProbabilityMeasure μ]
    {s : Set L} (hs : MeasurableSet s) :
    Summable (fun z : L ↦ (μ {z}).toReal) ∧
      μ.real s = ∑' z : L, s.indicator (fun z ↦ (μ {z}).toReal) z := by
  classical
  have hset (A : Set L) (hA : MeasurableSet A) :
      μ A = ∑' z : L, A.indicator (fun z ↦ μ {z}) z := by
    rw [← lintegral_indicator_one hA, lintegral_countable']
    exact tsum_congr fun z ↦ by simp [Set.indicator_apply]
  have hne : ∑' z : L, μ {z} ≠ ⊤ := by
    have h1 := hset Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at h1
    exact h1 ▸ ENNReal.one_ne_top
  refine ⟨ENNReal.summable_toReal hne, ?_⟩
  rw [Measure.real, hset s hs, ENNReal.tsum_toReal_eq fun z ↦ by
    by_cases hz : z ∈ s <;> simp [hz, measure_ne_top]]
  exact tsum_congr fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]

/-- Peikert's continuous-plus-discrete Gaussian coupling
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 2.10, p. 7; Peikert 2010, Theorem 3.1):
for `0 < r`, `0 < s`, `0 < ε`, and `smoothingParameter L ε ≤ s`,
`gaussianAddDiscreteMeasure L r s hs` is within Mathlib full-L¹ total variation distance `4 * ε`
(half-L¹ distance `2 * ε`) of `(discreteGaussian L √(r² + s²) ht 0).toMeasure`. -/
theorem tvDist_gaussianAddDiscreteMeasure_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (r s ε : ℝ) (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε)
    (hη : smoothingParameter L ε ≤ s) :
    tvDist (gaussianAddDiscreteMeasure L r s hs)
      (discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2))
        (Real.sqrt_pos.mpr (by positivity)) 0).toMeasure ≤ 4 * ε := by
  classical
  have _ := isProbabilityMeasure_gaussianAddDiscreteMeasure L r s hr hs
  let P := gaussianAddDiscreteMeasure L r s hs
  let Qpmf := discreteGaussian L (Real.sqrt (r ^ 2 + s ^ 2)) (Real.sqrt_pos.mpr (by positivity)) 0
  let Q := Qpmf.toMeasure
  obtain ⟨t, ht⟩ := exists_isHahnDecomposition P Q
  have htm : MeasurableSet t := ht.measurableSet
  have htv : tvDist P Q = 2 * (Q.real t - P.real t) := by
    rw [ht.tvDist_eq, probReal_compl_eq_one_sub htm, probReal_compl_eq_one_sub htm]
    ring
  obtain ⟨hQs, hQt⟩ := measureReal_eq_tsum_singleton L Q htm
  obtain ⟨hPs, hPt⟩ := measureReal_eq_tsum_singleton L P htm
  have hpt (z : L) : t.indicator (fun z ↦ (Q {z}).toReal) z -
      t.indicator (fun z ↦ (P {z}).toReal) z ≤ (2 * ε) * (Q {z}).toReal := by
    by_cases hz : z ∈ t
    · simp only [Set.indicator_of_mem hz]
      have hlb := gaussianAddDiscreteMeasure_singleton_ge L r s ε hr hs hε hη z
      rw [← PMF.toMeasure_apply_singleton Qpmf z (measurableSet_singleton z)] at hlb
      have hratio : 1 - (1 - ε) / (1 + ε) ≤ 2 * ε := by
        rw [one_sub_div (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
      have h1 := mul_le_mul_of_nonneg_right hratio (ENNReal.toReal_nonneg (a := Q {z}))
      linarith
    · simp only [Set.indicator_of_notMem hz, sub_self]
      positivity
  have hdiff : Q.real t - P.real t ≤ 2 * ε := by
    rw [hQt, hPt, ← Summable.tsum_sub (hQs.indicator t) (hPs.indicator t)]
    calc ∑' z : L, (t.indicator (fun z ↦ (Q {z}).toReal) z -
            t.indicator (fun z ↦ (P {z}).toReal) z)
        ≤ ∑' z : L, (2 * ε) * (Q {z}).toReal :=
          ((hQs.indicator t).sub (hPs.indicator t)).tsum_le_tsum hpt (hQs.mul_left _)
      _ = (2 * ε) * ∑' z : L, (Q {z}).toReal := tsum_mul_left
      _ = 2 * ε := by
          have h1 := (measureReal_eq_tsum_singleton L Q MeasurableSet.univ).2
          simp only [probReal_univ, Set.indicator_univ] at h1
          rw [← h1, mul_one]
  linarith

end PeikertCoupling

end Cslib.ForMathlib.ZLattice
