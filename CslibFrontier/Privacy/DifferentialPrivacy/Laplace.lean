/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
public import CslibFrontier.Privacy.DifferentialPrivacy.Sensitivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Tactic.RealLog
import Mathlib.Probability.Distributions.Exponential

/-!
# The continuous Laplace mechanism on `ℝ`

The continuous Laplace distribution `laplaceMeasure μ σ` with location `μ : ℝ` and scale `σ > 0`
has probability density `x ↦ (2 σ)⁻¹ * exp (-|x - μ| / σ)` with respect to Lebesgue measure
([Vadhan2016, Definition 1.2, p. 8]; when `σ ≤ 0` it defaults to `Measure.dirac μ`, matching
`ProbabilityTheory.gaussianReal`). Because `laplacePDF 0 σ` equals `(1 / 2) · exponentialPDF σ⁻¹`
on `[0, ∞)` and is even, normalization (`lintegral_laplacePDF_eq_one`), translation
(`laplaceMeasure_eq_map_add`), and exact two-sided tail probability
`Pr[|Lap(σ)| > r] = exp (-r / σ)` for `r ≥ 0` (`laplaceMeasure_abs_sub_gt`) follow from
Mathlib's exponential distribution (`ProbabilityTheory.exponentialPDF`).

For a real-valued query `q : D → ℝ` of sensitivity at most `B` (`Sensitivity Adj q B`),
releasing `laplaceMeasure (q x) (B / ε)` satisfies the event inequality of `ε`-differential
privacy (`laplaceMeasure_differentiallyPrivate`, [Vadhan2016, Theorem 1.3, p. 8]) and has error
at most `(B / ε) * ln (1 / β)` except with probability at most `β` for every `B ≥ 0` and
`ε, β > 0` (`laplaceMeasure_accuracy`). When every pair of inputs has query difference at most
`B`, the laws are `(ε, 0)`-pairwise close (`pairwiseClose_laplaceMeasure`).

## Main definitions

* `Cslib.Privacy.laplacePDFReal`: real-valued Laplace density `(2 * σ)⁻¹ * exp (-|x - μ| / σ)`
  for `σ > 0` (and `0` for `σ ≤ 0`).
* `Cslib.Privacy.laplacePDF`: `ℝ≥0∞`-valued Laplace density.
* `Cslib.Privacy.laplaceMeasure`: the Laplace probability measure on `ℝ`.

## Main results

* `Cslib.Privacy.lintegral_laplacePDF_eq_one`,
  `Cslib.Privacy.isProbabilityMeasure_laplaceMeasure`: `laplaceMeasure μ σ` is a probability
  measure.
* `Cslib.Privacy.laplaceMeasure_abs_sub_gt`,
  `Cslib.Privacy.laplaceMeasure_abs_sub_gt_mul`: exact two-sided tail probabilities.
* `Cslib.Privacy.laplaceMeasure_differentiallyPrivate`: `(ε, 0)`-differential privacy for
  `Sensitivity Adj q B` ([Vadhan2016, Theorem 1.3]).
* `Cslib.Privacy.laplaceMeasure_accuracy`: high-probability `(B / ε) * ln (1 / β)` accuracy
  ([Vadhan2016, Theorem 1.3]).
* `Cslib.Privacy.pairwiseClose_laplaceMeasure`: `PairwiseClose` specialization for global
  sensitivity on all pairs.

## References

* [Vadhan2016]
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

public section

namespace Cslib.Privacy

section LaplacePDF

/-- Real-valued probability density function of the Laplace distribution with location `μ` and
scale `σ` (zero when `σ ≤ 0`). -/
noncomputable def laplacePDFReal (μ σ x : ℝ) : ℝ :=
  if σ ≤ 0 then 0 else (2 * σ)⁻¹ * Real.exp (-|x - μ| / σ)

theorem laplacePDFReal_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    laplacePDFReal μ σ x = (2 * σ)⁻¹ * Real.exp (-|x - μ| / σ) :=
  ite_eq_right (not_le.mpr hσ)

@[simp]
theorem laplacePDFReal_of_nonpos (μ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) (x : ℝ) :
    laplacePDFReal μ σ x = 0 :=
  ite_eq_left hσ

theorem laplacePDFReal_nonneg (μ σ x : ℝ) : 0 ≤ laplacePDFReal μ σ x := by
  unfold laplacePDFReal
  split_ifs with hσ
  · exact le_rfl
  · have : 0 < σ := lt_of_not_ge hσ
    positivity

@[fun_prop]
theorem measurable_laplacePDFReal (μ σ : ℝ) : Measurable (laplacePDFReal μ σ) := by
  unfold laplacePDFReal
  split_ifs <;> fun_prop

theorem laplacePDFReal_add (μ σ x : ℝ) :
    laplacePDFReal μ σ (x + μ) = laplacePDFReal 0 σ x := by
  simp [laplacePDFReal]

/-- `ℝ≥0∞`-valued probability density function of the Laplace distribution with location `μ` and
scale `σ`. -/
noncomputable def laplacePDF (μ σ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (laplacePDFReal μ σ x)

theorem laplacePDF_eq_ofReal (μ σ x : ℝ) :
    laplacePDF μ σ x = ENNReal.ofReal (laplacePDFReal μ σ x) := by
  rfl

theorem laplacePDF_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    laplacePDF μ σ x = ENNReal.ofReal ((2 * σ)⁻¹ * Real.exp (-|x - μ| / σ)) := by
  rw [laplacePDF_eq_ofReal, laplacePDFReal_of_pos μ hσ]

@[simp]
theorem laplacePDF_of_nonpos (μ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) (x : ℝ) :
    laplacePDF μ σ x = 0 := by
  rw [laplacePDF_eq_ofReal, laplacePDFReal_of_nonpos μ hσ, ENNReal.ofReal_zero]

@[fun_prop]
theorem measurable_laplacePDF (μ σ : ℝ) : Measurable (laplacePDF μ σ) :=
  Measurable.ennreal_ofReal (measurable_laplacePDFReal μ σ)

theorem laplacePDF_add (μ σ x : ℝ) : laplacePDF μ σ (x + μ) = laplacePDF 0 σ x := by
  rw [laplacePDF_eq_ofReal, laplacePDF_eq_ofReal, laplacePDFReal_add]

private theorem laplacePDF_zero_neg (σ x : ℝ) : laplacePDF 0 σ (-x) = laplacePDF 0 σ x := by
  simp [laplacePDF_eq_ofReal, laplacePDFReal, abs_neg]

private theorem laplacePDF_zero_eq_half_exponentialPDF {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    laplacePDF 0 σ x = (2 : ℝ≥0∞)⁻¹ * exponentialPDF σ⁻¹ x := by
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [laplacePDF_of_pos 0 hσ, exponentialPDF_of_nonneg hx, h2,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  simp only [sub_zero, abs_of_nonneg hx]
  ring_nf

private theorem setLIntegral_exponentialPDF_Ioi {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioi t, exponentialPDF r x = ENNReal.ofReal (Real.exp (-(r * t))) := by
  have hadd :
      (∫⁻ x in Iic t, exponentialPDF r x) + ∫⁻ x in Ioi t, exponentialPDF r x = 1 := by
    have h := lintegral_add_compl (μ := volume) (exponentialPDF r) (measurableSet_Iic (a := t))
    rw [compl_Iic, lintegral_exponentialPDF_eq_one hr] at h
    exact h
  have hanti :
      ∫⁻ x in Iic t, exponentialPDF r x = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
    simpa [ht] using lintegral_exponentialPDF_eq_antiDeriv hr t
  rw [hanti] at hadd
  have hlt : ENNReal.ofReal (1 - Real.exp (-(r * t))) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [add_comm] at hadd
  have hsub := ENNReal.eq_sub_of_add_eq hlt hadd
  rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  ring_nf

private theorem setLIntegral_laplacePDF_Ioi {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Ioi t, laplacePDF 0 σ x =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-t / σ)) := by
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := fun x => (2 : ℝ≥0∞)⁻¹ * exponentialPDF σ⁻¹ x)
    (fun x hx => laplacePDF_zero_eq_half_exponentialPDF hσ (ht.trans hx.le))]
  rw [lintegral_const_mul' _ _ (by norm_num), setLIntegral_exponentialPDF_Ioi (inv_pos.mpr hσ) ht,
    show -(σ⁻¹ * t) = -t / σ by ring]

private theorem setLIntegral_laplacePDF_Iio {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in Iio (-t), laplacePDF 0 σ x =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-t / σ)) := by
  have hpre : (Neg.neg ⁻¹' Iio (-t) : Set ℝ) = Ioi t := by
    ext x
    simp
  have hmap : ∫⁻ x in Iio (-t), laplacePDF 0 σ x = ∫⁻ x in Ioi t, laplacePDF 0 σ x := by
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
      measurableEmbedding_neg.restrict_map,
      lintegral_map (measurable_laplacePDF 0 σ) measurable_neg]
    simp only [laplacePDF_zero_neg, hpre]
  rw [hmap, setLIntegral_laplacePDF_Ioi hσ ht]

/-- The Laplace density integrates to `1` for every location `μ` and scale `σ > 0`. -/
@[simp]
theorem lintegral_laplacePDF_eq_one (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x, laplacePDF μ σ x = 1 := by
  have hshift : ∫⁻ x, laplacePDF μ σ x = ∫⁻ x, laplacePDF 0 σ x := by
    simpa [laplacePDF_add] using
      (lintegral_add_right_eq_self (fun x => laplacePDF μ σ x) μ).symm
  rw [hshift, ← lintegral_add_compl (μ := volume) (laplacePDF 0 σ)
      (measurableSet_Iio (a := (0 : ℝ))),
    compl_Iio, Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := (0 : ℝ))).symm]
  have h1 : ∫⁻ x in Iio (0 : ℝ), laplacePDF 0 σ x =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-0 / σ)) := by
    simpa using setLIntegral_laplacePDF_Iio hσ le_rfl
  rw [h1, setLIntegral_laplacePDF_Ioi hσ le_rfl]
  simp only [neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Shifting the mean of a Laplace density by at most `Δ` changes its value by a factor of at
most `exp (Δ / σ)`. -/
theorem laplacePDF_le_exp_mul {μ₀ μ₁ σ Δ : ℝ} (hσ : 0 < σ) (hμ : |μ₀ - μ₁| ≤ Δ) (x : ℝ) :
    laplacePDF μ₀ σ x ≤ ENNReal.ofReal (Real.exp (Δ / σ)) * laplacePDF μ₁ σ x := by
  rw [laplacePDF_of_pos _ hσ, laplacePDF_of_pos _ hσ,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : |x - μ₁| ≤ |x - μ₀| + Δ := by
    calc |x - μ₁| = |(x - μ₀) + (μ₀ - μ₁)| := by ring_nf
      _ ≤ |x - μ₀| + |μ₀ - μ₁| := abs_add_le _ _
      _ ≤ |x - μ₀| + Δ := add_le_add le_rfl hμ
  have hexp : Real.exp (-|x - μ₀| / σ) ≤ Real.exp (Δ / σ) * Real.exp (-|x - μ₁| / σ) := by
    real_log [htri, hσ]
  have h2σ : (0 : ℝ) ≤ (2 * σ)⁻¹ := by positivity
  calc (2 * σ)⁻¹ * Real.exp (-|x - μ₀| / σ)
      ≤ (2 * σ)⁻¹ * (Real.exp (Δ / σ) * Real.exp (-|x - μ₁| / σ)) :=
        mul_le_mul_of_nonneg_left hexp h2σ
    _ = Real.exp (Δ / σ) * ((2 * σ)⁻¹ * Real.exp (-|x - μ₁| / σ)) := by ring

end LaplacePDF

section LaplaceMeasure

/-- The continuous Laplace distribution on `ℝ` with location `μ` and scale `σ`
([Vadhan2016, Definition 1.2, p. 8]); when `σ ≤ 0` it defaults to `Measure.dirac μ`. -/
noncomputable def laplaceMeasure (μ σ : ℝ) : Measure ℝ :=
  if σ ≤ 0 then Measure.dirac μ else volume.withDensity (laplacePDF μ σ)

theorem laplaceMeasure_of_pos (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    laplaceMeasure μ σ = volume.withDensity (laplacePDF μ σ) :=
  ite_eq_right (not_le.mpr hσ)

@[simp]
theorem laplaceMeasure_of_nonpos (μ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    laplaceMeasure μ σ = Measure.dirac μ :=
  ite_eq_left hσ

instance isProbabilityMeasure_laplaceMeasure (μ σ : ℝ) :
    IsProbabilityMeasure (laplaceMeasure μ σ) where
  measure_univ := by
    by_cases hσ : σ ≤ 0
    · simp [laplaceMeasure_of_nonpos _ hσ]
    · have hσ' : 0 < σ := lt_of_not_ge hσ
      simp [laplaceMeasure_of_pos _ hσ', withDensity_apply _ MeasurableSet.univ,
        lintegral_laplacePDF_eq_one _ hσ']

/-- Translation invariance: `laplaceMeasure μ σ` is the pushforward of `laplaceMeasure 0 σ` by
`(· + μ)`. -/
theorem laplaceMeasure_eq_map_add (μ σ : ℝ) :
    laplaceMeasure μ σ = (laplaceMeasure 0 σ).map (· + μ) := by
  by_cases hσ : σ ≤ 0
  · rw [laplaceMeasure_of_nonpos _ hσ, laplaceMeasure_of_nonpos _ hσ]
    ext s hs
    simp [Measure.dirac_apply' _ hs]
  · have hσ' : 0 < σ := lt_of_not_ge hσ
    rw [laplaceMeasure_of_pos _ hσ', laplaceMeasure_of_pos _ hσ']
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply (measurable_add_const μ) hs,
      withDensity_apply _ (hs.preimage (measurable_add_const μ)),
      ← lintegral_indicator hs, ← lintegral_indicator (hs.preimage (measurable_add_const μ)),
      ← lintegral_add_right_eq_self (s.indicator (laplacePDF μ σ)) μ]
    congr 1
    ext z
    by_cases hz : z + μ ∈ s <;> simp [hz, laplacePDF_add]

/-- **Exact two-sided Laplace tail**: for `σ > 0` and `r ≥ 0`,
`Pr[|Lap(μ, σ) - μ| > r] = exp (-r / σ)`. -/
theorem laplaceMeasure_abs_sub_gt (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {r : ℝ} (hr : 0 ≤ r) :
    laplaceMeasure μ σ {x | r < |x - μ|} = ENNReal.ofReal (Real.exp (-r / σ)) := by
  have hshift : laplaceMeasure μ σ {x | r < |x - μ|} = laplaceMeasure 0 σ {z | r < |z|} := by
    rw [laplaceMeasure_eq_map_add,
      Measure.map_apply (measurable_add_const μ) (by measurability)]
    simp
  rw [hshift, laplaceMeasure_of_pos _ hσ, withDensity_apply _ (by measurability)]
  have hset : {z : ℝ | r < |z|} = Iio (-r) ∪ Ioi r := by
    ext z
    simp [lt_abs, lt_neg, or_comm]
  have hdisj : Disjoint (Iio (-r)) (Ioi r) := by
    rw [Set.disjoint_iff]
    intro z ⟨hz1, hz2⟩
    simp only [Set.mem_Iio, Set.mem_Ioi] at hz1 hz2
    linarith
  rw [hset, Measure.restrict_union hdisj measurableSet_Ioi, lintegral_add_measure,
    setLIntegral_laplacePDF_Iio hσ hr, setLIntegral_laplacePDF_Ioi hσ hr,
    ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Dimensionless two-sided Laplace tail: for `σ > 0` and `t ≥ 0`,
`Pr[|Lap(μ, σ) - μ| > σ * t] = exp (-t)`. -/
theorem laplaceMeasure_abs_sub_gt_mul (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    laplaceMeasure μ σ {x | σ * t < |x - μ|} = ENNReal.ofReal (Real.exp (-t)) := by
  rw [laplaceMeasure_abs_sub_gt μ hσ (mul_nonneg hσ.le ht)]
  congr 2
  field_simp

/-- Shifting the location of `laplaceMeasure` by at most `Δ` scales every event's measure by at
most `exp (Δ / σ)`. -/
theorem laplaceMeasure_apply_le {μ₀ μ₁ σ Δ : ℝ} (hσ : 0 < σ) (hμ : |μ₀ - μ₁| ≤ Δ) (S : Set ℝ) :
    laplaceMeasure μ₀ σ S ≤ ENNReal.ofReal (Real.exp (Δ / σ)) * laplaceMeasure μ₁ σ S := by
  rw [laplaceMeasure_of_pos _ hσ, laplaceMeasure_of_pos _ hσ]
  let ν := volume.withDensity (laplacePDF μ₁ σ)
  let T := toMeasurable ν S
  have hST : S ⊆ T := subset_toMeasurable ν S
  have hTm : MeasurableSet T := measurableSet_toMeasurable ν S
  have hνT : ν T = ν S := measure_toMeasurable S
  calc (volume.withDensity (laplacePDF μ₀ σ)) S
      ≤ (volume.withDensity (laplacePDF μ₀ σ)) T := measure_mono hST
    _ = ∫⁻ x in T, laplacePDF μ₀ σ x := withDensity_apply _ hTm
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (Real.exp (Δ / σ)) * laplacePDF μ₁ σ x :=
        setLIntegral_mono' hTm fun x _ => laplacePDF_le_exp_mul hσ hμ x
    _ = ENNReal.ofReal (Real.exp (Δ / σ)) * ∫⁻ x in T, laplacePDF μ₁ σ x :=
        lintegral_const_mul _ (measurable_laplacePDF μ₁ σ)
    _ = ENNReal.ofReal (Real.exp (Δ / σ)) * ν S := by
        rw [← withDensity_apply _ hTm, hνT]

/-- **Laplace mechanism privacy** ([Vadhan2016, Definition 1.2 & Theorem 1.3, p. 8]): releasing
`laplaceMeasure (q x) (B / ε)` for a query `q` of sensitivity at most `B` satisfies the
event inequality of `(ε, 0)`-differential privacy for every `ε > 0`. When `B = 0`, sensitivity
forces `q x = q y` on adjacent inputs, so the `Measure.dirac (q x)` branch is `(ε, 0)`-private.
(For a sensitivity bound `Δ ≤ B`, apply `Sensitivity.mono` first.) -/
theorem laplaceMeasure_differentiallyPrivate {D : Type*} {Adj : D → D → Prop} {q : D → ℝ}
    {B ε : ℝ} (hq : Sensitivity Adj q B) (hε : 0 < ε)
    ⦃x y : D⦄ (hxy : Adj x y) (S : Set ℝ) :
    laplaceMeasure (q x) (B / ε) S ≤
      ENNReal.ofReal (Real.exp ε) * laplaceMeasure (q y) (B / ε) S := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hq hxy)
  rcases hB0.eq_or_lt with rfl | hB
  · have hqeq : q x = q y := sub_eq_zero.mp (abs_nonpos_iff.mp (hq hxy))
    rw [hqeq]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le))
  · have h := laplaceMeasure_apply_le (div_pos hB hε) (hq hxy) S
    rwa [show B / (B / ε) = ε by field_simp] at h

/-- When `q` has sensitivity at most `B` across all pairs of inputs, the Laplace mechanism
laws `x ↦ laplaceMeasure (q x) (B / ε)` are `(ε, 0)`-pairwise close for every `ε > 0`. -/
theorem pairwiseClose_laplaceMeasure {D : Type*} {q : D → ℝ} {B ε : ℝ}
    (hq : Sensitivity (fun _ _ => True) q B) (hε : 0 < ε) :
    PairwiseClose (fun x => laplaceMeasure (q x) (B / ε)) ε 0 := by
  intro x y A _
  simpa using laplaceMeasure_differentiallyPrivate hq hε trivial A

/-- **Laplace mechanism accuracy** ([Vadhan2016, Theorem 1.3, p. 8]): for `B ≥ 0` and `ε, β > 0`,
the Laplace output with mean `μ` and scale `B / ε` deviates from `μ` by more than
`(B / ε) * ln (1 / β)` with probability at most `β`. -/
theorem laplaceMeasure_accuracy (μ : ℝ) {B ε β : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) (hβ : 0 < β) :
    laplaceMeasure μ (B / ε) {z | B / ε * Real.log (1 / β) < |z - μ|} ≤ ENNReal.ofReal β := by
  rcases hB.eq_or_lt with rfl | hBpos
  · rw [zero_div, zero_mul, laplaceMeasure_of_nonpos _ le_rfl,
      Measure.dirac_apply' _ (by measurability)]
    simp
  · rcases le_total β 1 with hβ1 | hβ1
    · have ht : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ1)
      rw [laplaceMeasure_abs_sub_gt_mul μ (div_pos hBpos hε) ht, one_div, Real.log_inv, neg_neg,
        Real.exp_log hβ]
    · exact (measure_mono (Set.subset_univ _)).trans
        (by simpa [measure_univ] using ENNReal.one_le_ofReal.mpr hβ1)

end LaplaceMeasure

end Cslib.Privacy
