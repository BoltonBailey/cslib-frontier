/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Value distributions and virtual valuations

This file sets up the Bayesian side of single-parameter mechanism design
([Roughgarden2013CS364A], Lecture 5; [Myerson1981]). A bidder's private valuation is drawn from a
distribution `μ` on `[0, h]` with density `f` (`HasValueDensity μ f h`). Its *virtual valuation*
is `φ(v) = v − (1 − F(v)) / f(v)` (Lecture 5, §2, Step 4). Here `1 − F(v)` is written
`μ.real (Ioi v)`, so the definition needs no separate cumulative distribution function. The
distribution is *regular* when `φ` is strictly increasing on `(0, h)` (Lecture 5,
Definition 3.1; see `IsRegular` for the boundary endpoints).

The main result is the one-dimensional revenue identity (Lecture 5, §2, Steps 1–4, eq. (4)). For
an allocation curve `g` that is measurable and bounded on `[0, h]`,
`E_v[v g(v) − ∫₀ᵛ g] = E_v[φ(v) g(v)]`.
The left side is the expected Myerson payment (Lecture 3, Theorem 4.3 (c)) of a bidder facing
allocation curve `g`. Roughgarden proves it by reversing the order of integration (Step 2) and then
integrating by parts (Step 3). We reverse the order of integration only
(`integral_intervalIntegral_eq_integral_measureReal_Ici_mul`): the tail `μ([z, ∞))` then cancels
the density in `φ`. No differentiability or monotonicity of `g` is needed.

The density is assumed positive on the open interval `(0, h)`. Without this, the identity can fail
on a set of positive measure where `f = 0` but `μ((v, ∞)) > 0`, because `φ` uses Lean's
`x / 0 = 0`. Even with interior positivity, `φ(0)` depends on the chosen value `f(0)` on the null
singleton `{0}` (with `f(0) = 0` giving the division-by-zero artifact `φ(0) = 0`), while at `v = h`
we already have `μ((h, ∞)) = 0` so `φ(h) = h`. Defining `IsRegular` on `(0, h)` depends only on
points where `f > 0`, includes regular distributions whose density vanishes at `0` (such as
`f(v) = 2v` on `[0, 1]`, where `φ(v) → −∞` as `v → 0⁺`), and still extends to all of `(0, ∞)`
(`IsRegular.strictMonoOn_Ioi`).

## Main definitions

* `SingleParameter.HasValueDensity μ f h`: `μ` is a finite measure on `[0, h]` with density `f`,
  positive on `(0, h)`.
* `SingleParameter.virtualValue μ f v`: the virtual valuation `v − μ((v, ∞)) / f(v)`.
* `SingleParameter.IsRegular μ f h`: `μ` has a value density on `[0, h]` with `0 < h` and its
  virtual valuation is strictly increasing on `(0, h)`.

## Main results

* `SingleParameter.HasValueDensity.integral_payment_eq_integral_virtualValue_mul`: the
  one-dimensional revenue identity.
* `SingleParameter.HasValueDensity.integrable_virtualValue`: virtual valuations are integrable.
* `SingleParameter.IsRegular.strictMonoOn_Ioi`: a regular virtual valuation is strictly increasing
  on all of `(0, ∞)`, because `φ(v) = v` at and above `h`.
* `SingleParameter.virtualValue_uniform`, `SingleParameter.isRegular_uniform`: the uniform
  distribution on `[0, 1]` has `φ(v) = 2v − 1` and is regular (Lecture 5, §2).

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set
open Cslib.ForMathlib.MeasureTheory (integrable_intervalIntegral
  integral_intervalIntegral_eq_integral_measureReal_Ici_mul)

public section

namespace Cslib.GameTheory.SingleParameter

/-- `μ` is a finite valuation measure on `[0, h]` with density `f`, and `f` is positive on the
interior `(0, h)`. -/
structure HasValueDensity (μ : Measure ℝ) (f : ℝ → NNReal) (h : ℝ) : Prop where
  /-- The valuation measure has finite total mass (equivalently, `f` is integrable on `[0, h]`). -/
  isFiniteMeasure : IsFiniteMeasure μ
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- `μ` is Lebesgue measure on `[0, h]` weighted by `f`. -/
  eq_withDensity : μ = (volume.restrict (Icc 0 h)).withDensity fun v => (f v : ENNReal)
  /-- The density is positive on the interior of the support. -/
  pos : ∀ v ∈ Ioo 0 h, 0 < f v

/-- The **virtual valuation** `φ(v) = v − (1 − F(v)) / f(v)` ([Roughgarden2013CS364A], Lecture 5,
§2, Step 4), with `1 − F(v) = μ((v, ∞))`. -/
@[expose] noncomputable def virtualValue (μ : Measure ℝ) (f : ℝ → NNReal) (v : ℝ) : ℝ :=
  v - μ.real (Ioi v) / f v

/-- A valuation distribution on `[0, h]` is **regular** if it has a finite interior-positive value
density on `[0, h]` (`HasValueDensity μ f h`) with `0 < h` and its virtual valuation is strictly
increasing on `(0, h)` ([Roughgarden2013CS364A], Lecture 5, Definition 3.1).

Bundling `HasValueDensity μ f h` and `0 < h` rules out division-by-zero artifacts from passing a
zero or mismatched density on `(0, h)`, infinite-mass densities where `μ.real (Ioi v)` collapses
via `ENNReal.toReal ⊤ = 0`, and vacuous empty intervals `(0, h)`. Restricting monotonicity to the
open interior `(0, h)` avoids the lower endpoint `v = 0`, where `f` is unconstrained by
`HasValueDensity` and `f(0) = 0` produces `φ(0) = 0` (while textbook regular densities such as
`f(v) = 2v` on `[0, 1]` have `φ(v) → −∞` as `v → 0⁺`, so no real value at `0` makes `φ` monotone
on `[0, h]`). At and above the upper endpoint `h`, `HasValueDensity.virtualValue_eq_self` gives
`φ(v) = v`, so `IsRegular` extends automatically to `(0, ∞)` (`IsRegular.strictMonoOn_Ioi`), and
in particular to `(0, h]`. -/
structure IsRegular (μ : Measure ℝ) (f : ℝ → NNReal) (h : ℝ) : Prop where
  /-- `μ` is a finite measure on `[0, h]` with measurable interior-positive density `f`. -/
  hasValueDensity : HasValueDensity μ f h
  /-- The upper support bound is strictly positive, so `(0, h)` and `μ` are nontrivial. -/
  h_pos : 0 < h
  /-- The virtual valuation is strictly increasing on `(0, h)`. -/
  strictMonoOn : StrictMonoOn (virtualValue μ f) (Ioo 0 h)

/-- The tail `v ↦ μ((v, ∞))` of a finite measure is measurable (it is antitone). -/
theorem measurable_measureReal_Ioi (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun v => μ.real (Ioi v) :=
  Antitone.measurable fun _ _ hab => measureReal_mono (Ioi_subset_Ioi hab)

/-- The virtual valuation never exceeds the valuation. -/
theorem virtualValue_le (μ : Measure ℝ) (f : ℝ → NNReal) (v : ℝ) : virtualValue μ f v ≤ v :=
  sub_le_self _ (by positivity)

namespace HasValueDensity

variable {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}

theorem absolutelyContinuous (hμ : HasValueDensity μ f h) : μ ≪ volume :=
  hμ.eq_withDensity ▸ (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Almost every valuation lies in `[0, h]`. -/
theorem ae_mem (hμ : HasValueDensity μ f h) : ∀ᵐ v ∂μ, v ∈ Icc 0 h :=
  hμ.eq_withDensity ▸ (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)

/-- A distribution with a density has no atoms. -/
theorem nullSingletonClass (hμ : HasValueDensity μ f h) : NullSingletonClass μ :=
  ⟨fun x => hμ.absolutelyContinuous (measure_singleton x)⟩

/-- No mass lies above `h`. -/
theorem measure_Ioi_eq_zero (hμ : HasValueDensity μ f h) {v : ℝ} (hv : h ≤ v) :
    μ (Ioi v) = 0 :=
  measure_mono_null (t := {w | w ∉ Icc 0 h})
    (fun w (hw : v < w) (hw' : w ∈ Icc 0 h) => absurd (hw'.2.trans hv) (not_le.2 hw))
    (ae_iff.1 hμ.ae_mem)

/-- Above the support, the virtual valuation is the valuation. -/
theorem virtualValue_eq_self (hμ : HasValueDensity μ f h) {v : ℝ} (hv : h ≤ v) :
    virtualValue μ f v = v := by
  simp [virtualValue, measureReal_def, hμ.measure_Ioi_eq_zero hv]

/-- Integrals against `μ` are integrals of `f · g` over `[0, h]`. -/
theorem integral_eq (hμ : HasValueDensity μ f h) (g : ℝ → ℝ) :
    ∫ v, g v ∂μ = ∫ v in Icc 0 h, (f v : ℝ) * g v := by
  rw [hμ.eq_withDensity, integral_withDensity_eq_integral_smul hμ.measurable]
  rfl

/-- The density `f` is integrable on `[0, h]`. -/
theorem integrableOn_density (hμ : HasValueDensity μ f h) :
    IntegrableOn (fun v => (f v : ℝ)) (Icc 0 h) := by
  have := hμ.isFiniteMeasure
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      ((volume.restrict (Icc 0 h)).withDensity fun v => (f v : ENNReal)) :=
    hμ.eq_withDensity ▸ integrable_const (1 : ℝ)
  simpa only [IntegrableOn, NNReal.smul_def, smul_eq_mul, mul_one] using
    (integrable_withDensity_iff_integrable_smul hμ.measurable).1 h1

/-- Dividing by the density cancels it: `∫ (t / f) · g dμ = ∫_{(0, h]} t · g`. -/
theorem integral_div_mul (hμ : HasValueDensity μ f h) (t g : ℝ → ℝ) :
    ∫ v, t v / f v * g v ∂μ = ∫ v in Ioc 0 h, t v * g v := by
  rw [hμ.integral_eq, integral_Icc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have : (f v : ℝ) ≠ 0 := by exact_mod_cast (hμ.pos v hv).ne'
  field_simp

theorem integrable_div_mul (hμ : HasValueDensity μ f h) {t g : ℝ → ℝ} (ht : Measurable t)
    (hg : Measurable g) {C : ℝ} (hC : ∀ v ∈ Icc 0 h, |t v * g v| ≤ C) :
    Integrable (fun v => t v / f v * g v) μ := by
  rw [hμ.eq_withDensity, integrable_withDensity_iff_integrable_smul hμ.measurable]
  refine Integrable.of_bound ((hμ.measurable.coe_nnreal_real).smul
    ((ht.div hμ.measurable.coe_nnreal_real).mul hg)).aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Icc).mono fun v hv => ?_)
  rw [NNReal.smul_def, smul_eq_mul, Real.norm_eq_abs]
  by_cases hfv : (f v : ℝ) = 0
  · simpa [hfv] using (abs_nonneg _).trans (hC v hv)
  · rw [← mul_assoc, mul_div_cancel₀ _ hfv]
    exact hC v hv

theorem measurable_virtualValue (hμ : HasValueDensity μ f h) :
    Measurable (virtualValue μ f) := by
  have := hμ.isFiniteMeasure
  exact measurable_id.sub ((measurable_measureReal_Ioi μ).div hμ.measurable.coe_nnreal_real)

/-- Virtual valuations are integrable. -/
theorem integrable_virtualValue (hμ : HasValueDensity μ f h) :
    Integrable (virtualValue μ f) μ := by
  have := hμ.isFiniteMeasure
  refine (Integrable.of_bound (by fun_prop) h (hμ.ae_mem.mono fun v hv => ?_)).sub ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg hv.1]; exact hv.2
  · simpa only [mul_one] using hμ.integrable_div_mul (measurable_measureReal_Ioi μ)
      (measurable_const (a := (1 : ℝ))) (C := μ.real univ) fun v _ => by
        rw [mul_one, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _)

/-- **One-dimensional revenue identity** ([Roughgarden2013CS364A], Lecture 5, §2, Steps 1–4,
eq. (4)). For an allocation curve `g` that is measurable and bounded on `[0, h]`, the expected
Myerson payment `v g(v) − ∫₀ᵛ g` equals the expected virtual surplus `φ(v) g(v)`. -/
theorem integral_payment_eq_integral_virtualValue_mul
    (hμ : HasValueDensity μ f h) {g : ℝ → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ v ∈ Icc 0 h, |g v| ≤ B) :
    ∫ v, (v * g v - ∫ z in (0 : ℝ)..v, g z) ∂μ = ∫ v, virtualValue μ f v * g v ∂μ := by
  have := hμ.isFiniteMeasure
  have := hμ.nullSingletonClass
  have hae := hμ.ae_mem
  have hgI : IntegrableOn g (Ioc 0 h) := Integrable.of_bound hg.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioc).mono fun v hv => hB v (Ioc_subset_Icc_self hv))
  have h1 : Integrable (fun v => v * g v) μ :=
    Integrable.of_bound (by fun_prop) (h * B) (hae.mono fun v hv => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv.1]
      gcongr
      · exact hv.1.trans hv.2
      · exact hv.2
      · exact hB v hv)
  have h2 : Integrable (fun v => ∫ z in (0 : ℝ)..v, g z) μ :=
    integrable_intervalIntegral aemeasurable_const aemeasurable_id
      (hae.mono fun _ hv => ⟨⟨le_rfl, hv.1.trans hv.2⟩, hv⟩) hgI
  have h3 : Integrable (fun v => μ.real (Ioi v) / f v * g v) μ :=
    hμ.integrable_div_mul (measurable_measureReal_Ioi μ) hg (C := μ.real univ * B) fun v hv => by
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul (measureReal_mono (subset_univ _)) (hB v hv) (abs_nonneg _)
        measureReal_nonneg
  have hφ : (fun v => virtualValue μ f v * g v) = fun v => v * g v - μ.real (Ioi v) / f v * g v :=
    funext fun v => by simp only [virtualValue, sub_mul]
  rw [integral_sub h1 h2, hφ, integral_sub h1 h3,
    integral_intervalIntegral_eq_integral_measureReal_Ici_mul hae hgI, hμ.integral_div_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun z _ => by
    rw [measureReal_congr (Ioi_ae_eq_Ici (μ := μ) (a := z))]

end HasValueDensity

/-- A regular virtual valuation is strictly increasing on all of `(0, ∞)`: at and above `h` it is
the identity, and below it never exceeds the valuation. -/
theorem IsRegular.strictMonoOn_Ioi {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}
    (hreg : IsRegular μ f h) :
    StrictMonoOn (virtualValue μ f) (Ioi 0) := by
  intro a ha b hb hab
  rcases lt_or_ge b h with hbh | hbh
  · exact hreg.strictMonoOn ⟨ha, hab.trans hbh⟩ ⟨hb, hbh⟩ hab
  · rw [hreg.hasValueDensity.virtualValue_eq_self hbh]
    exact (virtualValue_le μ f a).trans_lt hab

/-! ### The uniform distribution -/

/-- The uniform distribution on `[0, 1]` has density `1`. -/
theorem hasValueDensity_uniform : HasValueDensity (volume.restrict (Icc 0 1)) (fun _ => 1) 1 where
  isFiniteMeasure := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  measurable := measurable_const
  eq_withDensity := by simp
  pos := fun _ _ => one_pos

/-- The uniform distribution on `[0, 1]` has virtual valuation `φ(v) = 2v − 1` on `[0, 1]`
([Roughgarden2013CS364A], Lecture 5, §2). -/
theorem virtualValue_uniform {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1) v = 2 * v - 1 := by
  have hset : Ioi v ∩ Icc (0 : ℝ) 1 = Ioc v 1 := by ext; grind
  rw [virtualValue, measureReal_def, Measure.restrict_apply measurableSet_Ioi, hset,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hv.2), NNReal.coe_one, div_one]
  ring

/-- The uniform distribution on `[0, 1]` is regular. -/
theorem isRegular_uniform : IsRegular (volume.restrict (Icc 0 1)) (fun _ => 1) 1 where
  hasValueDensity := hasValueDensity_uniform
  h_pos := zero_lt_one
  strictMonoOn a ha b hb hab := by
    rw [virtualValue_uniform (Ioo_subset_Icc_self ha),
      virtualValue_uniform (Ioo_subset_Icc_self hb)]
    linarith

/-! ### Regression witnesses for density and regularity guards -/

/-- Negative regression witness: on an irregular bimodal probability distribution (`3/2` on
`[0, 1/2]`, `1/2` on `(1/2, 1]`), both its true positive density and the zero density are rejected
by `IsRegular` (blocking the `a / 0 = 0` loophole). -/
private example :
    let fBimod : ℝ → NNReal := fun v => if v ≤ 1 / 2 then (3 / 2 : NNReal) else (1 / 2 : NNReal)
    let μBimod : Measure ℝ :=
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun v => (fBimod v : ENNReal)
    HasValueDensity μBimod fBimod 1 ∧
      ¬ IsRegular μBimod fBimod 1 ∧
      ¬ IsRegular μBimod (fun _ => 0) 1 := by
  intro fBimod μBimod
  have hmeas : Measurable fBimod :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hle2 : ∀ v : ℝ, (fBimod v : ENNReal) ≤ ENNReal.ofReal 2 := fun v => by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [fBimod]
    split_ifs <;> norm_num
  have hfin : IsFiniteMeasure μBimod := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ v in Icc (0 : ℝ) 1, (fBimod v : ENNReal)
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal 2 := lintegral_mono hle2
      _ < ⊤ := by simp⟩
  have hdens : HasValueDensity μBimod fBimod 1 :=
    ⟨hfin, hmeas, rfl, fun _ _ => by dsimp only [fBimod]; split_ifs <;> positivity⟩
  refine ⟨hdens, fun hreg => ?_, fun hzero =>
    absurd (hzero.hasValueDensity.pos (1 / 2) (by norm_num)) (lt_irrefl _)⟩
  have hlt := hreg.strictMonoOn (a := (1 / 2 : ℝ)) (by norm_num) (b := (3 / 5 : ℝ))
    (by norm_num) (by norm_num)
  have htail : ∀ v ∈ Ico (1 / 2 : ℝ) 1, μBimod (Ioi v) = ENNReal.ofReal ((1 - v) / 2) :=
    fun v hv => by
      rw [withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        show Ioi v ∩ Icc (0 : ℝ) 1 = Ioc v 1 by ext; grind,
        setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => ENNReal.ofReal (1 / 2))
          fun x hx => by
            dsimp only [fBimod]
            rw [ite_eq_right (by linarith [hv.1, hx.1] : ¬ x ≤ 1 / 2), ← ENNReal.ofReal_coe_nnreal]
            norm_num,
        setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring
  have h1 : virtualValue μBimod fBimod (1 / 2) = 1 / 3 := by
    rw [virtualValue, measureReal_def, htail (1 / 2) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    dsimp only [fBimod]
    rw [ite_eq_left (le_refl (1 / 2 : ℝ))]
    norm_num
  have h2 : virtualValue μBimod fBimod (3 / 5) = 1 / 5 := by
    rw [virtualValue, measureReal_def, htail (3 / 5) (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    dsimp only [fBimod]
    rw [ite_eq_right (by norm_num : ¬ (3 / 5 : ℝ) ≤ 1 / 2)]
    norm_num
  linarith

/-- Negative regression witness: the non-integrable pole density `fInf(v) = (1 - v)⁻¹` on `[0, 1]`
fails both `HasValueDensity` and `IsRegular` (blocking the `ENNReal.toReal ⊤ = 0` loophole), and
the zero measure on `[0, 0]` fails `IsRegular`. -/
private example :
    let fInf : ℝ → NNReal := fun v => Real.toNNReal (1 / (1 - v))
    let μInf : Measure ℝ :=
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun v => (fInf v : ENNReal)
    ¬ HasValueDensity μInf fInf 1 ∧
      ¬ IsRegular μInf fInf 1 ∧
      ¬ IsRegular 0 (fun _ => 0) 0 := by
  intro fInf μInf
  have hnotDens : ¬ HasValueDensity μInf fInf 1 := fun hμ => by
    have hint : IntervalIntegrable (fun v : ℝ => (1 - v)⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 <|
        (hμ.integrableOn_density.mono_set Ioc_subset_Icc_self).congr_fun
          (fun v hv => by
            simp only [fInf, one_div]
            exact Real.coe_toNNReal _ (inv_nonneg.2 (sub_nonneg.2 hv.2)))
          measurableSet_Ioc
    have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
      simpa only [sub_zero, sub_self, sub_sub_cancel] using (hint.comp_sub_left (1 : ℝ)).symm
    exact (by simp [intervalIntegrable_inv_iff] :
      ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1) hinv
  exact ⟨hnotDens, fun h => hnotDens h.hasValueDensity, fun h => lt_irrefl _ h.h_pos⟩

end Cslib.GameTheory.SingleParameter
