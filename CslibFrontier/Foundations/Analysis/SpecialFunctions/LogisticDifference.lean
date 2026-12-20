/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LogisticMeasure
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The logistic law from the positive-part price

In a pair law of site flags the price of two lines gives the mean positive part of their
biased difference. Differentiating that price recovers the law of the difference
[OpenAI2026HamiltonianPermanent, Section 10.2]. The argument treats strict thresholds directly:
the indicator of a strict exceedance is a subgradient of the positive part even at a tie.

## Main results

* `map_sub_eq_scaledMeasure_of_max_price` recovers the difference law from the mean of
  a biased maximum, without separate moment or centering hypotheses.
* `eq_scaledMeasure_of_posPart_price` identifies an arbitrary Borel measure from its price.
* `integral_sq_scaledMeasure` gives the second moment at any real scale.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.Logistic

/-- Differentiability of the mean positive part identifies its derivative with the strict
upper tail. At a tie, zero is an admissible subgradient, so no atomlessness assumption is needed. -/
private theorem measureReal_Ioi_of_hasDerivAt_posPart (μ : Measure ℝ)
    (hi : ∀ t : ℝ, Integrable (fun x => max 0 (x + t)) μ) {b p : ℝ}
    (hfin : μ (Ioi (-b)) ≠ ⊤)
    (hd : HasDerivAt (fun t => ∫ x, max 0 (x + t) ∂μ) p b) : μ.real (Ioi (-b)) = p := by
  let S := Ioi (-b)
  have hmin : IsLocalMin (fun t => (∫ x, max 0 (x + t) ∂μ) - μ.real S * t) b := by
    refine .of_forall fun t => ?_
    have hpt (x : ℝ) : max 0 (x + b) + S.indicator (fun _ => t - b) x ≤ max 0 (x + t) := by
      by_cases h : -b < x
      · rw [Set.indicator_of_mem (show x ∈ S from h), max_eq_right (by linarith : 0 ≤ x + b)]
        linarith [le_max_right 0 (x + t)]
      · rw [Set.indicator_of_notMem (show x ∉ S from h), max_eq_left (by linarith : x + b ≤ 0),
          zero_add]
        exact le_max_left _ _
    have hind : Integrable (S.indicator (fun _ => t - b)) μ :=
      (integrableOn_const hfin).integrable_indicator measurableSet_Ioi
    have h := integral_mono ((hi b).add hind) (hi t) hpt
    change (∫ x, max 0 (x + b) + S.indicator (fun _ => t - b) x ∂μ) ≤ _ at h
    rw [integral_add (hi b) hind, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul] at h
    change (∫ x, max 0 (x + b) ∂μ) - μ.real S * b ≤ (∫ x, max 0 (x + t) ∂μ) - μ.real S * t
    dsimp only [S] at *
    linarith
  have hz := hmin.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id b).const_mul (μ.real S)))
  simpa [S] using (sub_eq_zero.mp (by simpa using hz)).symm

/-- A positive-part price equal to the softplus at scale `r > 0` determines the entire
distribution, including its second moment. -/
theorem eq_scaledMeasure_of_posPart_price (μ : Measure ℝ)
    {r : ℝ} (hr : 0 < r)
    (hprice : ∀ t : ℝ, (∫ x, max 0 (x + t) ∂μ) = r * Real.softplus (t / r)) :
    μ = scaledMeasure r := by
  have hi (t : ℝ) : Integrable (fun x => max 0 (x + t)) μ := by
    by_contra h
    exact (mul_pos hr (Real.softplus_pos _)).ne' ((hprice t).symm.trans (integral_undef h))
  have hfin (a : ℝ) : μ (Ioi a) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ((hi (1 - a)).measure_ge_lt_top zero_lt_one).ne ?_
    refine measure_mono fun x hx => le_max_of_le_right ?_
    change a < x at hx
    linarith
  have hmeas (a : ℝ) : μ (Ioi a) = scaledMeasure r (Ioi a) := by
    have hder := ((Real.hasDerivAt_softplus (-a / r)).comp (-a)
      ((hasDerivAt_id (-a)).div_const r)).const_mul r
    have hd : HasDerivAt (fun t => ∫ x, max 0 (x + t) ∂μ) (Real.sigmoid (-a / r)) (-a) := by
      rw [funext hprice]
      change HasDerivAt (fun x => r * Real.softplus (x / r)) _ (-a) at hder
      convert hder using 1
      field_simp
    have htail := measureReal_Ioi_of_hasDerivAt_posPart μ hi (b := -a) (by simpa using hfin a) hd
    rw [neg_neg] at htail
    apply (measureReal_eq_measureReal_iff (hfin a) (measure_ne_top _ _)).mp
    rw [htail, scaledMeasure_real_Ioi hr, neg_div]
  refine Measure.ext_of_Ioc' μ _ (fun a b _ => measure_ne_top_of_subset Ioc_subset_Ioi_self
    (hfin a)) ?_
  intro a b hab
  rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi hab.le)
    measurableSet_Ioi.nullMeasurableSet (hfin b), hmeas, hmeas,
    measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)]

private theorem integral_snd_eq_zero_of_max_price (μ : Measure (ℝ × ℝ))
    {r : ℝ} (hr : 0 < r)
    (hp : ∀ t : ℝ, (∫ x, max (x.1 + t) x.2 ∂μ) = r * Real.softplus (t / r))
    (hi : ∀ t : ℝ, Integrable (fun x => max (x.1 + t) x.2) μ) :
    Integrable Prod.snd μ ∧ ∫ x, x.2 ∂μ = 0 := by
  let m (t : ℝ) (x : ℝ × ℝ) := max (x.1 + t) x.2
  let d (n : ℕ) (x : ℝ × ℝ) := m 0 x - m (-n * r) x
  have hd (n : ℕ) : Integrable (d n) μ := (hi 0).sub (hi _)
  have hn (n : ℕ) : 0 ≤ᵐ[μ] d n := .of_forall fun x =>
    sub_nonneg.mpr (max_le_max (add_le_add_right
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hr.le) _) le_rfl)
  have hlim : Tendsto (fun n : ℕ => ∫ x, d n x ∂μ) atTop (𝓝 (∫ x, m 0 x ∂μ)) := by
    have hs := squeeze_zero (fun n : ℕ => (Real.softplus_pos (-n)).le)
      (fun n => Real.softplus_le_exp (-n))
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    simp only [d, m, integral_sub (hi 0) (hi _), hp, mul_div_cancel_right₀ _ hr.ne']
    simpa only [mul_zero, sub_zero] using
      (hs.const_mul r).const_sub (r * Real.softplus (0 / r))
  have hnonneg : 0 ≤ᵐ[μ] fun x => m 0 x - x.2 := .of_forall fun _ =>
    sub_nonneg.mpr (le_max_right ..)
  have he : (∫⁻ x, ENNReal.ofReal (m 0 x - x.2) ∂μ) = ENNReal.ofReal (∫ x, m 0 x ∂μ) := by
    refine tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hd n).aemeasurable.ennreal_ofReal) ?_ ?_) ?_
    · exact .of_forall fun x i j hij => ENNReal.ofReal_le_ofReal
        (sub_le_sub_left (max_le_max (add_le_add_right
          (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hij)) hr.le) _) le_rfl) _)
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ((x.1 - x.2) / r)] with n h
      simp only [d, m, max_eq_right (show x.1 + -↑n * r ≤ x.2 by
        linarith [(div_le_iff₀ hr).mp h])]
    · simp_rw [← ofReal_integral_eq_lintegral_ofReal (hd _) (hn _)]
      exact ENNReal.tendsto_ofReal hlim
  have hdif : Integrable (fun x => m 0 x - x.2) μ := by
    refine ⟨(hi 0).aestronglyMeasurable.sub measurable_snd.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
    rw [he]
    exact ENNReal.ofReal_lt_top
  have hy : Integrable Prod.snd μ := by
    exact ((hi 0).sub hdif).congr (.of_forall fun x => sub_sub_cancel _ _)
  have h := congrArg ENNReal.toReal he
  have hb : 0 < ∫ x, m 0 x ∂μ := (hp 0).symm ▸ mul_pos hr (Real.softplus_pos _)
  rw [← integral_eq_lintegral_of_nonneg_ae hnonneg hdif.1, ENNReal.toReal_ofReal hb.le,
    integral_sub (hi 0) hy] at h
  exact ⟨hy, sub_eq_self.mp h⟩

/-- A scaled softplus law for the expected maximum of the first coordinate plus a bias
and the second coordinate determines the distribution of their difference. -/
theorem map_sub_eq_scaledMeasure_of_max_price (μ : Measure (ℝ × ℝ)) {r : ℝ} (hr : 0 < r)
    (hp : ∀ t : ℝ, (∫ x, max (x.1 + t) x.2 ∂μ) = r * Real.softplus (t / r)) :
    μ.map (fun x => x.1 - x.2) = scaledMeasure r := by
  have hi (t : ℝ) : Integrable (fun x => max (x.1 + t) x.2) μ :=
    Integrable.of_integral_ne_zero ((hp t).symm ▸ (mul_pos hr (Real.softplus_pos _)).ne')
  obtain ⟨hy, hzero⟩ := integral_snd_eq_zero_of_max_price μ hr hp hi
  apply eq_scaledMeasure_of_posPart_price _ hr
  intro t
  have hm : Measurable (fun x : ℝ × ℝ => x.1 - x.2) := measurable_fst.sub measurable_snd
  rw [integral_map hm.aemeasurable (by fun_prop), ← hp t]
  have he (x : ℝ × ℝ) : max 0 (x.1 - x.2 + t) = max (x.1 + t) x.2 - x.2 := by grind
  simp_rw [he]
  rw [integral_sub (hi t) hy, hzero, sub_zero]

/-- Scaling the standard logistic law by a real factor scales the second moment by its square. -/
theorem integral_sq_scaledMeasure (r : ℝ) :
    (∫ x, x ^ 2 ∂scaledMeasure r) = r ^ 2 * ∫ x, x ^ 2 ∂measure := by
  rw [scaledMeasure,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul]

end Cslib.Logistic
