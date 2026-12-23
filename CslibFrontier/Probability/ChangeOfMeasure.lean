/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/InformationTheory/KullbackLeibler/ChangeOfMeasure.lean`)

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The change-of-measure inequality

For probability measures `μ` and `ν` with finite Kullback–Leibler divergence and a function `f`
integrable under `μ` with `exp ∘ f` integrable under `ν`,

`∫ f ∂μ ≤ KL(μ ‖ ν) + log ∫ exp f ∂ν`,

the divergence in nats. This is the easy half of the Donsker–Varadhan variational formula, and
the change-of-measure step of PAC-Bayes bounds [McAllester1999] [ShalevShwartzBenDavid2014,
Section 31.1, inequality (31.2)]. The proof is Gibbs' inequality for the exponentially tilted
measure `ν.tilted f`, through Mathlib's `integral_llr_tilted_right`; the source derives it from
Jensen's inequality for discrete distributions, and the measure form covers that case.

For nonnegative `f`, finiteness of `∫ exp f ∂ν` already makes `f` integrable under `μ`, by the
inequality for the truncations `min f n` and monotone convergence; this applies the inequality to
unbounded functions, such as the binary relative entropy in the PAC-Bayes-kl bound.

For the indicator of an event times a constant, the inequality says that an event of small
probability `q` under `ν` has `μ`-probability at most `(KL(μ ‖ ν) + log 2) / log (1 / q)`. This is
the form used for decoding: a decoder that ignores the message succeeds with small probability.

The divergence of a point mass from a probability measure `ν` with an atom at `a` is
`log (1 / ν {a})`. This evaluates the change-of-measure bound at a point mass, which turns a
PAC-Bayes bound into an Occam bound.

## Main results

* `Cslib.Probability.integral_le_toReal_klDiv_add_log_integral_exp`: the change-of-measure
  inequality.
* `Cslib.Probability.integrable_of_lintegral_exp_ne_top`: integrability of nonnegative `f` with
  `∫ exp f ∂ν < ∞`.
* `Cslib.Probability.measureReal_mul_log_one_div_le`: events of small reference probability.
* `Cslib.Probability.klDiv_dirac_ne_top`, `Cslib.Probability.toReal_klDiv_dirac`: the divergence
  of a point mass.

## References

* [M. D. Donsker, S. R. S. Varadhan, *Asymptotic evaluation of certain Markov process
  expectations for large time, IV*][DonskerVaradhan1983]
* [D. A. McAllester, *PAC-Bayesian model averaging*][McAllester1999]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory

variable {α : Type*} {mα : MeasurableSpace α}

/-- **The change-of-measure inequality** (Donsker–Varadhan): for probability measures with
`klDiv μ ν ≠ ∞`, `∫ f ∂μ ≤ KL(μ ‖ ν) + log ∫ exp f ∂ν`, in nats. -/
theorem integral_le_toReal_klDiv_add_log_integral_exp {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ⊤) {f : α → ℝ} (hfμ : Integrable f μ)
    (hfν : Integrable (fun x => Real.exp (f x)) ν) :
    ∫ x, f x ∂μ ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 hkl
  have := isProbabilityMeasure_tilted hfν
  have hgibbs := integral_llr_add_sub_measure_univ_nonneg
    (hac.trans (absolutelyContinuous_tilted hfν)) (integrable_llr_tilted_right hac hfμ hint hfν)
  simp only [probReal_univ, add_sub_cancel_right,
    integral_llr_tilted_right hac hfμ hfν hint] at hgibbs
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith

/-- A nonnegative function whose exponential has finite `ν`-integral is `μ`-integrable whenever
`KL(μ ‖ ν) < ∞`: by change of measure, its truncations at level `n` have `μ`-integrals at most
`KL(μ ‖ ν) + log ∫ exp f ∂ν`. -/
theorem integrable_of_lintegral_exp_ne_top {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ⊤) {f : α → ℝ} (hfm : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hexp : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂ν ≠ ⊤) :
    Integrable f μ := by
  have hf_exp : Integrable (fun x => Real.exp (f x)) ν :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => by positivity)).2 hexp.lt_top⟩
  refine ⟨hfm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)).2 ?_⟩
  rw [lintegral_congr fun x => le_antisymm
        (Exists.elim (exists_nat_ge (f x)) fun n hn =>
          le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn)))
        (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    lintegral_iSup (fun n => (hfm.min measurable_const).ennreal_ofReal)
      fun _ _ h x => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 h))]
  refine (iSup_le fun n => ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν)))
  have hgi : Integrable (fun x => min (f x) n) μ :=
    .of_mem_Icc 0 n (by fun_prop)
      (ae_of_all _ fun x => ⟨le_min (hf0 x) (by positivity), min_le_right _ _⟩)
  have hei : Integrable (fun x => Real.exp (min (f x) n)) ν :=
    .of_mem_Icc 0 (Real.exp n) (by fun_prop)
      (ae_of_all _ fun x => ⟨by positivity, Real.exp_le_exp.2 (min_le_right _ _)⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi
    (ae_of_all _ fun x => le_min (hf0 x) (by positivity))]
  refine ENNReal.ofReal_le_ofReal
    ((integral_le_toReal_klDiv_add_log_integral_exp hkl hgi hei).trans
      (add_le_add_right (Real.log_le_log (integral_exp_pos hei)
        (integral_mono hei hf_exp fun _ => Real.exp_le_exp.2 (min_le_left _ _))) _))

/-- **An event of small reference probability.** If `A` has `ν`-probability at most `q`, then its
`μ`-probability is at most `(KL(μ ‖ ν) + log 2) / log (1 / q)`; this is the change-of-measure
inequality for the function `log (1 / q)` on `A` and `0` elsewhere. -/
theorem measureReal_mul_log_one_div_le {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ⊤) {A : Set α} (hA : MeasurableSet A) {q : ℝ}
    (hq : 0 < q) (hν : ν.real A ≤ q) :
    μ.real A * Real.log (1 / q) ≤ (klDiv μ ν).toReal + Real.log 2 := by
  have hexp : (fun x => Real.exp (A.indicator (fun _ => Real.log (1 / q)) x)) =
      fun x => 1 + A.indicator (fun _ => 1 / q - 1) x := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, Real.exp_log, Real.exp_neg, hq]
  have hi : Integrable (A.indicator fun _ => 1 / q - 1) ν := (integrable_const _).indicator hA
  have h := integral_le_toReal_klDiv_add_log_integral_exp hkl
    (f := A.indicator fun _ => Real.log (1 / q)) ((integrable_const _).indicator hA)
    (by rw [hexp]; exact (integrable_const _).add hi)
  rw [hexp, integral_add (integrable_const _) hi, integral_indicator_const _ hA,
    integral_indicator_const _ hA] at h
  simp only [smul_eq_mul, integral_const, probReal_univ, mul_sub, mul_one_div, mul_one] at h
  refine h.trans (add_le_add_right (Real.log_le_log ?_ ?_) _)
  · rcases (measureReal_nonneg (μ := ν) (s := A)).eq_or_lt with h0 | h0
    · simp [← h0]
    · linarith [div_pos h0 hq, measureReal_le_one (μ := ν) (s := A)]
  · linarith [(div_le_one hq).2 hν, measureReal_nonneg (μ := ν) (s := A)]

section Dirac

variable [MeasurableSingletonClass α] {ν : Measure α}

private theorem dirac_absolutelyContinuous {a : α} (ha : ν {a} ≠ 0) : Measure.dirac a ≪ ν :=
  fun _ hs => by
    rw [Measure.dirac_apply, Set.indicator_of_notMem
      fun h => ha (measure_mono_null (Set.singleton_subset_iff.2 h) hs)]

/-- The divergence of a point mass at an atom of `ν` is finite. -/
theorem klDiv_dirac_ne_top {a : α} (ha : ν {a} ≠ 0) :
    klDiv (Measure.dirac a) ν ≠ ⊤ :=
  klDiv_ne_top (dirac_absolutelyContinuous ha) (integrable_dirac eNorm_lt_top)

/-- The divergence of a point mass at an atom `a` of `ν` is `log (1 / ν {a})`, in nats. -/
theorem toReal_klDiv_dirac [IsProbabilityMeasure ν] {a : α} (ha : ν {a} ≠ 0) :
    (klDiv (Measure.dirac a) ν).toReal = -Real.log (ν.real {a}) := by
  have hac := dirac_absolutelyContinuous ha
  have hmass := congrArg (· {a}) (Measure.withDensity_rnDeriv_eq _ ν hac)
  rw [withDensity_apply _ (measurableSet_singleton a), lintegral_singleton,
    Measure.dirac_apply_of_mem (Set.mem_singleton a)] at hmass
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_dirac, llr,
    ENNReal.eq_inv_of_mul_eq_one_left hmass, ENNReal.toReal_inv, Real.log_inv, measureReal_def]

end Dirac

end Cslib.Probability
