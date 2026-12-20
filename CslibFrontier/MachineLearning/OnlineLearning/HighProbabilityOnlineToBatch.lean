/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.AzumaPi
public import CslibFrontier.MachineLearning.LossMinimization.Basic
import CslibFrontier.Foundations.Probability.BernsteinPi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-probability online-to-batch conversion

Run an online learner on an i.i.d. sample `S = (z₀, …, z_{T-1})` from `D`. In round `t` it
commits to a loss function `f t S` that depends only on the examples before round `t`, and then
suffers the online loss `f t S (S t)`.

## Azuma–Hoeffding bounds

If every `f t S` takes values in `[a, b]`, then with probability at least `1 - δ`

  `(1 / T) ∑ t, ∫ f t S dD ≤ (1 / T) ∑ t, f t S (S t) + (b - a) √(ln (1 / δ) / (2 T))`

(`measureReal_average_integral_gt_le`). The differences `∫ f t S dD - f t S (S t)` are martingale
differences of the natural filtration of the sample, and Hoeffding's lemma bounds each of them on
an interval of length `b - a`. The Azuma–Hoeffding inequality under a product measure
(`ProbabilityTheory.measure_sum_ge_le_pi`) then bounds their sum. This is the conversion of
[CesaBianchiConconiGentile2004, Section II, Proposition 1] for bounded losses (there the loss range
is `[0, 1]` and the deviation term comes from Azuma's inequality; Section III applies the
conversion to the kernel Perceptron).

## Variance-sensitive Bernstein bounds

If each `f t S` also has conditional variance `∫ z, (f t S z - ∫ z', f t S z' ∂D)² ∂D ≤ s2 t`,
the product-filtration Bernstein bound (`ProbabilityTheory.measure_sum_gt_sqrt_add_le_pi`) refines
the worst-case sub-Gaussian deviation to

  `(1 / T) ∑ t, ∫ f t S dD ≤ (1 / T) ∑ t, f t S (S t) +
    (1 / T) √(2 (∑ t, s2 t) ln (1 / δ)) + 2 (b - a) ln (1 / δ) / (3 T)`

(`measureReal_average_integral_gt_le_bernstein`). Under a uniform variance bound `s2` across
rounds, the leading deviation term scales with `√(2 s2 ln (1 / δ) / T)` instead of
`(b - a) √(ln (1 / δ) / (2 T))`; in the zero-variance regime `s2 = 0`, this bound (driven by
`ProbabilityTheory.measure_sum_gt_sqrt_add_le_pi`) reduces to `2 (b - a) ln (1 / δ) / (3 T)`.

## Iterates and convex losses

For the iterates `w t S` of an online learner and a loss `ℓ` with values in `[a, b]`, the
average true risk `(1 / T) ∑ t, L_D (w t S)` is bounded by the average online loss plus the
corresponding Azuma–Hoeffding (`measureReal_average_trueRisk_gt_le`) or Bernstein
(`measureReal_average_trueRisk_gt_le_bernstein`) deviation term. For convex losses, Jensen's
inequality turns a worst-case regret bound `R` against `u ∈ K` (with `|ℓ w z - ℓ u z| ≤ c` on `K`)
into an excess true risk bound for the average iterate:

  `L_D ((1 / T) ∑ t, w t S) ≤ L_D u + R / T + c √(2 ln (1 / δ) / T)`

(`measureReal_trueRisk_average_gt_le`), or with conditional excess-loss variance at most `s2`,

  `L_D ((1 / T) ∑ t, w t S) ≤ L_D u + R / T + √(2 s2 ln (1 / δ) / T) + 4 c ln (1 / δ) / (3 T)`

(`measureReal_trueRisk_average_gt_le_bernstein`).

The in-expectation conversion uses only that `w t S` does not depend on `S t`. Here `f t S`
must not depend on any of the examples `S t, S (t + 1), …`, so that the differences form a
martingale. The faster rates for strongly convex losses and running time are not treated here.

## Main results

* `Cslib.MachineLearning.OnlineLearning.hasSubgaussianMGF_sum_integral_sub`: the sum of the
  differences between expected and online losses is sub-Gaussian.
* `Cslib.MachineLearning.OnlineLearning.measureReal_sum_integral_gt_le`,
  `Cslib.MachineLearning.OnlineLearning.measureReal_average_integral_gt_le`: the Azuma–Hoeffding
  high-probability conversion in sum and average form.
* `Cslib.MachineLearning.OnlineLearning.measureReal_average_trueRisk_gt_le`: the Azuma–Hoeffding
  form for the true risks of the iterates of an online learner.
* `Cslib.MachineLearning.OnlineLearning.measureReal_sum_integral_gt_le_bernstein`,
  `Cslib.MachineLearning.OnlineLearning.measureReal_average_integral_gt_le_bernstein`: the
  Bernstein conversion in sum and average form with per-round variance bounds `s2 t`.
* `Cslib.MachineLearning.OnlineLearning.measureReal_average_trueRisk_gt_le_bernstein`: the
  Bernstein form for the true risks of an online learner's iterates under uniform conditional
  variance `s2`.
* `Cslib.MachineLearning.OnlineLearning.measureReal_trueRisk_average_gt_le`,
  `Cslib.MachineLearning.OnlineLearning.measureReal_trueRisk_average_gt_le_bernstein`: excess true
  risk bounds for the average iterate under a convex loss and a regret bound.

## References

* [N. Cesa-Bianchi, A. Conconi, C. Gentile, *On the generalization ability of on-line learning
  algorithms*][CesaBianchiConconiGentile2004]
* [K. Azuma, *Weighted sums of certain dependent random variables*][Azuma1967]
* [D. A. Freedman, *On tail probabilities for martingales*][Freedman1975]
-/

public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

namespace Cslib.MachineLearning.OnlineLearning

variable {Z : Type*} [MeasurableSpace Z] {D : Measure Z} [IsProbabilityMeasure D] {T : ℕ}

/-! ### Azuma–Hoeffding bounds -/

private theorem integrable_slice_of_Icc {f : (Fin T → Z) → Z → ℝ}
    (hf : Measurable (Function.uncurry f)) {a b : ℝ} (hab : ∀ S z, f S z ∈ Set.Icc a b)
    (S : Fin T → Z) : Integrable (f S) D :=
  Integrable.of_mem_Icc a b (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable
    (Filter.Eventually.of_forall (hab S))

private theorem martingaleDiff_spec {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab : ∀ t S z, f t S z ∈ Set.Icc a b) :
    let Y : Fin T → (Fin T → Z) → ℝ := fun t S => ∫ z, f t S z ∂D - f t S (S t)
    (∀ t, Measurable (Y t)) ∧
    (∀ t s, t < s → ∀ S z, Y t (Function.update S s z) = Y t S) ∧
    (∀ t S, ∫ z, Y t (Function.update S t z) ∂D = 0) :=
  ⟨fun t => (hf t).stronglyMeasurable.integral_prod_right'.measurable.sub
      ((hf t).comp (measurable_id.prodMk (measurable_pi_apply t))),
    fun t s hts S z => by simp only [hfresh t s hts.le, Function.update_of_ne hts.ne],
    fun t S => by
      simp only [hfresh t t le_rfl, Function.update_self]
      rw [integral_sub (integrable_const _) (integrable_slice_of_Icc (hf t) (hab t) S)]
      simp⟩

/-- If `f t S` depends only on the examples before round `t` and takes values in `[a, b]`, the sum
of the differences `∫ f t S dD - f t S (S t)` between expected and online losses has a
sub-Gaussian moment generating function with parameter `T ((b - a) / 2) ^ 2`. -/
theorem hasSubgaussianMGF_sum_integral_sub {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab : ∀ t S z, f t S z ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun S => ∑ t, (∫ z, f t S z ∂D - f t S (S t)))
      (T * (‖b - a‖₊ / 2) ^ 2) (Measure.pi fun _ => D) := by
  obtain ⟨hmeas, hfr, hzero⟩ := martingaleDiff_spec (D := D) hf hfresh hab
  simpa [Finset.sum_const, nsmul_eq_mul] using hasSubgaussianMGF_sum_pi (μ := fun _ => D)
    (Y := fun t S => ∫ z, f t S z ∂D - f t S (S t)) (c := fun _ => ‖b - a‖₊)
    hmeas hfr hzero fun t S => ⟨∫ z, f t S z ∂D - b, fun z => by
      simp only [hfresh t t le_rfl, Function.update_self, coe_nnNorm, Real.norm_eq_abs]
      exact ⟨by linarith [(hab t S z).2], by linarith [(hab t S z).1, le_abs_self (b - a)]⟩⟩

/-- **High-probability online-to-batch conversion, sum form.** If `f t S` depends only on the
examples before round `t` and takes values in `[a, b]`, then for `T > 0` and `δ ∈ (0, 1]`, with
probability at least `1 - δ`, `∑ t, ∫ f t S dD ≤ ∑ t, f t S (S t) + (b - a) √(T ln (1 / δ) / 2)`.
-/
theorem measureReal_sum_integral_gt_le (hT : 0 < T) {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab : ∀ t S z, f t S z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ => D).real {S | ∑ t, f t S (S t) + (b - a) * √(T * log (1 / δ) / 2) <
      ∑ t, ∫ z, f t S z ∂D} ≤ δ := by
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure D
  obtain ⟨S⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin T => D)
  have hle : a ≤ b := (hab ⟨0, hT⟩ S z).1.trans (hab ⟨0, hT⟩ S z).2
  refine le_trans (measureReal_mono fun S hS => ?_)
    ((hasSubgaussianMGF_sum_integral_sub hf hfresh hab).measure_sqrt_lt_le hδ hδ1)
  have hsq : √(2 * ((T * (‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * log (1 / δ)) =
      (b - a) * √(T * log (1 / δ) / 2) := by
    rw [show 2 * ((T * (‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * log (1 / δ) =
        (b - a) ^ 2 * (T * log (1 / δ) / 2) by
          push_cast
          rw [Real.norm_of_nonneg (sub_nonneg.2 hle)]
          ring,
      sqrt_mul (sq_nonneg _), sqrt_sq (sub_nonneg.2 hle)]
  simp only [Set.mem_ofPred_eq, hsq, Finset.sum_sub_distrib] at hS ⊢
  linarith

/-- **High-probability online-to-batch conversion.** If `f t S` depends only on the examples
before round `t` and takes values in `[a, b]`, then for `T > 0` and `δ ∈ (0, 1]`, with probability
at least `1 - δ`, the average expected loss `(1 / T) ∑ t, ∫ f t S dD` is at most the average
online loss `(1 / T) ∑ t, f t S (S t)` plus `(b - a) √(ln (1 / δ) / (2 T))`. -/
theorem measureReal_average_integral_gt_le (hT : 0 < T) {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab : ∀ t S z, f t S z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ => D).real {S | (T : ℝ)⁻¹ * ∑ t, f t S (S t) +
      (b - a) * √(log (1 / δ) / (2 * T)) < (T : ℝ)⁻¹ * ∑ t, ∫ z, f t S z ∂D} ≤ δ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  refine le_trans (measureReal_mono fun S hS => ?_)
    (measureReal_sum_integral_gt_le hT hf hfresh hab hδ hδ1)
  have h := mul_lt_mul_of_pos_left (Set.mem_ofPred_eq.mp hS) hTr
  rwa [mul_add, mul_inv_cancel_left₀ hTr.ne', mul_inv_cancel_left₀ hTr.ne',
    mul_left_comm (T : ℝ) (b - a), show (T : ℝ) * √(log (1 / δ) / (2 * T)) =
      √(T * log (1 / δ) / 2) by
        rw [show (T : ℝ) * log (1 / δ) / 2 = (T : ℝ) ^ 2 * (log (1 / δ) / (2 * T)) by field_simp,
          sqrt_mul (sq_nonneg _), sqrt_sq hTr.le]] at h

/-- **High-probability online-to-batch conversion for the iterates of an online learner.** If the
iterate `w t S` depends only on the examples before round `t` and the loss `ℓ` takes values in
`[a, b]`, then for `T > 0` and `δ ∈ (0, 1]`, with probability at least `1 - δ`, the average true
risk `(1 / T) ∑ t, L_D (w t S)` is at most the average online loss `(1 / T) ∑ t, ℓ (w t S) (S t)`
plus `(b - a) √(ln (1 / δ) / (2 T))`. -/
theorem measureReal_average_trueRisk_gt_le (hT : 0 < T) {W : Type*} [MeasurableSpace W]
    {ℓ : W → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) {w : Fin T → (Fin T → Z) → W}
    (hwm : ∀ t, Measurable (w t))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, w t (Function.update S s z) = w t S)
    {a b : ℝ} (hab : ∀ t S z, ℓ (w t S) z ∈ Set.Icc a b) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ => D).real {S | (T : ℝ)⁻¹ * ∑ t, ℓ (w t S) (S t) +
      (b - a) * √(log (1 / δ) / (2 * T)) < (T : ℝ)⁻¹ * ∑ t, trueRisk ℓ D (w t S)} ≤ δ := by
  simpa only [trueRisk_def] using
    measureReal_average_integral_gt_le (D := D) hT (f := fun t S z => ℓ (w t S) z)
      (fun t => hℓ.comp (((hwm t).comp measurable_fst).prodMk measurable_snd))
      (fun t s hts S z => by simp only [hfresh t s hts]) hab hδ hδ1

/-! ### Variance-sensitive Bernstein bounds -/

/-- **Bernstein online-to-batch conversion, sum form**: if `f t S` depends only on examples before
round `t`, takes values in `[a, b]` (`a ≤ b`), and has conditional variance at most `s2 t`
under `D`, then with probability at least `1 - δ` (`δ ∈ (0, 1]`),
`∑ t, ∫ f t S dD ≤ ∑ t, f t S (S t) + √(2 (∑ t, s2 t) ln (1 / δ)) + 2 (b - a) ln (1 / δ) / 3`. -/
theorem measureReal_sum_integral_gt_le_bernstein {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab_le : a ≤ b) (hab : ∀ t S z, f t S z ∈ Set.Icc a b)
    {s2 : Fin T → ℝ}
    (hvar : ∀ t S, ∫ z, (f t S z - ∫ z', f t S z' ∂D) ^ 2 ∂D ≤ s2 t)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (1 / δ)
    (Measure.pi fun _ : Fin T => D).real
      {S | ∑ t, f t S (S t) + √(2 * (∑ t, s2 t) * L) + 2 * (b - a) * L / 3 <
        ∑ t, ∫ z, f t S z ∂D} ≤ δ := by
  intro L
  obtain ⟨S₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin T => D)
  obtain ⟨hY_meas, hY_fresh, hY_zero⟩ := martingaleDiff_spec (D := D) hf hfresh hab
  set Y : Fin T → (Fin T → Z) → ℝ := fun t S => ∫ z, f t S z ∂D - f t S (S t)
  have hY_Icc (t : Fin T) (S : Fin T → Z) (z : Z) :
      Y t (Function.update S t z) ∈ Set.Icc (a - b) (b - a) := by
    simp only [Y, hfresh t t le_rfl, Function.update_self, Set.mem_Icc]
    have hint := integrable_slice_of_Icc (D := D) (hf t) (hab t) S
    exact ⟨by linarith [(hab t S z).2, (show a ≤ ∫ z', f t S z' ∂D by
        simpa using integral_mono (integrable_const a) hint fun z' => (hab t S z').1)],
      by linarith [(hab t S z).1, (show ∫ z', f t S z' ∂D ≤ b by
        simpa using integral_mono hint (integrable_const b) fun z' => (hab t S z').2)]⟩
  refine le_trans (measureReal_mono fun S hS => by
      simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib] at hS ⊢
      linarith) <|
    measure_sum_gt_sqrt_add_le_pi (μ := fun _ : Fin T => D) (Y := Y)
      (b := b - a) (s2 := s2) (sub_nonneg.mpr hab_le)
      (fun t => (integral_nonneg fun _ => sq_nonneg _).trans (hvar t S₀)) hδ hδ1
      hY_meas hY_fresh
      (fun t S => Integrable.of_mem_Icc (a - b) (b - a)
        ((hY_meas t).comp (measurable_update S)).aemeasurable
        (Filter.Eventually.of_forall (hY_Icc t S)))
      (fun t S => Integrable.of_mem_Icc 0 ((b - a) ^ 2)
        (((hY_meas t).comp (measurable_update S)).pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun z =>
          ⟨sq_nonneg _, by nlinarith only [(hY_Icc t S z).1, (hY_Icc t S z).2]⟩))
      (fun t S => (hY_zero t S).le)
      (fun t S => by simpa only [Function.update_eq_self] using (hY_Icc t S (S t)).2)
      (fun t S => by
        simpa only [Y, hfresh t t le_rfl, Function.update_self, sub_sq_comm] using hvar t S)

/-- **Bernstein online-to-batch conversion, average form**: if `f t S` depends only on examples
before round `t`, takes values in `[a, b]`, and has conditional variance at most `s2 t`, then
for `T > 0` and `δ ∈ (0, 1]`, with probability at least `1 - δ`,
`(1 / T) ∑ t, ∫ f t S dD ≤ (1 / T) ∑ t, f t S (S t) +
  (1 / T) √(2 (∑ t, s2 t) ln (1 / δ)) + 2 (b - a) ln (1 / δ) / (3 T)`. -/
theorem measureReal_average_integral_gt_le_bernstein (hT : 0 < T)
    {f : Fin T → (Fin T → Z) → Z → ℝ}
    (hf : ∀ t, Measurable (Function.uncurry (f t)))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, f t (Function.update S s z) = f t S)
    {a b : ℝ} (hab : ∀ t S z, f t S z ∈ Set.Icc a b)
    {s2 : Fin T → ℝ}
    (hvar : ∀ t S, ∫ z, (f t S z - ∫ z', f t S z' ∂D) ^ 2 ∂D ≤ s2 t)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (1 / δ)
    (Measure.pi fun _ : Fin T => D).real
      {S | (T : ℝ)⁻¹ * ∑ t, f t S (S t) + (T : ℝ)⁻¹ * √(2 * (∑ t, s2 t) * L) +
        2 * (b - a) * L / (3 * T) < (T : ℝ)⁻¹ * ∑ t, ∫ z, f t S z ∂D} ≤ δ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨z⟩ := nonempty_of_isProbabilityMeasure D
  obtain ⟨S₀⟩ := nonempty_of_isProbabilityMeasure (Measure.pi fun _ : Fin T => D)
  refine le_trans (measureReal_mono fun S hS => ?_)
    (measureReal_sum_integral_gt_le_bernstein hf hfresh
      ((hab ⟨0, hT⟩ S₀ z).1.trans (hab ⟨0, hT⟩ S₀ z).2) hab hvar hδ hδ1)
  have hmul := mul_lt_mul_of_pos_left (Set.mem_ofPred_eq.mp hS) hTr
  field_simp [hTr.ne'] at hmul
  exact Set.mem_ofPred_eq.mpr (by linarith)

/-- **Bernstein online-to-batch conversion for the iterates of an online learner**: if `w t S`
depends only on examples before round `t`, `ℓ (w t S) z ∈ [a, b]`, and the conditional variance of
`ℓ (w t S)` under `D` is at most `s2`, then for `T > 0` and `δ ∈ (0, 1]`, with probability at
least `1 - δ`, `(1 / T) ∑ t, L_D (w t S) ≤ (1 / T) ∑ t, ℓ (w t S) (S t) +
  √(2 s2 ln (1 / δ) / T) + 2 (b - a) ln (1 / δ) / (3 T)`. -/
theorem measureReal_average_trueRisk_gt_le_bernstein (hT : 0 < T) {W : Type*} [MeasurableSpace W]
    {ℓ : W → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ)) {w : Fin T → (Fin T → Z) → W}
    (hwm : ∀ t, Measurable (w t))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, w t (Function.update S s z) = w t S)
    {a b s2 : ℝ} (hab : ∀ t S z, ℓ (w t S) z ∈ Set.Icc a b)
    (hvar : ∀ t S, ∫ z, (ℓ (w t S) z - trueRisk ℓ D (w t S)) ^ 2 ∂D ≤ s2)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (1 / δ)
    (Measure.pi fun _ : Fin T => D).real
      {S | (T : ℝ)⁻¹ * ∑ t, ℓ (w t S) (S t) + √(2 * s2 * L / T) +
        2 * (b - a) * L / (3 * T) < (T : ℝ)⁻¹ * ∑ t, trueRisk ℓ D (w t S)} ≤ δ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hsqrt : (T : ℝ)⁻¹ * √(2 * (∑ _ : Fin T, s2) * log (1 / δ)) =
      √(2 * s2 * log (1 / δ) / T) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sqrt_sq (inv_nonneg.mpr hTr.le), ← sqrt_mul (sq_nonneg _)]
    exact congrArg Real.sqrt (by field_simp [hTr.ne'])
  simpa only [trueRisk_def, hsqrt] using
    measureReal_average_integral_gt_le_bernstein (D := D) hT
      (f := fun t S z => ℓ (w t S) z) (s2 := fun _ => s2)
      (fun t => hℓ.comp (((hwm t).comp measurable_fst).prodMk measurable_snd))
      (fun t s hts S z => by simp only [hfresh t s hts]) hab
      (fun t S => by simpa only [trueRisk_def] using hvar t S) hδ hδ1

/-! ### Convex losses -/

private theorem measureReal_trueRisk_average_gt_le_of_average_tail (hT : 0 < T)
    {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
    {K : Set E} {ℓ : E → Z → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z) {u : E} (hui : Integrable (ℓ u) D) {c : ℝ}
    (hc : ∀ w ∈ K, ∀ z, |ℓ w z - ℓ u z| ≤ c) {w : Fin T → (Fin T → Z) → E}
    (hwK : ∀ t S, w t S ∈ K) {R ε δ : ℝ}
    (hR : ∀ S, ∑ t, (ℓ (w t S) (S t) - ℓ u (S t)) ≤ R)
    (htail : (Measure.pi fun _ : Fin T => D).real
      {S | (T : ℝ)⁻¹ * ∑ t, (ℓ (w t S) (S t) - ℓ u (S t)) + ε <
        (T : ℝ)⁻¹ * ∑ t, trueRisk (fun v z => ℓ v z - ℓ u z) D (w t S)} ≤ δ) :
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + R / T + ε < trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t, w t S)} ≤ δ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure D
  have hint (v : E) (hv : v ∈ K) : Integrable (ℓ v) D :=
    (hui.norm.add (integrable_const c)).mono'
      (hℓ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs, Pi.add_apply] using
          (abs_sub_abs_le_abs_sub (ℓ v z) (ℓ u z)).trans (hc v hv z) |> fun h => by linarith)
  refine le_trans (measureReal_mono (Set.ofPred_subset_ofPred.2 fun S hS => ?_)) htail
  conv_rhs =>
    simp only [show ∀ t : Fin T, trueRisk (fun v z => ℓ v z - ℓ u z) D (w t S) =
        trueRisk ℓ D (w t S) - trueRisk ℓ D u from
      fun t => by simpa only [trueRisk_def] using integral_sub (hint _ (hwK t S)) hui,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, ← mul_assoc, inv_mul_cancel₀ hTr.ne', one_mul]
  linarith [(mul_le_mul_of_nonneg_left (hR S) (inv_nonneg.2 hTr.le)).trans_eq
      (div_eq_inv_mul R T).symm,
    show trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t, w t S) ≤ (T : ℝ)⁻¹ * ∑ t, trueRisk ℓ D (w t S) by
      simpa only [Finset.smul_sum, Finset.mul_sum, smul_eq_mul] using
        (convexOn_trueRisk (hconv z₀).1 hconv hint).map_sum_le (t := .univ)
          (w := fun _ => (T : ℝ)⁻¹) (p := fun t => w t S) (fun _ _ => inv_nonneg.2 hTr.le)
          (by simp [hTr.ne']) fun t _ => hwK t S]

/-- **High-probability online-to-batch conversion for convex losses.** Let `ℓ · z` be convex on `K`,
let `ℓ u` be integrable, and let `|ℓ w z - ℓ u z| ≤ c` for `w ∈ K`. If the iterates `w t S ∈ K`
depend only on the examples before round `t` and their regret against `u` is at most `R` on every
sample, then for `T > 0` and `δ ∈ (0, 1]`, with probability at least `1 - δ`, the average iterate
has true risk at most `L_D u + R / T + c √(2 ln (1 / δ) / T)`. -/
theorem measureReal_trueRisk_average_gt_le (hT : 0 < T) {E : Type*} [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] {K : Set E} {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z)
    {u : E} (hui : Integrable (ℓ u) D) {c : ℝ}
    (hc : ∀ w ∈ K, ∀ z, |ℓ w z - ℓ u z| ≤ c) {w : Fin T → (Fin T → Z) → E}
    (hwK : ∀ t S, w t S ∈ K) (hwm : ∀ t, Measurable (w t))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, w t (Function.update S s z) = w t S) {R : ℝ}
    (hR : ∀ S, ∑ t, (ℓ (w t S) (S t) - ℓ u (S t)) ≤ R) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ => D).real {S | trueRisk ℓ D u + R / T + c * √(2 * log (1 / δ) / T) <
      trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t, w t S)} ≤ δ := by
  refine measureReal_trueRisk_average_gt_le_of_average_tail hT hℓ hconv hui hc hwK hR ?_
  simpa only [show (c - -c) * √(log (1 / δ) / (2 * T)) = c * √(2 * log (1 / δ) / T) by
      rw [show 2 * log (1 / δ) / T = (2 : ℝ) ^ 2 * (log (1 / δ) / (2 * T)) by field_simp,
        sqrt_mul (sq_nonneg _), sqrt_sq zero_le_two]
      ring] using
    measureReal_average_trueRisk_gt_le (D := D) hT (ℓ := fun v z => ℓ v z - ℓ u z)
      (hℓ.sub (hℓ.comp ((measurable_const (a := u)).prodMk measurable_snd)))
      hwm hfresh (a := -c) (b := c) (fun t S z => abs_le.1 (hc _ (hwK t S) z)) hδ hδ1

/-- **Bernstein online-to-batch conversion for convex losses**: let `ℓ · z` be convex on `K`,
`ℓ u` be integrable, `|ℓ w z - ℓ u z| ≤ c` on `K`, and let the excess loss `z ↦ ℓ (w t S) z - ℓ u z`
have conditional variance at most `s2`. If `w t S ∈ K` depends only on examples before round `t`
and has cumulative online regret at most `R`, then for `T > 0` and `δ ∈ (0, 1]`, with probability
at least `1 - δ`, the average iterate has true risk at most
`L_D u + R / T + √(2 s2 ln (1 / δ) / T) + 4 c ln (1 / δ) / (3 T)`. -/
theorem measureReal_trueRisk_average_gt_le_bernstein (hT : 0 < T) {E : Type*} [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace E] {K : Set E} {ℓ : E → Z → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) (hconv : ∀ z, ConvexOn ℝ K fun w => ℓ w z)
    {u : E} (hui : Integrable (ℓ u) D) {c s2 : ℝ}
    (hc : ∀ w ∈ K, ∀ z, |ℓ w z - ℓ u z| ≤ c)
    {w : Fin T → (Fin T → Z) → E} (hwK : ∀ t S, w t S ∈ K) (hwm : ∀ t, Measurable (w t))
    (hfresh : ∀ t s, t ≤ s → ∀ S z, w t (Function.update S s z) = w t S)
    (hvar : ∀ t S, ∫ z, ((ℓ (w t S) z - ℓ u z) -
      ∫ z', (ℓ (w t S) z' - ℓ u z') ∂D) ^ 2 ∂D ≤ s2)
    {R : ℝ} (hR : ∀ S, ∑ t, (ℓ (w t S) (S t) - ℓ u (S t)) ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let L := log (1 / δ)
    (Measure.pi fun _ : Fin T => D).real
      {S | trueRisk ℓ D u + R / T + √(2 * s2 * L / T) + 4 * c * L / (3 * T) <
        trueRisk ℓ D ((T : ℝ)⁻¹ • ∑ t, w t S)} ≤ δ := by
  simpa only [add_assoc] using measureReal_trueRisk_average_gt_le_of_average_tail
    hT hℓ hconv hui hc hwK hR (by
      simpa only [add_assoc,
          show 2 * (c - -c) * log (1 / δ) / (3 * T) = 4 * c * log (1 / δ) / (3 * T) by ring] using
        measureReal_average_trueRisk_gt_le_bernstein (D := D) hT
          (ℓ := fun v z => ℓ v z - ℓ u z)
          (hℓ.sub (hℓ.comp ((measurable_const (a := u)).prodMk measurable_snd)))
          hwm hfresh (a := -c) (b := c) (s2 := s2)
          (fun t S z => abs_le.1 (hc _ (hwK t S) z))
          (fun t S => by simpa only [trueRisk_def] using hvar t S) hδ hδ1)

end Cslib.MachineLearning.OnlineLearning
