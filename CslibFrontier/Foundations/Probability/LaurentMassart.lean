/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Probability/Moments/ChiSquared.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential tail bounds for centered weighted chi-squared variables

Moment generating function formulas, sub-gamma / sub-Gaussian MGF bounds, and one-sided
exponential tail inequalities for weighted and unweighted centered sums
`∑ i, a i * (Z i ^ 2 - 1)` of independent standard Gaussian random variables, formalizing
[LaurentMassart2000], Section 4.1 (*An exponential inequality for chi-square distributions*),
Lemma 1, displays (4.1)–(4.2), and Comments, displays (4.3)–(4.4) (printed p. 1325; proof on
printed pp. 1325–1326 of the published *Annals of Statistics* 28(5) PDF; `CslibFrontierResults/`
registration awaits independent non-author source verification).

## Proof overview and source-to-Lean mapping

For a single standard Gaussian `Z ~ gaussianReal 0 1`, combining
`ProbabilityTheory.integral_exp_mul_sq_gaussianReal` with the quadratic exponential lower bound
`Real.quadratic_le_exp_of_nonneg` and the logarithmic lower bound
`Real.le_log_one_add_of_nonneg` yields the Laplace-transform formulas and bounds from the proof of
Lemma 1 ([LaurentMassart2000], pp. 1325–1326):

* `mgf (fun ω => Z ω ^ 2 - 1) P t = exp (-t - log (1 - 2 * t) / 2)` for all `t < 1 / 2`,
  and `≤ exp (t ^ 2 / (1 - 2 * t))` for `0 ≤ t < 1 / 2` (extending `0 < u < 1 / 2` on p. 1325,
  proved directly via `Real.quadratic_le_exp_of_nonneg` instead of power series);
* `mgf (fun ω => -(Z ω ^ 2 - 1)) P t = exp (t - log (1 + 2 * t) / 2)` for all `-(1 / 2) < t`,
  and `≤ exp (t ^ 2)` for `0 ≤ t` (extending `-1 / 2 < u < 0` on p. 1326 to all `t = -u ≥ 0`).

Because negative weights contribute purely sub-Gaussian upper tails
`exp (a i ^ 2 * s ^ 2) ≤ exp (a i ^ 2 * s ^ 2 / (1 - 2 * M * s))` whenever `0 ≤ M`, `0 ≤ s`, and
`2 * M * s < 1`, the weighted upper-tail MGF and concentration bounds hold for arbitrary real
weights `a : ι → ℝ` bounded above by `M` (strictly extending the nonnegative weights of Lemma 1).
The sub-gamma Chernoff inversion (attributed to Birgé and Massart 1998 on p. 1326) is proved
directly at `λ = √t / (√v + 2 M √t)`. Negating the weights and taking `M = 0` yields the
lower-tail bounds for nonnegative weights immediately.

In [LaurentMassart2000], p. 1325, Lemma 1 states the non-strict bounds (4.1)–(4.2) for
nonnegative `a₁, …, a_D` and `x > 0` without explicitly excluding `a = 0`, where both events equal
`Set.univ` and have probability `1 > exp (-x)` (likewise `D = 0` fails in (4.4)). The non-strict
`≤` theorems below carry the explicit guards `a ≠ 0 ∨ 0 < M`, `∃ i, 0 < a i`, `a ≠ 0`, and
`[Nonempty ι]`, and allow `t = 0`, while the strict `<` companions hold unconditionally (including
`a = 0`, `M = 0`, and empty `ι`). Display (4.4) (`D - U ≥ 2 √(D x)`) is written equivalently as
`∑ i, Z i ω ^ 2 - Fintype.card ι ≤ -(2 * √(Fintype.card ι) * √t)`.

## Main results

* `Cslib.ForMathlib.Probability.integrable_exp_mul_sq_sub_one`: integrability of
  `exp (t * (Z ^ 2 - 1))` for `t < 1 / 2`.
* `Cslib.ForMathlib.Probability.mgf_sq_sub_one`,
  `Cslib.ForMathlib.Probability.mgf_sq_sub_one_le`: exact MGF and upper sub-gamma MGF bound for
  `Z ^ 2 - 1`.
* `Cslib.ForMathlib.Probability.mgf_neg_sq_sub_one`,
  `Cslib.ForMathlib.Probability.mgf_neg_sq_sub_one_le`: exact MGF and lower-tail sub-Gaussian MGF
  bound for `-(Z ^ 2 - 1)`.
* `Cslib.ForMathlib.Probability.mgf_sum_mul_sq_sub_one_le`,
  `Cslib.ForMathlib.Probability.mgf_neg_sum_mul_sq_sub_one_le`: MGF bounds for weighted sums of
  independent centered standard-Gaussian squares.
* `Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_ge_le`,
  `Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_ge_ciSup_le`,
  `Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_gt_le`: weighted upper-tail
  bounds (`2 * √(∑ a i ^ 2) * √t + 2 * M * t`).
* `Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_le_neg_le`,
  `Cslib.ForMathlib.Probability.measureReal_sum_mul_sq_sub_one_lt_neg_le`: weighted lower-tail
  bounds (`-(2 * √(∑ a i ^ 2) * √t)`).
* `Cslib.ForMathlib.Probability.measureReal_sum_sq_sub_card_ge_le`,
  `Cslib.ForMathlib.Probability.measureReal_sum_sq_sub_card_le_neg_le`: unweighted `χ²_n` upper
  and lower tail specializations.

## References

* [B. Laurent and P. Massart, *Adaptive estimation of a quadratic functional by model
  selection*][LaurentMassart2000], *The Annals of Statistics* 28(5), 1302–1338, 2000, Section 4.1,
  Lemma 1, displays (4.1)–(4.2), and Comments, displays (4.3)–(4.4) (pp. 1325–1326)
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace Cslib.ForMathlib.Probability

section Single

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : Ω → ℝ} {t : ℝ}

/-- For a standard Gaussian random variable `Z` and any `t < 1 / 2`, `exp (t * (Z ^ 2 - 1))` is
integrable. -/
theorem integrable_exp_mul_sq_sub_one (hZ : HasLaw Z (gaussianReal 0 1) P) (ht : t < 1 / 2) :
    Integrable (fun ω => exp (t * (Z ω ^ 2 - 1))) P := by
  have hint : Integrable (fun z : ℝ => exp (t * (z ^ 2 - 1))) (gaussianReal 0 1) := by
    have hmul := (integrable_exp_mul_sq_gaussianReal (v := 1) (c := t)
      (by simpa using ht)).const_mul (exp (-t))
    exact hmul.congr <| Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [← exp_add]
      congr 1
      ring
  rw [← hZ.map_eq] at hint
  exact (integrable_map_measure (by fun_prop) hZ.aemeasurable).mp hint

/-- Exact moment generating function of `Z ^ 2 - 1` for a standard Gaussian `Z`: for every
`t < 1 / 2`, `mgf (fun ω => Z ω ^ 2 - 1) P t = exp (-t - log (1 - 2 * t) / 2)`. -/
theorem mgf_sq_sub_one (hZ : HasLaw Z (gaussianReal 0 1) P) (ht : t < 1 / 2) :
    mgf (fun ω => Z ω ^ 2 - 1) P t = exp (-t - log (1 - 2 * t) / 2) := by
  have h1 : 0 < 1 - 2 * t := by linarith
  calc mgf (fun ω => Z ω ^ 2 - 1) P t
      = ∫ z : ℝ, exp (t * (z ^ 2 - 1)) ∂(gaussianReal 0 1) := by
        rw [mgf, ← hZ.map_eq, integral_map hZ.aemeasurable (by fun_prop)]
    _ = ∫ z : ℝ, exp (-t) * exp (t * z ^ 2) ∂(gaussianReal 0 1) := by
        refine integral_congr_ae <| Filter.Eventually.of_forall fun z => ?_
        dsimp only
        rw [← exp_add]
        congr 1
        ring
    _ = exp (-t) * (√(1 - 2 * t))⁻¹ := by
        rw [integral_const_mul, integral_exp_mul_sq_gaussianReal (v := 1) (c := t)
          (by simpa using ht), NNReal.coe_one, mul_one]
    _ = exp (-t - log (1 - 2 * t) / 2) := by
        rw [exp_sub, ← log_sqrt h1.le, exp_log (sqrt_pos.mpr h1), div_eq_mul_inv]

/-- Sub-gamma upper moment generating function bound for `Z ^ 2 - 1`: for a standard Gaussian `Z`
and `0 ≤ t < 1 / 2`, `mgf (fun ω => Z ω ^ 2 - 1) P t ≤ exp (t ^ 2 / (1 - 2 * t))`. -/
theorem mgf_sq_sub_one_le (hZ : HasLaw Z (gaussianReal 0 1) P) (ht0 : 0 ≤ t) (ht : t < 1 / 2) :
    mgf (fun ω => Z ω ^ 2 - 1) P t ≤ exp (t ^ 2 / (1 - 2 * t)) := by
  have h1 : 0 < 1 - 2 * t := by linarith
  rw [mgf_sq_sub_one hZ ht, exp_le_exp]
  set x := 2 * t + 2 * t ^ 2 / (1 - 2 * t)
  have hpoly : 1 ≤ (1 - 2 * t) * (1 + x + x ^ 2 / 2) := by
    have hdiff : (1 - 2 * t) * (1 + x + x ^ 2 / 2) - 1 = 2 * t ^ 4 / (1 - 2 * t) := by
      simp only [x]
      field_simp
      ring
    linarith [show 0 ≤ 2 * t ^ 4 / (1 - 2 * t) by positivity]
  have hlog : -x ≤ log (1 - 2 * t) := by
    rw [le_log_iff_exp_le h1, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    exact hpoly.trans (mul_le_mul_of_nonneg_left
      (quadratic_le_exp_of_nonneg (show 0 ≤ x by positivity)) h1.le)
  simp only [x, mul_div_assoc] at hlog
  linarith

/-- Exact moment generating function of `-(Z ^ 2 - 1)` for a standard Gaussian `Z`: for every
`-(1 / 2) < t`, `mgf (fun ω => -(Z ω ^ 2 - 1)) P t = exp (t - log (1 + 2 * t) / 2)`. -/
theorem mgf_neg_sq_sub_one (hZ : HasLaw Z (gaussianReal 0 1) P) (ht : -(1 / 2) < t) :
    mgf (fun ω => -(Z ω ^ 2 - 1)) P t = exp (t - log (1 + 2 * t) / 2) := by
  change mgf (-(fun ω => Z ω ^ 2 - 1)) P t = exp (t - log (1 + 2 * t) / 2)
  rw [mgf_neg, mgf_sq_sub_one hZ (by linarith), neg_neg, mul_neg, sub_neg_eq_add]

/-- Lower-tail sub-Gaussian moment generating function bound for `Z ^ 2 - 1`: for a standard
Gaussian `Z` and `0 ≤ t`, `mgf (fun ω => -(Z ω ^ 2 - 1)) P t ≤ exp (t ^ 2)`. -/
theorem mgf_neg_sq_sub_one_le (hZ : HasLaw Z (gaussianReal 0 1) P) (ht : 0 ≤ t) :
    mgf (fun ω => -(Z ω ^ 2 - 1)) P t ≤ exp (t ^ 2) := by
  rw [mgf_neg_sq_sub_one hZ (by linarith), exp_le_exp]
  have hlog : 2 * (2 * t) / (2 * t + 2) ≤ log (1 + 2 * t) :=
    le_log_one_add_of_nonneg (by positivity)
  have hrat : t - t ^ 2 ≤ 2 * (2 * t) / (2 * t + 2) / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_nonneg ht 3]
  linarith

end Single

section Weighted

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {Z : ι → Ω → ℝ} {a : ι → ℝ} {M s t : ℝ}

/-- `AEMeasurable` variant of `ProbabilityTheory.iIndepFun.integrable_exp_mul_sum`. -/
private theorem integrable_exp_mul_sum₀ [IsFiniteMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, AEMeasurable (X i) P) {u : Finset ι}
    (hint : ∀ i ∈ u, Integrable (fun ω => exp (s * X i ω)) P) :
    Integrable (fun ω => exp (s * (∑ i ∈ u, X i) ω)) P := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, Finset.sum_empty, mul_zero, exp_zero]
    exact integrable_const _
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (hindep.indepFun_finsetSum_of_notMem₀ hmeas hi).symm.integrable_exp_mul_add
      (hint i (Finset.mem_insert_self i u))
      (ih fun j hj => hint j (Finset.mem_insert_of_mem hj))

/-- Single-coordinate MGF bound for `a * (Z ^ 2 - 1)` when `a ≤ M`, `0 ≤ M`, `0 ≤ s`, and
`2 * M * s < 1`, covering both nonnegative and negative weights uniformly. -/
private theorem mgf_const_mul_sq_sub_one_le {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) P)
    {c : ℝ} (hcM : c ≤ M) (hM : 0 ≤ M) (hs0 : 0 ≤ s) (hs : 2 * M * s < 1) :
    mgf (fun ω => c * (W ω ^ 2 - 1)) P s ≤ exp (c ^ 2 * s ^ 2 / (1 - 2 * M * s)) := by
  have hden : 0 < 1 - 2 * M * s := by linarith
  have hden1 : 1 - 2 * M * s ≤ 1 := by nlinarith
  rw [mgf_const_mul]
  rcases le_or_gt 0 c with hc0 | hc0
  · have hcs0 : 0 ≤ c * s := mul_nonneg hc0 hs0
    have hcsM : c * s ≤ M * s := mul_le_mul_of_nonneg_right hcM hs0
    refine (mgf_sq_sub_one_le hW hcs0 (by linarith)).trans (exp_le_exp.mpr ?_)
    rw [mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) hden (by linarith)
  · have hneg : mgf (fun ω => W ω ^ 2 - 1) P (c * s) =
        mgf (fun ω => -(W ω ^ 2 - 1)) P (-(c * s)) := by
      rw [mgf_neg_sq_sub_one hW (by nlinarith), mgf_sq_sub_one hW (by nlinarith),
        mul_neg, ← sub_eq_add_neg]
    rw [hneg]
    refine (mgf_neg_sq_sub_one_le hW (by nlinarith)).trans (exp_le_exp.mpr ?_)
    rw [neg_sq, mul_pow]
    exact (le_div_iff₀ hden).mpr (mul_le_of_le_one_right (by positivity) hden1)

/-- Upper-tail moment generating function bound for a weighted sum of independent centered
standard-Gaussian squares `∑ i, a i * (Z i ^ 2 - 1)` with arbitrary real weights `a i ≤ M`:
for `0 ≤ M`, `0 ≤ s`, and `2 * M * s < 1`,
`mgf (fun ω => ∑ i, a i * (Z i ω ^ 2 - 1)) P s ≤ exp ((∑ i, a i ^ 2) * s ^ 2 / (1 - 2 * M * s))`.
-/
theorem mgf_sum_mul_sq_sub_one_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (haM : ∀ i, a i ≤ M) (hM : 0 ≤ M) (hs0 : 0 ≤ s) (hs : 2 * M * s < 1) :
    mgf (fun ω => ∑ i, a i * (Z i ω ^ 2 - 1)) P s ≤
      exp ((∑ i, a i ^ 2) * s ^ 2 / (1 - 2 * M * s)) := by
  let X : ι → Ω → ℝ := fun i ω => a i * (Z i ω ^ 2 - 1)
  have hX_indep : iIndepFun X P :=
    hindep.comp (fun i z => a i * (z ^ 2 - 1)) fun _ => by fun_prop
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i => by
    have := (hZ i).aemeasurable
    fun_prop
  have hsum : (fun ω => ∑ i, a i * (Z i ω ^ 2 - 1)) = ∑ i ∈ Finset.univ, X i := by
    ext ω
    simp [X]
  rw [hsum, hX_indep.mgf_sum₀ hX_meas Finset.univ]
  calc ∏ i : ι, mgf (X i) P s
      ≤ ∏ i : ι, exp (a i ^ 2 * s ^ 2 / (1 - 2 * M * s)) :=
        Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i _ =>
          mgf_const_mul_sq_sub_one_le (hZ i) (haM i) hM hs0 hs
    _ = exp ((∑ i, a i ^ 2) * s ^ 2 / (1 - 2 * M * s)) := by
        rw [← exp_sum, ← Finset.sum_div, ← Finset.sum_mul]

/-- Lower-tail sub-Gaussian moment generating function bound for a weighted sum of independent
centered standard-Gaussian squares with nonnegative weights `0 ≤ a i`: for `0 ≤ s`,
`mgf (fun ω => -(∑ i, a i * (Z i ω ^ 2 - 1))) P s ≤ exp ((∑ i, a i ^ 2) * s ^ 2)`. -/
theorem mgf_neg_sum_mul_sq_sub_one_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (ha : ∀ i, 0 ≤ a i) (hs0 : 0 ≤ s) :
    mgf (fun ω => -(∑ i, a i * (Z i ω ^ 2 - 1))) P s ≤ exp ((∑ i, a i ^ 2) * s ^ 2) := by
  have h := mgf_sum_mul_sq_sub_one_le (a := fun i => -a i) (M := 0) hZ hindep
    (fun i => neg_nonpos.mpr (ha i)) le_rfl hs0 (by norm_num)
  simpa only [neg_mul, Finset.sum_neg_distrib, neg_sq, mul_zero, zero_mul, sub_zero,
    div_one] using h

/-- Weighted Laurent–Massart upper-tail bound (non-strict): for independent standard Gaussians
`Z i`, arbitrary real weights `a i ≤ M` with `0 ≤ M` and `a ≠ 0 ∨ 0 < M`, and `0 ≤ t`,
`P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * M * t ≤ ∑ i, a i * (Z i ω ^ 2 - 1)} ≤ exp (-t)`. -/
theorem measureReal_sum_mul_sq_sub_one_ge_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (haM : ∀ i, a i ≤ M) (hM : 0 ≤ M) (hpos : a ≠ 0 ∨ 0 < M) (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * M * t ≤ ∑ i, a i * (Z i ω ^ 2 - 1)} ≤
      exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [neg_zero, exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  set v := ∑ i, a i ^ 2
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have ha0 : ∀ i, a i = 0 := fun i => sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hv0.symm i (Finset.mem_univ i))
    have hM_pos : 0 < M := hpos.resolve_left (not_not.mpr (funext ha0))
    have hempty : {ω | 2 * √v * √t + 2 * M * t ≤ ∑ i, a i * (Z i ω ^ 2 - 1)} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      simp only [Set.mem_ofPred_eq, ha0, zero_mul, Finset.sum_const_zero] at hω
      rw [← hv0, sqrt_zero, mul_zero, zero_mul, zero_add] at hω
      linarith [mul_pos hM_pos ht_pos]
    rw [hempty, measureReal_empty]
    exact (exp_pos _).le
  set D := √v + 2 * M * √t
  have hsv : 0 < √v := sqrt_pos.mpr hv_pos
  have hD : 0 < D := by positivity
  set lam := √t / D
  have hlam0 : 0 ≤ lam := by positivity
  have h1m : 1 - 2 * M * lam = √v / D := by
    simp only [lam, D]
    field_simp
    ring
  have hlam : 2 * M * lam < 1 := by linarith [div_pos hsv hD]
  have hint : Integrable (fun ω => exp (lam * ∑ i, a i * (Z i ω ^ 2 - 1))) P := by
    let X : ι → Ω → ℝ := fun i ω => a i * (Z i ω ^ 2 - 1)
    have hX_indep : iIndepFun X P :=
      hindep.comp (fun i z => a i * (z ^ 2 - 1)) fun _ => by fun_prop
    have hX_meas : ∀ i, AEMeasurable (X i) P := fun i => by
      have := (hZ i).aemeasurable
      fun_prop
    have h := integrable_exp_mul_sum₀ (s := lam) hX_indep hX_meas (u := Finset.univ) fun i _ => by
      have hi : Integrable (fun ω => exp ((a i * lam) * (Z i ω ^ 2 - 1))) P :=
        integrable_exp_mul_sq_sub_one (hZ i) (by nlinarith [haM i])
      exact hi.congr <| Filter.Eventually.of_forall fun ω => by
        dsimp only
        simp only [X]
        ring_nf
    simpa only [Finset.sum_apply, X] using h
  refine (measure_ge_le_exp_mul_mgf _ hlam0 hint).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mgf_sum_mul_sq_sub_one_le hZ hindep haM hM hlam0 hlam) (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine le_of_eq (congrArg exp ?_)
  rw [h1m]
  simp only [lam]
  field_simp
  rw [show ∑ x, a x ^ 2 = v from rfl]
  have hv_sq : √v * √v = v := mul_self_sqrt hv_nn
  have ht_sq : √t * √t = t := mul_self_sqrt ht
  dsimp only [D]
  linear_combination (-t) * hv_sq + (-2 * (√v * √v) + v) * ht_sq

/-- Weighted Laurent–Massart upper-tail bound using the maximum weight `⨆ i, a i`
([LaurentMassart2000], Section 4.1, Lemma 1, display (4.1), p. 1325), assuming at least one
strictly positive weight `∃ i, 0 < a i` (which avoids the empty-`iSup` degenerate value and
guarantees `0 < ⨆ i, a i`) and allowing arbitrary real weights below it. -/
theorem measureReal_sum_mul_sq_sub_one_ge_ciSup_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (hpos : ∃ i, 0 < a i) (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * (⨆ i, a i) * t ≤ ∑ i, a i * (Z i ω ^ 2 - 1)} ≤
      exp (-t) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hbdd : BddAbove (Set.range a) := Finite.bddAbove_range a
  have hsup_pos : 0 < ⨆ i, a i := hi₀.trans_le (le_ciSup hbdd i₀)
  exact measureReal_sum_mul_sq_sub_one_ge_le hZ hindep (fun i => le_ciSup hbdd i)
    hsup_pos.le (Or.inr hsup_pos) ht

/-- Weighted Laurent–Massart upper-tail bound (strict), holding unconditionally for all `0 ≤ M`
(including `a = 0`, `M = 0`, and empty index types `ι`). -/
theorem measureReal_sum_mul_sq_sub_one_gt_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (haM : ∀ i, a i ≤ M) (hM : 0 ≤ M) (ht : 0 ≤ t) :
    P.real {ω | 2 * √(∑ i, a i ^ 2) * √t + 2 * M * t < ∑ i, a i * (Z i ω ^ 2 - 1)} ≤
      exp (-t) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hpos : a ≠ 0 ∨ 0 < M
  · exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ hω => hω.le)).trans
      (measureReal_sum_mul_sq_sub_one_ge_le hZ hindep haM hM hpos ht)
  · push Not at hpos
    obtain ⟨rfl, hM0⟩ := hpos
    have hMeq : M = 0 := le_antisymm hM0 hM
    simp only [hMeq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_pow two_ne_zero,
      sqrt_zero, mul_zero, add_zero, lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    exact (exp_pos _).le

/-- Weighted Laurent–Massart lower-tail bound (non-strict; [LaurentMassart2000], Section 4.1,
Lemma 1, display (4.2), p. 1325): for independent standard Gaussians `Z i`, nonnegative weights
`0 ≤ a i` not all zero (`a ≠ 0`), and `0 ≤ t`,
`P.real {ω | ∑ i, a i * (Z i ω ^ 2 - 1) ≤ -(2 * √(∑ i, a i ^ 2) * √t)} ≤ exp (-t)`. -/
theorem measureReal_sum_mul_sq_sub_one_le_neg_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (ha : ∀ i, 0 ≤ a i) (ha0 : a ≠ 0) (ht : 0 ≤ t) :
    P.real {ω | ∑ i, a i * (Z i ω ^ 2 - 1) ≤ -(2 * √(∑ i, a i ^ 2) * √t)} ≤ exp (-t) := by
  have h := measureReal_sum_mul_sq_sub_one_ge_le (a := -a) (M := 0) hZ hindep
    (fun i => neg_nonpos.mpr (ha i)) le_rfl (Or.inl (neg_ne_zero.mpr ha0)) ht
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_sq, mul_zero, zero_mul, add_zero,
    le_neg] using h

/-- Weighted Laurent–Massart lower-tail bound (strict), holding unconditionally for all nonnegative
weights `0 ≤ a i` (including `a = 0` and empty index types `ι`). -/
theorem measureReal_sum_mul_sq_sub_one_lt_neg_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P)
    (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    P.real {ω | ∑ i, a i * (Z i ω ^ 2 - 1) < -(2 * √(∑ i, a i ^ 2) * √t)} ≤ exp (-t) := by
  have h := measureReal_sum_mul_sq_sub_one_gt_le (a := -a) (M := 0) hZ hindep
    (fun i => neg_nonpos.mpr (ha i)) le_rfl ht
  simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_sq, mul_zero, zero_mul, add_zero,
    lt_neg] using h

end Weighted

section Unweighted

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z : ι → Ω → ℝ} {t : ℝ}

/-- Unweighted `χ²` upper-tail bound ([LaurentMassart2000], Section 4.1, Comments, display (4.3),
p. 1325): for independent standard Gaussians `Z i` over a finite index type `ι` (including empty
`ι`) and `0 ≤ t`,
`P.real {ω | 2 * √(Fintype.card ι) * √t + 2 * t ≤ ∑ i, Z i ω ^ 2 - Fintype.card ι} ≤ exp (-t)`.
-/
theorem measureReal_sum_sq_sub_card_ge_le [Fintype ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P) (ht : 0 ≤ t) :
    P.real {ω | 2 * √(Fintype.card ι) * √t + 2 * t ≤ ∑ i, Z i ω ^ 2 - Fintype.card ι} ≤
      exp (-t) := by
  have h := measureReal_sum_mul_sq_sub_one_ge_le (a := fun _ => (1 : ℝ)) (M := 1) hZ hindep
    (fun _ => le_rfl) zero_le_one (Or.inr one_pos) ht
  simpa only [one_pow, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using h

/-- Unweighted `χ²` lower-tail bound ([LaurentMassart2000], Section 4.1, Comments, display (4.4),
p. 1325, written equivalently as `U - D ≤ -2 √D √t`): for independent standard Gaussians `Z i`
over a nonempty finite index type `ι` and `0 ≤ t`,
`P.real {ω | ∑ i, Z i ω ^ 2 - Fintype.card ι ≤ -(2 * √(Fintype.card ι) * √t)} ≤ exp (-t)`. -/
theorem measureReal_sum_sq_sub_card_le_neg_le [Fintype ι] [Nonempty ι]
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (hindep : iIndepFun Z P) (ht : 0 ≤ t) :
    P.real {ω | ∑ i, Z i ω ^ 2 - Fintype.card ι ≤ -(2 * √(Fintype.card ι) * √t)} ≤ exp (-t) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : (fun _ : ι => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h i₀)
  have h := measureReal_sum_mul_sq_sub_one_le_neg_le (a := fun _ => (1 : ℝ)) hZ hindep
    (fun _ => zero_le_one) h1 ht
  simpa only [one_pow, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using h

end Unweighted

/-! ### Non-vacuity and boundary checks -/

section Checks

/-- Concrete non-vacuity check on 9 i.i.d. standard Gaussians at `t = 1`: both the upper tail
(`∑ x_i ^ 2 - 9 ≥ 8`) and lower tail (`∑ x_i ^ 2 - 9 ≤ -6`) are bounded by `exp (-1) < 1`. -/
private example :
    let P : Measure (Fin 9 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    P.real {x | 8 ≤ ∑ i, x i ^ 2 - 9} ≤ exp (-1) ∧
      P.real {x | ∑ i, x i ^ 2 - 9 ≤ -6} ≤ exp (-1) ∧
      exp (-1) < 1 := by
  intro P
  have hZ : ∀ i : Fin 9, HasLaw (fun x : Fin 9 → ℝ => x i) (gaussianReal 0 1) P := fun i =>
    (measurePreserving_eval (fun _ : Fin 9 => gaussianReal 0 1) i).hasLaw
  have hindep : iIndepFun (fun i (x : Fin 9 → ℝ) => x i) P :=
    iIndepFun_pi (μ := fun _ : Fin 9 => gaussianReal 0 1) fun _ => measurable_id.aemeasurable
  have hsqrt9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, exp_lt_one_iff.mpr (by norm_num)⟩
  · have h := measureReal_sum_sq_sub_card_ge_le hZ hindep zero_le_one
    rwa [Fintype.card_fin, Nat.cast_ofNat, hsqrt9,
      show (2 : ℝ) * 3 * √1 + 2 * 1 = 8 by norm_num] at h
  · have h := measureReal_sum_sq_sub_card_le_neg_le hZ hindep zero_le_one
    rwa [Fintype.card_fin, Nat.cast_ofNat, hsqrt9,
      show -(2 * (3 : ℝ) * √1) = -6 by norm_num] at h

/-- Boundary check at `a = 0`, `M = 0`, `t = 1` and `t = 0`: strict inequalities hold at `a = 0`,
while the non-strict inequality fails at `a = 0, M = 0, t = 1` (witnessing `a ≠ 0 ∨ 0 < M`). -/
private example :
    let P : Measure (Fin 1 → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    P.real {x | 0 < ∑ i : Fin 1, (0 : ℝ) * (x i ^ 2 - 1)} ≤ exp (-1) ∧
      P.real {x | ∑ i : Fin 1, (0 : ℝ) * (x i ^ 2 - 1) < 0} ≤ exp (-1) ∧
      ¬ P.real {x | 0 ≤ ∑ i : Fin 1, (0 : ℝ) * (x i ^ 2 - 1)} ≤ exp (-1) := by
  intro P
  have hZ : ∀ i : Fin 1, HasLaw (fun x : Fin 1 → ℝ => x i) (gaussianReal 0 1) P := fun i =>
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) i).hasLaw
  have hindep : iIndepFun (fun i (x : Fin 1 → ℝ) => x i) P :=
    iIndepFun_pi (μ := fun _ : Fin 1 => gaussianReal 0 1) fun _ => measurable_id.aemeasurable
  refine ⟨?_, ?_, ?_⟩
  · simpa using measureReal_sum_mul_sq_sub_one_gt_le (a := 0) (M := 0) hZ hindep
      (fun _ => le_rfl) le_rfl zero_le_one
  · simpa using measureReal_sum_mul_sq_sub_one_lt_neg_le (a := 0) hZ hindep
      (fun _ => le_rfl) zero_le_one
  · simp [P, probReal_univ, not_le.mpr (exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num))]

/-- Boundary check at `t = 0` and on the empty index type `Empty`. -/
private example :
    let P : Measure (Empty → ℝ) := Measure.pi fun _ => gaussianReal 0 1
    P.real {x | 0 ≤ ∑ i : Empty, x i ^ 2 - 0} ≤ exp (-0) ∧
      P.real {x | 2 ≤ ∑ i : Empty, x i ^ 2 - 0} ≤ exp (-1) := by
  intro P
  have hZ : ∀ i : Empty, HasLaw (fun x : Empty → ℝ => x i) (gaussianReal 0 1) P := fun i =>
    (measurePreserving_eval (fun _ : Empty => gaussianReal 0 1) i).hasLaw
  have hindep : iIndepFun (fun i (x : Empty → ℝ) => x i) P :=
    iIndepFun_pi (μ := fun _ : Empty => gaussianReal 0 1) fun _ => measurable_id.aemeasurable
  exact ⟨by
      have h0 := measureReal_sum_sq_sub_card_ge_le hZ hindep le_rfl
      simpa only [Fintype.card_empty, Nat.cast_zero, sqrt_zero, mul_zero, add_zero] using h0,
    by simpa using measureReal_sum_sq_sub_card_ge_le hZ hindep zero_le_one⟩

end Checks

end Cslib.ForMathlib.Probability
