/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic radial averaging bounds for logarithmic singularities

This module defines the one-dimensional radial logarithmic singularity kernel
`Cslib.ForMathlib.Complex.CartanBound.φ t = Real.log⁺ (1 / |1 - t|)` and proves an explicit
dyadic averaging bound and good-radius selection lemma on `(R, 2 * R]`, used as the radial
circle-selection step in the Hadamard factorization pipeline (together with the Weierstrass
inverse-factor and infinite-product bounds in `CartanInverseFactorBound` and
`CartanProductBound`).

Note on scope: this module is **not** a formalization of Cartan's planar polynomial
minimum-modulus / exclusion-disk theorem ([Cartan1928], Chapitre II, §I, no 15, Théorème III,
p. 273, which encloses `{M | MP₁ ⋯ MPₙ ≤ h^n}` in at most `n` disks of total radius `2 e h`,
with the logarithmic form in eq. (18) on p. 274). Instead, it provides the elementary 1D radial
averaging variant that selects a radius `r ∈ (R, 2 * R]` avoiding a Lebesgue-null set `bad` on
which a weighted sum `∑ i ∈ s, w i * φ (r / a i)` is bounded by `4 * ∑ i ∈ s, w i`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanBound` and
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog`), simplified via Mathlib's
`intervalIntegrable_log'` and `integral_log` to yield the explicit constant `4` without an
auxiliary square-root majorant, and generalized to arbitrary universe indices and arbitrary
Lebesgue-null excluded sets.

## Main definitions

* `Cslib.ForMathlib.Complex.CartanBound.φ`: the radial singularity kernel
  `Real.posLog (1 / |1 - t|)`. At `t = 1` it takes the value `0` by Lean's totalized division
  and logarithm conventions (a single-point, measure-zero set).

## Main results

* `Cslib.ForMathlib.Complex.CartanBound.neg_φ_le_log_norm_one_sub`: pointwise lower bound
  `-φ ‖w‖ ≤ Real.log ‖(1 : ℂ) - w‖` for `‖w‖ ≠ 1`.
* `Cslib.ForMathlib.Complex.CartanBound.intervalIntegrable_φ`: `φ` is interval-integrable on
  every bounded interval `[a, b]`.
* `Cslib.ForMathlib.Complex.CartanBound.integral_φ_zero_two`: exact total integral
  `∫ t in (0 : ℝ)..2, φ t = 2`.
* `Cslib.ForMathlib.Complex.CartanBound.integral_φ_le_four_mul`: uniform dyadic integral bound
  `∫ t in A..(2 * A), φ t ≤ 4 * A` for `0 ≤ A`.
* `Cslib.ForMathlib.Complex.CartanBound.integral_sum_mul_φ_div_le`: dyadic integral bound for
  a nonnegative weighted finite sum `∑ i ∈ s, w i * φ (r / a i)`.
* `Cslib.ForMathlib.Complex.CartanBound.exists_radius_Ioc_sum_mul_φ_div_le`: existence of a
  good radius `r ∈ Set.Ioc R (2 * R)` avoiding any Lebesgue-null set `bad` with
  `∑ i ∈ s, w i * φ (r / a i) ≤ 4 * ∑ i ∈ s, w i`.

## References

* [H. Cartan, *Sur les systèmes de fonctions holomorphes à variétés linéaires lacunaires et
  leurs applications*, Ann. Sci. Éc. Norm. Supér. (3) 45 (1928), 255–346][Cartan1928]
-/

public section

noncomputable section

namespace Cslib.ForMathlib.Complex.CartanBound

open MeasureTheory Real intervalIntegral
open scoped BigOperators

/-- The one-dimensional radial logarithmic singularity kernel `Real.posLog (1 / |1 - t|)`.
It is mathematically meaningful for `t ≠ 1` and evaluates to `0` at `t = 1` under Lean's
`1 / 0 = 0` and `Real.log 0 = 0` conventions (a Lebesgue-null singleton). -/
def φ (t : ℝ) : ℝ :=
  Real.posLog (1 / |1 - t|)

/-- Defining formula for `φ t`. -/
theorem φ_def (t : ℝ) : φ t = Real.posLog (1 / |1 - t|) := by
  unfold φ
  rfl

/-- `φ t` is equivalent to `max 0 (-Real.log (t - 1))` for all `t : ℝ`. -/
theorem φ_eq_max_neg_log (t : ℝ) : φ t = max 0 (-Real.log (t - 1)) := by
  have hsub : Real.log |1 - t| = Real.log (t - 1) := by
    rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
  have hdef : φ t = max 0 (Real.log (1 / |1 - t|)) := rfl
  simp only [hdef, one_div, Real.log_inv, hsub]

/-- `φ` is everywhere nonnegative. -/
theorem φ_nonneg (t : ℝ) : 0 ≤ φ t := by
  rw [φ_def]
  exact Real.posLog_nonneg

/-- `φ t` vanishes whenever `1 ≤ |1 - t|` (in particular, outside `(0, 2)`). -/
theorem φ_eq_zero_of_one_le_abs_one_sub {t : ℝ} (ht : 1 ≤ |1 - t|) : φ t = 0 := by
  rw [φ_eq_max_neg_log, ← Real.log_abs]
  have hpos : 0 ≤ Real.log |t - 1| := by
    rw [abs_sub_comm]
    exact Real.log_nonneg ht
  exact max_eq_left (neg_nonpos.mpr hpos)

/-- On any circle `‖w‖ ≠ 1`, `Real.log ‖(1 : ℂ) - w‖` is bounded below by `-φ ‖w‖`. -/
theorem neg_φ_le_log_norm_one_sub {w : ℂ} (hw : ‖w‖ ≠ 1) :
    -φ ‖w‖ ≤ Real.log ‖(1 : ℂ) - w‖ := by
  have hrev : |1 - ‖w‖| ≤ ‖(1 : ℂ) - w‖ := by
    simpa only [norm_one] using abs_norm_sub_norm_le (1 : ℂ) w
  have hpos : 0 < |1 - ‖w‖| := abs_pos.mpr fun h => hw (by linarith)
  have hlog : -φ ‖w‖ ≤ Real.log |1 - ‖w‖| := by
    rw [φ_def, one_div]
    linarith [Real.posLog_sub_posLog_inv (x := |1 - ‖w‖|), Real.posLog_nonneg (x := |1 - ‖w‖|)]
  exact hlog.trans (Real.log_le_log hpos hrev)

/-- The radial kernel `φ` is interval-integrable on every bounded interval. -/
theorem intervalIntegrable_φ (a b : ℝ) : IntervalIntegrable φ volume a b := by
  have hlog : IntervalIntegrable (-fun t : ℝ => Real.log (t - 1)) volume a b := by
    simpa only [sub_add_cancel] using
      ((intervalIntegrable_log' (a := a - 1) (b := b - 1)).comp_sub_right (1 : ℝ)).neg
  have hfun : φ = (fun _ => (0 : ℝ)) ⊔ (-fun t => Real.log (t - 1)) := by
    ext t
    rw [φ_eq_max_neg_log]
    rfl
  rw [hfun]
  have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a b := intervalIntegrable_const
  exact ⟨h0.1.sup hlog.1, h0.2.sup hlog.2⟩

private lemma integral_φ_zero_of_le_two {b : ℝ} (hb0 : 0 ≤ b) (hb2 : b ≤ 2) :
    ∫ t in (0 : ℝ)..b, φ t = b - (b - 1) * Real.log (b - 1) := by
  have hcongr : Set.EqOn φ (fun t => -Real.log (t - 1)) (Set.uIcc 0 b) := by
    intro t ht
    rw [Set.uIcc_of_le hb0] at ht
    rw [φ_eq_max_neg_log]
    refine max_eq_right (neg_nonneg.mpr ?_)
    rw [← Real.log_abs]
    exact Real.log_nonpos (abs_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [integral_congr hcongr, intervalIntegral.integral_neg,
    integral_comp_sub_right Real.log 1, integral_log]
  simp only [zero_sub, Real.log_neg_eq_log, Real.log_one, mul_zero]
  ring

/-- The exact integral of `φ` over its support `[0, 2]` equals `2`. -/
theorem integral_φ_zero_two : ∫ t in (0 : ℝ)..2, φ t = 2 := by
  rw [integral_φ_zero_of_le_two (by norm_num) le_rfl]
  norm_num

/-- Uniform dyadic integral bound `∫ t in A..(2 * A), φ t ≤ 4 * A` for every `0 ≤ A`. -/
theorem integral_φ_le_four_mul {A : ℝ} (hA : 0 ≤ A) :
    ∫ t in A..(2 * A), φ t ≤ 4 * A := by
  rcases le_total A (1 / 4) with hsmall | hge
  · have hmono : ∫ t in A..(2 * A), φ t ≤ ∫ _t in A..(2 * A), (1 : ℝ) := by
      refine integral_mono_on (by linarith) (intervalIntegrable_φ _ _) intervalIntegrable_const ?_
      intro t ht
      have hden : (1 / 2 : ℝ) ≤ |1 - t| := by
        rw [abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.2]
      have hinv : 1 / |1 - t| ≤ 2 := by
        simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          hden
      have hlog : Real.log (1 / |1 - t|) ≤ Real.log 2 := Real.log_le_log (by positivity) hinv
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num :
        (0 : ℝ) < 2)]
      rw [φ_eq_max_neg_log, ← Real.log_abs, abs_sub_comm, ← Real.log_inv, ← one_div]
      exact max_le (by norm_num) (hlog.trans hlog2)
    rw [intervalIntegral.integral_const] at hmono
    simp only [smul_eq_mul, mul_one] at hmono
    linarith
  · rcases le_total A (1 / 2) with hmid | hbig
    · have hle : ∫ t in A..(2 * A), φ t ≤ ∫ t in (0 : ℝ)..1, φ t :=
        integral_mono_interval hA (by linarith) (by linarith)
          (Filter.Eventually.of_forall φ_nonneg) (intervalIntegrable_φ _ _)
      rw [integral_φ_zero_of_le_two (by norm_num) (by norm_num)] at hle
      norm_num at hle
      linarith
    · let M : ℝ := max 2 (2 * A)
      have hle : ∫ t in A..(2 * A), φ t ≤ ∫ t in (0 : ℝ)..M, φ t :=
        integral_mono_interval hA (by linarith) (le_max_right _ _)
          (Filter.Eventually.of_forall φ_nonneg) (intervalIntegrable_φ _ _)
      have htail : ∫ t in (2 : ℝ)..M, φ t = 0 := by
        refine (integral_congr fun t ht => ?_).trans integral_zero
        rw [Set.uIcc_of_le (le_max_left 2 (2 * A))] at ht
        exact φ_eq_zero_of_one_le_abs_one_sub (by rw [abs_sub_comm, abs_of_nonneg] <;>
          linarith [ht.1])
      rw [← integral_add_adjacent_intervals (intervalIntegrable_φ 0 2)
        (intervalIntegrable_φ 2 M), integral_φ_zero_two, htail, add_zero] at hle
      linarith

private lemma intervalIntegrable_mul_φ_div {w a b c : ℝ} (ha : a ≠ 0) :
    IntervalIntegrable (fun r => w * φ (r / a)) volume b c := by
  have hφ : IntervalIntegrable (fun r => φ (r * a⁻¹)) volume b c := by
    simpa only [div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel₀ ha, mul_one, mul_inv_cancel₀ ha]
      using (intervalIntegrable_φ (b / a) (c / a)).comp_mul_right (c := a⁻¹)
  simpa only [div_eq_mul_inv] using hφ.const_mul w

/-- Dyadic integral bound for a nonnegative weighted finite sum of rescaled radial kernels. -/
theorem integral_sum_mul_φ_div_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i) {R : ℝ} (hR : 0 ≤ R) :
    (∫ r in R..(2 * R), ∑ i ∈ s, w i * φ (r / a i)) ≤ 4 * (∑ i ∈ s, w i) * R := by
  rw [intervalIntegral.integral_finsetSum fun i hi => intervalIntegrable_mul_φ_div (ha i hi).ne']
  have hsum : ∑ i ∈ s, ∫ r in R..(2 * R), w i * φ (r / a i) ≤ ∑ i ∈ s, w i * (4 * R) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [intervalIntegral.integral_const_mul, integral_comp_div φ (ha i hi).ne', smul_eq_mul]
    have hscaled : a i * ∫ t in (R / a i)..(2 * R / a i), φ t ≤ 4 * R := by
      have h1 : ∫ t in (R / a i)..(2 * (R / a i)), φ t ≤ 4 * (R / a i) :=
        integral_φ_le_four_mul (div_nonneg hR (ha i hi).le)
      rw [← mul_div_assoc] at h1
      calc a i * ∫ t in (R / a i)..(2 * R / a i), φ t
          ≤ a i * (4 * (R / a i)) := mul_le_mul_of_nonneg_left h1 (ha i hi).le
        _ = 4 * R := by field_simp [(ha i hi).ne']
    exact mul_le_mul_of_nonneg_left hscaled (hw i hi)
  refine hsum.trans_eq ?_
  rw [← Finset.sum_mul]
  ring

/-- Good-radius selection on `(R, 2 * R]` (Cartan-style 1D dyadic averaging, not the planar
exclusion-disk statement of [Cartan1928] Théorème III): given nonnegative weights `w`, positive
radii `a`, a Lebesgue-null excluded set `bad`, and `0 < R`, there exists `r ∈ Set.Ioc R (2 * R)`
outside `bad` with `∑ i ∈ s, w i * φ (r / a i) ≤ 4 * ∑ i ∈ s, w i`. -/
theorem exists_radius_Ioc_sum_mul_φ_div_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 < a i)
    {bad : Set ℝ} (hbad : volume bad = 0) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Set.Ioc R (2 * R), r ∉ bad ∧
      ∑ i ∈ s, w i * φ (r / a i) ≤ 4 * ∑ i ∈ s, w i := by
  by_contra hnone
  push Not at hnone
  let B : ℝ := 4 * ∑ i ∈ s, w i
  let g : ℝ → ℝ := ∑ i ∈ s, fun r => w i * φ (r / a i)
  have hg_apply : ∀ r, g r = ∑ i ∈ s, w i * φ (r / a i) := fun r => Finset.sum_apply r s _
  have hg_int : IntervalIntegrable g volume R (2 * R) :=
    IntervalIntegrable.sum s fun i hi => intervalIntegrable_mul_φ_div (w := w i) (ha i hi).ne'
  have hae_lt : ∀ᵐ r ∂volume.restrict (Set.Ioc R (2 * R)), B < g r := by
    have hnotBad : ∀ᵐ r ∂volume, r ∉ bad :=
      ae_iff.mpr (by simpa only [Classical.not_not, Set.ofPred_mem_eq] using hbad)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hnotBad] with r hr hnb
    rw [hg_apply]
    exact hnone r hr hnb
  have hmeas_ne : volume.restrict (Set.Ioc R (2 * R)) {r | B < g r} ≠ 0 := by
    have hvol : volume.restrict (Set.Ioc R (2 * R)) {r | B < g r} =
        volume (Set.Ioc R (2 * R)) := by
      rw [measure_congr (ae_eq_univ.mpr hae_lt), Measure.restrict_apply_univ]
    rw [hvol, Real.volume_Ioc]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  have hlt := integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero
    (by linarith) (intervalIntegrable_const (c := B)) hg_int
    (hae_lt.mono fun _ h => h.le) hmeas_ne
  have hconst : ∫ _r in R..(2 * R), B = B * R := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hle : ∫ r in R..(2 * R), g r ≤ B * R := by
    simpa only [hg_apply] using integral_sum_mul_φ_div_le s w a hw ha hR.le
  linarith

private example : φ 2 = 0 := φ_eq_zero_of_one_le_abs_one_sub (by norm_num)
private example : φ 0 = 0 := φ_eq_zero_of_one_le_abs_one_sub (by norm_num)
private example : -φ ‖(2 : ℂ)‖ ≤ Real.log ‖(1 : ℂ) - 2‖ :=
  neg_φ_le_log_norm_one_sub (by norm_num)
private example : ∃ r ∈ Set.Ioc (1 : ℝ) 2, r ≠ 3 / 2 ∧ φ (r / 1) ≤ 4 := by
  simpa using exists_radius_Ioc_sum_mul_φ_div_le ({()} : Finset Unit) (fun _ => 1) (fun _ => 1)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (bad := {3 / 2}) (Real.volume_singleton) (by norm_num : (0 : ℝ) < 1)

end Cslib.ForMathlib.Complex.CartanBound
