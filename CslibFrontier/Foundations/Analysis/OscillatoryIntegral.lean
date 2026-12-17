/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-!
# Oscillatory Integral and Exponential Sum Bounds (Foundational Steps)

Foundational first- and second-derivative oscillatory integral estimates and discrete first-order
exponential sum bounds over compact real intervals `[a, b]` and finite integer intervals
`Finset.Icc M N`, supporting downstream analytic number theory and harmonic analysis consumers
tracked in [#17959](https://github.com/cslib-community/cslib-frontier/issues/17959) (where
primary-source verification and `CslibFrontierResults/` registration are deferred; these
declarations are intermediate steps after [vanderCorput1921], [Landau1928], [Titchmarsh1986], and
[Stein1993] rather than full registered source endpoints).

## Main results

All 11 public declarations tie directly to the first- and second-derivative oscillatory integral
suite and the discrete first-order exponential sum suite tracked in
[#17959](https://github.com/cslib-community/cslib-frontier/issues/17959):

* `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_integral_exp_I_mul_le`: foundational
  first-derivative oscillatory integral step (after [vanderCorput1921]), proving
  `‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 / r` for monotone (or antitone) `φ'` with
  `0 < r ≤ |φ' t|` on `[a, b]` (attained e.g. by `φ t = r * t` on `[0, π / r]`, though no lower
  bound is formalized here).
* `Cslib.ForMathlib.Analysis.OscillatoryIntegral.abs_integral_cos_le`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.abs_integral_sin_le`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_integral_mul_exp_I_mul_le`: real `cos`/`sin`
  and weighted `HasDerivWithinAt` + `IntervalIntegrable` amplitude corollaries of the
  first-derivative bound.
* `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_integral_exp_I_mul_le_of_second_deriv`:
  foundational second-derivative oscillatory integral step (after [vanderCorput1921]), proving
  `‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 4 * Real.sqrt 2 / Real.sqrt r` for
  `0 < r ≤ |φ'' t|` on `[a, b]`.
* `Cslib.ForMathlib.Analysis.OscillatoryIntegral.abs_integral_cos_le_of_second_deriv`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.abs_integral_sin_le_of_second_deriv`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_integral_mul_exp_I_mul_le_of_second_deriv`:
  real `cos`/`sin` and weighted `HasDerivWithinAt` + `IntervalIntegrable` amplitude corollaries of
  the second-derivative bound.
* `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_sum_Icc_exp_two_pi_I_le_cot`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_sum_Icc_exp_two_pi_I_le`,
  `Cslib.ForMathlib.Analysis.OscillatoryIntegral.norm_sum_Icc_exp_two_pi_I_le_of_hasDerivWithinAt`:
  foundational discrete first-order exponential sum steps (after [Landau1928]) over
  `Finset.Icc M N`, in cotangent form `Real.cot (Real.pi * θ / 2)`, reciprocal form
  `2 / (Real.pi * θ)`, and `HasDerivWithinAt` phase form.

## References

Background sources (cited as motivation; primary-text locators and verification are deferred to
[#17959](https://github.com/cslib-community/cslib-frontier/issues/17959)):

* J. G. van der Corput, *Zahlentheoretische Abschätzungen* [vanderCorput1921].
* E. Landau, *Über eine trigonometrische Summe* [Landau1928].
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function* [Titchmarsh1986].
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*
  [Stein1993].
-/

public section

namespace Cslib.ForMathlib.Analysis.OscillatoryIntegral

open MeasureTheory Set intervalIntegral
open scoped Interval Topology

/-! ### Integration-by-parts amplitude lemma -/

/-- Private integration-by-parts amplitude helper for `ψ` satisfying
`HasDerivWithinAt ψ (ψ' t) (Icc a b) t` with `IntervalIntegrable ψ' volume a b` against a
continuous function `g : ℝ → ℂ` whose subinterval integrals `∫ s in a..t, g s` are uniformly
bounded in norm by `B` on `[a, b]`. -/
private theorem norm_integral_mul_le_of_norm_integral_le {a b B : ℝ} (hab : a ≤ b)
    {g ψ ψ' : ℝ → ℂ} (hg : ContinuousOn g (Icc a b))
    (hbound : ∀ t ∈ Icc a b, ‖∫ s in a..t, g s‖ ≤ B)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖∫ t in a..b, ψ t * g t‖ ≤ B * (‖ψ b‖ + ∫ t in a..b, ‖ψ' t‖) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hbound a (left_mem_Icc.mpr hab))
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [integral_same, norm_zero, add_zero]
    positivity
  let G : ℝ → ℂ := fun t => ∫ s in a..t, g s
  have hg_int : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab'.le
  have hG_cont : ContinuousOn G (Icc a b) := by
    simpa only [uIcc_of_le hab'.le] using
      continuousOn_primitive_interval' (μ := volume) (by simpa [uIcc_of_le hab'.le] using hg_int)
        (left_mem_uIcc (a := a) (b := b))
  have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G (g t) t := fun t ht => by
    have ht_nhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    exact integral_hasDerivAt_right
      ((hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hg.continuousAt ht_nhds)
  have hψ_cont : ContinuousOn ψ (Icc a b) := fun t ht => (hψ t ht).continuousWithinAt
  have hψ_deriv : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t := fun t ht =>
    (hψ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := a) (b := b)
    (by simpa [uIcc_of_le hab'.le] using hψ_cont)
    (by simpa [uIcc_of_le hab'.le] using hG_cont)
    (by simpa [min_eq_left hab'.le, max_eq_right hab'.le] using hψ_deriv)
    (by simpa [min_eq_left hab'.le, max_eq_right hab'.le] using hG_deriv)
    hψ' hg_int
  have hGa : G a = 0 := integral_same
  rw [hibp, hGa, mul_zero, sub_zero]
  have hrem_int : IntervalIntegrable (fun t => ψ' t * G t) volume a b :=
    hψ'.mul_continuousOn (by simpa [uIcc_of_le hab'.le] using hG_cont)
  have hnorm_rem : ‖∫ t in a..b, ψ' t * G t‖ ≤ B * ∫ t in a..b, ‖ψ' t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab'.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on hab'.le hrem_int.norm (hψ'.norm.const_mul B) fun t ht => ?_
    rw [norm_mul, mul_comm B ‖ψ' t‖]
    exact mul_le_mul_of_nonneg_left (hbound t ht) (norm_nonneg _)
  calc ‖ψ b * G b - ∫ t in a..b, ψ' t * G t‖
      ≤ ‖ψ b * G b‖ + ‖∫ t in a..b, ψ' t * G t‖ := norm_sub_le _ _
    _ ≤ ‖ψ b‖ * B + B * ∫ t in a..b, ‖ψ' t‖ := by
        rw [norm_mul]
        gcongr
        exact hbound b (right_mem_Icc.mpr hab'.le)
    _ = B * (‖ψ b‖ + ∫ t in a..b, ‖ψ' t‖) := by ring

/-! ### Shared trigonometric/complex integral helpers -/

private theorem continuousOn_exp_I_mul {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t) :
    ContinuousOn (fun t => Complex.exp (Complex.I * φ t)) (Icc a b) := by
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousWithinAt
  exact Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))

private theorem abs_cos_sin_le_of_norm_exp_le {a b B : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (uIcc a b))
    (hbound : ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ B) :
    |∫ t in a..b, Real.cos (φ t)| ≤ B ∧ |∫ t in a..b, Real.sin (φ t)| ≤ B := by
  have hint : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ t)) volume a b :=
    (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn hcont))).intervalIntegrable
  have hre : ∫ t in a..b, Real.cos (φ t) =
      (∫ t in a..b, Complex.exp (Complex.I * φ t)).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine integral_congr fun t _ => ?_
    simp [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : ∫ t in a..b, Real.sin (φ t) =
      (∫ t in a..b, Complex.exp (Complex.I * φ t)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    refine integral_congr fun t _ => ?_
    simp [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hre, him]
  exact ⟨(Complex.abs_re_le_norm _).trans hbound, (Complex.abs_im_le_norm _).trans hbound⟩

private theorem norm_integral_exp_I_mul_neg (a b : ℝ) (φ : ℝ → ℝ) :
    ‖∫ t in a..b, Complex.exp (Complex.I * (-φ t))‖ =
      ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ := by
  have hconj : (fun t : ℝ => Complex.exp (Complex.I * (-φ t))) =
      fun t => starRingEnd ℂ (Complex.exp (Complex.I * φ t)) := by
    ext t
    rw [← Complex.exp_conj]
    simp
  rw [hconj]
  have hint : ∫ t in a..b, starRingEnd ℂ (Complex.exp (Complex.I * φ t)) =
      starRingEnd ℂ (∫ t in a..b, Complex.exp (Complex.I * φ t)) := by
    simp only [intervalIntegral, integral_conj, map_sub]
  rw [hint, Complex.norm_conj]

/-! ### First-derivative van der Corput bounds -/

private theorem norm_integral_deriv_mul_exp_le {a b u v : ℝ} (hab : a ≤ b)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ'_int : IntervalIntegrable φ' volume a b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (huv : u ≤ v) :
    ‖∫ t in u..v, (φ' t : ℂ) * Complex.exp (Complex.I * φ t)‖ ≤ 2 := by
  let F : ℝ → ℂ := fun t => -Complex.I * Complex.exp (Complex.I * φ t)
  have hF_cont : ContinuousOn F (uIcc u v) := by
    rw [uIcc_of_le huv]
    exact continuousOn_const.mul ((continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc hu.1 hv.2))
  have hF_deriv : ∀ t ∈ Ioo (min u v) (max u v), HasDerivWithinAt F
      ((φ' t : ℂ) * Complex.exp (Complex.I * φ t)) (Ioi t) t := fun t ht => by
    rw [min_eq_left huv, max_eq_right huv] at ht
    have ht_ab : t ∈ Ioo a b := ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩
    have hφ_at : HasDerivAt φ (φ' t) t :=
      (hφ t (Ioo_subset_Icc_self ht_ab)).hasDerivAt (Icc_mem_nhds ht_ab.1 ht_ab.2)
    have hmul : HasDerivAt (fun x => Complex.I * (φ x : ℂ)) (Complex.I * (φ' t : ℂ)) t :=
      hφ_at.ofReal_comp.const_mul Complex.I
    have hexp := (Complex.hasDerivAt_exp _).comp t hmul
    have hF_at := hexp.const_mul (-Complex.I)
    refine hF_at.hasDerivWithinAt.congr_deriv ?_
    calc (-Complex.I) * (Complex.exp (Complex.I * φ t) * (Complex.I * (φ' t : ℂ)))
        = ((-Complex.I) * Complex.I) * (φ' t : ℂ) * Complex.exp (Complex.I * φ t) := by ring
      _ = (φ' t : ℂ) * Complex.exp (Complex.I * φ t) := by simp
  have hg_int : IntervalIntegrable (fun t => (φ' t : ℂ) * Complex.exp (Complex.I * φ t))
      volume u v := by
    have hφ'_sub : IntervalIntegrable φ' volume u v := hφ'_int.mono_set
      (by simpa [uIcc_of_le hab, uIcc_of_le huv] using Icc_subset_Icc hu.1 hv.2)
    have hsmul := hφ'_sub.smul_continuousOn
      (by rw [uIcc_of_le huv]; exact (continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc hu.1 hv.2))
    simpa only [Complex.real_smul] using hsmul
  rw [integral_eq_sub_of_hasDeriv_right hF_cont hF_deriv hg_int]
  calc ‖F v - F u‖ ≤ ‖F v‖ + ‖F u‖ := norm_sub_le _ _
    _ = 1 + 1 := by
        simp only [F, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_I_mul_ofReal]
    _ = 2 := by norm_num

private theorem norm_integral_exp_I_mul_le_of_pos {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hbd : ∀ t ∈ Icc a b, r ≤ φ' t) :
    ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 / r := by
  have hφ'_int : IntervalIntegrable φ' volume a b := by
    rw [← uIcc_of_le hab] at hmono
    exact hmono.elim (fun hm => hm.intervalIntegrable) (fun ha => ha.intervalIntegrable)
  let g : ℝ → ℂ := fun t => (φ' t : ℂ) * Complex.exp (Complex.I * φ t)
  have hg_int : IntervalIntegrable g volume a b := by
    have hsmul := hφ'_int.smul_continuousOn
      (by simpa [uIcc_of_le hab] using continuousOn_exp_I_mul hφ)
    simpa only [g, Complex.real_smul] using hsmul
  have hcongr : ∫ t in a..b, Complex.exp (Complex.I * φ t) = ∫ t in a..b, (φ' t)⁻¹ • g t := by
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hne : (φ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.trans_le (hbd t ht)).ne'
    simp only [g, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv]
    rw [inv_mul_cancel₀ hne, one_mul]
  rw [hcongr]
  obtain ⟨c, hc_le, u, hu, v, hv, huv, hle⟩ :
      ∃ c ≤ r⁻¹, ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, u ≤ v ∧
        ‖∫ t in a..b, (φ' t)⁻¹ • g t‖ ≤ c * ‖∫ t in u..v, g t‖ := by
    rcases hmono with hm | ha
    · obtain ⟨ξ, hξ, hle⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
        (f := fun t => (φ' t)⁻¹) hab
        (inv_nonneg.mpr (hr.trans_le (hbd b (right_mem_Icc.mpr hab))).le)
        (fun x hx y hy hxy => inv_anti₀ (hr.trans_le (hbd x hx)) (hm hx hy hxy)) hg_int
      exact ⟨(φ' a)⁻¹, inv_anti₀ hr (hbd a (left_mem_Icc.mpr hab)), a,
        left_mem_Icc.mpr hab, ξ, hξ, hξ.1, hle⟩
    · obtain ⟨ξ, hξ, hle⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
        (f := fun t => (φ' t)⁻¹) hab
        (inv_nonneg.mpr (hr.trans_le (hbd a (left_mem_Icc.mpr hab))).le)
        (fun x hx y hy hxy => inv_anti₀ (hr.trans_le (hbd y hy)) (ha hx hy hxy)) hg_int
      exact ⟨(φ' b)⁻¹, inv_anti₀ hr (hbd b (right_mem_Icc.mpr hab)), ξ,
        hξ, b, right_mem_Icc.mpr hab, hξ.2, hle⟩
  have h2 := norm_integral_deriv_mul_exp_le hab hφ hφ'_int hu hv huv
  rw [div_eq_inv_mul]
  exact hle.trans (mul_le_mul hc_le h2 (norm_nonneg _) (inv_nonneg.mpr hr.le))

/-- Foundational first-derivative oscillatory integral step (after [vanderCorput1921]; tracked
for downstream consumers and registration in #17959): if `φ : ℝ → ℝ` has monotone (or antitone)
derivative `φ'` on `[a, b]` with `0 < r ≤ |φ' t|` throughout `[a, b]`, then
`‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 / r`. -/
theorem norm_integral_exp_I_mul_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ' t|) :
    ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 / r := by
  have hne : ∀ t ∈ Icc a b, φ' t ≠ 0 := fun t ht h0 => by
    have := hbd t ht
    rw [h0, abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc a b) hφ hne with
    hneg | hpos
  · rw [← norm_integral_exp_I_mul_neg a b φ]
    have hle := norm_integral_exp_I_mul_le_of_pos hab hr
      (fun t ht => show HasDerivWithinAt (fun x => -φ x) (-φ' t) (Icc a b) t from
        (hφ t ht).neg)
      (by
        rcases hmono with hm | ha
        · exact Or.inr fun x hx y hy hxy => neg_le_neg (hm hx hy hxy)
        · exact Or.inl fun x hx y hy hxy => neg_le_neg (ha hx hy hxy))
      (fun t ht => by simpa only [abs_of_neg (hneg t ht)] using hbd t ht)
    simpa only [Complex.ofReal_neg] using hle
  · refine norm_integral_exp_I_mul_le_of_pos hab hr hφ hmono fun t ht => ?_
    simpa only [abs_of_pos (hpos t ht)] using hbd t ht

/-- Real cosine corollary of `norm_integral_exp_I_mul_le` (tracked in #17959). -/
theorem abs_integral_cos_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ' t|) :
    |∫ t in a..b, Real.cos (φ t)| ≤ 2 / r :=
  (abs_cos_sin_le_of_norm_exp_le (by rw [uIcc_of_le hab]; exact fun t ht =>
    (hφ t ht).continuousWithinAt) (norm_integral_exp_I_mul_le hab hr hφ hmono hbd)).1

/-- Real sine corollary of `norm_integral_exp_I_mul_le` (tracked in #17959). -/
theorem abs_integral_sin_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ' t|) :
    |∫ t in a..b, Real.sin (φ t)| ≤ 2 / r :=
  (abs_cos_sin_le_of_norm_exp_le (by rw [uIcc_of_le hab]; exact fun t ht =>
    (hφ t ht).continuousWithinAt) (norm_integral_exp_I_mul_le hab hr hφ hmono hbd)).2

/-- Weighted `HasDerivWithinAt` + `IntervalIntegrable` amplitude corollary of
`norm_integral_exp_I_mul_le` (tracked in #17959). -/
theorem norm_integral_mul_exp_I_mul_le {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' : ℝ → ℝ} {ψ ψ' : ℝ → ℂ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hmono : MonotoneOn φ' (Icc a b) ∨ AntitoneOn φ' (Icc a b))
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ' t|)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖∫ t in a..b, ψ t * Complex.exp (Complex.I * φ t)‖ ≤
      (2 / r) * (‖ψ b‖ + ∫ t in a..b, ‖ψ' t‖) := by
  refine norm_integral_mul_le_of_norm_integral_le hab (continuousOn_exp_I_mul hφ)
    (fun t ht => ?_) hψ hψ'
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  refine norm_integral_exp_I_mul_le ht.1 hr (fun s hs => (hφ s (hsub hs)).mono hsub) ?_
    (fun s hs => hbd s (hsub hs))
  exact hmono.elim (fun hm => Or.inl (hm.mono hsub)) (fun ha => Or.inr (ha.mono hsub))

/-! ### Second-derivative van der Corput bounds -/

private theorem sub_le_sub_of_hasDerivWithinAt {a b r : ℝ}
    {φ' φ'' : ℝ → ℝ} (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hpos : ∀ t ∈ Icc a b, r ≤ φ'' t) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : r * (y - x) ≤ φ' y - φ' x := by
  have hderiv : ∀ t ∈ interior (Icc a b), HasDerivAt φ' (φ'' t) t := fun t ht =>
    (hφ' t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  exact (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hφ' t ht).continuousWithinAt)
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hderiv t ht).deriv ▸ hpos t (interior_subset ht))
    x hx y hy hxy

private theorem norm_integral_exp_I_mul_le_of_second_deriv_nonneg {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hpos : ∀ t ∈ Icc a b, r ≤ φ'' t) (ha_nn : 0 ≤ φ' a) :
    ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 * Real.sqrt 2 / Real.sqrt r := by
  let h : ℝ := Real.sqrt (2 / r)
  let δ : ℝ := Real.sqrt (2 * r)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hrh : r * h = δ := by
    dsimp only [h, δ]
    nth_rw 1 [← Real.sqrt_sq hr.le]
    rw [← Real.sqrt_mul (sq_nonneg r)]
    congr 1
    field_simp
  have hsum : h + 2 / δ = 2 * Real.sqrt 2 / Real.sqrt r := by
    dsimp only [h, δ]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp
    nlinarith
  let c : ℝ := min b (a + h)
  have hac : a ≤ c := le_min hab (by linarith)
  have hcb : c ≤ b := min_le_left _ _
  have hmono : MonotoneOn φ' (Icc a b) := fun x hx y hy hxy => by
    have := sub_le_sub_of_hasDerivWithinAt hφ' hpos hx hy hxy
    have hnonneg : 0 ≤ r * (y - x) := mul_nonneg hr.le (sub_nonneg.mpr hxy)
    linarith
  have hint_ac : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ t)) volume a c :=
    ((continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc_right hcb)).intervalIntegrable_of_Icc hac
  have hint_cb : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ t)) volume c b :=
    ((continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc_left hac)).intervalIntegrable_of_Icc hcb
  have hnorm_ac : ‖∫ t in a..c, Complex.exp (Complex.I * φ t)‖ ≤ h := by
    have hle : ‖∫ t in a..c, Complex.exp (Complex.I * φ t)‖ ≤ 1 * |c - a| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
        rw [Complex.norm_exp_I_mul_ofReal]
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hac)] at hle
    exact hle.trans (by linarith [min_le_right b (a + h)])
  have hnorm_cb : ‖∫ t in c..b, Complex.exp (Complex.I * φ t)‖ ≤ 2 / δ := by
    rcases le_or_gt b (a + h) with hba | habh
    · have hcb_eq : c = b := min_eq_left hba
      rw [hcb_eq, integral_same, norm_zero]
      positivity
    · have hc_eq : c = a + h := min_eq_right habh.le
      have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hac
      refine norm_integral_exp_I_mul_le hcb hδ_pos (fun t ht => (hφ t (hsub ht)).mono hsub)
        (Or.inl (hmono.mono hsub)) fun t ht => ?_
      have hgrowth := sub_le_sub_of_hasDerivWithinAt hφ' hpos (left_mem_Icc.mpr hab) (hsub ht)
        (hac.trans ht.1)
      have hca : h ≤ t - a := by linarith [ht.1, hc_eq]
      have hδ_le : δ ≤ φ' t := by
        nlinarith [mul_le_mul_of_nonneg_left hca hr.le]
      exact hδ_le.trans (le_abs_self _)
  rw [← integral_add_adjacent_intervals hint_ac hint_cb]
  exact (norm_add_le _ _).trans ((add_le_add hnorm_ac hnorm_cb).trans_eq hsum)

private theorem hasDerivWithinAt_comp_neg {u v : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc u v, HasDerivWithinAt f (f' t) (Icc u v) t) :
    ∀ t ∈ Icc (-v) (-u),
      HasDerivWithinAt (fun x => f (-x)) (-f' (-t)) (Icc (-v) (-u)) t := fun t ht => by
  have hd := hf (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcomp := hd.comp t (hasDerivWithinAt_id t (Icc (-v) (-u))).neg
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact hcomp.congr_deriv (by ring)

private theorem norm_integral_exp_I_mul_le_of_second_deriv_pos {a b r : ℝ} (hab : a ≤ b)
    (hr : 0 < r) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hpos : ∀ t ∈ Icc a b, r ≤ φ'' t) :
    ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 4 * Real.sqrt 2 / Real.sqrt r := by
  have hbound_nonpos : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc a b → φ' v ≤ 0 →
      ‖∫ t in u..v, Complex.exp (Complex.I * φ t)‖ ≤ 2 * Real.sqrt 2 / Real.sqrt r := by
    intro u v huv hsub hv_np
    have hψ_int : ∫ t in (-v)..(-u), Complex.exp (Complex.I * φ (-t)) =
        ∫ t in u..v, Complex.exp (Complex.I * φ t) := by
      simpa using intervalIntegral.integral_comp_neg
        (fun t => Complex.exp (Complex.I * φ t)) (a := -v) (b := -u)
    rw [← hψ_int]
    refine norm_integral_exp_I_mul_le_of_second_deriv_nonneg (neg_le_neg huv) hr
      (hasDerivWithinAt_comp_neg fun t ht => (hφ t (hsub ht)).mono hsub)
      (fun t ht => ?_)
      (fun t ht => hpos (-t) (hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      (by rw [neg_neg]; linarith)
    have hd := (hasDerivWithinAt_comp_neg fun t ht => (hφ' t (hsub ht)).mono hsub) t ht
    exact hd.neg.congr_deriv (neg_neg _)
  have h2_le_4 : 2 * Real.sqrt 2 / Real.sqrt r ≤ 4 * Real.sqrt 2 / Real.sqrt r := by
    gcongr
    norm_num
  rcases le_or_gt 0 (φ' a) with ha_nn | ha_neg
  · exact (norm_integral_exp_I_mul_le_of_second_deriv_nonneg hab hr hφ hφ' hpos ha_nn).trans
      h2_le_4
  rcases le_or_gt (φ' b) 0 with hb_np | hb_pos
  · exact (hbound_nonpos hab Subset.rfl hb_np).trans h2_le_4
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun t ht => (hφ' t ht).continuousWithinAt
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hab hφ'_cont ⟨ha_neg.le, hb_pos.le⟩
  have hint_ac : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ t)) volume a c :=
    ((continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc_right hc.2)).intervalIntegrable_of_Icc hc.1
  have hint_cb : IntervalIntegrable (fun t => Complex.exp (Complex.I * φ t)) volume c b :=
    ((continuousOn_exp_I_mul hφ).mono (Icc_subset_Icc_left hc.1)).intervalIntegrable_of_Icc hc.2
  have h1 := hbound_nonpos hc.1 (Icc_subset_Icc_right hc.2) hc0.le
  have h2 := norm_integral_exp_I_mul_le_of_second_deriv_nonneg hc.2 hr
    (fun t ht => (hφ t (Icc_subset_Icc_left hc.1 ht)).mono (Icc_subset_Icc_left hc.1))
    (fun t ht => (hφ' t (Icc_subset_Icc_left hc.1 ht)).mono (Icc_subset_Icc_left hc.1))
    (fun t ht => hpos t (Icc_subset_Icc_left hc.1 ht)) hc0.ge
  rw [← integral_add_adjacent_intervals hint_ac hint_cb]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Foundational second-derivative oscillatory integral step (after [vanderCorput1921]; tracked
for downstream consumers and registration in #17959): if `φ : ℝ → ℝ` has derivative `φ'` and
second derivative `φ''` on `[a, b]` with `0 < r ≤ |φ'' t|` throughout `[a, b]`, then
`‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 4 * Real.sqrt 2 / Real.sqrt r`. -/
theorem norm_integral_exp_I_mul_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ'' t|) :
    ‖∫ t in a..b, Complex.exp (Complex.I * φ t)‖ ≤ 4 * Real.sqrt 2 / Real.sqrt r := by
  have hne : ∀ t ∈ Icc a b, φ'' t ≠ 0 := fun t ht h0 => by
    have := hbd t ht
    rw [h0, abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc a b) hφ' hne with
    hneg | hpos
  · rw [← norm_integral_exp_I_mul_neg a b φ]
    have hle := norm_integral_exp_I_mul_le_of_second_deriv_pos hab hr
      (fun t ht => show HasDerivWithinAt (fun x => -φ x) (-φ' t) (Icc a b) t from
        (hφ t ht).neg)
      (fun t ht => show HasDerivWithinAt (fun x => -φ' x) (-φ'' t) (Icc a b) t from
        (hφ' t ht).neg)
      (fun t ht => by simpa only [abs_of_neg (hneg t ht)] using hbd t ht)
    simpa only [Complex.ofReal_neg] using hle
  · refine norm_integral_exp_I_mul_le_of_second_deriv_pos hab hr hφ hφ' fun t ht => ?_
    simpa only [abs_of_pos (hpos t ht)] using hbd t ht

/-- Real cosine corollary of `norm_integral_exp_I_mul_le_of_second_deriv` (tracked in #17959). -/
theorem abs_integral_cos_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ'' t|) :
    |∫ t in a..b, Real.cos (φ t)| ≤ 4 * Real.sqrt 2 / Real.sqrt r :=
  (abs_cos_sin_le_of_norm_exp_le (by rw [uIcc_of_le hab]; exact fun t ht =>
    (hφ t ht).continuousWithinAt)
    (norm_integral_exp_I_mul_le_of_second_deriv hab hr hφ hφ' hbd)).1

/-- Real sine corollary of `norm_integral_exp_I_mul_le_of_second_deriv` (tracked in #17959). -/
theorem abs_integral_sin_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ'' t|) :
    |∫ t in a..b, Real.sin (φ t)| ≤ 4 * Real.sqrt 2 / Real.sqrt r :=
  (abs_cos_sin_le_of_norm_exp_le (by rw [uIcc_of_le hab]; exact fun t ht =>
    (hφ t ht).continuousWithinAt)
    (norm_integral_exp_I_mul_le_of_second_deriv hab hr hφ hφ' hbd)).2

/-- Weighted `HasDerivWithinAt` + `IntervalIntegrable` amplitude corollary of
`norm_integral_exp_I_mul_le_of_second_deriv` (tracked in #17959). -/
theorem norm_integral_mul_exp_I_mul_le_of_second_deriv {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    {φ φ' φ'' : ℝ → ℝ} {ψ ψ' : ℝ → ℂ}
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, HasDerivWithinAt φ' (φ'' t) (Icc a b) t)
    (hbd : ∀ t ∈ Icc a b, r ≤ |φ'' t|)
    (hψ : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (ψ' t) (Icc a b) t)
    (hψ' : IntervalIntegrable ψ' volume a b) :
    ‖∫ t in a..b, ψ t * Complex.exp (Complex.I * φ t)‖ ≤
      (4 * Real.sqrt 2 / Real.sqrt r) * (‖ψ b‖ + ∫ t in a..b, ‖ψ' t‖) := by
  refine norm_integral_mul_le_of_norm_integral_le hab (continuousOn_exp_I_mul hφ)
    (fun t ht => ?_) hψ hψ'
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact norm_integral_exp_I_mul_le_of_second_deriv ht.1 hr (fun s hs => (hφ s (hsub hs)).mono hsub)
    (fun s hs => (hφ' s (hsub hs)).mono hsub) (fun s hs => hbd s (hsub hs))

/-! ### Discrete Kusmin–Landau exponential sum bounds -/

private theorem exp_two_pi_I_sub_one_mul {Δ : ℝ} (h0 : 0 < Δ) (h1 : Δ < 1) :
    (Complex.exp (2 * Real.pi * Complex.I * Δ) - 1) *
      (-(Complex.I / 2) * (Real.cot (Real.pi * Δ) : ℂ) - 1 / 2) = 1 := by
  set α : ℝ := Real.pi * Δ
  have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (by nlinarith [Real.pi_pos])).ne'
  have hcos_sin : ((Real.cos α : ℝ) : ℂ) ^ 2 + ((Real.sin α : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq α
  rw [show (2 : ℂ) * Real.pi * Complex.I * Δ = (2 * α : ℝ) * Complex.I by
      dsimp [α]; push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_two_mul, Real.sin_two_mul, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  field_simp
  linear_combination -2 * (Real.cos α : ℂ) * Complex.I * hcos_sin -
    2 * (Real.cos α : ℂ) ^ 2 * (Real.sin α : ℂ) * Complex.I_sq

private theorem norm_half_add_I_div_two_mul_cot {α : ℝ} (h0 : 0 < α) (hpi : α < Real.pi) :
    ‖(1 / 2 : ℂ) + (Complex.I / 2) * (Real.cot α : ℂ)‖ = (2 * Real.sin α)⁻¹ ∧
    ‖(1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot α : ℂ)‖ = (2 * Real.sin α)⁻¹ := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hmul := exp_two_pi_I_sub_one_mul (Δ := α / Real.pi) (div_pos h0 Real.pi_pos)
    ((div_lt_one Real.pi_pos).mpr hpi)
  have hnorm_e : ‖Complex.exp (2 * Real.pi * Complex.I * (α / Real.pi : ℝ)) - 1‖ =
      2 * Real.sin α := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((α / Real.pi : ℝ) : ℂ) =
        Complex.I * ((2 * α : ℝ) : ℂ) by
      push_cast
      field_simp [Real.pi_ne_zero],
      Complex.norm_exp_I_mul_ofReal_sub_one,
      show 2 * α / 2 = α by ring, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hsin_pos)]
  have hinv : ‖-(Complex.I / 2) * (Real.cot α : ℂ) - 1 / 2‖ = (2 * Real.sin α)⁻¹ := by
    have hnorm := congrArg norm hmul
    rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hnorm
    rw [norm_mul, hnorm_e, norm_one] at hnorm
    exact eq_inv_of_mul_eq_one_right hnorm
  have hplus : ‖(1 / 2 : ℂ) + (Complex.I / 2) * (Real.cot α : ℂ)‖ = (2 * Real.sin α)⁻¹ := by
    simpa only [neg_neg, neg_add_eq_sub, sub_neg_eq_add, norm_neg,
      show (1 / 2 : ℂ) + Complex.I / 2 * (Real.cot α : ℂ) =
        -(-(Complex.I / 2) * (Real.cot α : ℂ) - 1 / 2) by ring] using hinv
  refine ⟨hplus, ?_⟩
  have hconj : (1 / 2 : ℂ) - (Complex.I / 2) * (Real.cot α : ℂ) =
      star ((1 / 2 : ℂ) + (Complex.I / 2) * (Real.cot α : ℂ)) := by
    simp only [Complex.star_def, map_add, map_div₀, map_one, map_ofNat, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj, norm_star, hplus]

private theorem cot_strictAntiOn_Ioo : StrictAntiOn Real.cot (Ioo 0 Real.pi) := by
  intro x hx y hy hxy
  rw [← Real.tan_inv_eq_cot, ← Real.tan_inv_eq_cot, ← Real.tan_pi_div_two_sub,
    ← Real.tan_pi_div_two_sub]
  exact Real.strictMonoOn_tan ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

private theorem half_angle_cot {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (2 * Real.sin (Real.pi * x))⁻¹ + Real.cot (Real.pi * x) / 2 =
      Real.cot (Real.pi * x / 2) / 2 := by
  have hpi := Real.pi_pos
  have hsin_half : Real.sin (Real.pi * x / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hpi hx0) two_pos) (by nlinarith)).ne'
  have hcos_half : Real.cos (Real.pi * x / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [div_pos (mul_pos hpi hx0) two_pos], by nlinarith⟩).ne'
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    show Real.pi * x = 2 * (Real.pi * x / 2) by ring, Real.sin_two_mul, Real.cos_two_mul]
  field_simp
  ring

private theorem half_angle_cot_tan_le {θ a b : ℝ} (h0 : 0 < θ)
    (ha : θ ≤ a) (hab : a ≤ b) (hb : b ≤ 1 - θ) :
    (2 * Real.sin (Real.pi * b))⁻¹ + (2 * Real.sin (Real.pi * a))⁻¹ +
      (Real.cot (Real.pi * a) - Real.cot (Real.pi * b)) / 2 ≤ Real.cot (Real.pi * θ / 2) := by
  have hpi := Real.pi_pos
  have h1 := half_angle_cot (h0.trans_le ha) (hab.trans_lt (hb.trans_lt (by linarith)))
  have h2 := half_angle_cot (x := 1 - b) (by linarith) (by linarith [h0.trans_le ha, hab])
  nth_rw 1 2 [show Real.pi * (1 - b) = Real.pi - Real.pi * b by ring] at h2
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div,
    ← Real.cot_eq_cos_div_sin] at h2
  have hc : ∀ {x : ℝ}, θ ≤ x → x < 1 →
      Real.cot (Real.pi * x / 2) ≤ Real.cot (Real.pi * θ / 2) := fun hx hx1 =>
    cot_strictAntiOn_Ioo.antitoneOn ⟨div_pos (mul_pos hpi h0) two_pos, by nlinarith⟩
      ⟨div_pos (mul_pos hpi (h0.trans_le hx)) two_pos, by nlinarith⟩ (by nlinarith)
  linarith [hc ha (hab.trans_lt (hb.trans_lt (by linarith))),
    hc (show θ ≤ 1 - b by linarith) (by linarith [h0.trans_le ha, hab])]

private theorem sum_Ico_sub_eq {E : Type*} [AddCommGroup E] (g : ℤ → E) {M N : ℤ}
    (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ico M N, (g (n + 1) - g n) = g N - g M := by
  rcases hMN.eq_or_lt with rfl | hlt
  · simp
  · rw [Finset.sum_sub_distrib, Finset.sum_Ico_add' g M N 1,
      ← Finset.sum_Ico_add_eq_sum_Ico_add_one (by omega : M + 1 ≤ N) g,
      ← Finset.insert_Ico_add_one_left_eq_Ico hlt, Finset.sum_insert (by simp)]
    abel

private theorem sum_Ico_abel_identity {u v : ℤ → ℂ} {M N : ℤ} (hMN : M < N)
    (hstep : ∀ n ∈ Finset.Ico M N, (u (n + 1) - u n) * (v n - 1 / 2) = u n) :
    ∑ n ∈ Finset.Icc M N, u n =
      u N * (1 / 2 + v (N - 1)) + u M * (1 / 2 - v M) -
        ∑ n ∈ Finset.Ico M (N - 1), u (n + 1) * (v (n + 1) - v n) := by
  have h1 : ∑ n ∈ Finset.Ico M N, u (n + 1) * v n =
      u N * v (N - 1) + ∑ n ∈ Finset.Ico M (N - 1), u (n + 1) * v n := by
    rw [← Finset.insert_Ico_sub_one_right_eq_Ico hMN,
      Finset.sum_insert Finset.right_notMem_Ico, sub_add_cancel]
  have h2 : ∑ n ∈ Finset.Ico M N, u n * v n =
      u M * v M + ∑ n ∈ Finset.Ico M (N - 1), u (n + 1) * v (n + 1) := by
    have hshift := Finset.sum_Ico_add' (fun n => u n * v n) M (N - 1) 1
    rw [sub_add_cancel] at hshift
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hMN, Finset.sum_insert (by simp), ← hshift]
  have h3 : ∑ n ∈ Finset.Ico M N, u (n + 1) * (1 / 2) -
      ∑ n ∈ Finset.Ico M N, u n * (1 / 2) = (u N - u M) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun n _ => show
        u (n + 1) * (1 / 2) - u n * (1 / 2) = (u (n + 1) - u n) / 2 by ring,
      ← Finset.sum_div, sum_Ico_sub_eq u hMN.le]
  rw [← Finset.add_sum_Ico_eq_sum_Icc hMN.le, ← Finset.sum_congr rfl fun n hn => hstep n hn]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2]
  linear_combination -h3

private theorem norm_sum_Ico_cot_diff_le {M N : ℤ} (hMN : M < N) {θ : ℝ} (h0 : 0 < θ)
    {Δ : ℤ → ℝ} (hmono : MonotoneOn Δ (Ico M N))
    (hdiff : ∀ n ∈ Ico M N, θ ≤ Δ n ∧ Δ n ≤ 1 - θ)
    {u : ℤ → ℂ} (hu : ∀ n, ‖u n‖ = 1) :
    ‖∑ n ∈ Finset.Ico M (N - 1),
        u (n + 1) * (-(Complex.I / 2) * (Real.cot (Real.pi * Δ (n + 1)) : ℂ) -
          -(Complex.I / 2) * (Real.cot (Real.pi * Δ n) : ℂ))‖ ≤
      (Real.cot (Real.pi * Δ M) - Real.cot (Real.pi * Δ (N - 1))) / 2 := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Ico M (N - 1),
      ‖u (n + 1) * (-(Complex.I / 2) * (Real.cot (Real.pi * Δ (n + 1)) : ℂ) -
        -(Complex.I / 2) * (Real.cot (Real.pi * Δ n) : ℂ))‖ =
        (-(Real.cot (Real.pi * Δ (n + 1)) - Real.cot (Real.pi * Δ n))) / 2 := fun n hn => by
    have hn' := Finset.mem_Ico.mp hn
    have hdn := hdiff n ⟨hn'.1, by omega⟩
    have hdn1 := hdiff (n + 1) ⟨by omega, by omega⟩
    have hanti := cot_strictAntiOn_Ioo.antitoneOn
      ⟨mul_pos Real.pi_pos (h0.trans_le hdn.1), by nlinarith [Real.pi_pos, hdn.2]⟩
      ⟨mul_pos Real.pi_pos (h0.trans_le hdn1.1), by nlinarith [Real.pi_pos, hdn1.2]⟩
      (mul_le_mul_of_nonneg_left (hmono ⟨hn'.1, by omega⟩ ⟨by omega, by omega⟩ (by omega))
        Real.pi_pos.le)
    rw [norm_mul, hu, one_mul, show -(Complex.I / 2) * (Real.cot (Real.pi * Δ (n + 1)) : ℂ) -
        -(Complex.I / 2) * (Real.cot (Real.pi * Δ n) : ℂ) = (Complex.I / 2) *
          ((Real.cot (Real.pi * Δ n) - Real.cot (Real.pi * Δ (n + 1)) : ℝ) : ℂ) by
        push_cast; ring,
      norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hanti)]
    norm_num
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_neg_distrib,
    sum_Ico_sub_eq (fun n => Real.cot (Real.pi * Δ n)) (by omega)]
  exact le_of_eq (by ring)

private theorem norm_sum_Icc_exp_two_pi_I_le_cot_of_monotoneOn {M N : ℤ}
    {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ 1 / 2) {f : ℤ → ℝ}
    (hmono : MonotoneOn (fun n : ℤ => f (n + 1) - f n) (Ico M N))
    (hdiff : ∀ n ∈ Ico M N, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤
      Real.cot (Real.pi * θ / 2) := by
  have hu_norm : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * x)‖ = 1 := fun x => by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal]
  have hcot_ge_one : 1 ≤ Real.cot (Real.pi * θ / 2) := by
    have hpi := Real.pi_pos
    have hle := cot_strictAntiOn_Ioo.antitoneOn
      ⟨by positivity, by nlinarith⟩ ⟨by positivity, by nlinarith⟩
      (by nlinarith : Real.pi * θ / 2 ≤ Real.pi / 4)
    rwa [← Real.tan_inv_eq_cot, Real.tan_pi_div_four, inv_one] at hle
  rcases lt_trichotomy M N with hMN' | rfl | hNM
  · let u : ℤ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I * f n)
    let Δ : ℤ → ℝ := fun n => f (n + 1) - f n
    let v : ℤ → ℂ := fun n => -(Complex.I / 2) * (Real.cot (Real.pi * Δ n) : ℂ)
    have hstep : ∀ n ∈ Finset.Ico M N, (u (n + 1) - u n) * (v n - 1 / 2) = u n := fun n hn => by
      have hd := hdiff n (Finset.mem_Ico.mp hn)
      have hmul := exp_two_pi_I_sub_one_mul (h0.trans_le hd.1) (hd.2.trans_lt (by linarith))
      rw [show u (n + 1) - u n = u n * (Complex.exp (2 * Real.pi * Complex.I * Δ n) - 1) by
          simp only [u, Δ, mul_sub, mul_one, ← Complex.exp_add]
          congr 2
          push_cast
          ring,
        mul_assoc, hmul, mul_one]
    rw [show ∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n) =
        ∑ n ∈ Finset.Icc M N, u n from rfl, sum_Ico_abel_identity hMN' hstep]
    have hM_bd := hdiff M ⟨le_rfl, hMN'⟩
    have hN1_bd := hdiff (N - 1) ⟨by omega, by omega⟩
    have hv1 : ‖(1 / 2 : ℂ) + v (N - 1)‖ = (2 * Real.sin (Real.pi * Δ (N - 1)))⁻¹ := by
      simpa [v, Δ, sub_eq_add_neg] using (norm_half_add_I_div_two_mul_cot
        (mul_pos Real.pi_pos (h0.trans_le hN1_bd.1)) (by nlinarith [Real.pi_pos, hN1_bd.2])).2
    have hv2 : ‖(1 / 2 : ℂ) - v M‖ = (2 * Real.sin (Real.pi * Δ M))⁻¹ := by
      simpa [v, Δ, sub_eq_add_neg] using (norm_half_add_I_div_two_mul_cot
        (mul_pos Real.pi_pos (h0.trans_le hM_bd.1)) (by nlinarith [Real.pi_pos, hM_bd.2])).1
    calc ‖u N * (1 / 2 + v (N - 1)) + u M * (1 / 2 - v M) -
            ∑ n ∈ Finset.Ico M (N - 1), u (n + 1) * (v (n + 1) - v n)‖
        ≤ ‖u N * (1 / 2 + v (N - 1))‖ + ‖u M * (1 / 2 - v M)‖ +
            ‖∑ n ∈ Finset.Ico M (N - 1), u (n + 1) * (v (n + 1) - v n)‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ (2 * Real.sin (Real.pi * Δ (N - 1)))⁻¹ + (2 * Real.sin (Real.pi * Δ M))⁻¹ +
            (Real.cot (Real.pi * Δ M) - Real.cot (Real.pi * Δ (N - 1))) / 2 := by
          rw [norm_mul, hu_norm, one_mul, norm_mul, hu_norm, one_mul, hv1, hv2]
          exact add_le_add le_rfl
            (norm_sum_Ico_cot_diff_le hMN' h0 hmono hdiff (fun n => hu_norm (f n)))
      _ ≤ Real.cot (Real.pi * θ / 2) :=
          half_angle_cot_tan_le h0 hM_bd.1 (hmono ⟨le_rfl, hMN'⟩ ⟨by omega, by omega⟩ (by omega))
            hN1_bd.2
  · simpa [Finset.Icc_self, Finset.sum_singleton, hu_norm] using hcot_ge_one
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    linarith

/-- Foundational discrete exponential sum step in cotangent form (after [Landau1928] and
[Titchmarsh1986]; tracked for downstream consumers and registration in #17959): for a real
sequence `f : ℤ → ℝ` whose forward differences `f (n + 1) - f n` are monotone (or antitone) on
`Ico M N` and lie in `[θ, 1 - θ]` (`0 < θ ≤ 1 / 2`),
`‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤
  Real.cot (Real.pi * θ / 2)`. -/
theorem norm_sum_Icc_exp_two_pi_I_le_cot {M N : ℤ}
    {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ 1 / 2) {f : ℤ → ℝ}
    (hmono : MonotoneOn (fun n : ℤ => f (n + 1) - f n) (Ico M N) ∨
      AntitoneOn (fun n : ℤ => f (n + 1) - f n) (Ico M N))
    (hdiff : ∀ n ∈ Ico M N, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤
      Real.cot (Real.pi * θ / 2) := by
  rcases hmono with hm | ha
  · exact norm_sum_Icc_exp_two_pi_I_le_cot_of_monotoneOn h0 hθ hm hdiff
  · let g : ℤ → ℝ := fun n => (n : ℝ) - f n
    have hg_diff : ∀ n : ℤ, g (n + 1) - g n = 1 - (f (n + 1) - f n) := fun n => by
      dsimp [g]
      push_cast
      ring
    have hconj : ∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * g n) =
        star (∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) - f n : ℝ)) =
          (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (f n : ℝ))) := by
        rw [← Complex.exp_conj]
        have hper : (2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) - f n : ℝ) =
            (starRingEnd ℂ) (2 * Real.pi * Complex.I * (f n : ℝ)) +
              (n : ℤ) * (2 * Real.pi * Complex.I) := by
          simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simpa [g] using hexp
    rw [← norm_star, ← hconj]
    refine norm_sum_Icc_exp_two_pi_I_le_cot_of_monotoneOn h0 hθ
      (fun x hx y hy hxy => by simp only [hg_diff]; exact sub_le_sub_left (ha hx hy hxy) 1)
      fun n hn => by
        simp only [hg_diff]
        have := hdiff n hn
        exact ⟨by linarith, by linarith⟩

/-- Foundational discrete exponential sum step (after [Landau1928] and [Titchmarsh1986]; tracked
for downstream consumers and registration in #17959):
`‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤ 2 / (Real.pi * θ)` when
forward differences `f (n + 1) - f n` are monotone (or antitone) on `Ico M N` and lie in
`[θ, 1 - θ]` (`0 < θ ≤ 1 / 2`). -/
theorem norm_sum_Icc_exp_two_pi_I_le {M N : ℤ}
    {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ 1 / 2) {f : ℤ → ℝ}
    (hmono : MonotoneOn (fun n : ℤ => f (n + 1) - f n) (Ico M N) ∨
      AntitoneOn (fun n : ℤ => f (n + 1) - f n) (Ico M N))
    (hdiff : ∀ n ∈ Ico M N, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤
      2 / (Real.pi * θ) := by
  refine (norm_sum_Icc_exp_two_pi_I_le_cot h0 hθ hmono hdiff).trans ?_
  have hpi := Real.pi_pos
  have htan : Real.pi * θ / 2 ≤ Real.tan (Real.pi * θ / 2) :=
    Real.le_tan (by positivity) (by nlinarith)
  rw [← Real.tan_inv_eq_cot, show 2 / (Real.pi * θ) = (Real.pi * θ / 2)⁻¹ by ring]
  exact inv_anti₀ (by positivity) htan

private theorem exists_hasDerivAt_eq_diff {M N : ℤ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (M : ℝ) N, HasDerivWithinAt f (f' t) (Icc (M : ℝ) N) t)
    {n : ℤ} (hn : n ∈ Ico M N) :
    ∃ ξ ∈ Ioo (n : ℝ) (n + 1), f (n + 1 : ℤ) - f n = f' ξ := by
  have hn' : M ≤ n ∧ n < N := hn
  have hsub : Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ⊆ Icc (M : ℝ) N :=
    Icc_subset_Icc (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)
  have hcont : ContinuousOn f (Icc (n : ℝ) (n + 1 : ℤ)) := fun t ht =>
    (hf t (hsub ht)).continuousWithinAt.mono hsub
  have hderiv : ∀ t ∈ Ioo (n : ℝ) (n + 1 : ℤ), HasDerivAt f (f' t) t := fun t ht =>
    (hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt (by exact_mod_cast hn'.1) ht.1)
        (lt_of_lt_of_le ht.2 (by exact_mod_cast hn'.2)))
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f'
    (by exact_mod_cast (by omega : n < n + 1)) hcont hderiv
  have hden : ((n + 1 : ℤ) : ℝ) - n = 1 := by push_cast; ring
  rw [hden, div_one] at hslope
  exact ⟨ξ, by simpa using hξ, hslope.symm⟩

private theorem monotoneOn_diff_of_hasDerivWithinAt {M N : ℤ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (M : ℝ) N, HasDerivWithinAt f (f' t) (Icc (M : ℝ) N) t)
    (hmono : MonotoneOn f' (Icc (M : ℝ) N)) (k : ℤ) :
    MonotoneOn (fun n : ℤ => f (n + 1 : ℤ) - f n - k) (Ico M N) := by
  intro m hm_mem n hn_mem hmn
  rcases hmn.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, h1⟩ := exists_hasDerivAt_eq_diff hf hm_mem
  obtain ⟨ξ₂, hξ₂, h2⟩ := exists_hasDerivAt_eq_diff hf hn_mem
  have hξ₁_ab : ξ₁ ∈ Icc (M : ℝ) N :=
    ⟨by cast_linarith [hm_mem.1, hξ₁.1], by cast_linarith [hm_mem.2, hξ₁.2]⟩
  have hξ₂_ab : ξ₂ ∈ Icc (M : ℝ) N :=
    ⟨by cast_linarith [hn_mem.1, hξ₂.1], by cast_linarith [hn_mem.2, hξ₂.2]⟩
  have hξ12 : ξ₁ ≤ ξ₂ := by cast_linarith [hlt, hξ₁.2, hξ₂.1]
  dsimp only
  rw [h1, h2]
  linarith [hmono hξ₁_ab hξ₂_ab hξ12]

/-- Foundational discrete exponential sum step for a differentiable phase (after [Landau1928]
and [Titchmarsh1986]; tracked for downstream consumers and registration in #17959): if
`f : ℝ → ℝ` satisfies `HasDerivWithinAt f (f' t) (Icc (M : ℝ) N) t` with monotone (or antitone)
`f'` on `[M, N]` satisfying `(k : ℝ) + θ ≤ f' t ≤ (k : ℝ) + 1 - θ` (`k : ℤ`, `0 < θ`), then
`‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤ 2 / (Real.pi * θ)`.
(When `M ≤ N`, `θ ≤ 1 / 2` follows from `hbd M`; when `N < M`, the sum is empty.) -/
theorem norm_sum_Icc_exp_two_pi_I_le_of_hasDerivWithinAt {M N : ℤ}
    (k : ℤ) {θ : ℝ} (h0 : 0 < θ) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (M : ℝ) N, HasDerivWithinAt f (f' t) (Icc (M : ℝ) N) t)
    (hmono : MonotoneOn f' (Icc (M : ℝ) N) ∨ AntitoneOn f' (Icc (M : ℝ) N))
    (hbd : ∀ t ∈ Icc (M : ℝ) N, (k : ℝ) + θ ≤ f' t ∧ f' t ≤ (k : ℝ) + 1 - θ) :
    ‖∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n)‖ ≤
      2 / (Real.pi * θ) := by
  rcases lt_or_ge N M with hNM | hMN
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hθ : θ ≤ 1 / 2 := by
    have hM := hbd M (left_mem_Icc.mpr (by exact_mod_cast hMN))
    linarith
  let g : ℤ → ℝ := fun n => f n - (k : ℝ) * n
  have hexp : ∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * g n) =
      ∑ n ∈ Finset.Icc M N, Complex.exp (2 * Real.pi * Complex.I * f n) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have hper : (2 : ℂ) * Real.pi * Complex.I * ((f n - (k : ℝ) * n : ℝ) : ℂ) =
        2 * Real.pi * Complex.I * f n + (-(k * n) : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [show g n = f n - (k : ℝ) * n from rfl, hper, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hgd : (fun n : ℤ => g (n + 1) - g n) = fun n : ℤ => f (n + 1 : ℤ) - f n - k := by
    ext n
    dsimp [g]
    push_cast
    ring
  rw [← hexp]
  refine norm_sum_Icc_exp_two_pi_I_le h0 hθ ?_ fun n hn => ?_
  · rw [hgd]
    rcases hmono with hm | ha
    · exact Or.inl (monotoneOn_diff_of_hasDerivWithinAt hf hm k)
    · have hm_neg := monotoneOn_diff_of_hasDerivWithinAt
        (fun t ht => show HasDerivWithinAt (fun x => -f x) (-f' t) (Icc (M : ℝ) N) t from
          (hf t ht).neg)
        (fun x hx y hy hxy => neg_le_neg (ha hx hy hxy)) (-k)
      refine Or.inr fun m hm_mem n hn_mem hmn => ?_
      have hstep := hm_neg hm_mem hn_mem hmn
      have hnegk : ((-k : ℤ) : ℝ) = -(k : ℝ) := Int.cast_neg k
      dsimp only at hstep
      rw [hnegk] at hstep
      linarith
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_diff hf hn
    have hξ_ab : ξ ∈ Icc (M : ℝ) N :=
      ⟨by cast_linarith [hn.1, hξ.1], by cast_linarith [hn.2, hξ.2]⟩
    have hgd_n : g (n + 1) - g n = f (n + 1 : ℤ) - f n - k := congrFun hgd n
    rw [hgd_n, hξeq]
    have := hbd ξ hξ_ab
    exact ⟨by linarith, by linarith⟩

/-! ### Non-vacuity and concrete witnesses -/

private example :
    ‖∫ t in (1 : ℝ)..10, (t : ℂ) * Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))‖ ≤ 19 ∧
    ‖∫ t in (1 : ℝ)..10, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))‖ ≤ 4 ∧
    ‖∫ t in (-5 : ℝ)..5, Complex.exp (Complex.I * ((t ^ 2 : ℝ) : ℂ))‖ ≤ 4 := by
  have hφ : ∀ t ∈ Icc (-5 : ℝ) 10,
      HasDerivWithinAt (fun x : ℝ => x ^ 2) (2 * t) (Icc (-5) 10) t :=
    fun t _ => ((hasDerivAt_pow 2 t).congr_deriv (by ring)).hasDerivWithinAt
  have hφ' : ∀ t ∈ Icc (-5 : ℝ) 10, HasDerivWithinAt (fun x : ℝ => 2 * x) 2 (Icc (-5) 10) t :=
    fun t _ => ((hasDerivAt_id t).const_mul 2 |>.congr_deriv (by ring)).hasDerivWithinAt
  have hsub1 : Icc (1 : ℝ) 10 ⊆ Icc (-5) 10 := Icc_subset_Icc (by norm_num) le_rfl
  have hsub2 : Icc (-5 : ℝ) 5 ⊆ Icc (-5) 10 := Icc_subset_Icc le_rfl (by norm_num)
  have hψ : ∀ t ∈ Icc (1 : ℝ) 10, HasDerivWithinAt (fun x : ℝ => (x : ℂ)) 1 (Icc 1 10) t :=
    fun t _ => (hasDerivAt_id t).ofReal_comp.hasDerivWithinAt
  have hsqrt2 : 4 * Real.sqrt 2 / Real.sqrt 2 = 4 := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_integral_mul_exp_I_mul_le (r := 2) (by norm_num) (by norm_num)
      (fun t ht => (hφ t (hsub1 ht)).mono hsub1) (Or.inl fun x _ y _ hxy => by linarith)
      (fun t ht => by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1])
      hψ intervalIntegrable_const).trans_eq ?_
    simp
    norm_num
  · exact (norm_integral_exp_I_mul_le_of_second_deriv (r := 2) (by norm_num) (by norm_num)
      (fun t ht => (hφ t (hsub1 ht)).mono hsub1)
      (fun t ht => (hφ' t (hsub1 ht)).mono hsub1) (fun t _ => by norm_num)).trans_eq hsqrt2
  · exact (norm_integral_exp_I_mul_le_of_second_deriv (r := 2) (by norm_num) (by norm_num)
      (fun t ht => (hφ t (hsub2 ht)).mono hsub2)
      (fun t ht => (hφ' t (hsub2 ht)).mono hsub2) (fun t _ => by norm_num)).trans_eq hsqrt2

private example :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) 4,
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℝ) ^ 2 / 10 : ℝ) : ℂ))‖ ≤
      2 / (Real.pi * (1 / 5)) := by
  have := norm_sum_Icc_exp_two_pi_I_le_of_hasDerivWithinAt (M := 1) (N := 4) 0
    (θ := 1 / 5) (by norm_num)
    (f := fun x : ℝ => x ^ 2 / 10) (f' := fun x : ℝ => x / 5)
    (fun t _ => (((hasDerivAt_pow 2 t).div_const 10).congr_deriv (by ring)).hasDerivWithinAt)
    (Or.inl fun x _ y _ hxy => by linarith)
    (fun t ht => ⟨by norm_num at ht ⊢; linarith [ht.1], by norm_num at ht ⊢; linarith [ht.2]⟩)
  simpa only [Int.cast_ofNat] using this

end Cslib.ForMathlib.Analysis.OscillatoryIntegral
