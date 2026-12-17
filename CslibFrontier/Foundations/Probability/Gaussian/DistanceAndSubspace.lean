/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Standard
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Gaussian total variation bounds and subspace anti-concentration

Three analytic prerequisites for worst-case to average-case lattice reductions:

1. **Variance / width-perturbation TV distance** ([Regev2009], Claim 2.2, p. 14): one-dimensional
   Gaussians with common mean `μ : ℝ` and variances `v₁ ≤ v₂` (`v₂ ≠ 0`) satisfy the density-ratio
   bound `tvDist (gaussianReal μ v₁) (gaussianReal μ v₂) ≤ 2 * (1 - √(v₁ / v₂))`. Under Regev's
   width parameterization `v = α² / (2π)`, this yields `2 * (1 - α / β)` for all `0 < α ≤ β`
   (uniformly `< 2`, sharper than Claim 2.2's `9 * (β / α - 1)` under `0 < α < β ≤ 2 * α` without
   a ratio cap, though not asymptotically sharp), and pushes forward onto `UnitAddCircle`.
2. **Shifted Gaussian TV distance**: translating a nondegenerate one-dimensional Gaussian
   between arbitrary means `μ₁, μ₂ : ℝ` at variance `v ≠ 0` moves it by at most
   `|μ₁ - μ₂| * √(2 / (π * v))` in full-`L¹` `tvDist`, and translating the normalized
   multivariate continuous Gaussian of width `s > 0` by `v : E` moves it by at most `2 * ‖v‖ / s`
   (half-`L¹` statistical distance `‖v‖ / s`).
3. **Proper-subspace anti-concentration and spanning probability** ([Regev2009], Lemma 3.15 &
   Corollary 3.16, p. 28): for any full-rank discrete lattice `L`, proper subspace `H ≠ ⊤`,
   `r > 0`, and `ε > 0`, a sample from `D_{L, r}` lies in `H` with probability at most
   `(1 + ε) * η_ε(L) / r` (via Poisson summation on a rank-1 stretch orthogonal to `H`). At
   Regev's Lemma 3.15 threshold `√2 * η_ε(L) ≤ r` with `0 < ε ≤ 1 / 10`, this gives
   `≤ (1 + ε) / √2 < 4 / 5 < 9 / 10`, strictly implying `Pr[x ∉ H] ≥ 1 / 10`. Drawing
   `m * finrank ℝ E` independent samples via `Cslib.Probability.PMF.iid` fails to span `E` with
   probability at most `(finrank ℝ E : ℝ) * ((1 + ε) * η_ε(L) / r) ^ m`.

## Main results

* `ProbabilityTheory.tvDist_gaussianReal_le_of_le`: density-ratio variance bound
  `2 * (1 - √(v₁ / v₂))` on `ℝ`.
* `ProbabilityTheory.tvDist_map_mod_one_gaussianReal_le_of_le`: mod-one width-perturbation bound
  `2 * (1 - α / β)` on `UnitAddCircle` ([Regev2009], Claim 2.2, p. 14).
* `ProbabilityTheory.tvDist_gaussianReal_shift_le`: 1-D shift bound `|μ₁ - μ₂| * √(2 / (π * v))`.
* `ProbabilityTheory.tvDist_gaussianWeight_shift_le`: multivariate shift bound `2 * ‖v‖ / s`.
* `ZLattice.discreteGaussian_mem_properSubspace_le`: proper-subspace anti-concentration
  `≤ (1 + ε) * η_ε(L) / r` ([Regev2009], Lemma 3.15, p. 28).
* `ZLattice.discreteGaussian_pi_not_span_le`: spanning failure bound for `m * finrank ℝ E` i.i.d.
  draws ([Regev2009], Corollary 3.16, p. 28).

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  May 2, 2009 author version: full-`L¹` statistical distance convention `∆ ∈ [0, 2]` (p. 13,
  matching Mathlib's `MeasureTheory.tvDist`), Claim 2.2 (p. 14: `∆(Ψ_α, Ψ_β) ≤ 9(β / α - 1)` for
  `0 < α < β ≤ 2α`), Lemma 3.15 (p. 28: `Pr_{x ∼ D_{L, r}}[x ∉ H] ≥ 1 / 10` for
  `r ≥ √2 * η_ε(L)` with `ε ≤ 1 / 10`), and Corollary 3.16 (p. 28: spanning probability of
  independent samples from `D_{L, r}` at the same threshold).
* In Lean, `tvDist_gaussianReal_le_of_le` and `tvDist_map_mod_one_gaussianReal_le_of_le` prove the
  density-ratio bound `2 * (1 - √(v₁ / v₂))` / `2 * (1 - α / β)` without a `β ≤ 2 * α` ratio cap
  (sharper than `9 * (β / α - 1)`, though not asymptotically sharp, as the exact small-perturbation
  leading term is `(4 / √(2πe)) * (β / α - 1)`). `discreteGaussian_mem_properSubspace_le` and
  `discreteGaussian_pi_not_span_le` prove the continuous-ratio bounds `(1 + ε) * η_ε(L) / r` and
  `(finrank ℝ E : ℝ) * ((1 + ε) * η_ε(L) / r) ^ m` for all `r > 0` and `ε > 0`, which strictly
  imply Lemma 3.15 and Corollary 3.16 across Regev's `r ≥ √2 * η_ε(L)`, `0 < ε ≤ 1 / 10` regime.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Private measure-theoretic total variation and width helpers -/

section Helpers

private theorem tvDist_le_two_mul_one_sub_of_smul_le {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : ENNReal.ofReal c • μ ≤ ν) :
    tvDist μ ν ≤ 2 * (1 - c) := by
  let ξ := ENNReal.ofReal c • μ
  have hξμ : ξ ≤ μ := Measure.le_iff'.mpr fun s => by
    simp only [ξ, smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr hc1)
  have _ : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξμ
  have hξuniv : ξ.real Set.univ = c := by
    simp only [ξ, Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ENNReal.toReal_ofReal hc0]
  calc
    tvDist μ ν ≤ tvDist μ ξ + tvDist ξ ν := tvDist_triangle μ ξ ν
    _ = (μ.real Set.univ - ξ.real Set.univ) + (ν.real Set.univ - ξ.real Set.univ) := by
      rw [tvDist_of_ge hξμ, tvDist_of_le h]
    _ = 2 * (1 - c) := by
      rw [probReal_univ (μ := μ), probReal_univ (μ := ν), hξuniv]
      ring

private theorem isHahnDecomposition_withDensity_of_le {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} {f g : X → ℝ≥0∞} {s : Set X} (hs : MeasurableSet s)
    (hf : ∀ x ∈ s, f x ≤ g x) (hg : ∀ x ∈ sᶜ, g x ≤ f x) :
    IsHahnDecomposition (ρ.withDensity f) (ρ.withDensity g) s := by
  refine ⟨hs, Measure.le_iff.mpr fun u hu => ?_, Measure.le_iff.mpr fun u hu => ?_⟩
  · rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
      withDensity_apply _ (hu.inter hs), withDensity_apply _ (hu.inter hs)]
    exact setLIntegral_mono' (hu.inter hs) fun x hx => hf x hx.2
  · rw [Measure.restrict_apply hu, Measure.restrict_apply hu,
      withDensity_apply _ (hu.inter hs.compl), withDensity_apply _ (hu.inter hs.compl)]
    exact setLIntegral_mono' (hu.inter hs.compl) fun x hx => hg x hx.2

private theorem tvDist_eq_two_mul_sub_of_isHahnDecomposition {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set X}
    (h : IsHahnDecomposition μ ν s) :
    tvDist μ ν = 2 * (ν.real s - μ.real s) := by
  rw [h.tvDist_eq, probReal_compl_eq_one_sub h.measurableSet,
    probReal_compl_eq_one_sub h.measurableSet]
  ring

private theorem toNNReal_sq_div_two_pi_ne_zero {w : ℝ} (hw : 0 < w) :
    (w ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 :=
  ne_of_gt (Real.toNNReal_pos.mpr (by positivity))

end Helpers

/-! ### 1. 1-D Gaussian TV distance for different variances / widths ([Regev2009], Claim 2.2) -/

namespace ProbabilityTheory

/-- Density-ratio bound for one-dimensional Gaussians with common mean `μ : ℝ` and variances
`v₁ ≤ v₂` (`v₂ ≠ 0`): `tvDist (gaussianReal μ v₁) (gaussianReal μ v₂) ≤ 2 * (1 - √(v₁ / v₂))`.
Under Regev's width parameterization `v = α² / (2π)`, this yields `2 * (1 - α / β)`, which is
sharper than [Regev2009], Claim 2.2 (p. 14: `9 * (β / α - 1)` for `0 < α < β ≤ 2 * α`) without
a ratio cap, though not asymptotically sharp. -/
theorem tvDist_gaussianReal_le_of_le (μ : ℝ) {v₁ v₂ : ℝ≥0} (hv₂ : v₂ ≠ 0) (hv : v₁ ≤ v₂) :
    tvDist (gaussianReal μ v₁) (gaussianReal μ v₂) ≤
      2 * (1 - Real.sqrt ((v₁ : ℝ) / v₂)) := by
  have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  rcases eq_or_ne v₁ 0 with rfl | hv₁
  · simpa using tvDist_le_two_mul_one_sub_of_smul_le (μ := gaussianReal μ 0)
      (ν := gaussianReal μ v₂) (c := 0) le_rfl zero_le_one
      (Measure.le_iff'.mpr fun _ => by simp)
  have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv_le : (v₁ : ℝ) ≤ v₂ := NNReal.coe_le_coe.mpr hv
  have hc1 : Real.sqrt ((v₁ : ℝ) / v₂) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_le_one hv₂_pos).mpr hv_le)
  refine tvDist_le_two_mul_one_sub_of_smul_le (Real.sqrt_nonneg _) hc1
    (Measure.le_iff'.mpr fun s => ?_)
  rw [smul_apply, smul_eq_mul, gaussianReal_apply μ hv₁, gaussianReal_apply μ hv₂,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [gaussianPDFReal_def]
  have hpre : Real.sqrt ((v₁ : ℝ) / v₂) * (Real.sqrt (2 * Real.pi * v₁))⁻¹ =
      (Real.sqrt (2 * Real.pi * v₂))⁻¹ := by
    rw [Real.sqrt_div hv₁_pos.le, Real.sqrt_mul Real.two_pi_pos.le,
      Real.sqrt_mul Real.two_pi_pos.le, mul_inv]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have h1 : Real.sqrt (v₁ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv₁_pos).ne'
    have h2 : Real.sqrt (v₂ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv₂_pos).ne'
    field_simp
  rw [← mul_assoc, hpre]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- Mod-one width-perturbation bound on `UnitAddCircle` via data processing ([Regev2009],
Claim 2.2, p. 14): for all `0 < α ≤ β`, `tvDist (Ψ_α) (Ψ_β) ≤ 2 * (1 - α / β)`, which is sharper
than Regev's `9 * (β / α - 1)` under `0 < α < β ≤ 2 * α` and requires no ratio cap. -/
theorem tvDist_map_mod_one_gaussianReal_le_of_le {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    tvDist
      ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun x : ℝ ↦ (x : UnitAddCircle)))
      ((gaussianReal 0 ((β ^ 2 / (2 * Real.pi)).toNNReal)).map
        (fun x : ℝ ↦ (x : UnitAddCircle))) ≤ 2 * (1 - α / β) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hv_le : (α ^ 2 / (2 * Real.pi)).toNNReal ≤ (β ^ 2 / (2 * Real.pi)).toNNReal :=
    Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (pow_le_pow_left₀ hα.le hαβ 2)
      Real.two_pi_pos.le)
  have hratio : Real.sqrt ((((α ^ 2 / (2 * Real.pi)).toNNReal : ℝ)) /
      (((β ^ 2 / (2 * Real.pi)).toNNReal : ℝ))) = α / β := by
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      div_div_div_cancel_right₀ Real.two_pi_pos.ne', ← div_pow,
      Real.sqrt_sq (div_nonneg hα.le hβ.le)]
  exact ((Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (by fun_prop)).trans
    (tvDist_gaussianReal_le_of_le 0 (toNNReal_sq_div_two_pi_ne_zero hβ) hv_le)).trans_eq
    (by rw [hratio])

/-! ### 2. Shifted Gaussian TV distance (1-D and multivariate) -/

/-- Translating a nondegenerate one-dimensional Gaussian between means `μ₁, μ₂ : ℝ` at variance
`v ≠ 0` moves it by at most `|μ₁ - μ₂| * √(2 / (π * v))` in full-`L¹` total variation distance. -/
theorem tvDist_gaussianReal_shift_le (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤
      |μ₁ - μ₂| * Real.sqrt (2 / (Real.pi * v)) := by
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · rw [tvDist_comm, abs_sub_comm]
    exact this μ₂ μ₁ (le_of_not_ge hle)
  set μ : ℝ := μ₂ - μ₁
  have hμ : 0 ≤ μ := sub_nonneg.mpr hle
  have hhv : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hmap : tvDist (gaussianReal μ₁ v) (gaussianReal μ₂ v) ≤
      tvDist (gaussianReal 0 v) (gaussianReal μ v) := by
    have h := Cslib.ForMathlib.MeasureTheory.tvDist_map_le
      (gaussianReal 0 v) (gaussianReal μ v) (measurable_add_const μ₁)
    simpa only [gaussianReal_map_add_const, zero_add, sub_add_cancel, μ] using h
  have hpdf (a b x : ℝ) (h : (x - b) ^ 2 ≤ (x - a) ^ 2) :
      gaussianPDF a v x ≤ gaussianPDF b v x := by
    refine ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hahn : IsHahnDecomposition (gaussianReal μ v) (gaussianReal 0 v) (Set.Iic (μ / 2)) := by
    rw [gaussianReal_of_var_ne_zero μ hv, gaussianReal_of_var_ne_zero 0 hv]
    refine isHahnDecomposition_withDensity_of_le measurableSet_Iic
      (fun x hx => hpdf μ 0 x (by nlinarith [Set.mem_Iic.mp hx]))
      (fun x hx => hpdf 0 μ x (by nlinarith [not_le.mp hx]))
  have hshift : (gaussianReal μ v).real (Set.Iic (μ / 2)) =
      (gaussianReal 0 v).real (Set.Iic (-μ / 2)) := by
    rw [show gaussianReal μ v = (gaussianReal 0 v).map (· + μ) by
          rw [gaussianReal_map_add_const, zero_add],
      map_measureReal_apply (measurable_add_const μ) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hanti := gaussianReal_real_Iic_add_le 0 (-μ / 2) hv hμ
  rw [show -μ / 2 + μ = μ / 2 by ring] at hanti
  have hconst : 2 * (μ / Real.sqrt (2 * Real.pi * v)) =
      |μ₁ - μ₂| * Real.sqrt (2 / (Real.pi * v)) := by
    rw [abs_sub_comm, abs_of_nonneg hμ,
      show 2 * (μ / Real.sqrt (2 * Real.pi * v)) = μ * (2 / Real.sqrt (2 * Real.pi * v)) by ring]
    congr 1
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  rw [tvDist_comm (gaussianReal 0 v), tvDist_eq_two_mul_sub_of_isHahnDecomposition hahn,
    hshift] at hmap
  linarith

/-- Translating the normalized multivariate continuous Gaussian of width `s > 0` by `v : E` moves
it by at most `2 * ‖v‖ / s` in full-`L¹` total variation distance (half-`L¹` distance `‖v‖ / s`). -/
theorem tvDist_gaussianWeight_shift_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (s : ℝ) (hs : 0 < s) (v : E) :
    tvDist
      (volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)))
      ((volume.withDensity (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))).map
        (· + v)) ≤
      2 * ‖v‖ / s := by
  by_cases hv : v = 0
  · subst v
    simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let ν₀ := volume.withDensity
    (fun x : E ↦ ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E))
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_gaussianWeight s hs
  let H : Set E := {x : E | ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  have hgw (a b : E) (h : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2) :
      ENNReal.ofReal (gaussianWeight s a / s ^ finrank ℝ E) ≤
        ENNReal.ofReal (gaussianWeight s b / s ^ finrank ℝ E) := by
    refine ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_pos hs _).le)
    simp only [neg_mul, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h Real.pi_pos.le) (by positivity)
  have hahn : IsHahnDecomposition (ν₀.map (· + v)) ν₀ H := by
    change IsHahnDecomposition (Measure.map (fun x : E ↦ x + v) ν₀) ν₀ H
    rw [map_add_gaussianWeight_withDensity s v]
    refine isHahnDecomposition_withDensity_of_le hH
      (fun x hx => hgw (x - v) x (by
        linarith [norm_sub_sq_real x v, real_inner_comm v x, show ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2 from hx]))
      (fun x hx => hgw x (x - v) (by
        linarith [norm_sub_sq_real x v, real_inner_comm v x,
          not_le.mp (show ¬ ⟪v, x⟫ ≤ ‖v‖ ^ 2 / 2 from hx)]))
  set V : ℝ≥0 := ((s * ‖v‖) ^ 2 / (2 * Real.pi)).toNNReal
  have hproj : ν₀.map (fun x : E ↦ ⟪v, x⟫) = gaussianReal 0 V :=
    gaussianWeight_withDensity_map_inner s hs v
  have hproj_shift : (ν₀.map (· + v)).map (fun x : E ↦ ⟪v, x⟫) = gaussianReal (‖v‖ ^ 2) V := by
    rw [Measure.map_map (by fun_prop) (measurable_add_const v)]
    have hcomp : (fun x : E ↦ ⟪v, x⟫) ∘ (· + v) = (· + ‖v‖ ^ 2) ∘ (fun x : E ↦ ⟪v, x⟫) := by
      ext x
      simp [inner_add_right]
    rw [hcomp, ← Measure.map_map (measurable_add_const _) (by fun_prop), hproj,
      gaussianReal_map_add_const, zero_add]
  have hμ0 : ν₀.real H = (gaussianReal 0 V).real (Set.Iic (‖v‖ ^ 2 / 2)) := by
    rw [← hproj, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hμ1 : (ν₀.map (· + v)).real H = (gaussianReal (‖v‖ ^ 2) V).real (Set.Iic (‖v‖ ^ 2 / 2)) := by
    rw [← hproj_shift, map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  have h1d := (abs_le.mp (Cslib.ForMathlib.MeasureTheory.abs_measureReal_sub_le_tvDist_div_two
    (gaussianReal 0 V) (gaussianReal (‖v‖ ^ 2) V) (Set.Iic (‖v‖ ^ 2 / 2)))).2
  have hshift := tvDist_gaussianReal_shift_le 0 (‖v‖ ^ 2)
    (toNNReal_sq_div_two_pi_ne_zero (mul_pos hs hn))
  have hval : |0 - ‖v‖ ^ 2| * Real.sqrt (2 / (Real.pi * (V : ℝ))) = 2 * ‖v‖ / s := by
    rw [zero_sub, abs_neg, abs_of_nonneg (sq_nonneg ‖v‖),
      Real.coe_toNNReal _ (by positivity),
      show 2 / (Real.pi * ((s * ‖v‖) ^ 2 / (2 * Real.pi))) = (2 / (s * ‖v‖)) ^ 2 by field_simp,
      Real.sqrt_sq (by positivity)]
    field_simp
  change tvDist ν₀ (ν₀.map (· + v)) ≤ 2 * ‖v‖ / s
  rw [tvDist_comm, tvDist_eq_two_mul_sub_of_isHahnDecomposition hahn, hμ0, hμ1]
  linarith

end ProbabilityTheory

/-! ### 3. Subspace anti-concentration & spanning ([Regev2009], Lemma 3.15 & Cor. 3.16) -/

namespace ZLattice

open ProbabilityTheory

/-- **Proper-subspace anti-concentration** ([Regev2009], Lemma 3.15, p. 28): for any full-rank
discrete lattice `L`, proper subspace `H ≠ ⊤`, `r > 0`, and `ε > 0`, a sample from `D_{L, r}`
lies in `H` with probability at most `(1 + ε) * η_ε(L) / r`. In Regev's Lemma 3.15 regime
`√2 * η_ε(L) ≤ r` and `0 < ε ≤ 1 / 10`, this gives `≤ (1 + ε) / √2 < 4 / 5 < 9 / 10`,
strictly implying `Pr[x ∉ H] ≥ 1 / 10`. -/
theorem discreteGaussian_mem_properSubspace_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε)
    (H : Submodule ℝ E) (hH : H ≠ ⊤) :
    ((discreteGaussian L r hr 0).toOuterMeasure {v : L | (v : E) ∈ H}).toReal ≤
      (1 + ε) * smoothingParameter L ε / r := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp hH)
  have _ : Nontrivial E := ⟨⟨w, 0, hw_ne⟩⟩
  let z : E := ‖w‖⁻¹ • w
  set η : ℝ := smoothingParameter L ε
  have hη : 0 < η := smoothingParameter_pos L hε
  set a : ℝ := r / η
  have ha : 0 < a := div_pos hr hη
  rcases lt_or_ge a 1 with ha1 | ha1
  · exact le_trans (ENNReal.toReal_le_of_le_ofReal zero_le_one <| by
      simpa only [ENNReal.ofReal_one] using Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
      ((one_le_div hr).mpr (by nlinarith [(div_lt_one hη).mp ha1]))
  obtain ⟨u, b, hzu, hb⟩ := Orthonormal.exists_orthonormalBasis_extension (𝕜 := ℝ) (v := {z})
    ⟨fun ⟨_, (hx : _ = z)⟩ => hx.symm ▸ norm_smul_inv_norm (𝕜 := ℝ) hw_ne,
      fun ⟨_, (hx : _ = z)⟩ ⟨_, (hy : _ = z)⟩ h => absurd (Subtype.ext (hx.trans hy.symm)) h⟩
  let i₀ : u := ⟨z, hzu rfl⟩
  let d : u → ℝ := fun j => if j = i₀ then a else 1
  have hd (j : u) : d j ≠ 0 := by by_cases h : j = i₀ <;> simp [d, h, ha.ne']
  let e := LinearEquiv.piCongrRight fun j : u => LinearEquiv.smulOfNeZero ℝ ℝ (d j) (hd j)
  let T := (b.toBasis.equivFun.trans (e.trans b.toBasis.equivFun.symm)).toContinuousLinearEquiv
  have hT_repr (x : E) (j : u) : b.repr (T x) j = d j * b.repr x j := by
    rw [← b.coe_toBasis_repr_apply, ← b.coe_toBasis_repr_apply]
    exact congrFun (b.toBasis.equivFun.apply_symm_apply (e (b.toBasis.equivFun x))) j
  have hdet : LinearMap.det T.toLinearMap = a := by
    rw [← LinearMap.det_toMatrix b.toBasis,
      show LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.diagonal d by
        ext i j
        simp [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, hT_repr, b.repr_self,
          PiLp.single_apply, Matrix.diagonal_apply]]
    simp [Matrix.det_diagonal, d]
  let L' : Submodule ℤ E := ZLattice.comap ℝ L T.symm.toLinearMap
  have hcov : covolume L' = r / η * covolume L := by
    let bL := Free.chooseBasis ℤ L
    rw [covolume_eq_measure_fundamentalDomain L volume (isAddFundamentalDomain bL volume),
      covolume_eq_measure_fundamentalDomain L' volume
        (isAddFundamentalDomain (bL.ofZLatticeComap ℝ L T.symm.toLinearEquiv) volume),
      Module.Basis.ofZLatticeBasis_comap, ← ZSpan.map_fundamentalDomain]
    simp only [Measure.real, T.symm_symm, T.coe_toLinearEquiv,
      Measure.addHaar_image_continuousLinearEquiv, hdet, abs_of_pos ha, a]
    ennreal_to_real
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let D' := LinearMap.BilinForm.dualSubmodule (innerₗ E) L'
  have _ : DiscreteTopology D := discreteTopology_dualSubmodule L
  have _ : DiscreteTopology D' := discreteTopology_dualSubmodule L'
  have hdual_le : gaussianMass D' (1 / r) 0 ≤ 1 + ε := by
    have hadj (x y : E) : ⟪T x, y⟫ = ⟪x, T y⟫ := by
      rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, PiLp.inner_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ => by
        simp only [hT_repr, RCLike.inner_apply, conj_trivial, mul_left_comm, mul_assoc]
    have hnorm (y : E) : ‖T y‖ ^ 2 * η ^ 2 ≤ ‖y‖ ^ 2 * r ^ 2 := by
      rw [← b.repr.norm_map (T y), ← b.repr.norm_map y, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hT_repr, mul_pow, mul_comm (d j ^ 2), mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases h : j = i₀ <;>
        simp only [d, h, ↓reduceIte, a, one_mul, div_mul_cancel₀ r hη.ne', le_rfl]
      nlinarith [(one_le_div hη).mp ha1]
    refine (Summable.tsum_le_tsum_of_inj
      (fun y : D' => (⟨T (y : E), fun u hu => by
        simpa only [innerₗ_apply_apply, hadj] using
          y.property (T u) (show T.symm (T u) ∈ L by rwa [T.symm_apply_apply])⟩ : D))
      (fun _ _ h => Subtype.ext (T.injective (congrArg Subtype.val h)))
      (fun _ _ => (gaussianWeight_pos _ _).le) (fun y => Real.exp_le_exp.mpr <| by
        simp only [sub_zero, one_div, inv_pow, div_inv_eq_mul, neg_mul]
        nlinarith [Real.pi_pos, hnorm (y : E)])
      (summable_gaussianWeight D' (1 / r) (one_div_pos.mpr hr) 0)
      (summable_gaussianWeight D (1 / η) (one_div_pos.mpr hη) 0)).trans_eq
      (eq_add_of_sub_eq' (gaussianMass_dual_smoothingParameter L hε))
  have hpos := gaussianMass_pos L r hr 0
  refine le_trans (ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (gaussianMass_pos L' r hr 0).le hpos.le) ?_) ((div_le_iff₀ hpos).mpr ?_)
  · rw [ENNReal.ofReal_div_of_pos hpos, PMF.toOuterMeasure_apply, ← tsum_subtype _,
      gaussianMass, ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos _ _).le)
        (summable_gaussianWeight L' r hr 0)]
    simp_rw [discreteGaussian_apply, sub_zero, div_eq_mul_inv, ENNReal.tsum_mul_right]
    gcongr
    simpa only [sub_zero] using tsum_comp_le_tsum_of_injective
      (f := fun v : ↥{v : L | (v : E) ∈ H} => (⟨(v.val : E), by
        have h : T (v.val : E) = (v.val : E) := b.repr.injective <| by
          ext j
          by_cases hj : j = i₀ <;> simp [hT_repr, d, hj, b.repr_apply_apply, hb, i₀, z,
            inner_smul_left, Submodule.inner_left_of_mem_orthogonal v.property hw_mem]
        exact show T.symm _ ∈ L from (T.symm_apply_eq.mpr h.symm).symm ▸ v.val.property⟩ : L'))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : L' => (x : E)) h)))
      (fun u : L' => ENNReal.ofReal (gaussianWeight r ((u : E) - 0)))
  · rw [gaussianMass_zero_poisson_eq L' r hr, hcov, gaussianMass_zero_poisson_eq L r hr]
    have hscale : r ^ finrank ℝ E / (r / η * covolume L) * (1 + ε) =
        (1 + ε) * η / r * (r ^ finrank ℝ E / covolume L) := by
      field_simp [(covolume_pos L volume).ne']
    exact (mul_le_mul_of_nonneg_left hdual_le (by positivity [covolume_pos L volume])).trans <|
      hscale.trans_le <| mul_le_mul_of_nonneg_left (le_mul_of_one_le_right
        (by positivity [covolume_pos L volume])
        (by linarith [gaussianMass_zero_sub_one_nonneg D (1 / r) (one_div_pos.mpr hr)]))
        (by positivity)

private theorem iid_add_eq_bind_right {α : Type*} (μ : PMF α) (a b : ℕ) :
    Cslib.Probability.PMF.iid μ (a + b) =
      (Cslib.Probability.PMF.iid μ b).bind fun ys =>
        (Cslib.Probability.PMF.iid μ a).map (fun zs => Fin.append zs ys) := by
  classical
  ext xs
  let e := (Equiv.prodComm (Fin b → α) (Fin a → α)).trans (Fin.appendEquiv a b)
  rw [PMF.bind_apply]
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [← tsum_prod' (f := fun p : (Fin b → α) × (Fin a → α) =>
    if xs = Fin.append p.2 p.1 then
      Cslib.Probability.PMF.iid μ b p.1 * Cslib.Probability.PMF.iid μ a p.2 else 0)]
  have hiff (p : (Fin b → α) × (Fin a → α)) : (xs = Fin.append p.2 p.1) ↔ p = e.symm xs := by
    rw [e.eq_symm_apply, eq_comm (a := e p)]
    rfl
  simp_rw [hiff, tsum_ite_eq]
  conv_lhs => rw [← e.apply_symm_apply xs]
  simp [e, Fin.appendEquiv_apply, Cslib.Probability.PMF.iid_apply, Fin.prod_univ_add, mul_comm]

private theorem iid_sup_span_ne_top_le {α E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (μ : PMF α) (f : α → E) (c : ℝ≥0∞)
    (hsub : ∀ H : Submodule ℝ E, H ≠ ⊤ → μ.toOuterMeasure {a | f a ∈ H} ≤ c) (m : ℕ) :
    ∀ d : ℕ, ∀ V : Submodule ℝ E, finrank ℝ E - finrank ℝ V ≤ d →
      (Cslib.Probability.PMF.iid μ (m * d)).toOuterMeasure
        {xs : Fin (m * d) → α | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} ≤
        (d : ℝ≥0∞) * c ^ m := by
  intro d
  induction d with
  | zero =>
    intro V hd
    simp [Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le V) (by omega))]
  | succ d ih =>
    intro V hd
    by_cases hV : V = ⊤
    · simp [hV]
    rw [Nat.mul_succ, iid_add_eq_bind_right, PMF.toOuterMeasure_bind_apply]
    let B : Set (Fin m → α) := {ys | ∀ i, ys i ∈ {a | f a ∈ V}}
    have hpoint (ys : Fin m → α) :
        Cslib.Probability.PMF.iid μ m ys *
          ((Cslib.Probability.PMF.iid μ (m * d)).map (fun zs => Fin.append zs ys)).toOuterMeasure
            {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} ≤
        B.indicator (Cslib.Probability.PMF.iid μ m) ys +
          Cslib.Probability.PMF.iid μ m ys * ((d : ℝ≥0∞) * c ^ m) := by
      by_cases hys : ys ∈ B
      · rw [Set.indicator_of_mem hys]
        exact (mul_le_of_le_one_right zero_le
          (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)).trans le_self_add
      · rw [Set.indicator_of_notMem hys, zero_add, PMF.toOuterMeasure_map_apply]
        obtain ⟨i₀, hi₀⟩ : ∃ i, f (ys i) ∉ V := by
          simpa only [B, Set.mem_ofPred_eq, not_forall] using hys
        let V' : Submodule ℝ E := V ⊔ Submodule.span ℝ (Set.range (f ∘ ys))
        have hfin : finrank ℝ V < finrank ℝ V' :=
          Submodule.finrank_lt_finrank_of_lt <| lt_of_le_of_ne le_sup_left fun hEq =>
            hi₀ (hEq ▸ Submodule.mem_sup_right (Submodule.subset_span ⟨i₀, rfl⟩))
        have hpre : (fun zs : Fin (m * d) → α => Fin.append zs ys) ⁻¹'
              {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤} =
            {zs : Fin (m * d) → α | V' ⊔ Submodule.span ℝ (Set.range (f ∘ zs)) ≠ ⊤} := by
          ext zs
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, not_iff_not]
          have hrange : Set.range (f ∘ Fin.append zs ys) =
              Set.range (f ∘ ys) ∪ Set.range (f ∘ zs) := by
            ext x
            simp only [Set.mem_range, Set.mem_union, Function.comp_apply]
            refine ⟨fun ⟨k, hk⟩ => ?_, fun h => h.elim
              (fun ⟨j, hj⟩ => ⟨Fin.natAdd _ j, by simpa using hj⟩)
              (fun ⟨i, hi⟩ => ⟨Fin.castAdd _ i, by simpa using hi⟩)⟩
            exact Fin.addCases (motive := fun k => f (Fin.append zs ys k) = x → _)
              (fun i hi => .inr ⟨i, by simpa using hi⟩)
              (fun j hj => .inl ⟨j, by simpa using hj⟩) k hk
          rw [hrange, Submodule.span_union, ← sup_assoc]
        rw [hpre]
        exact mul_le_mul_of_nonneg_left (ih V' (by omega)) zero_le
    calc
      ∑' ys, Cslib.Probability.PMF.iid μ m ys *
          ((Cslib.Probability.PMF.iid μ (m * d)).map (fun zs => Fin.append zs ys)).toOuterMeasure
            {xs | V ⊔ Submodule.span ℝ (Set.range (f ∘ xs)) ≠ ⊤}
        ≤ ∑' ys, (B.indicator (Cslib.Probability.PMF.iid μ m) ys +
            Cslib.Probability.PMF.iid μ m ys * ((d : ℝ≥0∞) * c ^ m)) := tsum_le_tsum hpoint
      _ = (μ.toOuterMeasure {a | f a ∈ V}) ^ m + (d : ℝ≥0∞) * c ^ m := by
          rw [tsum_add, ← PMF.toOuterMeasure_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            Cslib.Probability.PMF.toOuterMeasure_iid_forall]
      _ ≤ c ^ m + (d : ℝ≥0∞) * c ^ m :=
          add_le_add (pow_le_pow_left (hsub V hV) m) le_rfl
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * c ^ m := by
          push_cast
          ring

/-- **Spanning probability of independent discrete Gaussian samples** ([Regev2009],
Corollary 3.16, p. 28): drawing `m * finrank ℝ E` independent samples from `D_{L, r}` (via
`Cslib.Probability.PMF.iid`, the arbitrary-type independent product PMF; see
`Cslib.Probability.PMF.piFin_const`), the probability that their `ℝ`-span fails to be `⊤` is at
most `(finrank ℝ E : ℝ) * ((1 + ε) * η_ε(L) / r) ^ m`. In Regev's Corollary 3.16 regime
`√2 * η_ε(L) ≤ r` and `0 < ε ≤ 1 / 10`, each base factor is at most
`(1 + ε) / √2 < 4 / 5 < 9 / 10`. -/
theorem discreteGaussian_pi_not_span_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    ((Cslib.Probability.PMF.iid (discreteGaussian L r hr 0) (m * finrank ℝ E)).toOuterMeasure
      {xs : Fin (m * finrank ℝ E) → L |
        Submodule.span ℝ (Set.range (fun i => (xs i : E))) ≠ ⊤}).toReal ≤
      (finrank ℝ E : ℝ) * ((1 + ε) * smoothingParameter L ε / r) ^ m := by
  have hsub : ∀ H : Submodule ℝ E, H ≠ ⊤ →
      (discreteGaussian L r hr 0).toOuterMeasure {v : L | (v : E) ∈ H} ≤
        ENNReal.ofReal ((1 + ε) * smoothingParameter L ε / r) := fun H hH => by
    have hle := discreteGaussian_mem_properSubspace_le L r hr ε hε H hH
    rw [← ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hbound := iid_sup_span_ne_top_le (discreteGaussian L r hr 0) (fun v : L => (v : E))
    (ENNReal.ofReal ((1 + ε) * smoothingParameter L ε / r)) hsub m (finrank ℝ E) ⊥ (by simp)
  have hevent : {xs : Fin (m * finrank ℝ E) → L |
      (⊥ : Submodule ℝ E) ⊔ Submodule.span ℝ (Set.range ((fun v : L => (v : E)) ∘ xs)) ≠ ⊤} =
      {xs : Fin (m * finrank ℝ E) → L |
        Submodule.span ℝ (Set.range (fun i => (xs i : E))) ≠ ⊤} := by
    ext xs
    simp [Function.comp_def]
  have hnn : 0 ≤ (1 + ε) * smoothingParameter L ε / r :=
    div_nonneg (mul_nonneg (by linarith) (smoothingParameter_nonneg L ε)) hr.le
  rw [hevent] at hbound
  ennreal_to_real at hbound
  exact hbound

end ZLattice
