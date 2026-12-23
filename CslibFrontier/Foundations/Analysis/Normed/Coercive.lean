/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Normed/Module/FiniteDimension.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Positive definite bilinear forms are coercive in finite dimension

On a finite-dimensional real normed space, a continuous bilinear form `B` with `0 < B v v` for
every `v ≠ 0` is coercive (`isCoercive_of_forall_pos`): some `C > 0` has `C ‖u‖ ‖u‖ ≤ B u u` for
every `u`. The constant is the minimum of `v ↦ B v v` on the unit sphere, which is compact. No
inner product is used, and the norm is arbitrary.

The scaling argument behind it holds for every continuous function that is homogeneous of degree
two: such a function is at most a multiple of `‖u‖ ^ 2`, and at least a positive multiple if it is
positive off `0`.

This is coercivity of a bilinear form in the sense of Mathlib's `IsCoercive` (as in the Lax-Milgram
theorem), not the coercivity of an objective with compact sublevel sets used in
`CslibFrontier/Foundations/Analysis/CoerciveMinimum.lean`.

## Main results

* `isCoercive_of_forall_pos`: a positive definite continuous bilinear form on a
  finite-dimensional real normed space is `IsCoercive`.
* `Cslib.ForMathlib.exists_pos_forall_mul_sq_norm_le`,
  `Cslib.ForMathlib.exists_pos_forall_le_mul_sq_norm`: the lower and the upper bound for a
  continuous function that is homogeneous of degree two.
-/

public section

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cslib.ForMathlib

/-- A bound on the unit sphere scales to the whole space, for a function that is homogeneous of
degree two. -/
private theorem le_mul_sq_norm_of_forall_sphere {f : E → ℝ}
    (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 2 * f u) {C : ℝ} (h : ∀ u ∈ sphere (0 : E) 1, f u ≤ C)
    (u : E) : f u ≤ C * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using (hf 0 0).le
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := h (‖u‖⁻¹ • u) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hu))
  rw [hf] at h1
  calc f u = ‖u‖⁻¹ ^ 2 * f u * ‖u‖ ^ 2 := by field_simp
    _ ≤ C * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- In finite dimension, a continuous function that is homogeneous of degree two and positive off
`0` is at least a positive multiple of `‖u‖ ^ 2`: its minimum on the unit sphere. -/
theorem exists_pos_forall_mul_sq_norm_le [FiniteDimensional ℝ E] {f : E → ℝ} (hc : Continuous f)
    (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 2 * f u) (hpos : ∀ u ≠ 0, 0 < f u) :
    ∃ C > 0, ∀ u, C * ‖u‖ ^ 2 ≤ f u := by
  obtain ⟨C, hC, hle⟩ : ∃ C > 0, ∀ u ∈ sphere (0 : E) 1, C ≤ f u := by
    rcases (sphere (0 : E) 1).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hc.continuousOn
      exact ⟨f u₀, hpos u₀ (ne_zero_of_mem_unit_sphere ⟨u₀, hu₀⟩), fun u hu => hmin hu⟩
  refine ⟨C, hC, fun u => ?_⟩
  have := le_mul_sq_norm_of_forall_sphere (f := fun u => -f u) (C := -C)
    (fun c u => by rw [hf, mul_neg]) (fun u hu => neg_le_neg (hle u hu)) u
  linarith

/-- In finite dimension, a continuous function that is homogeneous of degree two is at most a
positive multiple of `‖u‖ ^ 2`. -/
theorem exists_pos_forall_le_mul_sq_norm [FiniteDimensional ℝ E] {f : E → ℝ} (hc : Continuous f)
    (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 2 * f u) : ∃ C > 0, ∀ u, f u ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : E) 1).image hc).bddAbove
  exact ⟨max C 1, by positivity, le_mul_sq_norm_of_forall_sphere hf fun u hu =>
    (hC (Set.mem_image_of_mem _ hu)).trans (le_max_left _ _)⟩

end Cslib.ForMathlib

/-- In finite dimension, a continuous bilinear form that is positive on every nonzero vector is
coercive: `B u u` is at least a positive multiple of `‖u‖ * ‖u‖`, the multiple being the minimum
of `B v v` on the unit sphere. -/
theorem isCoercive_of_forall_pos [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : IsCoercive B := by
  obtain ⟨C, hC, h⟩ := Cslib.ForMathlib.exists_pos_forall_mul_sq_norm_le (f := fun v => B v v)
    (B.continuous.clm_apply continuous_id)
    (fun c v => by simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring) hB
  exact ⟨C, hC, fun u => by simpa only [sq, mul_assoc] using h u⟩
