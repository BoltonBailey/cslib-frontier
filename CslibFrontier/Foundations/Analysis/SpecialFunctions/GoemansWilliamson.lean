/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.Filter.Extr
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Goemans–Williamson constant

The Goemans–Williamson constant is
`α = min_{0 < θ ≤ π} (2 / π) · θ / (1 - cos θ)`
[GoemansWilliamson1995, Section 3]. It is the approximation ratio of random-hyperplane rounding
for MAX-CUT: the probability `arccos y / π` that a uniformly random hyperplane separates two unit
vectors with inner product `y` is at least `α` times the contribution `(1 - y) / 2` of the pair to
the semidefinite relaxation [GoemansWilliamson1995, Lemma 3.4]. Its value is
`α ≈ 0.878567`; Goemans and Williamson show `α > 0.87856` [GoemansWilliamson1995, Lemma 3.5].

Here `α` is `Real.goemansWilliamsonConstant`, defined as an infimum over `θ ∈ (0, π]`. The bounds
`0.87856 < α < 0.87857` follow the source's proof. On `(0, π / 2]` the ratio is at least `1`,
because `1 - cos θ ≤ 2θ / π` there. On `[π / 2, π]`, the concave function `1 - cos θ` lies below
its tangent line at `θ₀ = π - 0.810474 ≈ 2.331119`, and that line lies below `θ · sin θ₀`. The
needed values of `cos` and `sin` at `0.810474` come from degree-ten Taylor bounds
(`Real.cos_bound_ten`, `Real.sin_bound_ten`) and the six-digit bounds on `π` in Mathlib, with
explicit rational arithmetic.

This module also defines the threshold angle `Real.thetaGW ∈ (π / 2, 3π / 4)` solving
`tan (θ / 2) = θ` and proves the global tangent-line lower bound
`Real.goemansWilliamson_tangent_ineq` on `t / π` for every `θ ∈ [thetaGW, π)`. At `θ = thetaGW`,
the tangent line passes through the origin with slope `α = Real.goemansWilliamsonConstant`, giving
the exact attainment `Real.goemansWilliamsonConstant_eq` and showing that the cutoff
`γ = (1 - cos thetaGW) / 2 ≈ 0.84458` minimizes `h(x) / x` on `(0, 1]` for
`h(x) = arccos (1 - 2x) / π` with minimum value `α` [GoemansWilliamson1995, Section 3.1].

## Main definitions

* `Real.goemansWilliamsonConstant`: the constant `α`.
* `Real.thetaGW`: the threshold angle `θ_GW ∈ (π / 2, 3π / 4)` solving `tan (θ / 2) = θ`.

## Main results

* `Real.goemansWilliamsonConstant_mul_one_sub_cos_le`: `α · (1 - cos θ) ≤ (2 / π) · θ` for
  `0 ≤ θ ≤ π`.
* `Real.goemansWilliamsonConstant_mul_le_arccos`: `α · (1 - y) / 2 ≤ arccos y / π` for
  `-1 ≤ y ≤ 1` [GoemansWilliamson1995, Lemma 3.4].
* `Real.lt_goemansWilliamsonConstant`: `0.87856 < α` [GoemansWilliamson1995, Lemma 3.5].
* `Real.goemansWilliamsonConstant_lt`: `α < 0.87857`, so `α = 0.87856…` to five decimal digits.
* `Real.thetaGW_mem_Ioo_pi_div_two`, `Real.tan_thetaGW_div_two`,
  `Real.eq_thetaGW_of_tan_div_two`: location and uniqueness of `thetaGW`.
* `Real.goemansWilliamson_tangent_ineq`: tangent lower bound on `t / π` for `θ ∈ [thetaGW, π)`.
* `Real.goemansWilliamsonConstant_eq`,
  `Real.arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant`,
  `Real.isMinOn_arccos_one_sub_two_mul_div`: `thetaGW` attains `α` and `γ = (1 - cos thetaGW) / 2`
  minimizes `h(x) / x` on `(0, 1]` with value `α` [GoemansWilliamson1995, Section 3.1].

## References

* [GoemansWilliamson1995]
-/

public section

open Set

namespace Real

/-- `1 - cos θ` is positive on `(0, π]`. -/
private theorem one_sub_cos_pos_of_mem_Ioc {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    0 < 1 - cos θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ h0
  rw [cos_zero] at this
  linarith

/-- **The Goemans–Williamson constant** `α = inf_{0 < θ ≤ π} (2 / π) · θ / (1 - cos θ)`
[GoemansWilliamson1995, Section 3]. The infimum is attained near `θ ≈ 2.33112`, where
`α ≈ 0.878567`. -/
noncomputable def goemansWilliamsonConstant : ℝ :=
  ⨅ θ : Ioc (0 : ℝ) π, 2 / π * θ / (1 - cos θ)

private theorem gw_term_nonneg (θ : Ioc (0 : ℝ) π) : 0 ≤ 2 / π * (θ : ℝ) / (1 - cos θ) :=
  div_nonneg (mul_nonneg (div_nonneg zero_le_two pi_pos.le) θ.property.1.le)
    (one_sub_cos_pos_of_mem_Ioc θ.property.1 θ.property.2).le

private theorem gw_bddBelow :
    BddBelow (range fun θ : Ioc (0 : ℝ) π => 2 / π * (θ : ℝ) / (1 - cos θ)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact gw_term_nonneg θ⟩

/-- The Goemans–Williamson constant is nonnegative. -/
theorem goemansWilliamsonConstant_nonneg : 0 ≤ goemansWilliamsonConstant :=
  Real.iInf_nonneg gw_term_nonneg

/-- The defining inequality of the Goemans–Williamson constant, multiplied out:
`α · (1 - cos θ) ≤ (2 / π) · θ` for `0 ≤ θ ≤ π`. -/
theorem goemansWilliamsonConstant_mul_one_sub_cos_le {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    goemansWilliamsonConstant * (1 - cos θ) ≤ 2 / π * θ := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  rw [← le_div_iff₀ (one_sub_cos_pos_of_mem_Ioc h0 hπ)]
  exact ciInf_le gw_bddBelow (⟨θ, h0, hπ⟩ : Ioc (0 : ℝ) π)

/-- **Goemans–Williamson, Lemma 3.4.** For `-1 ≤ y ≤ 1`,
`α · (1 - y) / 2 ≤ arccos y / π`: a random hyperplane separates two unit vectors with inner
product `y` with probability at least `α` times their contribution to the MAX-CUT semidefinite
relaxation [GoemansWilliamson1995, Lemma 3.4]. -/
theorem goemansWilliamsonConstant_mul_le_arccos {y : ℝ} (hy : -1 ≤ y) (hy1 : y ≤ 1) :
    goemansWilliamsonConstant * ((1 - y) / 2) ≤ arccos y / π := by
  have h := goemansWilliamsonConstant_mul_one_sub_cos_le (arccos_nonneg y) (arccos_le_pi y)
  rw [cos_arccos hy hy1] at h
  rw [le_div_iff₀ pi_pos]
  have := pi_pos
  field_simp at h ⊢
  linarith

/-- Rational bounds on `cos 0.810474`, from the degree-eight Taylor polynomial. -/
private theorem cos_x0_bounds :
    (3445775199 / 5000000000 : ℝ) ≤ cos (810474 / 1000000) ∧
      cos (810474 / 1000000) ≤ 344577557 / 500000000 := by
  have h := cos_bound_ten (x := 810474 / 1000000) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 810474 / 1000000), abs_le] at h
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]

/-- Rational bounds on `sin 0.810474`, from the degree-nine Taylor polynomial. -/
private theorem sin_x0_bounds :
    (3623069403 / 5000000000 : ℝ) ≤ sin (810474 / 1000000) ∧
      sin (810474 / 1000000) ≤ 1811534887 / 2500000000 := by
  have h := sin_bound_ten (x := 810474 / 1000000) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 810474 / 1000000), abs_le] at h
  constructor <;> norm_num at h ⊢ <;> linarith [h.1, h.2]

/-- The pointwise form of Lemma 3.5 with the slightly larger constant `0.878562`: on `(0, π / 2]`
use `1 - cos θ ≤ 2θ / π`; on `[π / 2, π]` use the tangent line of `1 - cos` at
`θ₀ = π - 0.810474`, which has negative intercept, so `1 - cos θ ≤ θ · sin θ₀`. -/
private theorem gw_lower_aux {θ : ℝ} (h0 : 0 < θ) (hπ : θ ≤ π) :
    (878562 / 1000000 : ℝ) * (1 - cos θ) ≤ 2 / π * θ := by
  have hpi := pi_pos
  rcases le_or_gt θ (π / 2) with hθ | hθ
  · have := one_sub_mul_le_cos h0.le hθ
    have h2 : 0 ≤ 2 / π * θ := by positivity
    nlinarith
  · obtain ⟨hc1, hc2⟩ := cos_x0_bounds
    obtain ⟨hs1, hs2⟩ := sin_x0_bounds
    generalize hx : (810474 / 1000000 : ℝ) = x₀ at hc1 hc2 hs1 hs2
    have hplo := pi_gt_d6
    have hphi := pi_lt_d6
    norm_num at hplo hphi
    have ht := cos_le_cos_sub_sin_mul (x := π - θ) (x₀ := x₀)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [cos_pi_sub] at ht
    have hs0 : 0 ≤ sin x₀ := le_trans (by norm_num) hs1
    -- the tangent line at `π - x₀` has negative intercept
    have hK : 1 + cos x₀ - (π - x₀) * sin x₀ ≤ 0 := by
      have := mul_le_mul (show (3141592 / 1000000 : ℝ) - x₀ ≤ π - x₀ by linarith) hs1
        (by norm_num) (by linarith)
      linarith
    have h1 : 1 - cos θ ≤ θ * sin x₀ := by nlinarith
    have hb : (878562 / 1000000 : ℝ) * π * sin x₀ ≤ 2 := by
      have := mul_le_mul (show (878562 / 1000000 : ℝ) * π ≤ 878562 / 1000000 * 3141593 / 1000000
        by linarith) hs2 hs0 (by positivity)
      linarith
    rw [show 2 / π * θ = 2 * θ / π by ring, le_div_iff₀ hpi]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 878562 / 1000000 * π),
      mul_le_mul_of_nonneg_left hb h0.le]

/-- **Goemans–Williamson, Lemma 3.5.** The Goemans–Williamson constant exceeds `0.87856`
[GoemansWilliamson1995, Lemma 3.5]. -/
theorem lt_goemansWilliamsonConstant : (0.87856 : ℝ) < goemansWilliamsonConstant := by
  have : Nonempty (Ioc (0 : ℝ) π) := ⟨⟨π, pi_pos, le_rfl⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0.87856 : ℝ) < 878562 / 1000000) ?_
  refine le_ciInf fun θ => ?_
  rw [le_div_iff₀ (one_sub_cos_pos_of_mem_Ioc θ.property.1 θ.property.2)]
  exact gw_lower_aux θ.property.1 θ.property.2

/-- The Goemans–Williamson constant is below `0.87857`, witnessed by `θ = π - 0.810474`. With
`Real.lt_goemansWilliamsonConstant`, this pins down the first five decimal digits. -/
theorem goemansWilliamsonConstant_lt : goemansWilliamsonConstant < 0.87857 := by
  have hplo := pi_gt_d6
  have hphi := pi_lt_d6
  norm_num at hplo hphi
  obtain ⟨hc1, hc2⟩ := cos_x0_bounds
  generalize hx : (810474 / 1000000 : ℝ) = x₀ at hc1 hc2
  refine (ciInf_le gw_bddBelow (⟨π - x₀, by linarith, by linarith⟩ : Ioc (0 : ℝ) π)).trans_lt ?_
  have hdiv : 2 / π * (π - x₀) = 2 * (π - x₀) / π := by ring
  rw [cos_pi_sub, div_lt_iff₀ (by linarith), hdiv, div_lt_iff₀ pi_pos]
  norm_num
  nlinarith

/-! ### The threshold angle `thetaGW`, tangent inequality, and Section 3.1 minimizer -/

/-- Auxiliary function `g(θ) = tan (θ / 2) - θ` defining the Goemans–Williamson threshold angle. -/
private noncomputable def gwAngleEq (θ : ℝ) : ℝ :=
  tan (θ / 2) - θ

/-- Derivative of `gwAngleEq`, rewritten via `2 cos²(θ / 2) = 1 + cos θ` so its sign on `(0, π)`
is governed directly by comparing `cos (θ / 2) ^ 2` with `1 / 2` (equivalently, the sign of
`cos θ`). -/
private theorem hasDerivAt_gwAngleEq {θ : ℝ} (h0 : -π < θ) (hπ : θ < π) :
    HasDerivAt gwAngleEq (-cos θ / (2 * cos (θ / 2) ^ 2)) θ := by
  have hcos : cos (θ / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h1 : HasDerivAt (fun x : ℝ => tan (x / 2)) (1 / cos (θ / 2) ^ 2 * (1 / 2)) θ := by
    simpa only [Function.comp_def] using
      (hasDerivAt_tan hcos).comp θ ((hasDerivAt_id' θ).div_const 2)
  have h2 : HasDerivAt gwAngleEq (1 / cos (θ / 2) ^ 2 * (1 / 2) - 1) θ :=
    h1.sub (hasDerivAt_id' θ)
  convert h2 using 1
  have hcos2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    simpa only [show 2 * (θ / 2) = θ by ring] using cos_two_mul (θ / 2)
  rw [hcos2]
  field_simp [hcos]
  ring

private theorem strictAntiOn_gwAngleEq : StrictAntiOn gwAngleEq (Icc 0 (π / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (π / 2)) ?_ ?_
  · intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, pi_pos])
      (by linarith [hθ.2, pi_pos])).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    rw [(hasDerivAt_gwAngleEq (by linarith [hθ.1, pi_pos])
      (by linarith [hθ.2, pi_pos])).deriv]
    have hcos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have hhalf : 0 < cos (θ / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hcos) (by positivity)

private theorem strictMonoOn_gwAngleEq : StrictMonoOn gwAngleEq (Ico (π / 2) π) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (π / 2) π) ?_ ?_
  · intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, pi_pos])
      hθ.2).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ico] at hθ
    rw [(hasDerivAt_gwAngleEq (by linarith [hθ.1, pi_pos]) hθ.2).deriv]
    have hcos : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ.1 (by linarith [hθ.2, pi_pos])
    have hhalf : 0 < cos (θ / 2) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
    exact div_pos (neg_pos_of_neg hcos) (by positivity)

private theorem tan_three_pi_div_eight : tan (3 * π / 8) = √2 + 1 := by
  have hhalf : tan (3 * π / 4) =
      2 * tan (3 * π / 8) / (1 - tan (3 * π / 8) ^ 2) := by
    have h := tan_two_mul (x := 3 * π / 8)
    simpa only [show 2 * (3 * π / 8) = 3 * π / 4 by ring] using h
  have htan34 : tan (3 * π / 4) = -1 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, tan_pi_sub, tan_pi_div_four]
  have hgt1 : 1 < tan (3 * π / 8) := by
    rw [← tan_pi_div_four]
    exact strictMonoOn_tan ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [pi_pos])
  have hden : 1 - tan (3 * π / 8) ^ 2 ≠ 0 := by nlinarith
  rw [htan34, eq_div_iff hden] at hhalf
  have hsq : (tan (3 * π / 8) - 1) ^ 2 = 2 := by nlinarith
  have hsub : 0 < tan (3 * π / 8) - 1 := by linarith
  have := sqrt_sq hsub.le
  rw [hsq] at this
  linarith

private theorem exists_thetaGW : ∃ θ ∈ Ioo (π / 2) (3 * π / 4), tan (θ / 2) = θ := by
  have hpi_gt : (3 : ℝ) < π := pi_gt_three
  have hpi_lt : π < 3.15 := pi_lt_d2
  have hlo : gwAngleEq (π / 2) < 0 := by
    simp only [gwAngleEq, show π / 2 / 2 = π / 4 by ring, tan_pi_div_four]
    linarith
  have hhi : 0 < gwAngleEq (3 * π / 4) := by
    simp only [gwAngleEq, show 3 * π / 4 / 2 = 3 * π / 8 by ring, tan_three_pi_div_eight]
    have hsqrt2 : (1.4 : ℝ) < √2 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hcont : ContinuousOn gwAngleEq (Icc (π / 2) (3 * π / 4)) := by
    intro θ hθ
    exact (hasDerivAt_gwAngleEq (by linarith [hθ.1, pi_pos])
      (by linarith [hθ.2, pi_pos])).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (gwAngleEq (π / 2)) (gwAngleEq (3 * π / 4)) := ⟨hlo.le, hhi.le⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ :=
    intermediate_value_Icc (by linarith [pi_pos] : π / 2 ≤ 3 * π / 4) hcont hmem
  have hθ₀_gt : π / 2 < θ₀ := lt_of_le_of_ne hθ₀_mem.1 (by rintro rfl; linarith)
  have hθ₀_lt : θ₀ < 3 * π / 4 := lt_of_le_of_ne hθ₀_mem.2 (by rintro rfl; linarith)
  exact ⟨θ₀, ⟨hθ₀_gt, hθ₀_lt⟩, sub_eq_zero.1 hθ₀_eq⟩

/-- The Goemans–Williamson threshold angle `θ_GW ≈ 2.33112 ≈ 0.742π`, defined as the unique
solution in `(0, π)` of `tan (θ / 2) = θ`. It attains `Real.goemansWilliamsonConstant`
(`Real.goemansWilliamsonConstant_eq`) and gives the cutoff `γ = (1 - cos thetaGW) / 2 ≈ 0.84458`
of [GoemansWilliamson1995, Section 3.1]. -/
noncomputable def thetaGW : ℝ :=
  Classical.choose exists_thetaGW

/-- `π / 2 < thetaGW < 3 * π / 4`. -/
theorem thetaGW_mem_Ioo_pi_div_two : thetaGW ∈ Ioo (π / 2) (3 * π / 4) :=
  (Classical.choose_spec exists_thetaGW).1

/-- `tan (thetaGW / 2) = thetaGW`. -/
theorem tan_thetaGW_div_two : tan (thetaGW / 2) = thetaGW :=
  (Classical.choose_spec exists_thetaGW).2

/-- Uniqueness of `thetaGW` in `(0, π)`. -/
theorem eq_thetaGW_of_tan_div_two {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (htan : tan (θ / 2) = θ) :
    θ = thetaGW := by
  have hθ_zero : gwAngleEq θ = 0 := sub_eq_zero.2 htan
  have hgw_zero : gwAngleEq thetaGW = 0 := sub_eq_zero.2 tan_thetaGW_div_two
  by_cases hhalf : θ ≤ π / 2
  · have hlt : gwAngleEq θ < gwAngleEq 0 :=
      strictAntiOn_gwAngleEq ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hθ.1.le, hhalf⟩ hθ.1
    simp only [gwAngleEq, zero_div, tan_zero, sub_self] at hlt
    linarith
  · push Not at hhalf
    exact strictMonoOn_gwAngleEq.injOn ⟨hhalf.le, hθ.2⟩
      ⟨thetaGW_mem_Ioo_pi_div_two.1.le, by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos]⟩
      (hθ_zero.trans hgw_zero.symm)

/-- The Section 3.1 cutoff `γ = (1 - cos thetaGW) / 2` lies in `(1 / 2, 1)`. -/
theorem one_sub_cos_thetaGW_div_two_mem_Ioo : (1 - cos thetaGW) / 2 ∈ Ioo (1 / 2) 1 := by
  have hlo : cos thetaGW < 0 := cos_neg_of_pi_div_two_lt_of_lt thetaGW_mem_Ioo_pi_div_two.1
    (by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos])
  have hhi : -1 < cos thetaGW := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (by linarith [thetaGW_mem_Ioo_pi_div_two.1, pi_pos])
      le_rfl (by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos] : thetaGW < π)
    rwa [cos_pi] at h
  exact ⟨by linarith, by linarith⟩

/-- Half-angle identity `(1 - cos θ) / sin θ = tan (θ / 2)` for `θ ∈ (0, π)`. -/
private theorem one_sub_cos_div_sin {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    (1 - cos θ) / sin θ = tan (θ / 2) := by
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsin : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    simpa only [show 2 * (θ / 2) = θ by ring] using sin_two_mul (θ / 2)
  have hcos : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
    have h1 := cos_two_mul (θ / 2)
    have h2 := sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  rw [hcos, hsin, tan_eq_sin_div_cos]
  field_simp [hs.ne', hc.ne']

/-- For `θ ∈ [thetaGW, π)`, `θ ≤ tan (θ / 2)`. -/
private theorem le_tan_div_two_of_ge_thetaGW {θ : ℝ} (hlo : thetaGW ≤ θ) (hhi : θ < π) :
    θ ≤ tan (θ / 2) := by
  have hmono := strictMonoOn_gwAngleEq.monotoneOn
    ⟨thetaGW_mem_Ioo_pi_div_two.1.le, by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos]⟩
    ⟨thetaGW_mem_Ioo_pi_div_two.1.le.trans hlo, hhi⟩ hlo
  have h0 : gwAngleEq thetaGW = 0 := sub_eq_zero.2 tan_thetaGW_div_two
  simp only [gwAngleEq] at hmono h0
  linarith

/-- Key tangent-line inequality for the Goemans–Williamson curve: for every `θ ∈ [thetaGW, π)` and
`t ∈ [0, π]`,
`θ / π + (2 / (π * sin θ)) * ((1 - cos t) / 2 - (1 - cos θ) / 2) ≤ t / π`.
At `θ = thetaGW`, the tangent passes through the origin with slope
`2 / (π * sin thetaGW) = Real.goemansWilliamsonConstant` [GoemansWilliamson1995, Section 3.1]. -/
theorem goemansWilliamson_tangent_ineq {θ t : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ < π)
    (ht0 : 0 ≤ t) (htπ : t ≤ π) :
    θ / π + 2 / (π * sin θ) * ((1 - cos t) / 2 - (1 - cos θ) / 2) ≤ t / π := by
  have hθ_gt : π / 2 < θ := lt_of_lt_of_le thetaGW_mem_Ioo_pi_div_two.1 hθ_lo
  have hsin_pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθ_hi
  let φ : ℝ → ℝ := fun x =>
    x / π - (θ / π + 2 / (π * sin θ) * ((1 - cos x) / 2 - (1 - cos θ) / 2))
  suffices hφ : 0 ≤ φ t by simp only [φ] at hφ; linarith
  have hderiv : ∀ x : ℝ, HasDerivAt φ ((sin θ - sin x) / (π * sin θ)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y / π) (1 / π) x := (hasDerivAt_id' x).div_const π
    have h2 : HasDerivAt (fun y : ℝ => (1 - cos y) / 2 - (1 - cos θ) / 2) (sin x / 2) x := by
      have hc := ((hasDerivAt_cos x).const_sub 1).div_const 2
      convert hc.sub_const ((1 - cos θ) / 2) using 1
      ring
    have h3 := h1.sub ((h2.const_mul (2 / (π * sin θ))).const_add (θ / π))
    convert h3 using 1
    field_simp [pi_ne_zero, hsin_pos.ne']
  have hφ_θ : φ θ = 0 := by simp [φ]
  have hφ_0 : 0 ≤ φ 0 := by
    have htan := le_tan_div_two_of_ge_thetaGW hθ_lo hθ_hi
    rw [← one_sub_cos_div_sin (by linarith [pi_pos]) hθ_hi] at htan
    have heq : φ 0 = ((1 - cos θ) / sin θ - θ) / π := by
      simp only [φ, cos_zero, sub_self, zero_div, zero_sub]
      field_simp [pi_ne_zero, hsin_pos.ne']
      ring
    rw [heq]
    exact div_nonneg (sub_nonneg.2 htan) pi_pos.le
  -- Check the three monotonicity intervals `[0, π - θ]`, `[π - θ, θ]`, `[θ, π]`.
  rcases le_or_gt t (π - θ) with h1 | h1
  · have hmono : MonotoneOn φ (Icc 0 (π - θ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π - θ))
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      rw [(hderiv x).deriv]
      refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
      rw [← sin_pi_sub θ]
      exact sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(interior_subset hx).1, pi_pos]) (by linarith [hθ_gt]) (interior_subset hx).2
    exact hφ_0.trans (hmono ⟨le_rfl, by linarith⟩ ⟨ht0, h1⟩ ht0)
  · rcases le_or_gt t θ with h2 | h2
    · have hanti : AntitoneOn φ (Icc (π - θ) θ) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (π - θ) θ)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        rw [(hderiv x).deriv]
        refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by positivity)
        have hxm := interior_subset hx
        rcases le_or_gt x (π / 2) with hx2 | hx2
        · rw [← sin_pi_sub θ]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hx2 hxm.1
        · rw [← sin_pi_sub x, ← sin_pi_sub θ]
          exact sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [pi_pos]) (by linarith) (by linarith [hxm.2])
      exact hφ_θ ▸ hanti ⟨h1.le, h2⟩ ⟨by linarith, le_rfl⟩ h2
    · have hmono : MonotoneOn φ (Icc θ π) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc θ π)
          (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        rw [(hderiv x).deriv]
        refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
        have hxm := interior_subset hx
        rw [← sin_pi_sub x, ← sin_pi_sub θ]
        exact sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [hxm.2, pi_pos]) (by linarith [hθ_gt]) (by linarith [hxm.1])
      exact hφ_θ ▸ hmono ⟨le_rfl, hθ_hi.le⟩ ⟨h2.le, htπ⟩ h2.le

/-- `Real.goemansWilliamsonConstant` is attained at `Real.thetaGW`:
`α = (2 / π) · thetaGW / (1 - cos thetaGW)`. At `thetaGW`, the tangent in
`goemansWilliamson_tangent_ineq` passes through the origin with slope `α`
[GoemansWilliamson1995, Section 3.1]. -/
theorem goemansWilliamsonConstant_eq :
    goemansWilliamsonConstant = 2 / π * thetaGW / (1 - cos thetaGW) := by
  have hgw0 : 0 < thetaGW := by linarith [thetaGW_mem_Ioo_pi_div_two.1, pi_pos]
  have hgwπ : thetaGW < π := by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos]
  have hsin_pos : 0 < sin thetaGW := sin_pos_of_pos_of_lt_pi hgw0 hgwπ
  have hcos_pos : 0 < 1 - cos thetaGW := one_sub_cos_pos_of_mem_Ioc hgw0 hgwπ.le
  have hrel : 1 - cos thetaGW = thetaGW * sin thetaGW := by
    have h := (one_sub_cos_div_sin hgw0 hgwπ).trans tan_thetaGW_div_two
    exact (div_eq_iff hsin_pos.ne').1 h
  refine le_antisymm (ciInf_le gw_bddBelow (⟨thetaGW, hgw0, hgwπ.le⟩ : Ioc (0 : ℝ) π)) ?_
  have : Nonempty (Ioc (0 : ℝ) π) := ⟨⟨π, pi_pos, le_rfl⟩⟩
  refine le_ciInf fun t => ?_
  have ht := goemansWilliamson_tangent_ineq le_rfl hgwπ t.property.1.le t.property.2
  have ht_pos : 0 < 1 - cos t := one_sub_cos_pos_of_mem_Ioc t.property.1 t.property.2
  have hsimp :
      thetaGW / π + 2 / (π * sin thetaGW) * ((1 - cos t) / 2 - (1 - cos thetaGW) / 2) =
        (2 / π * thetaGW / (1 - cos thetaGW)) * ((1 - cos t) / 2) := by
    rw [hrel]
    field_simp [pi_ne_zero, hsin_pos.ne', hgw0.ne']
    ring
  rw [hsimp] at ht
  rw [le_div_iff₀ ht_pos]
  have h2 := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 2)
  convert h2 using 1 <;> ring

/-- At the Section 3.1 cutoff `γ = (1 - cos thetaGW) / 2`, the ratio `h(γ) / γ` (where
`h(x) = arccos (1 - 2 * x) / π`) equals `Real.goemansWilliamsonConstant`
[GoemansWilliamson1995, Section 3.1]. -/
theorem arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant :
    arccos (1 - 2 * ((1 - cos thetaGW) / 2)) / π / ((1 - cos thetaGW) / 2) =
      goemansWilliamsonConstant := by
  have h0 : 0 ≤ thetaGW := by linarith [thetaGW_mem_Ioo_pi_div_two.1, pi_pos]
  have hπ : thetaGW ≤ π := by linarith [thetaGW_mem_Ioo_pi_div_two.2, pi_pos]
  rw [show 1 - 2 * ((1 - cos thetaGW) / 2) = cos thetaGW by ring, arccos_cos h0 hπ,
    goemansWilliamsonConstant_eq, div_div_eq_mul_div]
  ring

/-- The cutoff `γ = (1 - cos thetaGW) / 2` minimizes `h(x) / x` on `(0, 1]`, where
`h(x) = arccos (1 - 2 * x) / π` [GoemansWilliamson1995, Section 3.1]. -/
theorem isMinOn_arccos_one_sub_two_mul_div :
    IsMinOn (fun x => arccos (1 - 2 * x) / π / x) (Ioc 0 1) ((1 - cos thetaGW) / 2) := by
  intro x hx
  change arccos (1 - 2 * ((1 - cos thetaGW) / 2)) / π / ((1 - cos thetaGW) / 2) ≤
    arccos (1 - 2 * x) / π / x
  rw [arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant, le_div_iff₀ hx.1]
  have h := goemansWilliamsonConstant_mul_le_arccos (y := 1 - 2 * x) (by linarith [hx.2])
    (by linarith [hx.1])
  simpa only [show (1 - (1 - 2 * x)) / 2 = x by ring] using h

end Real
