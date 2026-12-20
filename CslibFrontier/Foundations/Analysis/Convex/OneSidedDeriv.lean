/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/Deriv.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.FunctionTopology

/-!
# One-sided derivatives of convex functions on the line

For a convex `f : ℝ → ℝ`, with right derivative `f'₊ x = derivWithin f (Ioi x) x` and left
derivative `f'₋ x = derivWithin f (Iio x) x`.

## Main results

* `Cslib.ForMathlib.ConvexOn.tendsto_slope_right`: secant slopes with left endpoint `x` converge to
  `f'₊ x` as the right endpoint approaches `x`.
* `Cslib.ForMathlib.ConvexOn.rightDeriv_le_of_slope_le` compares right derivatives by comparing the
  increments from a common base point.
* `Cslib.ForMathlib.ConvexOn.countable_kinks`: the *kinks* `{x | f'₋ x < f'₊ x}` form a countable
  set.
* `Cslib.ForMathlib.ConvexOn.tendsto_rightDeriv_right`: the right derivative is right-continuous.
* `Cslib.ForMathlib.ConvexOn.tendsto_rightDeriv_of_tendsto`: if convex functions converge pointwise
  to `f`, their right derivatives converge to `f'₊ x` wherever `f'₋ x = f'₊ x`.
* `Cslib.ForMathlib.ConvexOn.rightDeriv_le_add_of_le`: an inequality
  `a t - a 0 ≤ (b (2t) - b 0) / 2 + (c (2t) - c 0) / 2` for `t > 0` gives
  `a'₊ 0 ≤ b'₊ 0 + c'₊ 0`. This gives subadditivity of one-sided directional derivatives by
  applying convexity at the midpoint of two displacement vectors.

These results supply one-dimensional analytic steps for the threshold rank argument in
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. The pointwise limit controls the old suppliers'
bias derivatives, and right continuity handles a final common downward shift in their biases.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology

namespace Cslib.ForMathlib.ConvexOn

variable {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
include hf

private theorem rightDeriv_le_slope_univ {x y : ℝ} (hxy : x < y) :
    derivWithin f (Ioi x) x ≤ slope f x y :=
  hf.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) hxy

private theorem slope_le_leftDeriv_univ {x y : ℝ} (hxy : x < y) :
    slope f x y ≤ derivWithin f (Iio y) y :=
  hf.slope_le_leftDeriv_of_mem_interior (mem_univ _) (by simp) hxy

private theorem leftDeriv_le_rightDeriv_univ (x : ℝ) :
    derivWithin f (Iio x) x ≤ derivWithin f (Ioi x) x :=
  hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

/-- Secant slopes from `x` converge to the right derivative as the endpoint approaches from
above. -/
theorem tendsto_slope_right (x : ℝ) :
    Tendsto (slope f x) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))

/-- If every positive increment of `f` from `x` is at most the corresponding increment
of `g`, then the same holds for their right derivatives at `x`. -/
theorem rightDeriv_le_of_slope_le {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (x : ℝ)
    (h : ∀ t > 0, f (x + t) - f x ≤ g (x + t) - g x) :
    derivWithin f (Ioi x) x ≤ derivWithin g (Ioi x) x := by
  refine le_of_tendsto_of_tendsto (tendsto_slope_right hf x) (tendsto_slope_right hg x) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hpos : 0 < y - x := sub_pos.mpr hy
  simp only [slope_def_field]
  apply div_le_div_of_nonneg_right _ hpos.le
  simpa using h _ hpos

private theorem tendsto_slope_left (x : ℝ) :
    Tendsto (slope f x) (𝓝[<] x) (𝓝 (derivWithin f (Iio x) x)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hf.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp))

/-- **The kinks of a convex function form a countable set.** -/
theorem countable_kinks : {x | derivWithin f (Iio x) x < derivWithin f (Ioi x) x}.Countable := by
  refine (countable_image_lt_image_Ioi_within univ (fun x => derivWithin f (Iio x) x)).mono ?_
  intro x hx
  exact ⟨mem_univ x, derivWithin f (Ioi x) x, hx, fun y _ hxy =>
    (rightDeriv_le_slope_univ hf hxy).trans (slope_le_leftDeriv_univ hf hxy)⟩

/-- The right derivative of a convex function on the real line is right-continuous. -/
theorem tendsto_rightDeriv_right (x : ℝ) :
    Tendsto (fun y => derivWithin f (Ioi y) y) (𝓝[>] x) (𝓝 (derivWithin f (Ioi x) x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le (hf.monotoneOn_rightDeriv (by simp) (by simp) hy.le)
  · have hsecant : ∀ᶠ z in 𝓝[>] x, slope f x z < b :=
      tendsto_slope_right hf x (Iio_mem_nhds hb)
    obtain ⟨z, hz, hxz⟩ := (hsecant.and self_mem_nhdsWithin).exists
    have hcontinuous : Continuous f := by
      simpa only [interior_univ, continuousOn_univ] using hf.continuousOn_interior
    have hcont : ContinuousAt (fun y => slope f y z) x := by
      have hne : z - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxz)
      simp only [slope_def_field]
      fun_prop
    have hnear : ∀ᶠ y in 𝓝[>] x, slope f y z < b :=
      mem_nhdsWithin_of_mem_nhds (hcont.tendsto (Iio_mem_nhds hz))
    filter_upwards [hnear, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxz)] with y hy hyz
    exact (rightDeriv_le_slope_univ hf hyz).trans_lt hy

omit hf in
/-- **Convergence of right derivatives** of convex functions converging pointwise, at a point
where the limit is differentiable. -/
theorem tendsto_rightDeriv_of_tendsto {F : ℕ → ℝ → ℝ} (hF : ∀ k, ConvexOn ℝ univ (F k))
    (hlim : ∀ y, Tendsto (fun k => F k y) atTop (𝓝 (f y))) {x : ℝ}
    (hx : derivWithin f (Iio x) x = derivWithin f (Ioi x) x) :
    Tendsto (fun k => derivWithin (F k) (Ioi x) x) atTop (𝓝 (derivWithin f (Ioi x) x)) := by
  have hf : ConvexOn ℝ univ f :=
    (isClosed_setOfPred_convexOn (𝕜 := ℝ)).mem_of_tendsto (tendsto_pi_nhds.mpr hlim)
      (Eventually.of_forall hF)
  have hslope : ∀ z, Tendsto (fun k => slope (F k) x z) atTop (𝓝 (slope f x z)) := fun z => by
    simp only [slope_def_field]
    exact ((hlim z).sub (hlim x)).div_const _
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hleft := tendsto_slope_left hf x
    rw [hx] at hleft
    have hsecant : ∀ᶠ z in 𝓝[<] x, a < slope f x z := hleft (Ioi_mem_nhds ha)
    obtain ⟨z, hz, hzx⟩ := (hsecant.and self_mem_nhdsWithin).exists
    filter_upwards [(hslope z) (Ioi_mem_nhds hz)] with k hk
    change a < slope (F k) x z at hk
    rw [slope_comm] at hk
    exact (hk.trans_le (slope_le_leftDeriv_univ (hF k) hzx)).trans_le
      (leftDeriv_le_rightDeriv_univ (hF k) x)
  · have hsecant : ∀ᶠ z in 𝓝[>] x, slope f x z < b :=
      tendsto_slope_right hf x (Iio_mem_nhds hb)
    obtain ⟨z, hz, hxz⟩ := (hsecant.and self_mem_nhdsWithin).exists
    filter_upwards [(hslope z) (Iio_mem_nhds hz)] with k hk
    exact (rightDeriv_le_slope_univ (hF k) hxz).trans_lt hk

omit hf in
/-- A midpoint bound on increments gives a sum bound on the one-sided derivatives. -/
theorem rightDeriv_le_add_of_le {a b c : ℝ → ℝ} (ha : ConvexOn ℝ univ a)
    (hb : ConvexOn ℝ univ b) (hc : ConvexOn ℝ univ c)
    (h : ∀ t > 0, a t - a 0 ≤ (b (2 * t) - b 0) / 2 + (c (2 * t) - c 0) / 2) :
    derivWithin a (Ioi 0) 0 ≤ derivWithin b (Ioi 0) 0 + derivWithin c (Ioi 0) 0 := by
  have h2 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [mul_zero, id_eq] using
      TendstoNhdsWithinIoi.const_mul (b := (2 : ℝ)) (c := 0) (by norm_num) tendsto_id
  refine le_of_tendsto_of_tendsto (tendsto_slope_right ha 0)
    (((tendsto_slope_right hb 0).comp h2).add ((tendsto_slope_right hc 0).comp h2)) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp, slope_def_field, sub_zero]
  rw [← add_div, div_le_div_iff₀ ht' (by positivity)]
  have := h t ht'
  nlinarith [this]

end Cslib.ForMathlib.ConvexOn
