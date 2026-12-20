/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Angles at a point of a complete CAT(0) space

For points `y, z` of a complete CAT(0) space other than `o`, the *comparison cosine*
`Cslib.CAT0.cosRay o y z r s = ⟨ray o y r, ray o z s⟩_o / (r s)` of the rays at distances `r` and
`s` lies in `[-1, 1]` and does not decrease as `r` or `s` decreases
(`Cslib.CAT0.cosRay_anti_left`, `Cslib.CAT0.cosRay_anti_right`), by the CN inequality. Its
supremum `Cslib.CAT0.cos₀ o y z` is the cosine of the Alexandrov angle at `o`, and it is the limit
of the comparison cosines as both distances tend to zero in any way
(`Cslib.CAT0.tendsto_cosRay`).

The **first variation** (`Cslib.CAT0.tendsto_cosRay_dist`): the comparison cosine of the ray at
distance `t` towards `y` and the point `z` itself also tends to `cos₀ o y z` as `t → 0`. The
lower bound compares `z` with the ray at distance `s = t / ε` towards `z` by the triangle
inequality, and lets `s` and then `ε` tend to zero.

## Main definitions

* `Cslib.CAT0.cosRay`: the comparison cosine of two rays.
* `Cslib.CAT0.cos₀`: the cosine of the angle at `o`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, I.1.12, II.3.1 and
  II.3.5][BridsonHaefliger1999]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter Topology Set

namespace Cslib

namespace CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-- The *comparison cosine* of the rays at distances `r` and `s` from `o` towards `y` and `z`. -/
@[expose] noncomputable def cosRay (o y z : Y) (r s : ℝ) : ℝ :=
  pairing o (ray o y r) (ray o z s) / (r * s)

theorem cosRay_comm (o y z : Y) (r s : ℝ) : cosRay o y z r s = cosRay o z y s r := by
  rw [cosRay, cosRay, pairing_comm, mul_comm]

/-- The distance of two rays through their comparison cosine. -/
theorem dist_ray_ray_sq (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) :
    dist (ray o y r) (ray o z s) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cosRay o y z r s := by
  have h1 := dist_ray o y hr.le hry
  have h2 := dist_ray o z hs.le hsz
  rw [cosRay, pairing, h1, h2]
  field_simp
  ring

/-- **The comparison cosine does not decrease as the first distance decreases.** -/
theorem cosRay_anti_left (o y z : Y) {r r₂ s : ℝ} (hr : 0 < r) (hrr : r ≤ r₂)
    (hr₂ : r₂ ≤ dist o y) (hs : 0 < s) : cosRay o y z r₂ s ≤ cosRay o y z r s := by
  have hr₂0 : 0 < r₂ := hr.trans_le hrr
  have h := mul_le_mul_of_nonneg_right
    (mul_pairing_ray_le o y (ray o z s) hr₂0.le hr₂ (l := r / r₂)
      (div_nonneg hr.le hr₂0.le) ((div_le_one hr₂0).2 hrr)) hr₂0.le
  rw [div_mul_cancel₀ _ hr₂0.ne', div_mul_eq_mul_div, div_mul_cancel₀ _ hr₂0.ne'] at h
  rw [cosRay, cosRay, div_le_div_iff₀ (mul_pos hr₂0 hs) (mul_pos hr hs)]
  nlinarith

/-- **The comparison cosine does not decrease as the second distance decreases.** -/
theorem cosRay_anti_right (o y z : Y) {r s s₂ : ℝ} (hr : 0 < r) (hs : 0 < s) (hss : s ≤ s₂)
    (hs₂ : s₂ ≤ dist o z) : cosRay o y z r s₂ ≤ cosRay o y z r s := by
  rw [cosRay_comm o y z r s₂, cosRay_comm o y z r s]
  exact cosRay_anti_left o z y hs hss hs₂ hr

theorem abs_cosRay_le_one (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) : |cosRay o y z r s| ≤ 1 := by
  have h := abs_pairing_le o (ray o y r) (ray o z s)
  rw [dist_ray o y hr.le hry, dist_ray o z hs.le hsz] at h
  rw [cosRay, abs_div, abs_of_pos (mul_pos hr hs), div_le_one (mul_pos hr hs)]
  exact h

/-! ### The angle -/

/-- The cosine of the angle at `o` between the directions of `y` and `z`: the supremum of the
comparison cosines (`0` if `y` or `z` is `o`). -/
@[expose] noncomputable def cos₀ (o y z : Y) : ℝ :=
  sSup (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z)))

private theorem bddAbove_cosRay (o y z : Y) :
    BddAbove (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, rfl⟩
  exact (le_abs_self _).trans (abs_cosRay_le_one o y z hr hry hs hsz)

theorem cosRay_le_cos₀ (o y z : Y) {r s : ℝ} (hr : 0 < r) (hry : r ≤ dist o y) (hs : 0 < s)
    (hsz : s ≤ dist o z) : cosRay o y z r s ≤ cos₀ o y z :=
  le_csSup (bddAbove_cosRay o y z) ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, rfl⟩

theorem cos₀_le_one (o y z : Y) : cos₀ o y z ≤ 1 := by
  by_cases h : (image2 (cosRay o y z) (Ioc 0 (dist o y)) (Ioc 0 (dist o z))).Nonempty
  · exact csSup_le h fun _ ⟨r, ⟨hr, hry⟩, s, ⟨hs, hsz⟩, h⟩ =>
      h ▸ (le_abs_self _).trans (abs_cosRay_le_one o y z hr hry hs hsz)
  · simp [cos₀, not_nonempty_iff_eq_empty.1 h]

theorem cos₀_comm (o y z : Y) : cos₀ o y z = cos₀ o z y := by
  rw [cos₀, cos₀, image2_swap]
  simp_rw [cosRay_comm o y z]

/-- **The comparison cosines tend to the angle** as both distances tend to zero. -/
theorem tendsto_cosRay {α : Type*} {l : Filter α} {o y z : Y} (hy : y ≠ o) (hz : z ≠ o)
    {r s : α → ℝ} (hr : Tendsto r l (𝓝[>] 0)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun a => cosRay o y z (r a) (s a)) l (𝓝 (cos₀ o y z)) := by
  have hdy : 0 < dist o y := dist_pos.2 hy.symm
  have hdz : 0 < dist o z := dist_pos.2 hz.symm
  have hr' : ∀ᶠ a in l, r a ∈ Ioo 0 (dist o y) := hr (Ioo_mem_nhdsGT hdy)
  have hs' : ∀ᶠ a in l, s a ∈ Ioo 0 (dist o z) := hs (Ioo_mem_nhdsGT hdz)
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · unfold cos₀ at hb
    obtain ⟨_, ⟨r₀, ⟨hr₀, hr₀y⟩, s₀, ⟨hs₀, hs₀z⟩, rfl⟩, hb₀⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image2 (s := Ioc 0 (dist o y)) (t := Ioc 0 (dist o z))
        ⟨dist o y, hdy, le_rfl⟩ ⟨dist o z, hdz, le_rfl⟩) hb
    filter_upwards [hr', hs', hr (Ioo_mem_nhdsGT hr₀), hs (Ioo_mem_nhdsGT hs₀)]
      with a ha1 ha2 ha3 ha4
    exact hb₀.trans_le <| (cosRay_anti_right o y z hr₀ ha2.1 ha4.2.le hs₀z).trans
      (cosRay_anti_left o y z ha1.1 ha3.2.le hr₀y ha2.1)
  · filter_upwards [hr', hs'] with a ha1 ha2
    exact (cosRay_le_cos₀ o y z ha1.1 ha1.2.le ha2.1 ha2.2.le).trans_lt hb

/-! ### First variation -/

/-- The secant slope of the Euclidean comparison triangle, written without cancellation. -/
private noncomputable def comparisonSlope (ε c : ℝ) : ℝ :=
  (2 * c - ε) / (1 + √(1 - 2 * ε * c + ε ^ 2))

private theorem continuous_comparisonSlope : Continuous fun p : ℝ × ℝ =>
    comparisonSlope p.1 p.2 := by
  unfold comparisonSlope
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => 2 * p.2 - p.1).div
    (by fun_prop) fun p => (by positivity : 0 < 1 + √(1 - 2 * p.1 * p.2 + p.1 ^ 2)).ne'

/-- The shortened side of the comparison triangle controls the distance to the fixed endpoint. -/
private theorem comparisonSlope_le_dist {o y z : Y} {t s ε : ℝ} (ht : 0 < t)
    (hty : t ≤ dist o y) (hs : 0 < s) (hsz : s ≤ dist o z) (hε : 0 < ε) (hts : t = ε * s) :
    comparisonSlope ε (cosRay o y z t s) ≤ (dist o z - dist (ray o y t) z) / t := by
  set D := dist (ray o y t) (ray o z s)
  set c := cosRay o y z t s
  set R := 1 - 2 * ε * c + ε ^ 2
  have hR : 0 ≤ R := by
    have hc := (abs_le.1 (abs_cosRay_le_one o y z ht hty hs hsz)).2
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hc), sq_nonneg (ε - 1)]
  have hD : D / s = √R := by
    apply (pow_left_inj₀ (div_nonneg dist_nonneg hs.le) (Real.sqrt_nonneg R) two_ne_zero).1
    rw [div_pow, Real.sq_sqrt hR, div_eq_iff (pow_ne_zero _ hs.ne')]
    linear_combination dist_ray_ray_sq o y z ht hty hs hsz + (t + ε * s - 2 * s * c) * hts
  have hz' : dist (ray o z s) z = dist o z - s := by
    simpa only [ray_dist] using dist_ray_ray_self o z hs.le hsz le_rfl
  calc comparisonSlope ε c = (1 - √R) / ε := by
        rw [comparisonSlope, div_eq_div_iff (by positivity) hε.ne']
        nlinarith [Real.sq_sqrt hR]
    _ = (s - D) / t := by
        rw [← hD, hts]
        field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
        (by linarith [dist_triangle (ray o y t) (ray o z s) z, hz']) ht.le

/-- **First variation**: the comparison cosine of the ray at distance `t` towards `y` and the
point `z` tends to the angle as `t → 0`. -/
theorem tendsto_cosRay_dist {o y z : Y} (hy : y ≠ o) (hz : z ≠ o) :
    Tendsto (fun t => cosRay o y z t (dist o z)) (𝓝[>] 0) (𝓝 (cos₀ o y z)) := by
  let b := dist o z
  let c := cos₀ o y z
  have hdz : 0 < b := dist_pos.2 hz.symm
  have hty : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (dist o y) := Ioo_mem_nhdsGT (dist_pos.2 hy.symm)
  have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hεlim : Tendsto (fun ε => comparisonSlope ε c) (𝓝[>] 0) (𝓝 c) := by
      have hc : comparisonSlope 0 c = c := by
        unfold comparisonSlope
        norm_num
      simpa only [Function.comp_def, hc] using (continuous_comparisonSlope.tendsto (0, c)).comp
        (ht₀.prodMk_nhds (tendsto_const_nhds (x := c)))
    obtain ⟨ε, hε, haε⟩ :=
      (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)
        (hεlim.eventually (lt_mem_nhds ha))).exists
    have hst : Tendsto (fun t : ℝ => t / ε) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using ht₀.div_const ε)
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ ht => div_pos ht hε)
    have hSlope := (continuous_comparisonSlope.tendsto (ε, c)).comp
      ((tendsto_const_nhds (x := ε)).prodMk_nhds (tendsto_cosRay hy hz tendsto_id hst))
    have hray : Tendsto (ray o y) (𝓝[>] 0) (𝓝 o) :=
      tendsto_iff_dist_tendsto_zero.2 <| ht₀.congr' <| hty.mono fun t ht => by
        simpa only [dist_comm (ray o y t) o] using (dist_ray o y ht.1.le ht.2.le).symm
    let d t := dist (ray o y t) z
    have hlim : Tendsto (fun t => t / (2 * b) + comparisonSlope ε (cosRay o y z t (t / ε)) *
        ((b + d t) / (2 * b))) (𝓝[>] 0) (𝓝 (comparisonSlope ε c)) := by
      simpa only [zero_div, zero_add,
        show (b + dist o z) / (2 * b) = 1 from (div_eq_one_iff_eq (by positivity)).2 (by ring),
        mul_one, Function.comp_def, id_eq] using
        (ht₀.div_const (2 * b)).add
          (hSlope.mul (((hray.dist (tendsto_const_nhds (x := z))).const_add b).div_const (2 * b)))
    filter_upwards [hty, hst (Ioo_mem_nhdsGT hdz), hlim.eventually (lt_mem_nhds haε)]
      with t ht hs hlt
    have hgap := comparisonSlope_le_dist ht.1 ht.2.le hs.1 hs.2.le hε
      (show t = ε * (t / ε) by field_simp)
    refine hlt.trans_le <| (add_le_add le_rfl (mul_le_mul_of_nonneg_right hgap
      (by positivity : 0 ≤ (b + d t) / (2 * b)))).trans_eq ?_
    rw [cosRay, ray_dist, pairing, dist_ray o y ht.1.le ht.2.le]
    dsimp only [b, d]
    field_simp [ht.1.ne', hdz.ne']
    ring
  · filter_upwards [hty] with t ht
    exact (cosRay_le_cos₀ o y z ht.1 ht.2.le hdz le_rfl).trans_lt ha

end CAT0

end Cslib
