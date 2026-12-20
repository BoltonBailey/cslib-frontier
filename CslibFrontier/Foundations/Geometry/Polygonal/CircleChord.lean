/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
import CslibFrontier.Foundations.Geometry.SegmentSign
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circle chords and affine separation

The midpoint of a chord is an interior point of the circle. The two open circular
arcs cut out by its endpoints are exactly the two strict affine half-planes of the
chord. This works for both major and minor arcs, including a diameter.
`circle_chord_inter_iff_alternates` characterizes an interior contact between chords
with four distinct endpoints by alternation around their common circle. A segment through
the center can be cut at the circle, with an exact interval of parameters in the disk.
The chords joining two antipodal pairs across the original diameters are disjoint.

Real angle representatives in a single turn determine two actual gap points on the
circle. Finite extrema choose the second gap internally. Empty blocks retain the
specified cut: when one block is empty, both gaps lie in that block's empty slot.

Opposite small normal offsets of a chord midpoint have a straight connector. At each
offset, that connector occupies the complementary gap of its assigned circular block.
The order statements compare actual complex arguments in the fixed orientation.

A finite clockwise enumeration admits real angle representatives in one open turn,
in reverse linear order. The argument cut is chosen in the prescribed gap before the
last clockwise entry. Singleton enumerations are included.
-/

public section

namespace Cslib.Polygonal

/-- The open upper half-plane is the strict angle interval from zero to pi. -/
theorem sbtw_zero_arg_pi_iff (w : ℂ) :
    sbtw (0 : Real.Angle) (w.arg : Real.Angle) (Real.pi : Real.Angle) ↔ 0 < w.im := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hi | hi
    · exact h.not_sbtw (sbtw_angle_of_lt_of_span_lt (Complex.arg_neg_iff.mpr hi) Real.pi_pos
        (by linarith [Complex.neg_pi_lt_arg w])).cyclic_right
    · by_cases hr : 0 ≤ w.re
      · exact sbtw_irrefl_left (Real.Angle.coe_zero ▸ Complex.arg_eq_zero_iff.mpr ⟨hr, hi⟩ ▸ h)
      · exact sbtw_irrefl_right (Complex.arg_eq_pi_iff.mpr ⟨lt_of_not_ge hr, hi⟩ ▸ h)
  · intro hi
    have h₀ : 0 < w.arg := (Complex.arg_nonneg_iff.mpr hi.le).lt_of_ne
      fun h => hi.ne' (Complex.arg_eq_zero_iff.mp h.symm).2
    have hπ : w.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')
    simpa only [Real.Angle.coe_zero] using
      sbtw_angle_of_lt_of_span_lt h₀ hπ (by linarith [Real.pi_pos])

/-- Two distinct points on a circle have a chord midpoint strictly inside it. -/
theorem midpoint_mem_ball_of_mem_sphere {z p q : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q) :
    midpoint ℝ p q ∈ Metric.ball z ρ := by
  have hρ : ρ ≠ 0 := fun h => hpq (by simp_all)
  rw [← interior_closedBall z hρ]
  exact (strictConvex_closedBall ℝ z ρ).openSegment_subset
    (Metric.sphere_subset_closedBall hp) (Metric.sphere_subset_closedBall hq) hpq
    (midpoint_mem_openSegment p q)

/-- A segment through the center with endpoints outside the closed disk has two strictly
interior cuts on the circle. The cut points are antipodal, and the cut interval describes
the whole preimage of the disk under the affine parameterization. -/
theorem exists_closedBall_lineMap_cuts {a b z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : z ∈ openSegment ℝ a b) (ha : a ∉ Metric.closedBall z ρ)
    (hb : b ∉ Metric.closedBall z ρ) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ u < 1 ∧
      (∀ t, AffineMap.lineMap a b t ∈ Metric.closedBall z ρ ↔ t ∈ Set.Icc l u) ∧
      (∀ t, AffineMap.lineMap a b t ∈ Metric.sphere z ρ ↔ t = l ∨ t = u) ∧
      midpoint ℝ (AffineMap.lineMap a b l) (AffineMap.lineMap a b u) = z := by
  obtain ⟨s, hs, rfl⟩ := openSegment_eq_image_lineMap ℝ a b ▸ hz
  have hab : a ≠ b := fun h => ha (by simpa [h] using Metric.mem_closedBall_self (x := b) hρ.le)
  have hd : 0 < dist a b := dist_pos.mpr hab
  let δ := ρ / dist a b
  have hδ : 0 < δ := div_pos hρ hd
  have hdist (t : ℝ) : dist (AffineMap.lineMap a b t) (AffineMap.lineMap a b s) =
      |t - s| * dist a b := by rw [dist_lineMap_lineMap, Real.dist_eq]
  have hclosed (t : ℝ) :
      AffineMap.lineMap a b t ∈ Metric.closedBall (AffineMap.lineMap a b s) ρ ↔
        t ∈ Set.Icc (s - δ) (s + δ) := by
    rw [Metric.mem_closedBall, hdist, ← le_div_iff₀ hd, abs_le]
    constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith, by linarith⟩
  have hleft : 0 < s - δ := lt_of_not_ge fun h => ha <| by
    simpa only [AffineMap.lineMap_apply_zero] using (hclosed 0).mpr ⟨h, by linarith [hs.1]⟩
  have hright : s + δ < 1 := lt_of_not_ge fun h => hb <| by
    simpa only [AffineMap.lineMap_apply_one] using (hclosed 1).mpr ⟨by linarith [hs.2], h⟩
  refine ⟨s - δ, s + δ, hleft, by linarith, hright, hclosed, ?_, ?_⟩
  · intro t
    rw [Metric.mem_sphere, hdist, ← eq_div_iff hd.ne', abs_eq hδ.le, sub_eq_iff_eq_add,
      sub_eq_iff_eq_add, add_comm δ s, ← sub_eq_neg_add, or_comm]
  · rw [← AffineMap.map_midpoint, midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    exact congrArg _ (by ring)

/-- Join `p` to `q` and join their antipodes `x` to `y`. These closed chords are disjoint
whenever `p` and `q` lie on the same circle and `q` is not the antipode of `p`. -/
theorem disjoint_segments_of_antipodal_pairs {z p q x y : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hqx : q ≠ x) (hpx : midpoint ℝ p x = z) (hqy : midpoint ℝ q y = z) :
    Disjoint (segment ℝ p q) (segment ℝ x y) := by
  let reflect := AffineEquiv.pointReflection ℝ z
  have hx : reflect p = x := midpoint_eq_iff.mp hpx
  have himage : reflect.toAffineMap '' segment ℝ p q = segment ℝ x y := by
    rw [image_segment, AffineEquiv.coe_toAffineMap, hx, midpoint_eq_iff.mp hqy]
  refine Set.disjoint_left.mpr fun w hw hwr => hqx ?_
  obtain ⟨v, hv, hvw⟩ := himage ▸ hwr
  have hz : z ∈ segment ℝ p q := midpoint_eq_iff.mpr hvw ▸ (convex_segment p q).midpoint_mem hv hw
  have hdist := dist_add_dist_of_mem_segment hz
  have hp' := Metric.mem_sphere.mp hp
  have hq' := (dist_comm z q).trans (Metric.mem_sphere.mp hq)
  exact (midpoint_eq_iff.mp (eq_midpoint_of_dist_eq_half
    (by linarith only [hdist, hp', hq'])
    (by linarith only [hdist, hp', hq'])).symm).symm.trans hx

/-- The signed coordinate perpendicular to a chord, scaled so its normal has unit
coordinate. The first endpoint fixes the sign; its counterclockwise arc is positive. -/
@[expose] noncomputable def chordCoordinate (p q : ℂ) : ℂ →ᵃ[ℝ] ℝ :=
  { toFun := fun x => ((x - midpoint ℝ p q) / (p - midpoint ℝ p q)).im
    linear := Complex.imCLM.toLinearMap.comp
      (LinearMap.mulRight ℝ (p - midpoint ℝ p q)⁻¹)
    map_vadd' := by
      intro x y
      simp only [vadd_eq_add, Complex.add_im, div_eq_mul_inv,
        add_sub_assoc, add_mul, Complex.add_im]
      rfl }

private theorem sub_midpoint_right (p q : ℂ) : q - midpoint ℝ p q = -(p - midpoint ℝ p q) := by
  simp only [right_sub_midpoint, left_sub_midpoint, ← smul_neg, neg_sub]

/-- A circle arc has exactly the sign of its chord's affine coordinate. All real
coordinates are retained, with no angular-span restriction. -/
theorem sbtw_arg_iff_chordCoordinate_pos {z p q x : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hx : x ∈ Metric.sphere z ρ) (hpq : p ≠ q) (hpx : p ≠ x) (hxq : x ≠ q) :
    sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
      ((q - z).arg : Real.Angle) ↔ 0 < chordCoordinate p q x := by
  let m := midpoint ℝ p q
  have hm : m ∈ Metric.ball z ρ := midpoint_mem_ball_of_mem_sphere hp hq hpq
  have hne {w : ℂ} (hw : w ∈ Metric.sphere z ρ) : w - m ≠ 0 := fun h =>
    Set.disjoint_left.mp Metric.sphere_disjoint_ball hw (sub_eq_zero.mp h ▸ hm)
  rw [sbtw_arg_sub_iff_of_mem_ball (Metric.mem_ball_self (dist_nonneg.trans_lt hm)) hm
      hp hx hq hpx hxq hpq,
    sub_midpoint_right, Complex.arg_neg_coe_angle (hne hp),
    ← sbtw_angle_add_right_iff _ _ _ (-((p - m).arg : Real.Angle)), add_neg_cancel,
    add_comm _ (Real.pi : Real.Angle), add_neg_cancel_right, ← sub_eq_add_neg,
    ← Complex.arg_div_coe_angle (hne hx) (hne hp), sbtw_zero_arg_pi_iff]
  rfl

/-- Reversing the oriented chord reverses its affine coordinate. -/
theorem chordCoordinate_swap (p q : ℂ) : chordCoordinate q p = -chordCoordinate p q := by
  ext x
  simp [chordCoordinate, midpoint_comm q p, sub_midpoint_right p q, div_neg]

/-- Offset the chord midpoint in its oriented normal direction. -/
@[expose] noncomputable def chordOffset (p q : ℂ) (t : ℝ) : ℂ :=
  midpoint ℝ p q + t • (Complex.I * (p - midpoint ℝ p q))

/-- A finite collection on the two open arcs of a circle admits arbitrarily small
opposite interior offsets strictly separated from their assigned ports. Either port set
may be empty. The offsets and affine separator are constructed from the circle and gaps. -/
theorem exists_split_offsets_of_circle_gaps {z p q : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (A B : Finset ℂ)
    (hA : ∀ x ∈ A, x ∈ Metric.sphere z ρ ∧
      sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((q - z).arg : Real.Angle))
    (hB : ∀ x ∈ B, x ∈ Metric.sphere z ρ ∧
      sbtw ((q - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((p - z).arg : Real.Angle)) {bound : ℝ} (hbound : 0 < bound) :
    ∃ ε ∈ Set.Ioo 0 bound,
      chordOffset p q ε ∈ Metric.ball z ρ ∧ chordOffset p q (-ε) ∈ Metric.ball z ρ ∧
      chordCoordinate p q (chordOffset p q (-ε)) <
        chordCoordinate p q (chordOffset p q ε) ∧
      (∀ x ∈ A, chordCoordinate p q (chordOffset p q ε) < chordCoordinate p q x) ∧
      (∀ x ∈ B, chordCoordinate p q x < chordCoordinate p q (chordOffset p q (-ε))) := by
  classical
  let m := midpoint ℝ p q
  let n := Complex.I * (p - m)
  let f := chordCoordinate p q
  have hm : m ∈ Metric.ball z ρ := midpoint_mem_ball_of_mem_sphere hp hq hpq
  have hpm : p - m ≠ 0 := fun h =>
    Set.disjoint_left.mp Metric.sphere_disjoint_ball hp (sub_eq_zero.mp h ▸ hm)
  have hsign {a b x : ℂ} (ha : a ∈ Metric.sphere z ρ) (hb : b ∈ Metric.sphere z ρ) (hab : a ≠ b)
      (h : x ∈ Metric.sphere z ρ ∧ sbtw ((a - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((b - z).arg : Real.Angle)) : 0 < chordCoordinate a b x :=
    (sbtw_arg_iff_chordCoordinate_pos ha hb h.1 hab (fun heq => sbtw_irrefl_left (heq ▸ h.2))
      (fun heq => sbtw_irrefl_right (heq ▸ h.2))).mp h.2
  have hneg (x : ℂ) (hx : x ∈ B) : f x < 0 := by
    simpa [f, chordCoordinate_swap p q] using hsign hq hp hpq.symm (hB x hx)
  have hoff (t : ℝ) : chordCoordinate p q (chordOffset p q t) = t := by
    change ((m + t • (Complex.I * (p - m)) - m) / (p - m)).im = t
    rw [add_sub_cancel_left, Complex.real_smul, ← mul_assoc, mul_div_cancel_right₀ _ hpm]
    simp [Complex.mul_im]
  have hpball : ∀ᶠ t in nhds (0 : ℝ), m + t • n ∈ Metric.ball z ρ :=
    (by fun_prop : ContinuousAt (fun t : ℝ => m + t • n) 0).eventually
      (Metric.isOpen_ball.mem_nhds (by simpa using hm))
  have hAP : ∀ᶠ t in nhds (0 : ℝ), ∀ x ∈ A, t < f x :=
    (Filter.eventually_all_finset A).mpr fun x hx =>
      continuousAt_id.eventually_lt continuousAt_const (hsign hp hq hpq (hA x hx))
  have hBP : ∀ᶠ t in nhds (0 : ℝ), ∀ x ∈ B, f x < -t :=
    (Filter.eventually_all_finset B).mpr fun x hx =>
      continuousAt_const.eventually_lt continuousAt_id.neg (by simpa using hneg x hx)
  obtain ⟨δ, hδ, hδlocal⟩ := Metric.eventually_nhds_iff.mp
    (hpball.and (((continuous_neg.tendsto' 0 0 neg_zero).eventually hpball).and (hAP.and hBP)))
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hδ hbound)
  obtain ⟨hεδ, hεbound⟩ := lt_min_iff.mp hεlt
  obtain ⟨ha, hb, hA', hB'⟩ := hδlocal (by rwa [Real.dist_eq, sub_zero, abs_of_pos hε])
  refine ⟨ε, ⟨hε, hεbound⟩, ha, hb, ?_, ?_, ?_⟩ <;> simp only [hoff]
  exacts [by linarith, hA', hB']

private theorem exists_lineMap_eq_of_chordCoordinate_eq_zero {p q x : ℂ}
    (hpq : p ≠ q) (hx : chordCoordinate p q x = 0) :
    ∃ t : ℝ, AffineMap.lineMap p q t = x := by
  let m := midpoint ℝ p q
  have hd : p - m ≠ 0 := fun h => hpq ((left_eq_midpoint_iff (R := ℝ)).mp (sub_eq_zero.mp h))
  let w := (x - m) / (p - m)
  have hreal : w.re • (p - m) + m = x := by
    simpa only [Complex.real_smul, ← Complex.ext (z := w) (w := (w.re : ℂ)) rfl hx, w,
      div_mul_cancel₀ _ hd] using sub_add_cancel x m
  refine ⟨(1 - w.re) / 2, ?_⟩
  rw [← hreal, AffineMap.lineMap_apply_module']
  simp only [m, midpoint_eq_smul_add, invOf_eq_inv]
  module

private theorem lineMap_parameter_nonneg_of_mem_closedBall {z p q : ℂ} {ρ t : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (ht : AffineMap.lineMap p q t ∈ Metric.closedBall z ρ) : 0 ≤ t := by
  by_contra! htneg
  have hρ : ρ ≠ 0 := fun h => hpq (by simp_all)
  let s := -t / (1 - t)
  have hden : 0 < 1 - t := by linarith
  have hs : s ∈ Set.Ioo 0 1 :=
    ⟨div_pos (neg_pos.mpr htneg) hden, (div_lt_one hden).mpr (by linarith)⟩
  have hpar : 1 - (1 - s) * (1 - t) = 0 := by
    simp only [s, sub_mul, div_mul_cancel₀ _ hden.ne']; ring
  have hline : AffineMap.lineMap (AffineMap.lineMap p q t) q s = p := by
    rw [AffineMap.lineMap_lineMap_left, hpar, AffineMap.lineMap_apply_zero]
  have hne : AffineMap.lineMap p q t ≠ q := fun he =>
    (AffineMap.lineMap_eq_right_iff.mp he).elim hpq fun h => by linarith
  have hball := (strictConvex_closedBall ℝ z ρ).openSegment_subset ht
    (Metric.sphere_subset_closedBall hq) hne (lineMap_mem_openSegment ℝ _ _ hs)
  rw [interior_closedBall z hρ, hline] at hball
  exact Set.disjoint_left.mp Metric.sphere_disjoint_ball hp hball

private theorem lineMap_parameter_mem_Icc_of_mem_closedBall {z p q : ℂ} {ρ t : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (ht : AffineMap.lineMap p q t ∈ Metric.closedBall z ρ) : t ∈ Set.Icc 0 1 := by
  have hright := lineMap_parameter_nonneg_of_mem_closedBall hq hp hpq.symm
    ((AffineMap.lineMap_apply_one_sub q p t).symm ▸ ht)
  exact ⟨lineMap_parameter_nonneg_of_mem_closedBall hp hq hpq ht, by linarith⟩

/-- Two chords with four distinct endpoints on the same circle meet in their open
segments precisely when exactly one endpoint of the second chord lies in the strict
oriented arc from the first endpoint of the first chord to its other endpoint. -/
theorem circle_chord_inter_iff_alternates {z p q x y : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hx : x ∈ Metric.sphere z ρ) (hy : y ∈ Metric.sphere z ρ)
    (hpq : p ≠ q) (hxy : x ≠ y)
    (hpx : p ≠ x) (hxq : x ≠ q) (hpy : p ≠ y) (hyq : y ≠ q) :
    (openSegment ℝ p q ∩ openSegment ℝ x y).Nonempty ↔
      Xor (sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
          ((q - z).arg : Real.Angle))
        (sbtw ((p - z).arg : Real.Angle) ((y - z).arg : Real.Angle)
          ((q - z).arg : Real.Angle)) := by
  rw [sbtw_arg_iff_chordCoordinate_pos hp hq hx hpq hpx hxq,
    sbtw_arg_iff_chordCoordinate_pos hp hq hy hpq hpy hyq]
  let f := chordCoordinate p q
  have hρ : ρ ≠ 0 := fun h => hpq (by simp_all)
  have inside {a b : ℂ} (ha : a ∈ Metric.sphere z ρ) (hb : b ∈ Metric.sphere z ρ)
      (hab : a ≠ b) {w : ℂ} (hw : w ∈ openSegment ℝ a b) : w ∈ Metric.ball z ρ :=
    interior_closedBall z hρ ▸ (strictConvex_closedBall ℝ z ρ).openSegment_subset
      (Metric.sphere_subset_closedBall ha) (Metric.sphere_subset_closedBall hb) hab hw
  have param_Ioo {w : ℂ} {t : ℝ} (hwt : AffineMap.lineMap p q t = w)
      (hwb : w ∈ Metric.closedBall z ρ) (hpw : p ≠ w) (hwq : w ≠ q) : t ∈ Set.Ioo 0 1 :=
    have ht := lineMap_parameter_mem_Icc_of_mem_closedBall hp hq hpq (hwt ▸ hwb)
    ⟨ht.1.lt_of_ne fun he => hpw (by simpa [← he] using hwt),
      ht.2.lt_of_ne fun he => hwq (by simpa [he] using hwt.symm)⟩
  have f_ne_zero {w : ℂ} (hw : w ∈ Metric.sphere z ρ) (hpw : p ≠ w) (hwq : w ≠ q) :
      f w ≠ 0 := fun hf =>
    let ⟨_, hwt⟩ := exists_lineMap_eq_of_chordCoordinate_eq_zero hpq hf
    Set.disjoint_left.mp Metric.sphere_disjoint_ball hw (hwt ▸ inside hp hq hpq
      (lineMap_mem_openSegment ℝ _ _ (param_Ioo hwt (Metric.sphere_subset_closedBall hw) hpw hwq)))
  have left_zero {a b : ℂ} (hab : a ≠ b) : chordCoordinate a b a = 0 := by
    have hd : a - midpoint ℝ a b ≠ 0 := fun he =>
      hab ((left_eq_midpoint_iff (R := ℝ)).mp (sub_eq_zero.mp he))
    simpa only [chordCoordinate, AffineMap.coe_mk, div_self hd] using Complex.one_im
  have himage : f '' openSegment ℝ p q = {0} := by
    rw [image_openSegment ℝ f, left_zero hpq,
      show f q = 0 by simpa [f, chordCoordinate_swap p q] using left_zero hpq.symm,
      openSegment_same]
  change _ ↔ Xor (0 < f x) (0 < f y)
  rw [← Cslib.zero_mem_openSegment_iff_xor_pos (f_ne_zero hx hpx hxq)
    (f_ne_zero hy hpy hyq), ← image_openSegment ℝ f]
  refine ⟨fun ⟨w, hwpq, hwxy⟩ => ⟨w, hwxy, himage.subset (Set.mem_image_of_mem f hwpq)⟩,
    fun ⟨w, hw, hf⟩ => ?_⟩
  have hb := inside hx hy hxy hw
  obtain ⟨_, hwt⟩ := exists_lineMap_eq_of_chordCoordinate_eq_zero hpq hf
  exact ⟨w, hwt ▸ lineMap_mem_openSegment ℝ _ _ (param_Ioo hwt (Metric.ball_subset_closedBall hb)
    (fun he => Set.disjoint_left.mp Metric.sphere_disjoint_ball hp (he ▸ hb))
    (fun he => Set.disjoint_left.mp Metric.sphere_disjoint_ball hq (he ▸ hb))), hw⟩

end Cslib.Polygonal

/-! ### Gaps separating two finite circular blocks -/

namespace Cslib.Polygonal

open Set

/-- Two finite linearly ordered blocks in one open turn admit an intervening cut,
even when either block is empty. The original cut is retained. -/
theorem exists_gap_between_finite_blocks (A B : Finset ℂ) (θ : ℂ → ℝ) (cut : ℝ)
    (hA : ∀ x ∈ A, θ x ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hB : ∀ x ∈ B, θ x ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, θ x < θ y) :
    ∃ gap ∈ Set.Ioo cut (cut + 2 * Real.pi),
      (∀ x ∈ A, θ x < gap) ∧ (∀ y ∈ B, gap < θ y) := by
  classical
  let L := insert cut (A.image θ)
  let U := insert (cut + 2 * Real.pi) (B.image θ)
  have hL : L.Nonempty := ⟨cut, Finset.mem_insert_self _ _⟩
  have hU : U.Nonempty := ⟨cut + 2 * Real.pi, Finset.mem_insert_self _ _⟩
  obtain ⟨gap, hlo, hhi⟩ := exists_between <|
    (Finset.sup'_lt_iff hL (f := id)).mpr fun a ha =>
      (Finset.lt_inf'_iff hU (f := id)).mpr fun b hb => by
        simp only [L, U, Finset.mem_insert, Finset.mem_image] at ha hb
        rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
        exacts [lt_add_of_pos_right _ Real.two_pi_pos, (hB y hy).1, (hA x hx).2, hAB x hx y hy]
  exact ⟨gap,
    ⟨(Finset.le_sup' id (Finset.mem_insert_self _ _)).trans_lt hlo,
      hhi.trans_le (Finset.inf'_le id (Finset.mem_insert_self _ _))⟩,
    fun x hx => (Finset.le_sup' id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem θ hx))).trans_lt hlo,
    fun y hy => hhi.trans_le
      (Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem θ hy)))⟩

/-- Boundary point with the prescribed real angle representative and radius. -/
@[expose] noncomputable def circlePoint (z : ℂ) (ρ θ : ℝ) : ℂ :=
  z + (ρ : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)

/-- The parameterized circle point lies on its actual real metric sphere. -/
theorem circlePoint_mem_sphere (z : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    circlePoint z ρ θ ∈ Metric.sphere z ρ := by
  rw [Metric.mem_sphere, dist_eq_norm, circlePoint, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hρ, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.norm_cos_add_sin_mul_I, mul_one]

/-- The point's literal argument is the prescribed angle, without a principal-cut
restriction on the real representative. -/
theorem arg_circlePoint_sub (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ((circlePoint z ρ θ - z).arg : Real.Angle) = (θ : Real.Angle) := by
  rw [circlePoint, add_sub_cancel_left]
  simpa only [Real.Angle.cos_coe, Real.Angle.sin_coe] using
    Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ (θ : Real.Angle)

/-- Two finite contiguous blocks on a real circle supply their own two separating
gap points. The input records only their actual angle representatives and order.
It supplies no geometric separator, center or connector. -/
theorem exists_circle_gaps_of_finite_blocks {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (A B : Finset ℂ) (θ : ℂ → ℝ) (cut : ℝ)
    (hA : ∀ x ∈ A, x ∈ Metric.sphere z ρ ∧
      θ x ∈ Set.Ioo cut (cut + 2 * Real.pi) ∧
      ((x - z).arg : Real.Angle) = (θ x : Real.Angle))
    (hB : ∀ x ∈ B, x ∈ Metric.sphere z ρ ∧
      θ x ∈ Set.Ioo cut (cut + 2 * Real.pi) ∧
      ((x - z).arg : Real.Angle) = (θ x : Real.Angle))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, θ x < θ y) :
    ∃ gap ∈ Set.Ioo cut (cut + 2 * Real.pi),
      ∃ p ∈ Metric.sphere z ρ, ∃ q ∈ Metric.sphere z ρ,
      ((p - z).arg : Real.Angle) = (cut : Real.Angle) ∧
      ((q - z).arg : Real.Angle) = (gap : Real.Angle) ∧ p ≠ q ∧
      (∀ x ∈ A, θ x < gap) ∧ (∀ x ∈ B, gap < θ x) ∧
      (∀ x ∈ A, sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((q - z).arg : Real.Angle)) ∧
      (∀ x ∈ B, sbtw ((q - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((p - z).arg : Real.Angle)) := by
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨gap, hgap, hAgap, hBgap⟩ := exists_gap_between_finite_blocks A B θ cut
    (fun x hx => (hA x hx).2.1) (fun x hx => (hB x hx).2.1) hAB
  refine ⟨gap, hgap, circlePoint z ρ cut, circlePoint_mem_sphere z hρ.le cut,
    circlePoint z ρ gap, circlePoint_mem_sphere z hρ.le gap,
    arg_circlePoint_sub z hρ cut, arg_circlePoint_sub z hρ gap, ?_, hAgap, hBgap, ?_, ?_⟩
  · intro heq
    have hang := congrArg (fun x : ℂ => ((x - z).arg : Real.Angle)) heq
    rw [arg_circlePoint_sub z hρ, arg_circlePoint_sub z hρ] at hang
    exact hgap.1.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 2 * Real.pi)
      ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hgap.1.le, hgap.2⟩).mp hang)
  · intro x hx
    rw [arg_circlePoint_sub z hρ, arg_circlePoint_sub z hρ, (hA x hx).2.2]
    exact sbtw_angle_of_lt_of_span_lt (hA x hx).2.1.1 (hAgap x hx) (by linarith [hgap.2])
  · intro x hx
    rw [arg_circlePoint_sub z hρ, arg_circlePoint_sub z hρ, (hB x hx).2.2]
    simpa only [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero] using
      sbtw_angle_of_lt_of_span_lt (hBgap x hx) (hB x hx).2.1.2
        (by linarith [hgap.1])

/-- An angle lift identifies the circle point with a real multiple of its direction. -/
theorem circlePoint_of_arg {u : ℂ} (z : ℂ) (s φ : ℝ)
    (hφ : (u.arg : Real.Angle) = φ) :
    circlePoint z (s * ‖u‖) φ = z + s • u := by
  have hc : Real.cos u.arg = Real.cos φ := by
    simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos hφ
  have hs : Real.sin u.arg = Real.sin φ := by
    simpa only [Real.Angle.sin_coe] using congrArg Real.Angle.sin hφ
  rw [circlePoint, ← hc, ← hs, Complex.ofReal_mul, mul_assoc, Complex.ofReal_cos,
    Complex.ofReal_sin, Complex.norm_mul_cos_add_sin_mul_I, Complex.real_smul]

private theorem im_circlePoint_div {u : ℂ} (hu : u ≠ 0) (z : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (θ φ : ℝ) (hφ : (u.arg : Real.Angle) = φ) :
    ((circlePoint z ρ θ - z) / u).im = ρ / ‖u‖ * Real.sin (θ - φ) := by
  have hdist : ‖circlePoint z ρ θ - z‖ = ρ := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using circlePoint_mem_sphere z hρ.le θ
  have harg := Complex.arg_div_coe_angle (norm_pos_iff.mp (hdist.symm ▸ hρ)) hu
  rw [arg_circlePoint_sub z hρ θ, hφ, ← Real.Angle.coe_sub] at harg
  have he : Real.sin ((circlePoint z ρ θ - z) / u).arg = Real.sin (θ - φ) := by
    simpa only [Real.Angle.sin_coe] using congrArg Real.Angle.sin harg
  rw [← he, ← Complex.norm_mul_sin_arg, norm_div, hdist]

private theorem exists_circle_point_near_end (z : ℂ) (ρ α β : ℝ) (hαβ : α < β)
    (endTag : Bool) {ε : ℝ} (hε : 0 < ε) :
    let φ := if endTag then β else α
    ∃ θ ∈ Ioo α β, |θ - φ| < Real.pi ∧
      circlePoint z ρ θ ∈ Metric.ball (circlePoint z ρ φ) ε := by
  let φ := if endTag then β else α
  have hcont : Continuous (circlePoint z ρ) := by unfold circlePoint; fun_prop
  have hφ : φ ∈ closure (Ioo α β) := by
    rw [closure_Ioo hαβ.ne]
    cases endTag
    exacts [⟨le_rfl, hαβ.le⟩, ⟨hαβ.le, le_rfl⟩]
  obtain ⟨θ, hθ, hbetween⟩ := mem_closure_iff.mp hφ
    ((circlePoint z ρ) ⁻¹' Metric.ball (circlePoint z ρ φ) ε ∩ Metric.ball φ Real.pi)
    ((Metric.isOpen_ball.preimage hcont).inter Metric.isOpen_ball)
    ⟨Metric.mem_ball_self hε, Metric.mem_ball_self Real.pi_pos⟩
  exact ⟨θ, hbetween, by simpa only [Metric.mem_ball, Real.dist_eq] using hθ.2, hθ.1⟩

/-- Near an endpoint angle of an open sector, the same circle has points on the
corresponding side of the oriented radial line. The upper endpoint uses the right
side and the lower endpoint uses the left side. -/
theorem exists_circlePoint_near_sector_end_on_side {u : ℂ} (hu : u ≠ 0) (z : ℂ)
    {ρ α β : ℝ} (hρ : 0 < ρ) (hab : α < β) (upper : Bool)
    (harg : (u.arg : Real.Angle) = ((if upper then β else α : ℝ) : Real.Angle))
    {ε : ℝ} (hε : 0 < ε) :
    let φ := if upper then β else α
    ∃ θ ∈ Set.Ioo α β, circlePoint z ρ θ ∈ Metric.ball (circlePoint z ρ φ) ε ∧
      0 < ((circlePoint z ρ θ - z) / u).im * (if upper then -1 else 1) := by
  let φ := if upper then β else α
  obtain ⟨θ, hθ, hdiff, hball⟩ := exists_circle_point_near_end z ρ α β hab upper hε
  refine ⟨θ, hθ, hball, ?_⟩
  rw [im_circlePoint_div hu z hρ θ φ harg]
  have hquot := div_pos hρ (norm_pos_iff.mpr hu)
  cases upper
  · exact mul_pos (mul_pos hquot (Real.sin_pos_of_pos_of_lt_pi
      (sub_pos.mpr hθ.1) (abs_lt.mp hdiff).2)) one_pos
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hquot
      (Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hθ.2) (abs_lt.mp hdiff).1))
      (by norm_num)

end Cslib.Polygonal

/-! ### Connector insertion in a prescribed circle gap -/

namespace Cslib.Polygonal

private theorem same_gap_origin {p q t x y : Real.Angle}
    (hx : sbtw p x q) (hy : sbtw p y q) (ht : sbtw q t p) :
    sbtw t x y ↔ sbtw p x y := by
  have forward {x y : Real.Angle} (hy : sbtw p y q) (hxy : sbtw p x y) : sbtw t x y :=
    ((hy.cyclic_left.trans_left ht).cyclic_left).trans_left hxy
  refine ⟨fun h => sbtw_iff_not_btw.mpr fun hbad => h.not_sbtw
    (forward hx (hbad.cyclic_right.sbtw_of_not_btw fun hother => by
      rcases hbad.cyclic_right.antisymm hother with rfl | rfl | rfl
      exacts [sbtw_irrefl_left hy, sbtw_irrefl_right h, sbtw_irrefl_left hx])).cyclic_left,
    forward hy⟩

/-- Reversing the chord interchanges positive and negative normal offsets. -/
theorem chordOffset_swap (p q : ℂ) (t : ℝ) :
    chordOffset q p t = chordOffset p q (-t) := by
  simp only [chordOffset, midpoint_comm q p, sub_midpoint_right p q, mul_neg, smul_neg, neg_smul]

private theorem normal_complementary {p q : ℂ} (hpq : p ≠ q) :
    sbtw ((q - midpoint ℝ p q).arg : Real.Angle)
      ((-(Complex.I * (p - midpoint ℝ p q))).arg : Real.Angle)
      ((p - midpoint ℝ p q).arg : Real.Angle) := by
  have hd : p - midpoint ℝ p q ≠ 0 := fun h => hpq
    ((left_eq_midpoint_iff (R := ℝ)).mp (sub_eq_zero.mp h))
  rw [sub_midpoint_right, Complex.arg_neg_coe_angle hd, ← neg_mul,
    Complex.arg_mul_coe_angle (neg_ne_zero.mpr Complex.I_ne_zero) hd, Complex.arg_neg_I]
  simpa only [zero_add, Real.Angle.coe_zero,
    add_comm (Real.pi : Real.Angle) ((p - midpoint ℝ p q).arg : Real.Angle)] using
    (sbtw_angle_add_right_iff (Real.pi : Real.Angle) (-(Real.pi / 2) : ℝ) 0
      ((p - midpoint ℝ p q).arg : Real.Angle)).mpr
      (sbtw_angle_of_lt_of_span_lt (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0)
        Real.pi_pos (by linarith [Real.pi_pos])).cyclic_right

/-- At all sufficiently small offsets, the connector's outgoing direction has the
same position relative to two ports as the specified start of their circular block.
The strict circle gaps supply this position; no connector-order premise is used. -/
theorem eventually_connector_order_of_circle_arc {z p q x y : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hx : x ∈ Metric.sphere z ρ) (hy : y ∈ Metric.sphere z ρ)
    (hpq : p ≠ q) (hxy : x ≠ y)
    (hpxq : sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
      ((q - z).arg : Real.Angle))
    (hpyq : sbtw ((p - z).arg : Real.Angle) ((y - z).arg : Real.Angle)
      ((q - z).arg : Real.Angle)) :
    ∀ᶠ t in nhds (0 : ℝ),
      sbtw ((-(Complex.I * (p - midpoint ℝ p q))).arg : Real.Angle)
        ((x - chordOffset p q t).arg : Real.Angle)
        ((y - chordOffset p q t).arg : Real.Angle) ↔
      sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((y - z).arg : Real.Angle) := by
  let m := midpoint ℝ p q
  let n := Complex.I * (p - m)
  have h0 : chordOffset p q 0 = m := by simp [chordOffset, m]
  have hm : m ∈ Metric.ball z ρ := midpoint_mem_ball_of_mem_sphere hp hq hpq
  have hρ : 0 < ρ := (dist_nonneg : 0 ≤ dist m z).trans_lt hm
  have hpx : p ≠ x := fun h => sbtw_irrefl_left (h ▸ hpxq)
  have hpy : p ≠ y := fun h => sbtw_irrefl_left (h ▸ hpyq)
  have hxmid := (sbtw_arg_sub_iff_of_mem_ball (Metric.mem_ball_self hρ) hm
    hp hx hq hpx (fun h => sbtw_irrefl_right (h ▸ hpxq)) hpq).mp hpxq
  have hymid := (sbtw_arg_sub_iff_of_mem_ball (Metric.mem_ball_self hρ) hm
    hp hy hq hpy (fun h => sbtw_irrefl_right (h ▸ hpyq)) hpq).mp hpyq
  have ht : sbtw ((q - m).arg : Real.Angle) ((-n).arg : Real.Angle)
      ((p - m).arg : Real.Angle) := normal_complementary hpq
  have hcont (w : ℂ) (hw : w ∈ Metric.sphere z ρ) :
      ContinuousAt (fun t : ℝ => ((w - chordOffset p q t).arg : Real.Angle)) 0 :=
    ContinuousAt.comp (g := fun u : ℂ => (u.arg : Real.Angle))
      (f := fun t : ℝ => w - chordOffset p q t)
      (Complex.continuousAt_arg_coe_angle fun h => Set.disjoint_left.mp Metric.sphere_disjoint_ball
        hw ((sub_eq_zero.mp (by rwa [h0] at h)).symm ▸ hm))
      (by
        unfold chordOffset
        fun_prop)
  have horder := (same_gap_origin hxmid hymid ht).trans
    (sbtw_arg_sub_iff_of_mem_ball hm (Metric.mem_ball_self hρ) hp hx hy hpx hxy hpy)
  refine (eventually_sbtw_angle_iff (f := fun _ : ℝ => ((-n).arg : Real.Angle))
    continuousAt_const (hcont x hx) (hcont y hy)
    (fun h => ht.not_sbtw ((h0 ▸ h) ▸ hxmid))
    (by simpa [h0] using mt (arg_sub_injective_on_sphere hm hx hy) hxy)
    (fun h => ht.not_sbtw ((h0 ▸ h) ▸ hymid))).mono fun t ht' =>
      ht'.trans (by simpa [h0, n] using horder)

/-- Finite circle gaps determine two separated interior fans and a connector in the
exact complementary gap at each center. Empty blocks impose no spurious order condition.
All separation and connector orders are proved from the two actual circle arcs. -/
theorem exists_split_fans_of_circle_gaps {z p q : ℂ} {ρ : ℝ}
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (A B : Finset ℂ)
    (hA : ∀ x ∈ A, x ∈ Metric.sphere z ρ ∧
      sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((q - z).arg : Real.Angle))
    (hB : ∀ x ∈ B, x ∈ Metric.sphere z ρ ∧
      sbtw ((q - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((p - z).arg : Real.Angle)) :
    ∃ a ∈ Metric.ball z ρ, ∃ b ∈ Metric.ball z ρ,
      chordCoordinate p q b < chordCoordinate p q a ∧
      (∀ x ∈ A, chordCoordinate p q a < chordCoordinate p q x) ∧
      (∀ x ∈ B, chordCoordinate p q x < chordCoordinate p q b) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (sbtw ((b - a).arg : Real.Angle) ((x - a).arg : Real.Angle)
          ((y - a).arg : Real.Angle) ↔
        sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
          ((y - z).arg : Real.Angle))) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        (sbtw ((a - b).arg : Real.Angle) ((x - b).arg : Real.Angle)
          ((y - b).arg : Real.Angle) ↔
        sbtw ((q - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
          ((y - z).arg : Real.Angle))) := by
  classical
  let n := Complex.I * (p - midpoint ℝ p q)
  have hqn : -(Complex.I * (q - midpoint ℝ q p)) = n := by
    simp only [midpoint_comm q p, sub_midpoint_right p q, mul_neg, neg_neg, n]
  have hleft : ∀ᶠ t in nhds (0 : ℝ), ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (sbtw ((-n).arg : Real.Angle) ((x - chordOffset p q t).arg : Real.Angle)
        ((y - chordOffset p q t).arg : Real.Angle) ↔
      sbtw ((p - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((y - z).arg : Real.Angle)) := by
    simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
    exact fun x hx y hy hxy => eventually_connector_order_of_circle_arc hp hq (hA x hx).1
      (hA y hy).1 hpq hxy (hA x hx).2 (hA y hy).2
  have hright : ∀ᶠ t in nhds (0 : ℝ), ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      (sbtw (n.arg : Real.Angle) ((x - chordOffset p q (-t)).arg : Real.Angle)
        ((y - chordOffset p q (-t)).arg : Real.Angle) ↔
      sbtw ((q - z).arg : Real.Angle) ((x - z).arg : Real.Angle)
        ((y - z).arg : Real.Angle)) := by
    simp only [Filter.eventually_all_finset, Filter.eventually_imp_distrib_left]
    exact fun x hx y hy hxy => by
      simpa only [hqn, chordOffset_swap p q] using eventually_connector_order_of_circle_arc hq hp
        (hB x hx).1 (hB y hy).1 hpq.symm hxy (hB x hx).2 (hB y hy).2
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp (hleft.and hright)
  obtain ⟨ε, hε, ha, hb, hsep, hpa, hpb⟩ :=
    exists_split_offsets_of_circle_gaps hp hq hpq A B hA hB hδ
  obtain ⟨hAorder, hBorder⟩ := hlocal (y := ε)
    (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hε.1] using hε.2)
  refine ⟨chordOffset p q ε, ha, chordOffset p q (-ε), hb, hsep, hpa, hpb, ?_, ?_⟩
  · rwa [show chordOffset p q (-ε) - chordOffset p q ε = (2 * ε) • (-n) by
      dsimp only [chordOffset, n]
      module, Complex.real_smul, Complex.arg_ofReal_mul (mul_pos two_pos hε.1) _]
  · rwa [show chordOffset p q ε - chordOffset p q (-ε) = (2 * ε) • n by
      dsimp only [chordOffset, n]
      module, Complex.real_smul, Complex.arg_ofReal_mul (mul_pos two_pos hε.1) _]

/-- Two finite consecutive blocks of actual circle ports determine separated interior
fans and a straight connector in their prescribed insertion slots. Only the actual
circle, its port order and its specified cut are inputs; all gap points, centers,
the affine separator and connector order are chosen and proved internally. -/
theorem exists_split_fans_of_finite_blocks {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (A B : Finset ℂ) (θ : ℂ → ℝ) (cut : ℝ)
    (hA : ∀ x ∈ A, x ∈ Metric.sphere z ρ ∧
      θ x ∈ Set.Ioo cut (cut + 2 * Real.pi) ∧
      ((x - z).arg : Real.Angle) = (θ x : Real.Angle))
    (hB : ∀ x ∈ B, x ∈ Metric.sphere z ρ ∧
      θ x ∈ Set.Ioo cut (cut + 2 * Real.pi) ∧
      ((x - z).arg : Real.Angle) = (θ x : Real.Angle))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, θ x < θ y) :
    ∃ a ∈ Metric.ball z ρ, ∃ b ∈ Metric.ball z ρ, ∃ f : ℂ →ᵃ[ℝ] ℝ,
      f b < f a ∧ (∀ x ∈ A, f a < f x) ∧ (∀ x ∈ B, f x < f b) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        (sbtw ((b - a).arg : Real.Angle) ((x - a).arg : Real.Angle)
          ((y - a).arg : Real.Angle) ↔ θ x < θ y)) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        (sbtw ((a - b).arg : Real.Angle) ((x - b).arg : Real.Angle)
          ((y - b).arg : Real.Angle) ↔ θ x < θ y)) := by
  obtain ⟨gap, hgap, p, hp, q, hq, hpangle, hqangle, hpq, _, hBgap, hAgaps, hBgaps⟩ :=
    exists_circle_gaps_of_finite_blocks hρ A B θ cut hA hB hAB
  obtain ⟨a, ha, b, hb, hsep, hpa, hpb, horderA, horderB⟩ :=
    exists_split_fans_of_circle_gaps hp hq hpq A B
      (fun x hx => ⟨(hA x hx).1, hAgaps x hx⟩) (fun x hx => ⟨(hB x hx).1, hBgaps x hx⟩)
  refine ⟨a, ha, b, hb, chordCoordinate p q, hsep, hpa, hpb, fun x hx y hy hxy => ?_,
    fun x hx y hy hxy => ?_⟩
  · simpa only [hpangle, (hA x hx).2.2, (hA y hy).2.2] using
      (horderA x hx y hy hxy).trans (by
        rw [hpangle, (hA x hx).2.2, (hA y hy).2.2]
        exact sbtw_angle_cut_iff_lt (hA x hx).2.1 (hA y hy).2.1)
  · simpa only [hqangle, (hB x hx).2.2, (hB y hy).2.2] using
      (horderB x hx y hy hxy).trans (by
        rw [hqangle, (hB x hx).2.2, (hB y hy).2.2]
        exact sbtw_angle_cut_iff_lt ⟨hBgap x hx, by linarith [(hB x hx).2.1.2, hgap.1]⟩
          ⟨hBgap y hy, by linarith [(hB y hy).2.1.2, hgap.1]⟩)

end Cslib.Polygonal

/-! ### Real representatives of a finite directed circular order -/

namespace Cslib.Polygonal

/-- Choose one open turn of real representatives for a finite clockwise enumeration.
Only the circular order at its specified last entry is needed. -/
theorem exists_reverse_ordered_angle_lift (n : ℕ) (dir : Fin (n + 1) → Real.Angle)
    (hinj : Function.Injective dir)
    (horder : ∀ i j, i ≠ Fin.last n → j ≠ Fin.last n → i ≠ j →
      (sbtw (dir (Fin.last n)) (dir i) (dir j) ↔ j.val < i.val)) :
    ∃ cut : ℝ, ∃ L : Real.Angle → ℝ,
      (∀ i, L (dir i) ∈ Set.Ioo cut (cut + 2 * Real.pi)) ∧
      (∀ φ, (L φ : Real.Angle) = φ) ∧
      (∀ i j, L (dir i) < L (dir j) ↔ j.val < i.val) := by
  classical
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let base := (dir (Fin.last n)).toReal
  let L : Real.Angle → ℝ := fun φ => (AddCircle.equivIco (2 * Real.pi) base φ).val
  have hcoe (φ : Real.Angle) : (L φ : Real.Angle) = φ := AddCircle.coe_equivIco
  have hmem (φ : Real.Angle) : L φ ∈ Set.Ico base (base + 2 * Real.pi) :=
    (AddCircle.equivIco (2 * Real.pi) base φ).property
  have ho : L (dir (Fin.last n)) = base := by
    conv_lhs => rw [← Real.Angle.coe_toReal (dir (Fin.last n))]
    exact AddCircle.equivIco_coe_of_mem (p := 2 * Real.pi) (a := base)
      ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hstrict (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : base < L (dir i) :=
    lt_of_le_of_ne (hmem _).1 fun heq => hi (hinj (by
      rw [← hcoe (dir i), ← hcoe (dir (Fin.last n)), ho, heq]))
  let M := Finset.univ.sup' Finset.univ_nonempty fun i => L (dir i)
  have hM : M < base + 2 * Real.pi := (Finset.sup'_lt_iff _).mpr fun i _ => (hmem (dir i)).2
  refine ⟨base - (base + 2 * Real.pi - M) / 2, L, fun i =>
    ⟨by linarith [(hmem (dir i)).1],
      by linarith [Finset.le_sup' (fun i => L (dir i)) (Finset.mem_univ i)]⟩, hcoe, fun i j => ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · simp
  rcases eq_or_ne i (Fin.last n) with rfl | hi
  · rw [ho]
    exact iff_of_true (hstrict j (Ne.symm hij)) (Fin.lt_last_iff_ne_last.mpr (Ne.symm hij))
  rcases eq_or_ne j (Fin.last n) with rfl | hj
  · rw [ho]
    exact iff_of_false (not_lt.mpr (hmem _).1) (not_lt.mpr (Fin.le_last i))
  rw [← horder i j hi hj hij]
  simpa only [hcoe, ← ho] using
    (sbtw_angle_cut_iff_lt ⟨hstrict i hi, (hmem _).2⟩ ⟨hstrict j hj, (hmem _).2⟩).symm

end Cslib.Polygonal
