/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SegmentArrangement
import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The support of a plane polygonal drawing

The support contains every edge route and every declared vertex, including isolates.
It is compact. At an interior point of any listed segment of an embedding, a sufficiently
small ball meets the drawing in exactly the diameter along that segment's line.
The connected components of the complement in that ball are determined by the side
of the oriented segment. Each side stays in one component of the whole plane complement
along the segment's interior.

## Main results

* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_segment_ball_support_eq`.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_segment_ball_component_eq`.
* `Cslib.Complexity.Graph.PolygonalDrawing.IsEmbedding.exists_component_along_segment_side`.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Set Cslib.Polygonal
open scoped Topology

variable {G : Graph} (D : PolygonalDrawing G)

/-- The support is compact even if the drawing is empty or has isolated vertices. -/
theorem isCompact_support : IsCompact D.support :=
  (G.vertices.finite_toSet.image D.vertex).isCompact.union
    (isCompact_iUnion fun e => (D.route e).isCompact_support)

/-- A small ball can meet the drawing only at its center or on segments containing the center.
This includes the case of a declared isolated vertex. -/
theorem exists_support_ball_only_incident (z : ℂ) :
    ∃ R > 0, ∀ w ∈ Metric.ball z R, w ∈ D.support →
      w = z ∨ ∃ i : D.SegmentIndex,
        w ∈ segment ℝ (D.segmentStart i) (D.segmentFinish i) ∧
        z ∈ segment ℝ (D.segmentStart i) (D.segmentFinish i) := by
  let vertices := {v // v ∈ G.vertices}
  let _ : Finite vertices := G.vertices.finite_toSet.to_subtype
  let A : D.SegmentIndex ⊕ vertices → ℂ := Sum.elim D.segmentStart (D.vertex ∘ Subtype.val)
  let B : D.SegmentIndex ⊕ vertices → ℂ := Sum.elim D.segmentFinish (D.vertex ∘ Subtype.val)
  obtain ⟨R, hR, hlocal⟩ := exists_ball_only_incident_segments A B z
  refine ⟨R, hR, fun w hw hs => ?_⟩
  rcases hs with ⟨v, hv, rfl⟩ | he
  · have hz : z ∈ segment ℝ (D.vertex v) (D.vertex v) :=
      hlocal (.inr ⟨v, hv⟩) _ hw (left_mem_segment ℝ _ _)
    exact Or.inl ((by simpa only [segment_same, mem_singleton_iff] using hz : z = D.vertex v).symm)
  · obtain ⟨e, h⟩ := mem_iUnion.mp he
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact Or.inr ⟨⟨e, i⟩, hi, hlocal (.inl ⟨e, i⟩) w hw hi⟩

/-- Around a strict segment-interior parameter, the entire embedded graph agrees with
the supporting line inside a ball of positive radius. -/
theorem IsEmbedding.exists_segment_ball_support_eq {D : PolygonalDrawing G} (hD : D.IsEmbedding)
    (i : D.SegmentIndex) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let z := (D.route i.1).eval i.2 t
    ∃ ε > 0, Metric.ball z ε ∩ D.support = Metric.ball z ε ∩
      range (AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) : ℝ → ℂ) := by
  classical
  let z := (D.route i.1).eval i.2 t
  let a := D.segmentStart i
  let b := D.segmentFinish i
  obtain ⟨δ, hδ, hlocal⟩ := D.exists_support_ball_only_incident z
  have hd : 0 < dist a b := dist_pos.mpr ((hD.simple i.1).segment_ne i.2)
  let radius := min t (1 - t) * dist a b
  have hr : 0 < radius := mul_pos (lt_min ht.1 (sub_pos.mpr ht.2)) hd
  let ε := min δ radius
  refine ⟨ε, lt_min hδ hr, Set.Subset.antisymm ?_ ?_⟩
  · rintro w ⟨hw, hs⟩
    rcases hlocal w (Metric.ball_subset_ball (min_le_left _ _) hw) hs with
      rfl | ⟨⟨e, j⟩, hj, hz⟩
    · exact ⟨hw, ⟨t, rfl⟩⟩
    · have hidx : i = (⟨e, j⟩ : D.SegmentIndex) := by
        by_contra hne
        exact hD.segment_interior_disjoint i ⟨e, j⟩ (Ne.symm hne) t ht hz
      have hseg : w ∈ segment ℝ a b := by
        change w ∈ segment ℝ (D.segmentStart i) (D.segmentFinish i)
        rwa [hidx]
      rw [segment_eq_image_lineMap] at hseg
      exact ⟨hw, image_subset_range _ _ hseg⟩
  · rintro w ⟨hw, ⟨s, rfl⟩⟩
    have hdist : dist (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) < radius :=
      (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
    rw [dist_lineMap_lineMap, Real.dist_eq] at hdist
    have hs := abs_lt.mp ((mul_lt_mul_iff_of_pos_right hd).mp hdist)
    have hs' : s ∈ Icc 0 1 := ⟨by linarith [hs.1, min_le_left t (1 - t)],
      by linarith [hs.2, min_le_right t (1 - t)]⟩
    exact ⟨hw, Or.inr (mem_iUnion.mpr ⟨i.1, (D.route i.1).at_mem_support i.2 hs'⟩)⟩

/-- The imaginary coordinate after translating to the segment start and taking the segment
vector as the positive real axis. Positive values lie to the left of the segment. -/
@[expose] noncomputable def segmentSide (i : D.SegmentIndex) (w : ℂ) : ℝ :=
  ((w - D.segmentStart i) / (D.segmentFinish i - D.segmentStart i)).im

/-- The normalized side coordinate vanishes exactly on the supporting line. -/
theorem mem_range_lineMap_iff_side_eq_zero (i : D.SegmentIndex)
    (hne : D.segmentFinish i ≠ D.segmentStart i) (w : ℂ) :
    w ∈ range (AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) : ℝ → ℂ) ↔
      D.segmentSide i w = 0 := by
  let a := D.segmentStart i
  let b := D.segmentFinish i
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne
  change w ∈ range (AffineMap.lineMap a b : ℝ → ℂ) ↔ ((w - a) / (b - a)).im = 0
  constructor
  · rintro ⟨s, rfl⟩
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, Complex.real_smul,
      mul_div_cancel_right₀ _ hd, Complex.ofReal_im]
  · intro hw
    let c := (w - a) / (b - a)
    have hc : (c.re : ℂ) = c := Complex.ext rfl (Complex.ofReal_im c.re ▸ hw.symm)
    refine ⟨c.re, ?_⟩
    rw [AffineMap.lineMap_apply_module', Complex.real_smul, hc]
    exact congrArg (· + a) (div_mul_cancel₀ (w - a) hd) |>.trans (sub_add_cancel w a)

private theorem convex_segmentSide (i : D.SegmentIndex) :
    Convex ℝ {w | 0 < D.segmentSide i w} ∧ Convex ℝ {w | D.segmentSide i w < 0} := by
  let d := D.segmentFinish i - D.segmentStart i
  let im (w : ℂ) := (w / d).im
  have him : IsLinearMap ℝ im := by
    constructor
    · intro x y
      simp [im, add_div]
    · intro r x
      change ((r • x) / d).im = r • (x / d).im
      rw [Complex.real_smul, mul_div_assoc, ← Complex.real_smul, Complex.smul_im]
  have side (w : ℂ) : D.segmentSide i w = im w - im (D.segmentStart i) := by
    simp [segmentSide, im, d, sub_div, Complex.sub_im]
  exact ⟨by simpa only [side, sub_pos] using convex_halfSpace_gt him (im (D.segmentStart i)),
    by simpa only [side, sub_neg] using convex_halfSpace_lt him (im (D.segmentStart i))⟩

/-- For every sufficiently small positive radius at a strict segment-interior point, both
sides give nonempty half-disks. The local component of a point is its open half-disk. -/
theorem IsEmbedding.exists_segment_ball_component_eq {D : PolygonalDrawing G} (hD : D.IsEmbedding)
    (i : D.SegmentIndex) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    let z := (D.route i.1).eval i.2 t
    ∃ R > 0, ∀ ε ∈ Ioc (0 : ℝ) R,
      (∃ p ∈ Metric.ball z ε \ D.support, 0 < D.segmentSide i p) ∧
      (∃ p ∈ Metric.ball z ε \ D.support, D.segmentSide i p < 0) ∧
      ∀ w ∈ Metric.ball z ε \ D.support,
        connectedComponentIn (Metric.ball z ε \ D.support) w =
          {p ∈ Metric.ball z ε | 0 < D.segmentSide i p * D.segmentSide i w} := by
  obtain ⟨R, hR, hline⟩ := hD.exists_segment_ball_support_eq i ht
  refine ⟨R, hR, fun ε hε => ?_⟩
  let z := (D.route i.1).eval i.2 t
  let ball := Metric.ball z ε
  let f := D.segmentSide i
  have hne : D.segmentFinish i ≠ D.segmentStart i := ((hD.simple i.1).segment_ne i.2).symm
  have hzero {x : ℂ} (hx : x ∈ ball) : x ∈ D.support ↔ f x = 0 := by
    have hx' : x ∈ Metric.ball z R := Metric.ball_subset_ball hε.2 hx
    have hi : x ∈ Metric.ball z R ∩ D.support ↔ x ∈ Metric.ball z R ∩
        range (AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) : ℝ → ℂ) :=
      Set.ext_iff.mp hline x
    simpa only [mem_inter_iff, hx', true_and, D.mem_range_lineMap_iff_side_eq_zero i hne] using hi
  have hcont : Continuous f := Complex.continuous_im.comp
    ((continuous_id.sub continuous_const).div_const _)
  let d := D.segmentFinish i - D.segmentStart i
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hfz : f z = 0 := (D.mem_range_lineMap_iff_side_eq_zero i hne z).mp ⟨t, rfl⟩
  let step := (ε / 2) / ‖d‖
  have hstep : 0 < step := div_pos (half_pos hε.1) hnorm
  have hstepdist : step * ‖d‖ < ε := by
    dsimp only [step]
    rw [div_mul_cancel₀ _ hnorm.ne']
    exact half_lt_self hε.1
  have moved (s : ℝ) (hs : |s| * ‖d‖ < ε) :
      z + s • (Complex.I * d) ∈ ball ∧ f (z + s • (Complex.I * d)) = s := by
    constructor
    · change dist (z + s • (Complex.I * d)) z < ε
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul, Complex.norm_I,
        one_mul, Real.norm_eq_abs]
      exact hs
    · have he : (z + s • (Complex.I * d) - D.segmentStart i) =
          (z - D.segmentStart i) + s • (Complex.I * d) := by abel
      change ((z + s • (Complex.I * d) - D.segmentStart i) / d).im = s
      rw [he, add_div, Complex.add_im, show ((z - D.segmentStart i) / d).im = 0 from hfz,
        zero_add, Complex.real_smul, ← mul_assoc, mul_div_cancel_right₀ _ hd]
      simp
  have hleft := moved step (by simpa only [abs_of_pos hstep] using hstepdist)
  have hright := moved (-step) (by simpa only [abs_neg, abs_of_pos hstep] using hstepdist)
  have avoid {w : ℂ} {p : ℂ} (hp : p ∈ ball) (hpos : 0 < f p * f w) :
      p ∈ ball \ D.support := by
    refine ⟨hp, fun h => ?_⟩
    rw [(hzero hp).mp h, zero_mul] at hpos
    exact (lt_irrefl _ hpos)
  have hshiftPos : 0 < f (z + step • (Complex.I * d)) := by rw [hleft.2]; exact hstep
  have hshiftNeg : f (z + (-step) • (Complex.I * d)) < 0 := by
    rw [hright.2]
    exact neg_neg_of_pos hstep
  refine ⟨⟨_, avoid hleft.1 (mul_self_pos.mpr hshiftPos.ne'), hshiftPos⟩,
    ⟨_, avoid hright.1 (mul_self_pos.mpr hshiftNeg.ne), hshiftNeg⟩, fun w hw => ?_⟩
  have hw' : f w ≠ 0 := fun he => hw.2 ((hzero hw.1).mpr he)
  have signConvex : Convex ℝ {p ∈ ball | 0 < f p * f w} := by
    have hf := D.convex_segmentSide i
    rcases lt_or_gt_of_ne hw' with hneg | hpos
    · have heq : {p ∈ ball | 0 < f p * f w} = ball ∩ {p | f p < 0} := by
        ext p
        simp [mul_pos_iff, hneg, hneg.not_gt]
      rw [heq]
      exact (convex_ball z ε).inter hf.2
    · have heq : {p ∈ ball | 0 < f p * f w} = ball ∩ {p | 0 < f p} := by
        ext p
        simp [hpos]
      rw [heq]
      exact (convex_ball z ε).inter hf.1
  refine Set.Subset.antisymm ?_ (signConvex.isPreconnected.subset_connectedComponentIn
    ⟨hw.1, mul_self_pos.mpr hw'⟩ (fun _ h => avoid h.1 h.2))
  intro p hp
  let C := connectedComponentIn (ball \ D.support) w
  have hC := connectedComponentIn_subset (ball \ D.support) w
  have hx : p ∈ ball := (hC hp).1
  have hf : ∀ x ∈ C, f x ≠ 0 := fun x hx he => (hC hx).2 ((hzero (hC hx).1).mpr he)
  rcases (isPreconnected_connectedComponentIn (x := w)).mapsTo_Ioi_or_Iio hcont.continuousOn hf
    with h | h
  · exact ⟨hx, mul_pos (h hp) (h (mem_connectedComponentIn hw))⟩
  · exact ⟨hx, mul_pos_of_neg_of_neg (h hp) (h (mem_connectedComponentIn hw))⟩

/-- The plane-complement component incident along a segment on the selected side.
A positive sign selects the left side and a negative sign selects the right side.
The sign must be nonzero. -/
@[expose] def IsSegmentSideComponent (i : D.SegmentIndex) (sign : ℝ) (face : Set ℂ) : Prop :=
  sign ≠ 0 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ ε > 0,
    ∀ w ∈ Metric.ball ((D.route i.1).eval i.2 t) ε \ D.support,
      0 < D.segmentSide i w * sign → connectedComponentIn D.supportᶜ w = face

private theorem exists_point_of_selected_side {S : Set ℂ} {f : ℂ → ℝ} {sign : ℝ}
    (hsign : sign ≠ 0) (hpos : ∃ w ∈ S, 0 < f w) (hneg : ∃ w ∈ S, f w < 0) :
    ∃ w ∈ S, 0 < f w * sign := by
  rcases lt_or_gt_of_ne hsign with hs | hs
  · obtain ⟨w, hw, hf⟩ := hneg
    exact ⟨w, hw, mul_pos_of_neg_of_neg hf hs⟩
  · obtain ⟨w, hw, hf⟩ := hpos
    exact ⟨w, hw, mul_pos hf hs⟩

/-- The complement component incident on a selected side is unique. -/
theorem IsEmbedding.segment_side_component_unique {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (i : D.SegmentIndex) {sign : ℝ}
    {left right : Set ℂ} (hl : D.IsSegmentSideComponent i sign left)
    (hr : D.IsSegmentSideComponent i sign right) : left = right := by
  have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨a, ha, hla⟩ := hl.2 (1 / 2) ht
  obtain ⟨b, hb, hrb⟩ := hr.2 (1 / 2) ht
  obtain ⟨R, hR, hsmall⟩ := hD.exists_segment_ball_component_eq i ht
  let ε := min (min a b) R
  have hε := lt_min (lt_min ha hb) hR
  have hsource := hsmall ε ⟨hε, min_le_right _ _⟩
  obtain ⟨w, hw, hwside⟩ := exists_point_of_selected_side hl.1 hsource.1 hsource.2.1
  have hwA := Metric.ball_subset_ball ((min_le_left (min a b) R).trans (min_le_left a b)) hw.1
  have hwB := Metric.ball_subset_ball ((min_le_left (min a b) R).trans (min_le_right a b)) hw.1
  exact (hla w ⟨hwA, hw.2⟩ hwside).symm.trans (hrb w ⟨hwB, hw.2⟩ hwside)

/-- A fixed side of a listed segment is incident with the same component of the plane
complement at every interior point. -/
theorem IsEmbedding.exists_component_along_segment_side {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) (i : D.SegmentIndex) (sign : ℝ) (hsign : sign ≠ 0) :
    ∃ face : Set ℂ, D.IsSegmentSideComponent i sign face := by
  classical
  let T := Ioo (0 : ℝ) 1
  let point (t : T) := (D.route i.1).eval i.2 t.val
  let side := D.segmentSide i
  choose R hR hlocal using fun t : T => hD.exists_segment_ball_component_eq i t.property
  have sample (t : T) (ε : ℝ) (hε : ε ∈ Ioc 0 (R t)) :
      ∃ w ∈ Metric.ball (point t) ε \ D.support, 0 < side w * sign := by
    have h := hlocal t ε hε
    exact exists_point_of_selected_side hsign h.1 h.2.1
  choose w hw hside using fun t : T => sample t (R t) ⟨hR t, le_rfl⟩
  let label (t : T) := connectedComponentIn D.supportᶜ (w t)
  have agrees (t : T) {z : ℂ} (hz : z ∈ Metric.ball (point t) (R t) \ D.support)
      (hzside : 0 < side z * sign) : connectedComponentIn D.supportᶜ z = label t := by
    have hprod := mul_pos hzside (hside t)
    rw [show (side z * sign) * (side (w t) * sign) =
      (side z * side (w t)) * (sign * sign) by ring] at hprod
    have hpos := (mul_pos_iff_of_pos_right (mul_self_pos.mpr hsign)).mp hprod
    have hm : z ∈ connectedComponentIn (Metric.ball (point t) (R t) \ D.support) (w t) := by
      rw [(hlocal t (R t) ⟨hR t, le_rfl⟩).2.2 _ (hw t)]
      exact ⟨hz.1, hpos⟩
    have hsub : Metric.ball (point t) (R t) \ D.support ⊆ D.supportᶜ := fun _ h => h.2
    exact (connectedComponentIn_eq (connectedComponentIn_mono (w t) hsub hm)).symm
  have hcont : Continuous point := AffineMap.lineMap_continuous.comp continuous_subtypeVal
  have hlc : IsLocallyConstant label := by
    apply (IsLocallyConstant.iff_eventually_eq label).mpr
    intro t
    have hnear : point ⁻¹' Metric.ball (point t) (R t / 2) ∈ 𝓝 t :=
      hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos (hR t)))
    filter_upwards [hnear] with s hs
    let ε := min (R s) (R t / 2)
    obtain ⟨p, hp, hps⟩ := sample s ε
      ⟨lt_min (hR s) (half_pos (hR t)), min_le_left _ _⟩
    have hst : ε + dist (point s) (point t) ≤ R t := by
      have hnear' : dist (point s) (point t) < R t / 2 := hs
      dsimp only [ε]
      linarith [min_le_right (R s) (R t / 2)]
    exact (agrees s ⟨Metric.ball_subset_ball (min_le_left _ _) hp.1, hp.2⟩ hps).symm.trans
      (agrees t ⟨Metric.ball_subset_ball' hst hp.1, hp.2⟩ hps)
  let _ : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let t₀ : T := ⟨1 / 2, by change (1 / 2 : ℝ) ∈ Ioo 0 1; constructor <;> norm_num⟩
  refine ⟨label t₀, hsign, fun t ht => ⟨R ⟨t, ht⟩, hR ⟨t, ht⟩, fun w hw hp => ?_⟩⟩
  exact (agrees ⟨t, ht⟩ hw hp).trans (hlc.apply_eq_of_preconnectedSpace ⟨t, ht⟩ t₀)

end Cslib.Complexity.Graph.PolygonalDrawing
