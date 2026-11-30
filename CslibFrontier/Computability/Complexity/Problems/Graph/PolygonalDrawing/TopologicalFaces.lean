/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Foundations.Geometry.FiniteLineAvoidance
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import CslibFrontier.Foundations.Topology.FirstContact

/-!
# Faces of an embedded polygonal drawing

A generic segment from a point of the complement hits the drawing first at an interior
point of an edge. Hence each complement component has an incident dart whenever an edge
exists. The face-orbit map is surjective and separates orbits within a graph component.
It is a bijection for connected drawings with an edge. With no edges, the complement
is path connected.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set

variable {G : Graph} {D : PolygonalDrawing G}

private theorem lineMap_from_right_eq_left (x y : ℂ) {t : ℝ} (ht : t ≠ 1) :
    AffineMap.lineMap y (AffineMap.lineMap x y t) (1 / (1 - t)) = x := by
  rw [← AffineMap.lineMap_apply_one_sub y x t, AffineMap.lineMap_lineMap_right,
    div_mul_cancel₀ _ (sub_ne_zero.mpr ht.symm), AffineMap.lineMap_apply_one]

private theorem first_contact_from_complement (hD : D.IsEmbedding) (i₀ : D.SegmentIndex)
    (w : ℂ) (hw : w ∉ D.support) :
    ∃ (w' : ℂ) (i : D.SegmentIndex) (t : ℝ), t ∈ Ioo 0 1 ∧
      connectedComponentIn D.supportᶜ w' = connectedComponentIn D.supportᶜ w ∧
      w' ∉ range (AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) : ℝ → ℂ) ∧
      ∀ u ∈ Ico (0 : ℝ) 1, AffineMap.lineMap w' ((D.route i.1).eval i.2 t) u ∉ D.support := by
  classical
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp D.isCompact_support.isClosed.isOpen_compl w hw
  let q := (D.route i₀.1).eval i₀.2 (1 / 2)
  let P := D.vertex '' {v | v ∈ G.vertices} ∪ range (rayEndpoint D.segmentStart D.segmentFinish)
  have hP : P.Finite := (G.vertices.finite_toSet.image D.vertex).union (finite_range _)
  let _ : Finite {p // p ∈ P \ {q}} := (hP.sdiff (t := {q})).to_subtype
  let I := D.SegmentIndex ⊕ {p // p ∈ P \ {q}}
  let a : I → ℂ := Sum.elim D.segmentStart (fun _ => q)
  let b : I → ℂ := Sum.elim D.segmentFinish Subtype.val
  have hne (j : I) : a j ≠ b j := by
    rcases j with i | j
    · exact (hD.simple i.1).segment_ne i.2
    · exact Ne.symm j.property.2
  obtain ⟨w', hw', hlines⟩ := Cslib.exists_mem_ball_avoiding_lines a b hne w hR
  have hcomp : connectedComponentIn D.supportᶜ w' = connectedComponentIn D.supportᶜ w :=
    (connectedComponentIn_eq ((convex_ball w R).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self hR) hball hw')).symm
  let p := AffineMap.lineMap (k := ℝ) w' q
  have hq : q ∈ D.support := mem_union_right _ (mem_iUnion.mpr
    ⟨i₀.1, (D.route i₀.1).at_mem_support i₀.2 (by constructor <;> norm_num)⟩)
  have hp0 : p 0 ∉ D.support := by
    simpa only [p, AffineMap.lineMap_apply_zero, Set.mem_compl_iff] using hball hw'
  have hp1 : p 1 ∈ D.support := by simpa only [p, AffineMap.lineMap_apply_one] using hq
  obtain ⟨s, hs, hhit, hfirst⟩ := Continuous.exists_first_mem_closed
    (f := p) AffineMap.lineMap_continuous zero_le_one D.isCompact_support.isClosed hp0 hp1
  have hsec : ∃ (i : D.SegmentIndex) (t : ℝ), t ∈ Ioo 0 1 ∧
      (D.route i.1).eval i.2 t = p s := by
    by_cases hq' : p s = q
    · exact ⟨i₀, 1 / 2, by constructor <;> norm_num, hq'.symm⟩
    have hnP : p s ∉ P := by
      intro hmem
      let j : {p // p ∈ P \ {q}} := ⟨p s, hmem, hq'⟩
      have hs' : s ≠ 1 := fun h => hq' (by simp [p, h])
      exact hlines (.inr j) (1 / (1 - s)) (lineMap_from_right_eq_left w' q hs')
    have he : p s ∈ ⋃ e, (D.route e).support := by
      rcases hhit with h | h
      · exact (hnP (Or.inl h)).elim
      · exact h
    obtain ⟨e, he⟩ := mem_iUnion.mp he
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    change p s ∈ segment ℝ ((D.route e).point i.castSucc) ((D.route e).point i.succ) at hi
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, hte⟩ := hi
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hte
      exact hnP (Or.inr ⟨(⟨e, i⟩, false), hte⟩)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [AffineMap.lineMap_apply_one] at hte
      exact hnP (Or.inr ⟨(⟨e, i⟩, true), hte⟩)
    exact ⟨⟨e, i⟩, t, ⟨ht.1.lt_of_ne ht0.symm, ht.2.lt_of_ne ht1⟩, hte⟩
  obtain ⟨i, t, ht, hti⟩ := hsec
  refine ⟨w', i, t, ht, hcomp, ?_, fun u hu => ?_⟩
  · rintro ⟨v, hv⟩
    exact hlines (.inl i) v hv
  rw [hti, show p s = AffineMap.lineMap w' q s from rfl, AffineMap.lineMap_lineMap_right]
  exact hfirst (u * s) ⟨mul_nonneg hu.1 hs.1.le, mul_lt_of_lt_one_left hs.1 hu.2⟩

/-- Every component of the plane complement borders a dart on its right if the
drawing has at least one listed edge. -/
private theorem IsEmbedding.exists_incident_dart_of_complement (hD : D.IsEmbedding)
    (hE : G.edges ≠ []) (comp : G.Dart → Set ℂ)
    (hside : ∀ d (i : Fin (D.route d.1).segments),
      D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (comp d))
    (w : ℂ) (hw : w ∉ D.support) :
    ∃ d, comp d = connectedComponentIn D.supportᶜ w := by
  let first : D.SegmentIndex := ⟨⟨0, List.length_pos_iff.mpr hE⟩, 0⟩
  obtain ⟨w', i, t, ht, hcomp, hline, hfirst⟩ := first_contact_from_complement hD first w hw
  let z := (D.route i.1).eval i.2 t
  let p := AffineMap.lineMap (k := ℝ) w' z
  let S := affineSpan ℝ ({D.segmentStart i, D.segmentFinish i} : Set ℂ)
  have hz : z ∈ S := AffineMap.lineMap_mem_affineSpan_pair t _ _
  have hne := ((hD.simple i.1).segment_ne i.2).symm
  have hoff (u : ℝ) (hu : u < 1) : D.segmentSide i (p u) ≠ 0 := by
    intro he
    have hm := (D.mem_range_lineMap_iff_side_eq_zero i hne (p u)).mpr he
    have hp : p u ∈ S := by
      obtain ⟨s, hs⟩ := hm
      rw [← hs]
      exact AffineMap.lineMap_mem_affineSpan_pair s _ _
    have hw' := AffineMap.lineMap_mem (1 / (1 - u)) hz hp
    change AffineMap.lineMap z (AffineMap.lineMap w' z u) (1 / (1 - u)) ∈ S at hw'
    rw [lineMap_from_right_eq_left w' z hu.ne] at hw'
    exact hline (mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw')
  obtain ⟨a, ha, hab⟩ := (hside (i.1, false) i.2).2 t ht
  obtain ⟨b, hb, hbb⟩ := (hside (i.1, true) i.2).2 t ht
  have hε := lt_min ha hb
  have hc : ContinuousAt (p : ℝ → ℂ) 1 := AffineMap.lineMap_continuous.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (min a b) hε
  let η := min δ 1 / 2
  have hη : 0 < η := half_pos (lt_min hδ zero_lt_one)
  let u := 1 - η
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((half_lt_self (lt_min hδ zero_lt_one)).le.trans (min_le_right _ _)),
      sub_lt_self 1 hη⟩
  have hdist : dist u 1 < δ := by
    rw [Real.dist_eq, show u - 1 = -η by dsimp [u]; ring, abs_neg, abs_of_pos hη]
    exact (half_lt_self (lt_min hδ zero_lt_one)).trans_le (min_le_left _ _)
  have hbmem : p u ∈ Metric.ball z (min a b) := by
    have h := hclose hdist
    simpa only [Metric.mem_ball, p, AffineMap.lineMap_apply_one] using h
  have hpmem : p u ∈ connectedComponentIn D.supportᶜ w' := by
    have hpre : IsPreconnected (p '' Ico 0 1) :=
      isPreconnected_Ico.image _ AffineMap.lineMap_continuous.continuousOn
    have hroot : w' ∈ p '' Ico 0 1 :=
      ⟨0, ⟨le_rfl, zero_lt_one⟩, AffineMap.lineMap_apply_zero _ _⟩
    exact hpre.subset_connectedComponentIn hroot (by rintro _ ⟨s, hs, rfl⟩; exact hfirst s hs)
      ⟨u, hu, rfl⟩
  have hsame : connectedComponentIn D.supportᶜ w =
      connectedComponentIn D.supportᶜ (p u) :=
    hcomp.symm.trans (connectedComponentIn_eq hpmem)
  rcases lt_or_gt_of_ne (hoff u hu.2) with h | h
  · refine ⟨(i.1, false), (hab (p u) ⟨Metric.ball_subset_ball (min_le_left _ _) hbmem,
      hfirst u hu⟩ ?_).symm.trans hsame.symm⟩
    simpa only [Bool.false_eq_true, ↓reduceIte, mul_neg_one, neg_pos] using h
  · refine ⟨(i.1, true), (hbb (p u) ⟨Metric.ball_subset_ball (min_le_right _ _) hbmem,
      hfirst u hu⟩ ?_).symm.trans hsame.symm⟩
    simpa only [↓reduceIte, mul_one] using h

/-- In a polygonal embedding with an edge, every complement component is incident to a
realized face orbit. An orbit maps to the component on its darts' right sides.
Orbits from the same graph component have distinct images when they are distinct. -/
theorem IsEmbedding.exists_face_map_complement (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ []) :
    ∃ f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C},
      Function.Surjective f ∧
      (∀ d (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (f (Quotient.mk _ d)).val) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e) := by
  obtain ⟨comp, hside, horbit⟩ := hD.exists_dart_components_sameFace_iff hR hG
  have hreal (d : G.Dart) : ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = comp d := by
    let i : D.SegmentIndex := ⟨d.1, 0⟩
    have ht : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ha, haSide⟩ := (hside d 0).2 _ ht
    obtain ⟨b, hb, hbSide⟩ := hD.exists_segment_ball_component_eq i ht
    have hε := lt_min ha hb
    have hsmall := hbSide (min a b) ⟨hε, min_le_right _ _⟩
    rcases d with ⟨e, t⟩
    cases t
    · obtain ⟨w, hw, hneg⟩ := hsmall.2.1
      exact ⟨w, hw.2, haSide w ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
        (by simpa only [Bool.false_eq_true, ↓reduceIte, mul_neg_one, neg_pos] using hneg)⟩
    · obtain ⟨w, hw, hpos⟩ := hsmall.1
      exact ⟨w, hw.2, haSide w ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩
        (by simpa only [↓reduceIte, mul_one] using hpos)⟩
  let f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    Quotient.lift (fun d => ⟨comp d, hreal d⟩) (fun d e he =>
      Subtype.ext ((horbit d e (r.sameComponent_of_sameFace hG he)).mpr he))
  have hsurj : Function.Surjective f := by
    rintro ⟨C, z, hz, rfl⟩
    obtain ⟨d, hd⟩ := hD.exists_incident_dart_of_complement hE comp hside z hz
    exact ⟨Quotient.mk _ d, Subtype.ext hd⟩
  refine ⟨f, hsurj, hside, fun d e hde => ?_⟩
  exact ⟨fun h => (horbit d e hde).mp (congrArg Subtype.val h),
    fun h => congrArg f (Quotient.sound h)⟩

/-- For a connected polygonal embedding with a listed edge, the realized rotation's
face orbits are in bijection with actual components of the plane complement.
A dart's orbit maps to the component to its right along the whole route. -/
theorem IsEmbedding.exists_face_equiv_complement (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hconn : G.induced.Preconnected)
    (hE : G.edges ≠ []) :
    ∃ f : r.Face ≃ {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C},
      ∀ d (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (f (Quotient.mk _ d)).val := by
  obtain ⟨f, hsurj, hside, horbit⟩ := hD.exists_face_map_complement hR hG hE
  have hinj : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun d e h => ?_
    have hc : RotationCertificate.SameComponent G d.vertex e.vertex :=
      ⟨RotationSystem.vertex_mem hG d, RotationSystem.vertex_mem hG e, hconn _ _⟩
    exact Quotient.sound ((horbit d e hc).mp h)
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hside⟩

/-- A drawing with no edges has a path-connected complement, including when some
of its finitely many declared points coincide. -/
theorem isPathConnected_compl_support_of_edges_eq_nil (hE : G.edges = []) :
    IsPathConnected D.supportᶜ := by
  have hedges : (⋃ e, (D.route e).support) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨e, _⟩ := mem_iUnion.mp hz
    exact (by simpa only [hE, List.length_nil, Nat.not_lt_zero] using e.isLt : False)
  rw [support, hedges, union_empty]
  exact (G.vertices.finite_toSet.image D.vertex).countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)

end Cslib.Complexity.Graph.PolygonalDrawing
