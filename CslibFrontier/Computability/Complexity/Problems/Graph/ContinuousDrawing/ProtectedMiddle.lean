/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
public import Mathlib.Topology.Homotopy.Path
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.ArcHomotopy
import CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import CslibFrontier.Foundations.Topology.Path
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Simple middle routes with protected radial segments

Retain the inner quarter of each radial segment for the final attachment. Append the
outer three quarters to the sampled middle route, then replace its support by a simple
subroute. The two inner contacts are distinct even for loops. The simple middle routes
miss all declared vertices and meet the protected segments only at the prescribed joins.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Set RotationSystem
open Cslib.ForMathlib.Path (trans_injective_of_contact)

variable {G : Graph} {D : ContinuousDrawing G}

/-- The contact one quarter of the way from the vertex to its disk boundary. -/
@[expose] noncomputable def DiskCuts.innerContact (cuts : D.DiskCuts) (d : G.Dart) : ℂ :=
  AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) (1 / 4 : ℝ)

/-- The protected portion of the radial segment between its vertex and inner contact. -/
@[expose] noncomputable def DiskCuts.innerSegment (cuts : D.DiskCuts) (d : G.Dart) : Set ℂ :=
  segment ℝ (D.vertex d.vertex) (cuts.innerContact d)

/-- The inner contact retains exactly one quarter of the outward vector. -/
theorem DiskCuts.innerContact_sub_vertex (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerContact d - D.vertex d.vertex =
      (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex) := by
  rw [innerContact, AffineMap.lineMap_apply_module', add_sub_cancel_right]

/-- The inner contact lies one quarter of the disk radius from its vertex. -/
theorem DiskCuts.dist_innerContact_vertex (cuts : D.DiskCuts) (d : G.Dart) :
    dist (cuts.innerContact d) (D.vertex d.vertex) = cuts.radius d.vertex / 4 := by
  rw [dist_eq_norm, cuts.innerContact_sub_vertex, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← dist_eq_norm,
    Metric.mem_sphere.mp (cuts.contact_mem_sphere d)]
  ring

/-- The inner contact lies strictly away from its declared vertex. -/
theorem DiskCuts.innerContact_ne_vertex (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) : cuts.innerContact d ≠ D.vertex d.vertex := by
  apply dist_pos.mp
  rw [cuts.dist_innerContact_vertex]
  exact div_pos (cuts.radius_pos _ hd) (by norm_num)

private theorem inner_mem_radial (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerContact d ∈ cuts.radialSegment d :=
  lineMap_mem_segment ℝ _ _ ⟨by norm_num, by norm_num⟩

/-- A protected inner segment lies in its full radial segment. -/
theorem DiskCuts.innerSegment_subset_radialSegment (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.innerSegment d ⊆ cuts.radialSegment d :=
  (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _) (inner_mem_radial cuts d)

private theorem outer_subset_radial (cuts : D.DiskCuts) (d : G.Dart) :
    segment ℝ (cuts.innerContact d) (cuts.contact d) ⊆ cuts.radialSegment d :=
  (convex_segment _ _).segment_subset (inner_mem_radial cuts d) (right_mem_segment ℝ _ _)

private theorem inner_subset_halfDisk (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) :
    cuts.innerSegment d ⊆ Metric.closedBall (D.vertex d.vertex) (cuts.radius d.vertex / 2) := by
  have hp := cuts.radius_pos _ hd
  apply (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (by positivity))
  rw [Metric.mem_closedBall, cuts.dist_innerContact_vertex]
  linarith

private theorem outer_mem_iff (cuts : D.DiskCuts) (d : G.Dart) {z : ℂ} :
    z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d) ↔
      ∃ t ∈ Icc (1 / 4 : ℝ) 1,
        AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t = z := by
  rw [← mem_image, ← segment_eq_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1), image_segment,
    AffineMap.lineMap_apply_one]
  rfl

private theorem inner_mem_iff (cuts : D.DiskCuts) (d : G.Dart) {z : ℂ} :
    z ∈ cuts.innerSegment d ↔ ∃ t ∈ Icc (0 : ℝ) (1 / 4),
      AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t = z := by
  rw [← mem_image, ← segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4), image_segment,
    AffineMap.lineMap_apply_zero]
  rfl

private theorem radial_distance (cuts : D.DiskCuts) (d : G.Dart) {t : ℝ} (ht : 0 ≤ t) :
    dist (AffineMap.lineMap (D.vertex d.vertex) (cuts.contact d) t) (D.vertex d.vertex) =
      t * cuts.radius d.vertex := by
  rw [dist_lineMap_left, Real.norm_of_nonneg ht, dist_comm (D.vertex d.vertex),
    Metric.mem_sphere.mp (cuts.contact_mem_sphere d)]

/-- Within the quarter-radius ball, every point on a radial segment is on its inner part. -/
theorem DiskCuts.mem_innerSegment_of_mem_radialSegment (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) {z : ℂ} (hz : z ∈ cuts.radialSegment d)
    (hball : z ∈ Metric.ball (D.vertex d.vertex) (cuts.radius d.vertex / 4)) :
    z ∈ cuts.innerSegment d := by
  change z ∈ segment ℝ (D.vertex d.vertex) (cuts.contact d) at hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hdlt := Metric.mem_ball.mp hball
  rw [radial_distance cuts d ht.1] at hdlt
  have hquarter := lt_of_mul_lt_mul_right
    (by linarith : t * cuts.radius d.vertex < (1 / 4) * cuts.radius d.vertex)
    (cuts.radius_pos _ hd).le
  exact (inner_mem_iff cuts d).mpr ⟨t, ⟨ht.1, hquarter.le⟩, rfl⟩

private theorem outer_ne_vertex (cuts : D.DiskCuts) (d : G.Dart) (hd : d.vertex ∈ G.vertices)
    {z : ℂ} (hz : z ∈ segment ℝ (cuts.innerContact d) (cuts.contact d)) :
    z ≠ D.vertex d.vertex := by
  obtain ⟨t, ht, he⟩ := (outer_mem_iff cuts d).mp hz
  intro h
  have ht0 : t = 0 := AffineMap.lineMap_injective ℝ (cuts.contact_ne_vertex d hd).symm
    (he.trans (h.trans (AffineMap.lineMap_apply_zero _ _).symm))
  linarith [ht.1]

private theorem inner_outer_contact (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {d f : G.Dart} {z : ℂ}
    (hz : z ∈ cuts.innerSegment d)
    (hw : z ∈ segment ℝ (cuts.innerContact f) (cuts.contact f)) :
    d = f ∧ z = cuts.innerContact d := by
  have he : d = f := by
    by_contra hne
    obtain ⟨hv, hu⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hne
      (cuts.innerSegment_subset_radialSegment d hz) (outer_subset_radial cuts f hw)
    exact outer_ne_vertex cuts f (vertex_mem hG f) hw (hu.trans (congrArg D.vertex hv))
  subst f
  obtain ⟨t, ht, htZ⟩ := (inner_mem_iff cuts d).mp hz
  obtain ⟨s, hs, hsZ⟩ := (outer_mem_iff cuts d).mp hw
  have heq := AffineMap.lineMap_injective ℝ (cuts.contact_ne_vertex d (vertex_mem hG d)).symm
    (htZ.trans hsZ.symm)
  have ht' : t = 1 / 4 := by linarith [ht.2, hs.1]
  exact ⟨rfl, by simpa only [ht', DiskCuts.innerContact] using htZ.symm⟩

private theorem outer_avoids_quarter_ball (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    (v : ℕ) (hv : v ∈ G.vertices) :
    Disjoint (segment ℝ (cuts.innerContact d) (cuts.contact d))
      (Metric.ball (D.vertex v) (cuts.radius v / 4)) := by
  apply Set.disjoint_left.mpr
  intro z hz hball
  by_cases he : d.vertex = v
  · obtain ⟨t, ht, rfl⟩ := (outer_mem_iff cuts d).mp hz
    have hb := Metric.mem_ball.mp hball
    rw [← he, radial_distance cuts d (by linarith [ht.1])] at hb
    have hmul := mul_le_mul_of_nonneg_right ht.1 (cuts.radius_pos _ (vertex_mem hG d)).le
    linarith
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv he)
    (cuts.radialSegment_subset_disk d (vertex_mem hG d) (outer_subset_radial cuts d hz))
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [cuts.radius_pos v hv])
      hball))

/-- The inner contacts of distinct darts are distinct, including the two ends of a loop. -/
theorem DiskCuts.innerContact_injective (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) : Function.Injective cuts.innerContact := by
  intro d f he
  by_contra hn
  have hh := cuts.eq_vertex_of_mem_radialSegments h hG hn
    (inner_mem_radial cuts d) (he.symm ▸ inner_mem_radial cuts f)
  exact cuts.innerContact_ne_vertex d (vertex_mem hG d) hh.2

private noncomputable def extendMiddle (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (e : Fin G.edges.length) : Route :=
  ((p e).prepend (cuts.innerContact (e, false))).append (cuts.innerContact (e, true))

private theorem extendMiddle_end (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (e : Fin G.edges.length) (b : Bool) :
    (extendMiddle cuts p e).endpoint b = cuts.innerContact (e, b) := by
  cases b
  · rw [extendMiddle, Route.endpoint_append]
    exact Route.endpoint_prepend _ _ false
  · simp only [extendMiddle, Route.endpoint_append, ↓reduceIte]

private theorem extendMiddle_mem (cuts : D.DiskCuts) (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.contact (e, false) ∧ (p e).finish = cuts.contact (e, true))
    (e : Fin G.edges.length) {z : ℂ} (hz : z ∈ (extendMiddle cuts p e).support) :
    z ∈ (p e).support ∨ ∃ b : Bool,
      z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b)) := by
  rw [extendMiddle, Route.support_attach, (ends e).1, (ends e).2] at hz
  rcases hz with (hm | hs) | hf
  · exact .inl hm
  · exact .inr ⟨false, hs⟩
  · exact .inr ⟨true, by rwa [segment_symm ℝ]⟩

private theorem outerSegments_disjoint (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {d f : G.Dart} (hne : d ≠ f) :
    Disjoint (segment ℝ (cuts.innerContact d) (cuts.contact d))
      (segment ℝ (cuts.innerContact f) (cuts.contact f)) := by
  refine Set.disjoint_left.mpr fun _ hd hf => ?_
  obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hne
    (outer_subset_radial cuts _ hd) (outer_subset_radial cuts _ hf)
  exact outer_ne_vertex cuts d (vertex_mem hG d) hd hv

/-- The continuous middle path between the protected inner contacts, with the outer
parts of both radial segments attached. -/
@[expose] noncomputable def DiskCuts.middlePath (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    Path (cuts.innerContact (e, false)) (cuts.innerContact (e, true)) :=
  ((Path.segment (cuts.innerContact (e, false)) (cuts.contact (e, false))).trans
    (cuts.trimmedPath e)).trans
    (Path.segment (cuts.contact (e, true)) (cuts.innerContact (e, true)))

/-- Each inner contact belongs to its edge's middle path. -/
theorem DiskCuts.innerContact_mem_range_middlePath (cuts : D.DiskCuts)
    (e : Fin G.edges.length) (side : Bool) :
    cuts.innerContact (e, side) ∈ range (cuts.middlePath e) := by
  cases side
  · exact ⟨0, (cuts.middlePath e).source⟩
  · exact ⟨1, (cuts.middlePath e).target⟩

/-- The middle path has the trimmed arc and precisely the two outer radial portions as its
support. -/
theorem DiskCuts.range_middlePath (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    range (cuts.middlePath e) =
      (segment ℝ (cuts.innerContact (e, false)) (cuts.contact (e, false)) ∪ cuts.trimmed e) ∪
        segment ℝ (cuts.innerContact (e, true)) (cuts.contact (e, true)) := by
  rw [middlePath, Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment,
    cuts.range_trimmedPath, segment_symm ℝ (cuts.contact (e, true))]

/-- Adding the outer radial portions still gives a simple middle path, including for loops. -/
theorem DiskCuts.middlePath_injective (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (e : Fin G.edges.length) :
    Function.Injective (cuts.middlePath e) := by
  have hinner_ne (d : G.Dart) : cuts.innerContact d ≠ cuts.contact d := by
    intro he
    have hne := (cuts.contact_ne_vertex d (vertex_mem hG d)).symm
    have ht : (1 / 4 : ℝ) = 1 := AffineMap.lineMap_injective ℝ hne
      (he.trans (AffineMap.lineMap_apply_one _ _).symm)
    norm_num at ht
  unfold DiskCuts.middlePath
  apply trans_injective_of_contact
  · apply trans_injective_of_contact
      (Path.segment_injective_of_ne (hinner_ne (e, false))) (cuts.trimmedPath_injective h e)
    intro w hw htrim
    rw [Path.range_segment] at hw
    rw [cuts.range_trimmedPath] at htrim
    exact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG htrim
      (outer_subset_radial cuts _ hw)).2
  · exact Path.segment_injective_of_ne (hinner_ne (e, true)).symm
  · intro w hw hr
    rw [Path.trans_range, Path.range_segment, cuts.range_trimmedPath] at hw
    rw [Path.range_segment, segment_symm ℝ (cuts.contact (e, true))] at hr
    rcases hw with hw | hw
    · have hne : ((e, false) : G.Dart) ≠ (e, true) := by simp
      exact (Set.disjoint_left.mp (outerSegments_disjoint cuts h hG hne) hw hr).elim
    · exact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hw (outer_subset_radial cuts _ hr)).2

/-- The middle path traverses part of the cut drawing. -/
theorem DiskCuts.range_middlePath_subset_support (cuts : D.DiskCuts) (e : Fin G.edges.length) :
    range (cuts.middlePath e) ⊆ cuts.support := by
  rw [cuts.range_middlePath]
  rintro z ((h₁ | h₂) | h₃)
  · exact Or.inr (mem_iUnion.mpr ⟨(e, false), outer_subset_radial cuts (e, false) h₁⟩)
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, h₂⟩))
  · exact Or.inr (mem_iUnion.mpr ⟨(e, true), outer_subset_radial cuts (e, true) h₃⟩)

/-- Each edge admits a simple middle route between its inner contacts. The supports
are disjoint, omit the open quarter-radius vertex balls, and meet the protected radial segments
only at the corresponding endpoints. The replacements are homotopic rel endpoints
to the continuous middle paths within their prescribed open neighborhoods. -/
theorem DiskCuts.exists_simple_middle_routes (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {U : Fin G.edges.length → Set ℂ} (hU : ∀ e, IsOpen (U e))
    (hsub : ∀ e, range (cuts.middlePath e) ⊆ U e) :
    ∃ q : Fin G.edges.length → Route,
      ∃ ends : ∀ e b, (q e).endpoint b = cuts.innerContact (e, b),
      (∀ e, (q e).IsSimple) ∧
      (∀ e, ∃ H : (cuts.middlePath e).Homotopy
        ((q e).toPath.cast (ends e false).symm (ends e true).symm), ∀ st, H st ∈ U e) ∧
      Pairwise (fun e f => Disjoint (q e).support (q f).support) ∧
      (∀ e v, v ∈ G.vertices →
        Disjoint (q e).support (Metric.ball (D.vertex v) (cuts.radius v / 4))) ∧
      ∀ e (d : G.Dart) z, z ∈ cuts.innerSegment d → z ∈ (q e).support →
        d.1 = e ∧ z = cuts.innerContact d := by
  choose W hW hmiddle hhomotopy using fun e =>
    exists_open_forall_path_homotopy_of_injective (cuts.middlePath e)
      (cuts.middlePath_injective h hG e) (hU e) (hsub e)
  have hparts (e : Fin G.edges.length) :
      (segment ℝ (cuts.innerContact (e, false)) (cuts.contact (e, false)) ∪ cuts.trimmed e) ∪
        segment ℝ (cuts.innerContact (e, true)) (cuts.contact (e, true)) ⊆ W e := by
    rw [← cuts.range_middlePath]
    exact hmiddle e
  obtain ⟨p, ends, sep, avoid, radial, hnear⟩ :=
    cuts.exists_polygonal_middle_routes h hG hW
      (fun e => subset_union_right.trans (subset_union_left.trans (hparts e)))
  have replacements (e : Fin G.edges.length) : ∃ q : Route, q.IsSimple ∧
      q.start = cuts.innerContact (e, false) ∧ q.finish = cuts.innerContact (e, true) ∧
      q.support ⊆ (extendMiddle cuts p e).support := by
    have hs := extendMiddle_end cuts p e false
    have hf := extendMiddle_end cuts p e true
    have hne : (extendMiddle cuts p e).start ≠ (extendMiddle cuts p e).finish := by
      change (extendMiddle cuts p e).endpoint false ≠ (extendMiddle cuts p e).endpoint true
      rw [hs, hf]
      exact (cuts.innerContact_injective h hG).ne (by simp)
    obtain ⟨q, hq, he, hg, hw⟩ :=
      (extendMiddle cuts p e).exists_simple_replacement_subset_support hne
    exact ⟨q, hq, he.trans hs, hg.trans hf, hw⟩
  choose q hsimple hstart hfinish hsupport using replacements
  have support (e : Fin G.edges.length) {z : ℂ} (hz : z ∈ (q e).support) :
      z ∈ (p e).support ∨ ∃ b : Bool,
        z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b)) :=
    extendMiddle_mem cuts p ends e (hsupport e hz)
  have endpoint (e : Fin G.edges.length) (b : Bool) :
      (q e).endpoint b = cuts.innerContact (e, b) := by
    cases b
    · exact hstart e
    · exact hfinish e
  refine ⟨q, endpoint, hsimple, ?_, ?_, ?_, ?_⟩
  · intro e
    apply hhomotopy e
    rw [show range ((q e).toPath.cast (endpoint e false).symm (endpoint e true).symm) =
        (q e).support by
      change range (q e).toPath = (q e).support
      rw [← (q e).image_toPath_extend]
      exact ((q e).toPath.image_extend_of_subset Subset.rfl).symm]
    intro z hz
    rcases support e hz with hm | ⟨b, hb⟩
    · exact hnear e hm
    · cases b
      · exact hparts e (Or.inl (Or.inl hb))
      · exact hparts e (Or.inr hb)
  · intro e f hef
    apply Set.disjoint_left.mpr
    intro z hz hw
    rcases support e hz with hme | ⟨b, hb⟩
    · rcases support f hw with hmf | ⟨c, hc⟩
      · exact Set.disjoint_left.mp (sep hef) hme hmf
      · exact Set.disjoint_left.mp (radial e (f, c) hef.symm) hme
          (outer_subset_radial cuts (f, c) hc)
    rcases support f hw with hmf | ⟨c, hc⟩
    · exact Set.disjoint_left.mp (radial f (e, b) hef) hmf
        (outer_subset_radial cuts (e, b) hb)
    have hne : ((e, b) : G.Dart) ≠ (f, c) := fun he => hef (congrArg Prod.fst he)
    obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hne
      (outer_subset_radial cuts (e, b) hb) (outer_subset_radial cuts (f, c) hc)
    exact outer_ne_vertex cuts (e, b) (vertex_mem hG _) hb hv
  · intro e v hv
    apply Set.disjoint_left.mpr
    intro z hz hball
    rcases support e hz with hme | ⟨b, hb⟩
    · exact Set.disjoint_left.mp (avoid e v hv) hme
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (by linarith [cuts.radius_pos v hv]) hball))
    · exact Set.disjoint_left.mp (outer_avoids_quarter_ball cuts hG (e, b) v hv) hb hball
  · intro e d z hz hw
    rcases support e hw with hme | ⟨b, hb⟩
    · exact (Set.disjoint_left.mp (avoid e d.vertex (vertex_mem hG d)) hme
        (inner_subset_halfDisk cuts d (vertex_mem hG d) hz)).elim
    · obtain ⟨he, hz'⟩ := inner_outer_contact cuts h hG hz hb
      exact ⟨congrArg Prod.fst he, hz'⟩

end Cslib.Complexity.Graph.ContinuousDrawing
