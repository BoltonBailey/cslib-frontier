/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters
import CslibFrontier.Foundations.Geometry.Polygonal.SimpleReplacement
import Mathlib.Analysis.Convex.Basic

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

/-- The inner contact lies strictly away from its declared vertex. -/
theorem DiskCuts.innerContact_ne_vertex (cuts : D.DiskCuts) (d : G.Dart)
    (hd : d.vertex ∈ G.vertices) : cuts.innerContact d ≠ D.vertex d.vertex := by
  intro he
  have hn := (cuts.contact_ne_vertex d hd).symm
  have ht : (1 / 4 : ℝ) = 0 :=
    AffineMap.lineMap_injective ℝ hn (he.trans (AffineMap.lineMap_apply_zero _ _).symm)
  norm_num at ht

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
  rw [Metric.mem_closedBall, dist_eq_norm, cuts.innerContact_sub_vertex, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), ← dist_eq_norm]
  have hr := Metric.mem_sphere.mp (cuts.contact_mem_sphere d)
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

private theorem outer_avoids_declared_vertex (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    (v : ℕ) (hv : v ∈ G.vertices) :
    D.vertex v ∉ segment ℝ (cuts.innerContact d) (cuts.contact d) := by
  intro hz
  by_cases he : d.vertex = v
  · exact outer_ne_vertex cuts d (vertex_mem hG d) hz (congrArg D.vertex he).symm
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv he)
    (cuts.radialSegment_subset_disk d (vertex_mem hG d) (outer_subset_radial cuts d hz))
    (Metric.mem_closedBall_self (cuts.radius_pos v hv).le)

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

/-- Each edge admits a simple middle route between its inner contacts. The supports
are disjoint, omit all declared vertices, and meet the protected radial segments
only at the corresponding endpoints. -/
theorem DiskCuts.exists_simple_middle_routes (cuts : D.DiskCuts) (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ q : Fin G.edges.length → Route,
      (∀ e, (q e).IsSimple ∧
        (q e).start = cuts.innerContact (e, false) ∧ (q e).finish = cuts.innerContact (e, true)) ∧
      Pairwise (fun e f => Disjoint (q e).support (q f).support) ∧
      (∀ e v, v ∈ G.vertices → D.vertex v ∉ (q e).support) ∧
      ∀ e (d : G.Dart) z, z ∈ cuts.innerSegment d → z ∈ (q e).support →
        d.1 = e ∧ z = cuts.innerContact d := by
  obtain ⟨p, ends, sep, avoid, radial, _⟩ :=
    cuts.exists_polygonal_middle_routes h hG (W := fun _ => univ)
      (fun _ => isOpen_univ) (fun _ => subset_univ _)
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
  choose q hs using replacements
  have support (e : Fin G.edges.length) {z : ℂ} (hz : z ∈ (q e).support) :
      z ∈ (p e).support ∨ ∃ b : Bool,
        z ∈ segment ℝ (cuts.innerContact (e, b)) (cuts.contact (e, b)) :=
    extendMiddle_mem cuts p ends e ((hs e).2.2.2 hz)
  refine ⟨q, fun e => ⟨(hs e).1, (hs e).2.1, (hs e).2.2.1⟩, ?_, ?_, ?_⟩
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
  · intro e v hv hz
    rcases support e hz with hme | ⟨b, hb⟩
    · exact Set.disjoint_left.mp (avoid e v hv) hme
        (Metric.mem_closedBall_self (by linarith [cuts.radius_pos v hv]))
    · exact outer_avoids_declared_vertex cuts hG (e, b) v hv hb
  · intro e d z hz hw
    rcases support e hw with hme | ⟨b, hb⟩
    · exact (Set.disjoint_left.mp (avoid e d.vertex (vertex_mem hG d)) hme
        (inner_subset_halfDisk cuts d (vertex_mem hG d) hz)).elim
    · obtain ⟨he, hz'⟩ := inner_outer_contact cuts h hG hz hb
      exact ⟨congrArg Prod.fst he, hz'⟩

end Cslib.Complexity.Graph.ContinuousDrawing
