/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior

/-!
# Polygonal realization of a continuous drawing

Attaching the protected radial segments to the simple middle routes produces a
polygonal embedding. Its outgoing directions agree with the disk contacts.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Cslib.Polygonal Set

variable {G : Graph}

private noncomputable def attach {D : ContinuousDrawing G}
    (p : Fin G.edges.length → Route) : PolygonalDrawing G where
  vertex := D.vertex
  route e := ((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
    (D.vertex (G.edgeEndpoint e true))
  endpoint_eq e b := by
    cases b
    · rw [Route.endpoint_append]
      exact Route.endpoint_prepend (D.vertex (G.edgeEndpoint e false)) (p e) false
    · simp only [Route.endpoint_append, ↓reduceIte, Dart.vertex]

private theorem attach_germ {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (d : G.Dart) :
    (attach (D := D) p).germ d = cuts.innerContact d - D.vertex d.vertex := by
  obtain ⟨e, b⟩ := d
  cases b
  · simp [PolygonalDrawing.germ, attach, Dart.vertex, ends]
  · have hf : ((p e).prepend (D.vertex (G.edgeEndpoint e false))).finish =
        cuts.innerContact (e, true) :=
      (Route.endpoint_prepend _ _ true).trans (ends e).2
    simp [PolygonalDrawing.germ, attach, Dart.vertex, hf]

private theorem eval_in_middle_or_radial {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let z := ((attach (D := D) p).route e).eval i t
    z ∈ (p e).support ∨ ∃ b : Bool, z ∈ cuts.innerSegment (e, b) := by
  have hz := ((attach (D := D) p).route e).at_mem_support i ht
  change _ ∈ (((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
    (D.vertex (G.edgeEndpoint e true))).support at hz
  rw [Route.support_attach, (ends e).1, (ends e).2] at hz
  rcases hz with (hm | hs) | hf
  · exact .inl hm
  · exact .inr ⟨false, hs⟩
  · exact .inr ⟨true, by
      change _ ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.innerContact (e, true))
      rwa [segment_symm ℝ]⟩

open RotationSystem in
private theorem radial_vertex_eq {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (d : G.Dart)
    {v : ℕ} (hv : v ∈ G.vertices) (hmem : D.vertex v ∈ cuts.innerSegment d) :
    d.vertex = v := by
  by_contra hne
  have hball := cuts.radialSegment_subset_disk d (vertex_mem hG d)
    (cuts.innerSegment_subset_radialSegment d hmem)
  exact Set.disjoint_left.mp (cuts.disks_disjoint _ (vertex_mem hG d) v hv hne) hball
    (Metric.mem_closedBall_self (cuts.radius_pos v hv).le)

open RotationSystem in
private theorem attach_vertex_contacts {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (avoid : ∀ e v, v ∈ G.vertices → D.vertex v ∉ (p e).support)
    (e : Fin G.edges.length) (i : Fin ((attach (D := D) p).route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
    (he : ((attach (D := D) p).route e).eval i t = D.vertex v) :
    ∃ b, ((attach (D := D) p).route e).AtEnd i t b ∧ Dart.vertex (e, b) = v := by
  have param : ∀ b : Bool, D.vertex v ∈ cuts.innerSegment (e, b) →
      Dart.vertex (e, b) = v :=
    fun b => radial_vertex_eq cuts hG (e, b) hv
  rcases Route.attach_eval_cases (D.vertex (G.edgeEndpoint e false)) (p e)
    (D.vertex (G.edgeEndpoint e true)) i t with ⟨j, hj, _⟩ | ⟨hz, hp⟩ | ⟨hz, hp⟩
  · exact (avoid e v hv (((p e).mem_support_iff _).mpr ⟨j, t, ht, hj.symm.trans he⟩)).elim
  · rw [(ends e).1] at hz
    have hv' := param false ((hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht)
    have hne := (cuts.innerContact_ne_vertex (e, false) (vertex_mem hG (e, false))).symm
    have ht0 : t = 0 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_zero]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    change ((attach (D := D) p).route e).position i t = t at hp
    exact ⟨false, by rw [Route.AtEnd, hp, ht0]; rfl, hv'⟩
  · rw [(ends e).2] at hz
    have hline : D.vertex v ∈ segment ℝ (cuts.innerContact (e, true))
        (D.vertex (G.edgeEndpoint e true)) :=
      (hz.symm.trans he) ▸ lineMap_mem_segment ℝ _ _ ht
    have hv' := param true (by
      change D.vertex v ∈ segment ℝ (D.vertex (G.edgeEndpoint e true)) (cuts.innerContact (e, true))
      rwa [segment_symm ℝ])
    have hne := cuts.innerContact_ne_vertex (e, true) (vertex_mem hG (e, true))
    have ht1 : t = 1 := (AffineMap.lineMap_injective ℝ hne) (by
      rw [AffineMap.lineMap_apply_one]
      exact (hz.symm.trans he).trans (congrArg D.vertex hv').symm)
    change ((attach (D := D) p).route e).position i t = ((p e).segments : ℝ) + 1 + t at hp
    refine ⟨true, ?_, hv'⟩
    rw [Route.AtEnd, hp, ht1]
    change ((p e).segments : ℝ) + 1 + 1 =
      ((((p e).prepend (D.vertex (G.edgeEndpoint e false))).append
        (D.vertex (G.edgeEndpoint e true))).segments : ℝ)
    simp [Nat.cast_add]

open RotationSystem in
private theorem attach_simple {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (p : Fin G.edges.length → Route)
    (ends : ∀ e, (p e).start = cuts.innerContact (e, false) ∧
      (p e).finish = cuts.innerContact (e, true))
    (simple : ∀ e, (p e).IsSimple)
    (contact : ∀ e (d : G.Dart) z, z ∈ cuts.innerSegment d → z ∈ (p e).support →
      d.1 = e ∧ z = cuts.innerContact d) (e : Fin G.edges.length) :
    ((attach (D := D) p).route e).IsSimple := by
  let a := D.vertex (G.edgeEndpoint e false)
  let b := D.vertex (G.edgeEndpoint e true)
  let q := (p e).prepend a
  have hs : a ≠ (p e).start := by
    rw [(ends e).1]
    exact (cuts.innerContact_ne_vertex (e, false) (vertex_mem hG (e, false))).symm
  have hf : (p e).finish ≠ b := by
    rw [(ends e).2]
    exact cuts.innerContact_ne_vertex (e, true) (vertex_mem hG (e, true))
  have hopen : (p e).start ≠ (p e).finish := by
    rw [(ends e).1, (ends e).2]
    exact (cuts.innerContact_injective h hG).ne (by simp)
  have atStart {u : ℝ} (hu : u ∈ Icc 0 1) :
      AffineMap.lineMap a (p e).start u ∈ cuts.innerSegment (e, false) := by
    change _ ∈ segment ℝ a (cuts.innerContact (e, false))
    rw [← (ends e).1]
    exact lineMap_mem_segment ℝ _ _ hu
  have atFinish {u : ℝ} (hu : u ∈ Icc 0 1) :
      AffineMap.lineMap (p e).finish b u ∈ cuts.innerSegment (e, true) := by
    change _ ∈ segment ℝ b (cuts.innerContact (e, true))
    rw [← (ends e).2, segment_symm ℝ]
    exact lineMap_mem_segment ℝ _ _ hu
  have hq : q.IsSimple := by
    apply (simple e).prepend hs
    intro j s t hₛ hₜ he
    have hj := (contact e (e, false) _ (atStart hₛ)
      (he.symm ▸ (p e).at_mem_support j hₜ)).2.trans (ends e).1.symm
    exact Or.inl ⟨AffineMap.lineMap_injective ℝ hs
      (hj.trans (AffineMap.lineMap_apply_one _ _).symm),
      (simple e).atEnd_of_eval_eq_endpoint hopen j hₜ false (he.symm.trans hj)⟩
  change (q.append b).IsSimple
  have hqf : q.finish = (p e).finish := Route.endpoint_prepend a (p e) true
  apply hq.append (fun he => hf (hqf.symm.trans he))
  intro i s t hₛ hₜ he
  rw [hqf] at he
  rcases Route.prepend_eval_cases a (p e) i s with ⟨j, hj, hp⟩ | ⟨hj, hp⟩
  · have hj' := hj.symm.trans he
    have hpoint := (contact e (e, true) _ (atFinish hₜ)
      (hj' ▸ (p e).at_mem_support j hₛ)).2.trans (ends e).2.symm
    refine Or.inl ⟨?_, AffineMap.lineMap_injective ℝ hf
      (hpoint.trans (AffineMap.lineMap_apply_zero _ _).symm)⟩
    have hEnd := (simple e).atEnd_of_eval_eq_endpoint hopen j hₛ true (hj'.trans hpoint)
    rw [Route.AtEnd, hp]
    change (p e).position j s = ((p e).segments : ℝ) at hEnd
    change 1 + (p e).position j s = (((p e).prepend a).segments : ℝ)
    have hcast : (((p e).prepend a).segments : ℝ) = ((p e).segments : ℝ) + 1 := by
      exact_mod_cast Route.segments_prepend a (p e)
    linarith
  · have heq := hj.symm.trans he
    obtain ⟨hab, hz⟩ := cuts.eq_vertex_of_mem_radialSegments h hG
      (show ((e, false) : G.Dart) ≠ (e, true) by simp)
      (cuts.innerSegment_subset_radialSegment _ (atStart hₛ))
      (cuts.innerSegment_subset_radialSegment _ (heq.symm ▸ atFinish hₜ))
    have hs0 : s = 0 := AffineMap.lineMap_injective ℝ hs
      (hz.trans (AffineMap.lineMap_apply_zero _ _).symm)
    have ht1 : t = 1 := AffineMap.lineMap_injective ℝ hf
      (heq.symm.trans (hz.trans ((congrArg D.vertex hab).trans
        (AffineMap.lineMap_apply_one _ _).symm)))
    exact Or.inr ⟨by rw [Route.AtEnd, hp, hs0]; rfl, ht1⟩

open RotationSystem in
/-- A continuous drawing with disjoint disk cuts has a polygonal embedding at the same
vertex positions. Each outgoing germ is a positive multiple of its disk contact vector. -/
theorem DiskCuts.exists_polygonal_embedding {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧
      ∀ d, P.germ d = (1 / 4 : ℝ) • (cuts.contact d - D.vertex d.vertex) := by
  obtain ⟨p, ends, simple, _, sep, avoid, radial⟩ := cuts.exists_simple_middle_routes h hG
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let P := attach (D := D) p
  have ep e := And.intro (ends e false) (ends e true)
  have vertexContacts (e : Fin G.edges.length) (i : Fin (P.route e).segments)
      {t : ℝ} (ht : t ∈ Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
      (he : (P.route e).eval i t = P.vertex v) :
      ∃ b, (P.route e).AtEnd i t b ∧ Dart.vertex (e, b) = v :=
    attach_vertex_contacts cuts hG p ep avoid e i ht hv he
  refine ⟨P, ⟨h.vertices_injective, attach_simple cuts h hG p ep simple radial,
    fun e i _ ht _ hv he => vertexContacts e i ht hv he, ?_⟩, rfl, ?_⟩
  · intro e f hne i j s t hs ht heq
    rcases eval_in_middle_or_radial cuts p ep e i hs with hm | ⟨b, hb⟩
    · rcases eval_in_middle_or_radial cuts p ep f j ht with hn | ⟨c, hc⟩
      · exact (Set.disjoint_left.mp (sep hne) hm (heq.symm ▸ hn)).elim
      · exact (hne.symm (radial e (f, c) _ (heq.symm ▸ hc) hm).1).elim
    rcases eval_in_middle_or_radial cuts p ep f j ht with hn | ⟨c, hc⟩
    · exact (hne (radial f (e, b) _ (heq ▸ hb) hn).1).elim
    have hbc : ((e, b) : G.Dart) ≠ (f, c) := fun he => hne (congrArg Prod.fst he)
    obtain ⟨_, hv⟩ := cuts.eq_vertex_of_mem_radialSegments h hG hbc
      (cuts.innerSegment_subset_radialSegment _ hb)
      (cuts.innerSegment_subset_radialSegment _ (heq.symm ▸ hc))
    have hdecl := vertex_mem hG ((e, b) : G.Dart)
    obtain ⟨u, hu, huv⟩ := vertexContacts e i hs hdecl hv
    obtain ⟨v, hw, hvw⟩ := vertexContacts f j ht hdecl (heq.symm.trans hv)
    exact ⟨u, v, hu, hw, huv.trans hvw.symm⟩
  · intro d
    exact (attach_germ cuts p ep d).trans (cuts.innerContact_sub_vertex d)

end Cslib.Complexity.Graph.ContinuousDrawing
