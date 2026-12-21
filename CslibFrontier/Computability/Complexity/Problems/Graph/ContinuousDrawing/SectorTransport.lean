/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorSamples
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalFaces
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Transport of corner samples to polygonal embeddings

A single polygonal replacement preserves joins among samples in the clockwise
vertex sectors. In the replacement, each sample lies in the component incident
to both boundary sides of its sector. Within each graph component, the cut
complement identifies exactly the samples in the same face orbit. If there is
an edge, every complementary component of the cut drawing contains a sample.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Metric RotationSystem Set
open Cslib.ForMathlib.IsOpen (joinedIn_iff_connectedComponentIn_eq)

variable {G : Graph} {D : ContinuousDrawing G}

/-- A polygonal replacement realizing the disk-contact rotation preserves joins
between the chosen corner samples and places each sample beside both boundary
sides of its corner. With an edge, these samples reach every component of the
cut complement. Each sample joins every point in its sector in the quarter-radius ball. -/
theorem exists_polygonal_embedding_with_sector_samples (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) :
    ∃ (P : PolygonalDrawing G) (sample : G.Dart → ℂ),
      P.IsEmbedding ∧ P.vertex = D.vertex ∧ P.Realizes r ∧
      (∀ d, sample d ∈ ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d, sample d ∉ P.support) ∧
      (∀ d e, JoinedIn cuts.supportᶜ (sample d) (sample e) ↔
        JoinedIn P.supportᶜ (sample d) (sample e)) ∧
      (∀ d,
        let face := connectedComponentIn P.supportᶜ (sample d)
        P.IsSegmentSideComponent (P.segmentEnd (r.rotate d)).1
          (if (r.rotate d).2 then -1 else 1) face ∧
        P.IsSegmentSideComponent (P.segmentEnd d).1 (if d.2 then 1 else -1) face) ∧
      (∀ d z, dist z (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
        cuts.InVertexSector r d ((z - D.vertex d.vertex).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ z (sample d)) ∧
      (G.edges ≠ [] → ∀ z ∉ cuts.support, ∃ d, JoinedIn cuts.supportᶜ z (sample d)) := by
  have hrad (d : G.Dart) := cuts.radius_pos _ (vertex_mem hG d)
  choose sample hs hsSector hlocalSample using fun d =>
    cuts.exists_vertex_sector_sample hD hG horder d
      (R := cuts.radius d.vertex / 4) (by linarith [hrad d]) (by linarith [hrad d])
  have hdisj : Disjoint cuts.support (range sample) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hmem ⟨d, rfl⟩
    exact (hs d).2 hmem
  have replacement (K : Set ℂ) (hK : IsClosed K)
      (hdisjK : Disjoint cuts.support K) :
      ∃ P : PolygonalDrawing G, P.IsEmbedding ∧ P.vertex = D.vertex ∧ P.Realizes r ∧
        Disjoint P.support K ∧
        (∀ x ∈ K, ∀ y ∈ K, JoinedIn cuts.supportᶜ x y ↔ JoinedIn P.supportᶜ x y) ∧
        ∀ d,
          let face := connectedComponentIn P.supportᶜ (sample d)
          P.IsSegmentSideComponent (P.segmentEnd (r.rotate d)).1
            (if (r.rotate d).2 then -1 else 1) face ∧
          P.IsSegmentSideComponent (P.segmentEnd d).1 (if d.2 then 1 else -1) face := by
    obtain ⟨P, hP, hvertex, hgerm, hprotect, hj, hlocal⟩ :=
      cuts.exists_polygonal_embedding_preserving_joins_on_closed hD hG hK hdisjK
    have hdir := cuts.direction_eq_of_germ_eq hgerm
    refine ⟨P, hP, hvertex, (cuts.clockwiseOrder_iff_realizes_of_germ_eq hP hgerm).mp horder,
      hprotect, fun x hx y hy => (hj x hx y hy).symm, fun d => ?_⟩
    have hv := vertex_mem hG d
    have hcenter : D.vertex d.vertex ∈ cuts.support := Or.inl (Or.inl ⟨_, hv, rfl⟩)
    have hdist : dist (sample d) (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) :=
      ⟨dist_pos.mpr (fun he => (hs d).2 (he.symm ▸ hcenter)), (hs d).1⟩
    exact cuts.polygonal_side_components_of_inVertexSector hD hG horder d hP hvertex
      (hdir d) (hdir (r.rotate d)) (by linarith [hrad d]) (hlocal _ hv) hdist (hsSector d)
  obtain ⟨P, hP, hvertex, hrealizes, hprotect, hj, hsides⟩ :=
    replacement (range sample) (finite_range sample).isClosed hdisj
  refine ⟨P, sample, hP, hvertex, hrealizes,
    hs, fun d hmem => Set.disjoint_left.mp hprotect hmem (mem_range_self d),
    fun d e => hj _ (mem_range_self d) _ (mem_range_self e), hsides, hlocalSample, ?_⟩
  intro hE z hz
  -- Fix the samples first, then protect the query point in the chosen replacement.
  let K := insert z (range sample)
  have hK : IsClosed K := ((finite_range sample).insert z).isClosed
  have hdisjK : Disjoint cuts.support K :=
    Set.disjoint_left.mpr fun y hy hyK =>
      hyK.elim (fun he => hz (he ▸ hy)) (Set.disjoint_left.mp hdisj hy)
  obtain ⟨Q, hQ, _, hQr, hQK, hjoin, hsideQ⟩ :=
    replacement K hK hdisjK
  have hQz : z ∉ Q.support := fun hm => Set.disjoint_left.mp hQK hm (mem_insert _ _)
  obtain ⟨f, hf, hside, _⟩ := hQ.exists_face_map_complement hQr hG hE
  obtain ⟨F, hF⟩ := hf ⟨_, z, hQz, rfl⟩
  obtain ⟨d, rfl⟩ := Quotient.exists_rep F
  have hsame := hQ.segment_side_component_unique _ (hsideQ d).2 (hside d _)
  have hsd : sample d ∈ K := mem_insert_of_mem _ (mem_range_self d)
  have hQd : sample d ∉ Q.support := fun hm => Set.disjoint_left.mp hQK hm hsd
  have heq : connectedComponentIn Q.supportᶜ (sample d) =
      connectedComponentIn Q.supportᶜ z := hsame.trans (congrArg Subtype.val hF)
  exact ⟨d, (hjoin z (mem_insert _ _) (sample d) hsd).mpr
    ((joinedIn_iff_connectedComponentIn_eq Q.isCompact_support.isClosed.isOpen_compl
      hQz hQd).mpr heq.symm)⟩

/-- The chosen samples of darts in the same graph component lie in the same
component of the cut complement exactly when the darts are in the same face orbit.
A sample joins all points in the same quarter-radius sector. For a drawing with an
edge, the samples cover every complement component. -/
theorem exists_complement_samples_same_face_iff (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) :
    ∃ sample : G.Dart → ℂ,
      (∀ d, sample d ∈ ball (D.vertex d.vertex) (cuts.radius d.vertex / 4) \ cuts.support) ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (connectedComponentIn cuts.supportᶜ (sample d) =
          connectedComponentIn cuts.supportᶜ (sample e) ↔ r.faceNext.SameCycle d e)) ∧
      (∀ d z, dist z (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
        cuts.InVertexSector r d ((z - D.vertex d.vertex).arg : Real.Angle) →
        JoinedIn cuts.supportᶜ z (sample d)) ∧
      (G.edges ≠ [] → ∀ z ∉ cuts.support, ∃ d, JoinedIn cuts.supportᶜ z (sample d)) := by
  obtain ⟨P, sample, hP, _, hrealizes, hs, hmem, hj, hsides, hlocalSample, hcover⟩ :=
    cuts.exists_polygonal_embedding_with_sector_samples hD hG horder
  obtain ⟨comp, hcomp, horbit⟩ := hP.exists_dart_components_sameFace_iff hrealizes hG
  have hlabel (d : G.Dart) : connectedComponentIn P.supportᶜ (sample d) = comp d := by
    exact hP.segment_side_component_unique _ (hsides d).2 (hcomp d _)
  refine ⟨sample, hs, (fun d e hde => ?_), hlocalSample, hcover⟩
  have horb := horbit d e hde
  rw [← hlabel d, ← hlabel e] at horb
  have hcompact : IsCompact cuts.support := by
    rw [← cuts.toContinuousDrawing_support]
    exact cuts.toContinuousDrawing.isCompact_support
  have hcut := joinedIn_iff_connectedComponentIn_eq hcompact.isClosed.isOpen_compl
    (hs d).2 (hs e).2
  have hpoly := joinedIn_iff_connectedComponentIn_eq P.isCompact_support.isClosed.isOpen_compl
    (hmem d) (hmem e)
  exact hcut.symm.trans ((hj d e).trans (hpoly.trans horb))

/-- For a drawing with an edge, its face orbits map onto the components of the
cut complement. Two orbits from the same graph component have distinct images
unless they are equal. Each image is the component containing the corresponding
sector near the vertex. -/
theorem exists_face_map_complement (cuts : D.DiskCuts)
    (hD : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {r : RotationSystem G} (horder : cuts.ClockwiseOrder r) (hE : G.edges ≠ []) :
    ∃ f : r.Face → {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C},
      Function.Surjective f ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e)) ∧
      ∀ d z, dist z (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) →
        cuts.InVertexSector r d ((z - D.vertex d.vertex).arg : Real.Angle) →
        (f (Quotient.mk _ d)).val = connectedComponentIn cuts.supportᶜ z := by
  obtain ⟨sample, hs, horbit, hlocalSample, hcover⟩ :=
    cuts.exists_complement_samples_same_face_iff hD hG horder
  let comp (d : G.Dart) := connectedComponentIn cuts.supportᶜ (sample d)
  let f : r.Face → {C : Set ℂ | ∃ z ∉ cuts.support, connectedComponentIn cuts.supportᶜ z = C} :=
    Quotient.lift (fun d => ⟨comp d, sample d, (hs d).2, rfl⟩)
      (fun d e he => Subtype.ext ((horbit d e (r.sameComponent_of_sameFace hG he)).mpr he))
  refine ⟨f, ?_, (fun d e hde => ?_), fun d z hz hsector => ?_⟩
  · rintro ⟨C, z, hz, rfl⟩
    obtain ⟨d, hd⟩ := hcover hE z hz
    exact ⟨Quotient.mk _ d, Subtype.ext (Cslib.ForMathlib.JoinedIn.connectedComponentIn_eq hd).symm⟩
  · exact ⟨fun he => (horbit d e hde).mp (congrArg Subtype.val he),
      fun he => congrArg f (Quotient.sound he)⟩
  · exact (Cslib.ForMathlib.JoinedIn.connectedComponentIn_eq (hlocalSample d z hz hsector)).symm

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts
