/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.AccessSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ConnectedEuler
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Face orbits and access paths in a continuous embedding

Small radial cuts assign each face orbit a component of the original complement.
The last contacts of finitely many prescribed access paths give stable orbit
labels for their target components. For a connected graph with an edge, the
bijection between face orbits and complement components gives Euler's formula.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric RotationSystem Set Cslib.ForMathlib

variable {G : Graph} {D : ContinuousDrawing G}

private theorem IsEmbedding.exists_access_cutoff (h : D.IsEmbedding)
    {v : ℕ} (hv : v ∈ G.vertices) {x : ℂ} (p : Path (D.vertex v) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ δ > (0 : ℝ), ∀ cuts : D.DiskCuts, (∀ w ∈ G.vertices, cuts.radius w < δ) →
      cuts.radius v < dist x (D.vertex v) ∧
      (∀ w ∈ G.vertices, w ≠ v →
        Disjoint (range p) (closedBall (D.vertex w) (cuts.radius w))) := by
  let W : Set ℕ := {w | w ∈ G.vertices ∧ w ≠ v}
  let Z := D.vertex '' W
  have hW : W.Finite := G.vertices.finite_toSet.subset (fun _ hw => hw.1)
  have hZD : Disjoint (range p) Z := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨w, ⟨hw, hwv⟩, he⟩
    by_cases hs : s = 0
    · rw [hs, p.source] at he
      exact hwv (h.vertices_injective hw hv he)
    · exact hp s hs (Or.inl ⟨w, hw, he⟩)
  obtain ⟨ρ, hρ, hsep⟩ := Metric.exists_pos_forall_lt_edist (isCompact_range p.continuous)
    (hW.image D.vertex).isClosed hZD
  have hx : x ≠ D.vertex v := fun he =>
    hp 1 one_ne_zero (Or.inl ⟨v, hv, he.symm.trans p.target.symm⟩)
  have hρ₀ : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  refine ⟨min (ρ : ℝ) (dist x (D.vertex v)), lt_min hρ₀ (dist_pos.mpr hx), fun cuts hcuts =>
    ⟨(hcuts v hv).trans_le (min_le_right _ _), fun w hw hne => ?_⟩⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ hm
  have hh := hsep (p s) (mem_range_self s) (D.vertex w) (mem_image_of_mem _ ⟨hw, hne⟩)
  rw [eDist_nnDist, ENNReal.coe_lt_coe] at hh
  have hdist : (ρ : ℝ) < dist (p s) (D.vertex w) := by exact_mod_cast hh
  exact ((hcuts w hw).trans ((min_le_left _ _).trans_lt hdist)).not_ge (mem_closedBall.mp hm)

private theorem IsEmbedding.exists_stable_access_vertexSector (h : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) {r : RotationSystem G}
    (hrot : ∀ cuts : D.DiskCuts, (∀ v ∈ G.vertices, cuts.radius v < ε₀) →
      cuts.ClockwiseOrder r)
    (a : G.Dart) {x : ℂ} (p : Path (D.vertex a.vertex) x)
    (hp : ∀ t : unitInterval, t ≠ 0 → p t ∉ D.support) :
    ∃ (ε : ℝ) (d : G.Dart), 0 < ε ∧ d.vertex = a.vertex ∧
      ∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < ε) →
        ∃ t : unitInterval, p t ∈ sphere (D.vertex a.vertex) (Q.radius a.vertex) ∧
          (∀ u : unitInterval, t < u → Q.radius a.vertex < dist (p u) (D.vertex a.vertex)) ∧
          (∀ s ∈ Ioc (0 : ℝ) 1,
            JoinedIn Q.supportᶜ x (AffineMap.lineMap (D.vertex a.vertex) (p t) s)) ∧
          Q.InVertexSector r d ((p t - D.vertex a.vertex).arg : Real.Angle) := by
  let T := {b : G.Dart // b.vertex = a.vertex ∧ r.rotate b ≠ b}
  have hvert (b : T) : (r.rotate b.val).vertex = a.vertex :=
    (r.vertex_rotate b.val).trans b.property.1
  let q (b : T) : Path (D.vertex (r.rotate b.val).vertex) x :=
    p.cast (congrArg D.vertex (hvert b)) rfl
  have hdata (b : T) := h.exists_stable_access_contact_order
    (vertex_mem hG (r.rotate b.val)) (r.vertex_rotate b.val) b.property.2 (q b)
    (by simpa only [q, Path.cast_coe] using hp)
  choose radius hpos hstable using hdata
  obtain ⟨η, hη, hcompat⟩ := h.exists_access_cutoff (vertex_mem hG a) p hp
  obtain ⟨δ, hδ, hδlt⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  simp only [zero_add] at hδlt
  let ε := min ε₀ (min η δ)
  have hε : 0 < ε := lt_min hε₀ (lt_min hη hδ)
  have hε₀' : ε ≤ ε₀ := min_le_left _ _
  have hεη : ε ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨P, _, _, _, hPrad, _, _, _, _, _, _, _, _⟩ :=
    h.exists_diskCuts_preserving_frontiers hG hε isClosed_empty (fun _ _ => notMem_empty _)
  have hP (v : ℕ) (hv : v ∈ G.vertices) : P.radius v < ε :=
    (hPrad v hv).1.trans_le (hPrad v hv).2
  have haccess (Q : D.DiskCuts) (hQ : ∀ v ∈ G.vertices, Q.radius v < ε) :=
    Q.exists_access_vertexSector h hG (hrot Q (fun v hv => (hQ v hv).trans_le hε₀'))
      a p hp
      (hcompat Q (fun v hv => (hQ v hv).trans_le hεη)).1
      (hcompat Q (fun v hv => (hQ v hv).trans_le hεη)).2
  obtain ⟨s, hs, hsAfter, _, d, ⟨hd, hsSector⟩, _⟩ := haccess P hP
  refine ⟨ε, d, hε, hd, fun Q hQ => ?_⟩
  obtain ⟨t, ht, htAfter, htRay, e, ⟨he, htSector⟩, _⟩ := haccess Q hQ
  refine ⟨t, ht, htAfter, htRay, ?_⟩
  by_cases hleaf : r.rotate d = d
  · have heq := ((r.sameCycle_iff d e).2 (hd.trans he.symm)).eq_of_left hleaf
    simpa only [← heq] using htSector
  · let b : T := ⟨d, hd, hleaf⟩
    have hbound (R : D.DiskCuts) (hR : ∀ v ∈ G.vertices, R.radius v < ε) :
        R.radius (r.rotate b.val).vertex < radius b :=
      (hR _ (vertex_mem hG _)).trans_le (hεδ.trans (hδlt b).le)
    have ho := hstable b P Q (hbound P hP) (hbound Q hQ) s t
      (by simpa only [q, Path.cast_coe, hvert] using hs)
      (by simpa only [q, Path.cast_coe, hvert] using hsAfter)
      (by simpa only [q, Path.cast_coe, hvert] using ht)
      (by simpa only [q, Path.cast_coe, hvert] using htAfter)
    rw [DiskCuts.InVertexSector, ite_eq_right hleaf] at hsSector ⊢
    have hvd := (r.vertex_rotate d).trans hd
    exact (by simpa only [q, Path.cast_coe, b, hvd] using ho :
      sbtw (P.direction (r.rotate d)) ((p s - D.vertex a.vertex).arg : Real.Angle)
          (P.direction d) ↔
        sbtw (Q.direction (r.rotate d)) ((p t - D.vertex a.vertex).arg : Real.Angle)
          (Q.direction d)).mp hsSector

/-- For an embedded graph with an edge, arbitrarily small cuts give a genus-zero
rotation whose face orbits map onto the original complement components. Within
each graph component, distinct orbits have distinct images. For each of finitely
many specified access paths, the sector of its last contact maps to the
component of its target. Every choice of cuts below the returned radius bound
gives the same clockwise rotation and the same sector for each prescribed path. -/
theorem IsEmbedding.exists_face_map_complement (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hE : G.edges ≠ [])
    {ε : ℝ} (hε : 0 < ε) {ι : Type*} [Finite ι]
    (a : ι → G.Dart) (x : ι → ℂ) (p : ∀ i, Path (D.vertex (a i).vertex) (x i))
    (hp : ∀ i (t : unitInterval), t ≠ 0 → p i t ∉ D.support) :
    ∃ (cuts : D.DiskCuts) (r : RotationSystem G)
      (f : r.Face → {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C})
      (label : ι → G.Dart) (η : ℝ), η ∈ Ioc 0 ε ∧
      (∀ v ∈ G.vertices, cuts.radius v < η) ∧
      (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < η) → Q.ClockwiseOrder r) ∧
      r.NumericalGenusZero ∧
      Function.Surjective f ∧
      (∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (f (Quotient.mk _ d) = f (Quotient.mk _ e) ↔ r.faceNext.SameCycle d e)) ∧
      (∀ i, (label i).vertex = (a i).vertex) ∧
      (∀ Q : D.DiskCuts, (∀ v ∈ G.vertices, Q.radius v < η) →
        ∀ i, ∃ t : unitInterval, p i t ∈ sphere (D.vertex (a i).vertex) (Q.radius (a i).vertex) ∧
          (∀ u : unitInterval, t < u →
            Q.radius (a i).vertex < dist (p i u) (D.vertex (a i).vertex)) ∧
          Q.InVertexSector r (label i) ((p i t - D.vertex (a i).vertex).arg : Real.Angle)) ∧
      ∀ i, (f (Quotient.mk _ (label i))).val = connectedComponentIn D.supportᶜ (x i) := by
  have hxD (i : ι) : x i ∉ D.support := by simpa only [Path.target] using hp i 1 one_ne_zero
  have hKvertex (v : ℕ) (hv : v ∈ G.vertices) : D.vertex v ∉ range x := by
    rintro ⟨i, he⟩
    exact hxD i (he.symm ▸ Or.inl ⟨v, hv, rfl⟩)
  obtain ⟨ρ, r, hρ, hgenus, _, hstable⟩ := hD.exists_stable_diskCuts_rotation hG
  choose radius label hpos hvertex hlabel using fun i =>
    hD.exists_stable_access_vertexSector hG hρ hstable (a i) (p i) (hp i)
  obtain ⟨δ, hδ, hδlt⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (0 : ℝ)) hpos
  simp only [zero_add] at hδlt
  let η := min (min ε ρ) δ
  have hη : 0 < η := lt_min (lt_min hε hρ) hδ
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hηρ : η ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hηδ : η ≤ δ := min_le_right _ _
  obtain ⟨cuts, E, W, _, hsmall, _, hxW, _, hWmatch, _, _, _, _⟩ :=
    hD.exists_diskCuts_preserving_frontiers hG hη (finite_range x).isClosed hKvertex
  have hrad (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < η :=
    (hsmall v hv).1.trans_le (hsmall v hv).2
  have hsmallRotation (Q : D.DiskCuts) (hQ : ∀ v ∈ G.vertices, Q.radius v < η) :
      Q.ClockwiseOrder r := hstable Q (fun v hv => (hQ v hv).trans_le hηρ)
  have hclock := hsmallRotation cuts hrad
  obtain ⟨cutFace, hsurj, hsame, hsector⟩ := cuts.exists_face_map_complement hD hG hclock hE
  have haccess (Q : D.DiskCuts) (hQ : ∀ v ∈ G.vertices, Q.radius v < η) (i : ι) :=
    hlabel i Q (fun v hv => (hQ v hv).trans_le (hηδ.trans (hδlt i).le))
  refine ⟨cuts, r, E.symm ∘ cutFace, label, η, ⟨hη, hηε⟩,
    hrad, hsmallRotation, hgenus, E.symm.surjective.comp hsurj,
    fun d e hde => E.symm.injective.eq_iff.trans (hsame d e hde), hvertex,
    (fun Q hQ i => ?_), fun i => ?_⟩
  · obtain ⟨t, ht, hpost, _, hangle⟩ := haccess Q hQ i
    exact ⟨t, ht, hpost, hangle⟩
  obtain ⟨t, ht, _, hray, hangle⟩ := haccess cuts hrad i
  let d := label i
  have hd : d.vertex = (a i).vertex := hvertex i
  let z := D.vertex (a i).vertex
  let w := AffineMap.lineMap z (p i t) (1 / 8 : ℝ)
  have hw : dist w z = (1 / 8) * cuts.radius (a i).vertex := by
    change dist (AffineMap.lineMap z (p i t) (1 / 8 : ℝ)) z = _
    rw [dist_lineMap_left, dist_comm z, mem_sphere.mp ht]
    norm_num
  have hpos := cuts.radius_pos _ (vertex_mem hG (a i))
  have hdisk : dist w (D.vertex d.vertex) ∈ Ioo 0 (cuts.radius d.vertex / 4) := by
    rw [hd]
    change dist w z ∈ Ioo 0 (cuts.radius (a i).vertex / 4)
    rw [hw]
    exact ⟨by linarith, by linarith⟩
  have hwne : w ≠ z := dist_pos.mp (by rw [hw]; positivity)
  have hwseg : w ∈ segment ℝ z (p i t) :=
    lineMap_mem_segment ℝ _ _ (by constructor <;> norm_num)
  have harg := Cslib.Polygonal.arg_sub_eq_of_mem_segment_left hwseg hwne
  have hangle' : cuts.InVertexSector r d ((w - D.vertex d.vertex).arg : Real.Angle) := by
    rw [hd]
    change cuts.InVertexSector r d ((w - z).arg : Real.Angle)
    rw [harg]
    exact hangle
  let C : {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C} :=
    ⟨_, x i, hxD i, rfl⟩
  have hxmatch : x i ∈ (E C).val := by
    have hm : x i ∈ C.val ∩ W := ⟨mem_connectedComponentIn (hxD i), hxW (mem_range_self i)⟩
    rw [hWmatch C] at hm
    exact hm.1
  obtain ⟨y, _, hy⟩ := (E C).property
  have hcutEq : cutFace (Quotient.mk _ d) = E C := Subtype.ext
    ((hsector d w hdisk hangle').trans
      ((JoinedIn.connectedComponentIn_eq (hray (1 / 8) (by constructor <;> norm_num))).symm.trans
        ((connectedComponentIn_eq (hy.symm ▸ hxmatch)).symm.trans hy)))
  change (E.symm (cutFace (Quotient.mk _ d))).val = C.val
  rw [hcutEq, E.symm_apply_apply]

/-- Euler's formula for the components of the complement of a connected
continuous graph embedding with at least one edge. -/
theorem IsEmbedding.compl_components_euler (hD : D.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hconn : G.induced.Preconnected) (hE : G.edges ≠ []) :
    let Faces := {C : Set ℂ | ∃ z ∉ D.support, connectedComponentIn D.supportᶜ z = C}
    G.vertices.toFinset.card + Nat.card Faces = G.edges.length + 2 := by
  obtain ⟨_, r, f, _, _, _, _, _, hgenus, hsurj, hsame, _, _, _⟩ :=
    hD.exists_face_map_complement hG hE zero_lt_one (ι := Fin 0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have hc (u : ℕ) (hu : u ∈ G.vertices) (v : ℕ) (hv : v ∈ G.vertices) :
      RotationCertificate.SameComponent G u v := ⟨hu, hv, hconn ⟨u, hu⟩ ⟨v, hv⟩⟩
  have hinj := r.injective_faceMap_of_preconnected hG hconn (fun d e h => (hsame d e h).mp)
  let d : G.Dart := (⟨0, List.length_pos_iff.mpr hE⟩, false)
  have heuler := (r.numericalGenusZero_iff_connected_euler hG hc d).mp hgenus
  rwa [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)] at heuler

end Cslib.Complexity.Graph.ContinuousDrawing
