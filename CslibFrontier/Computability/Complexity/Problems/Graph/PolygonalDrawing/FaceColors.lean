/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SegmentArrangement
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Sectors
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Components
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceDartColors
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Geometry.Polygonal.RayParityTransport

/-!
# Right-side colors of polygonal drawings

The construction uses one internally chosen ray direction, actual segment endpoints,
and angular prefix sums. Segment interiors transport colors, the two bend germs transport
them through each bend, and literal clockwise realization identifies the empty vertex sectors.
`HasRegularContacts.exists_dart_colors` includes the indexed route crossing parity in
the sum of the two endpoint colors. For an embedding, ray parity is constant on each
component of the plane complement and its jump across each edge is the edge label.
Within an edge component, this identifies the complement component incident on a dart
with its formal face orbit.
`HasRegularContacts.exists_faceColors_of_pairwise_even_crossings` and
`IsEmbedding.exists_faceColors` give colors on the actual face quotient.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Polygonal Set Filter
open scoped Topology

variable {G : Graph} {D : PolygonalDrawing G}

open Classical in
private noncomputable def endpointSet (D : PolygonalDrawing G) : Finset ℂ :=
  Finset.univ.image D.segmentStart ∪ Finset.univ.image D.segmentFinish

private structure Frame (D : PolygonalDrawing G) where
  u : ℂ
  nonzero : u ≠ 0
  heights : Set.InjOn (fun z => (u * z).im) (↑(endpointSet D) : Set ℂ)

private def Frame.a (F : Frame D) (i : D.SegmentIndex) : ℂ := F.u * D.segmentStart i
private def Frame.b (F : Frame D) (i : D.SegmentIndex) : ℂ := F.u * D.segmentFinish i

private theorem Frame.mem_start (_F : Frame D) (i : D.SegmentIndex) :
    D.segmentStart i ∈ endpointSet D := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem Frame.mem_finish (_F : Frame D) (i : D.SegmentIndex) :
    D.segmentFinish i ∈ endpointSet D := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem Frame.endpoint (F : Frame D) (k : D.SegmentIndex × Bool) :
    rayEndpoint F.a F.b k = F.u * rayEndpoint D.segmentStart D.segmentFinish k := by
  rcases k with ⟨i, tag⟩
  cases tag <;> rfl

private theorem Frame.vector (F : Frame D) (k : D.SegmentIndex × Bool) :
    rayEndVector F.a F.b k = F.u * rayEndVector D.segmentStart D.segmentFinish k := by
  rcases k with ⟨i, tag⟩
  cases tag <;> simp [rayEndVector, a, b, mul_sub]

private theorem Frame.mem_endpoint (F : Frame D) (k : D.SegmentIndex × Bool) :
    rayEndpoint D.segmentStart D.segmentFinish k ∈ endpointSet D := by
  rcases k with ⟨i, tag⟩
  cases tag
  · exact F.mem_start i
  · exact F.mem_finish i

private theorem Frame.height (F : Frame D) (hsimple : ∀ e, (D.route e).IsSimple)
    (i : D.SegmentIndex) : (F.a i).im ≠ (F.b i).im := by
  intro h
  exact (hsimple i.1).segment_ne i.2 (F.heights (F.mem_start i) (F.mem_finish i) h)

private noncomputable def Frame.scale (F : Frame D) : ℂ →ᵃ[ℝ] ℂ :=
  ((LinearMap.mulLeft ℂ F.u).restrictScalars ℝ).toAffineMap

private theorem Frame.scale_injective (F : Frame D) : Function.Injective F.scale :=
  fun _ _ h => mul_left_cancel₀ F.nonzero h

private theorem Frame.lineMap (F : Frame D) (i : D.SegmentIndex) (t : ℝ) :
    AffineMap.lineMap (F.a i) (F.b i) t =
      F.u * AffineMap.lineMap (D.segmentStart i) (D.segmentFinish i) t :=
  (F.scale.apply_lineMap _ _ t).symm

private theorem Frame.open_inter (F : Frame D) (i j : D.SegmentIndex) :
    openSegment ℝ (F.a i) (F.b i) ∩ openSegment ℝ (F.a j) (F.b j) =
      F.scale '' (openSegment ℝ (D.segmentStart i) (D.segmentFinish i) ∩
        openSegment ℝ (D.segmentStart j) (D.segmentFinish j)) := by
  rw [Set.image_inter F.scale_injective, image_openSegment ℝ F.scale, image_openSegment ℝ F.scale]
  rfl

private theorem Frame.disjoint (F : Frame D) (hD : D.IsEmbedding)
    (i j : D.SegmentIndex) (hne : j ≠ i) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    AffineMap.lineMap (F.a i) (F.b i) t ∉ segment ℝ (F.a j) (F.b j) := by
  rw [segment_eq_image_lineMap]
  rintro ⟨s, hs, heq⟩
  rw [F.lineMap, F.lineMap] at heq
  exact hD.segment_interior_disjoint i j hne t ht
    (mul_left_cancel₀ F.nonzero heq ▸ lineMap_mem_segment ℝ _ _ hs)

private theorem Frame.remote (F : Frame D)
    (hcontact : ∀ (k : D.SegmentIndex × Bool) j,
      rayEndpoint D.segmentStart D.segmentFinish k ∈
        segment ℝ (D.segmentStart j) (D.segmentFinish j) →
      D.segmentStart j = rayEndpoint D.segmentStart D.segmentFinish k ∨
      D.segmentFinish j = rayEndpoint D.segmentStart D.segmentFinish k)
    (k : D.SegmentIndex × Bool) (j : D.SegmentIndex)
    (ha : F.a j ≠ rayEndpoint F.a F.b k) (hb : F.b j ≠ rayEndpoint F.a F.b k) :
    (rayEndpoint F.a F.b k).im ≠ (F.a j).im ∧
      (rayEndpoint F.a F.b k).im ≠ (F.b j).im ∧
      rayEndpoint F.a F.b k ∉ segment ℝ (F.a j) (F.b j) := by
  have ha' : D.segmentStart j ≠ rayEndpoint D.segmentStart D.segmentFinish k := fun h => ha <| by
    rw [F.endpoint]
    exact congrArg (F.u * ·) h
  have hb' : D.segmentFinish j ≠ rayEndpoint D.segmentStart D.segmentFinish k := fun h => hb <| by
    rw [F.endpoint]
    exact congrArg (F.u * ·) h
  refine ⟨fun h => ha'
      (F.heights (F.mem_endpoint k) (F.mem_start j) (by rwa [F.endpoint] at h)).symm,
    fun h => hb' (F.heights (F.mem_endpoint k) (F.mem_finish j) (by rwa [F.endpoint] at h)).symm,
    ?_⟩
  rw [segment_eq_image_lineMap]
  rintro ⟨t, ht, heq⟩
  rw [F.lineMap, F.endpoint] at heq
  exact (hcontact k j (mul_left_cancel₀ F.nonzero heq ▸ lineMap_mem_segment ℝ _ _ ht)).elim ha' hb'

private structure Frame.Contacts (F : Frame D) : Prop where
  height : ∀ i, (F.a i).im ≠ (F.b i).im
  distinct : ∀ k e : D.SegmentIndex × Bool, rayEndpoint F.a F.b e = rayEndpoint F.a F.b k →
    turnArg (rayEndVector F.a F.b e) = turnArg (rayEndVector F.a F.b k) → e = k
  atBend : ∀ e (i : Fin (D.route e).bends) (k : D.SegmentIndex × Bool),
    rayEndpoint D.segmentStart D.segmentFinish k = (D.route e).point i.castSucc.succ →
    k = (⟨e, i.castSucc⟩, true) ∨ k = (⟨e, i.succ⟩, false)
  atVertex : ∀ v ∈ G.vertices, ∀ k : D.SegmentIndex × Bool,
    rayEndpoint D.segmentStart D.segmentFinish k = D.vertex v →
    ∃ d : Dart G, d.vertex = v ∧ D.segmentEnd d = k

private theorem Frame.contacts_of_embedding (F : Frame D) (hD : D.IsEmbedding) :
    F.Contacts := by
  refine ⟨F.height hD.simple, ?_, hD.segment_ends_at_bend, hD.segment_end_at_vertex⟩
  apply rayEndVector_injective_of_open_inter_subsingleton F.a F.b
    (fun i h => F.height hD.simple i (congrArg Complex.im h))
  rintro i j hij z ⟨hzi, hzj⟩
  rw [openSegment_eq_image_lineMap] at hzi
  obtain ⟨t, ht, rfl⟩ := hzi
  exact (F.disjoint hD i j hij.symm t ht (openSegment_subset_segment ℝ _ _ hzj)).elim

private theorem Frame.regular_open_inter (F : Frame D) (hD : D.HasRegularContacts)
    (i j : D.SegmentIndex) (hij : i ≠ j) :
    (openSegment ℝ (F.a i) (F.b i) ∩ openSegment ℝ (F.a j) (F.b j)).Subsingleton := by
  rw [F.open_inter]
  exact (hD.open_inter_subsingleton i j hij).image _

private theorem Frame.contacts_of_regular (F : Frame D) (hD : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple) : F.Contacts := by
  refine ⟨F.height hsimple, ?_, hD.segment_ends_at_bend hsimple, ?_⟩
  · exact rayEndVector_injective_of_open_inter_subsingleton F.a F.b
      (fun i h => F.height hsimple i (congrArg Complex.im h)) (F.regular_open_inter hD)
  · intro v hv
    exact D.segment_end_at_vertex_of_contacts v (fun e i t ht => hD.vertex_contacts e i t ht v hv)

private theorem Frame.even (F : Frame D) (x : Fin G.edges.length → Bool) (hx : G.VertexEven x)
    (p : ℂ) :
    (∑ i : D.SegmentIndex, ((if F.a i = p then x i.1 else 0) +
      (if F.b i = p then x i.1 else 0))) = false :=
  D.segment_endpoints_even x hx F.u p

private noncomputable def Frame.color (F : Frame D) (x : Fin G.edges.length → Bool)
    (k : D.SegmentIndex × Bool) : Bool :=
  rayGermColor F.a F.b (fun i => x i.1) (rayEndpoint F.a F.b k) (rayEndVector F.a F.b k)

private theorem Frame.color_adjacent (F : Frame D) (hc : F.Contacts)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) (p : ℂ)
    (k l : D.SegmentIndex × Bool)
    (hk : rayEndpoint F.a F.b k = p) (hl : rayEndpoint F.a F.b l = p) (hkl : k ≠ l)
    (hgap : ∀ j : D.SegmentIndex × Bool, rayEndpoint F.a F.b j = p → j ≠ k → j ≠ l →
      ¬sbtw ((rayEndVector F.a F.b k).arg : Real.Angle)
        ((rayEndVector F.a F.b j).arg : Real.Angle)
        ((rayEndVector F.a F.b l).arg : Real.Angle)) :
    F.color x k + F.color x l = x k.1.1 := by
  unfold Frame.color
  rw [hk, hl]
  exact rayGermColor_adjacent F.a F.b (fun i => x i.1) hc.height p
    (F.even x hx p) k l hk hl hkl
    (fun j f hj hf h => hc.distinct f j (hj.trans hf.symm) h) hgap

private theorem Frame.color_ends (F : Frame D) (hD : D.IsEmbedding) (hc : F.Contacts)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) (i : D.SegmentIndex) :
    F.color x (i, false) + F.color x (i, true) = x i.1 := by
  exact rayGermColor_ends F.a F.b (fun i => x i.1) hc.height (F.even x hx) i
    (F.disjoint hD i) (F.remote hD.segment_endpoint_contact) hc.distinct

private theorem Frame.color_bend (F : Frame D) (hc : F.Contacts)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x)
    (e : Fin G.edges.length) (i : Fin (D.route e).bends) :
    F.color x (⟨e, i.castSucc⟩, true) + F.color x (⟨e, i.succ⟩, false) = x e := by
  let k : D.SegmentIndex × Bool := (⟨e, i.castSucc⟩, true)
  let l : D.SegmentIndex × Bool := (⟨e, i.succ⟩, false)
  let p := F.u * (D.route e).point i.castSucc.succ
  refine F.color_adjacent hc x hx p k l rfl rfl
    (fun h => Bool.false_ne_true (congrArg Prod.snd h).symm) fun j hj hjk hjl => ?_
  rw [F.endpoint] at hj
  exact ((hc.atBend e i j (mul_left_cancel₀ F.nonzero hj)).elim hjk hjl).elim

private theorem Frame.color_route_ends_of_segment_crossings (F : Frame D)
    (x : Fin G.edges.length → Bool) (e : Fin G.edges.length)
    (crossings : Fin (D.route e).segments → Bool)
    (hsegment : ∀ i, F.color x (⟨e, i⟩, false) + F.color x (⟨e, i⟩, true) =
      x e + crossings i)
    (hbend : ∀ i : Fin (D.route e).bends,
      F.color x (⟨e, i.castSucc⟩, true) + F.color x (⟨e, i.succ⟩, false) = x e) :
    F.color x (D.segmentEnd (e, false)) + F.color x (D.segmentEnd (e, true)) =
      x e + ∑ i, crossings i := by
  let p (i : Fin (D.route e).segments) := F.color x (⟨e, i⟩, false)
  let q (i : Fin (D.route e).segments) := F.color x (⟨e, i⟩, true)
  let n := (D.route e).bends
  have telescope :
      (∑ i : Fin (n + 1), (p i + q i)) + (∑ i : Fin n, (q i.castSucc + p i.succ)) =
        p 0 + q (Fin.last n) := by
    simpa only [BooleanRing.sub_eq_add, add_comm] using
      Fin.sum_univ_adjacent_differences (n := n) p q
  change p 0 + q (Fin.last n) = _
  rw [← telescope, Finset.sum_congr rfl (fun i _ => hsegment i),
    Finset.sum_congr rfl (fun i _ => hbend i), Finset.sum_add_distrib,
    Fin.sum_univ_succ (fun _ : Fin (n + 1) => x e)]
  calc
    _ = (x e + ∑ i, crossings i) + ((∑ _i : Fin n, x e) + ∑ _i : Fin n, x e) := by ac_rfl
    _ = _ := by rw [BooleanRing.add_self, add_zero]

private theorem Frame.color_route_ends (F : Frame D) (hD : D.IsEmbedding) (hc : F.Contacts)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) (e : Fin G.edges.length) :
    F.color x (D.segmentEnd (e, false)) + F.color x (D.segmentEnd (e, true)) = x e := by
  simpa only [Finset.sum_const_zero, add_zero] using
    F.color_route_ends_of_segment_crossings x e (fun _ => 0)
      (fun i => (F.color_ends hD hc x hx ⟨e, i⟩).trans (add_zero _).symm) (F.color_bend hc x hx e)

private theorem Frame.color_vertex (F : Frame D) (hc : F.Contacts)
    {r : RotationSystem G} (hR : D.Realizes r)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x)
    (d : Dart G) (hv : d.vertex ∈ G.vertices) :
    F.color x (D.segmentEnd d) + F.color x (D.segmentEnd (r.rotate.symm d)) = x d.1 := by
  classical
  let a := r.rotate.symm d
  let k := D.segmentEnd d
  let l := D.segmentEnd a
  let p := F.u * D.vertex d.vertex
  have har : r.rotate a = d := r.rotate.apply_symm_apply d
  have hav : a.vertex = d.vertex := by rw [← har, r.vertex_rotate]
  have hk : rayEndpoint F.a F.b k = p := by rw [F.endpoint, D.segmentEnd_endpoint]
  have hl : rayEndpoint F.a F.b l = p := by rw [F.endpoint, D.segmentEnd_endpoint, hav]
  have hclass (j : D.SegmentIndex × Bool) (hj : rayEndpoint F.a F.b j = p) :
      ∃ c : Dart G, c.vertex = d.vertex ∧ D.segmentEnd c = j := by
    rw [F.endpoint] at hj
    exact hc.atVertex d.vertex hv j (mul_left_cancel₀ F.nonzero hj)
  by_cases had : a = d
  · have hfixed : r.rotate d = d := had ▸ har
    have hsum : (∑ j : D.SegmentIndex × Bool,
        if rayEndpoint F.a F.b j = p then x j.1.1 else 0) = x d.1 := by
      rw [Finset.sum_eq_single k (fun j _ hj => ite_eq_right fun hp => hj ?_) (by simp)]
      · exact ite_eq_left hk
      · obtain ⟨c, hcv, hcj⟩ := hclass j hp
        exact (((r.sameCycle_iff c d).mpr hcv).eq_of_right hfixed ▸ hcj).symm
    have heven : (∑ j : D.SegmentIndex × Bool,
        if rayEndpoint F.a F.b j = p then x j.1.1 else 0) = 0 := by
      simpa only [Fintype.sum_prod_type, Fintype.sum_bool, rayEndpoint,
        Bool.false_eq_true, ↓reduceIte, add_comm, Bool.zero_eq_false] using F.even x hx p
    change F.color x (D.segmentEnd d) + F.color x (D.segmentEnd a) = x d.1
    rw [had, BooleanRing.add_self, hsum.symm.trans heven]
  · refine F.color_adjacent hc x hx p k l hk hl (fun h => had (D.segmentEnd_injective h.symm))
      fun j hj hjk hjl => ?_
    obtain ⟨c, hcv, rfl⟩ := hclass j hj
    change ¬sbtw ((rayEndVector F.a F.b (D.segmentEnd d)).arg : Real.Angle)
      ((rayEndVector F.a F.b (D.segmentEnd c)).arg : Real.Angle)
      ((rayEndVector F.a F.b (D.segmentEnd a)).arg : Real.Angle)
    simp only [F.vector, D.segmentEnd_vector]
    rw [sbtw_arg_mul_iff F.u (D.germ d) (D.germ c) (D.germ a) F.nonzero
      (hR.nonzero d) (hR.nonzero c) (hR.nonzero a)]
    exact hR.not_sbtw_inverse_rotate d c hcv (fun h => hjk (congrArg D.segmentEnd h))
      (fun h => hjl (congrArg D.segmentEnd h))

open Classical in
private noncomputable def Frame.crossingParity (F : Frame D) (x : Fin G.edges.length → Bool)
    (i : D.SegmentIndex) : Bool :=
  ∑ j, (@ite Bool (j = i) (Classical.propDecidable _) 0 (x j.1)) * decide
    ((openSegment ℝ (F.a j) (F.b j) ∩ openSegment ℝ (F.a i) (F.b i)).Nonempty)

private theorem Frame.color_regular_segment (F : Frame D) (hD : D.HasRegularContacts)
    (hc : F.Contacts) (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) (i : D.SegmentIndex) :
    F.color x (i, false) + F.color x (i, true) = x i.1 + F.crossingParity x i := by
  have hnodes (j : D.SegmentIndex) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
      AffineMap.lineMap (F.a i) (F.b i) t ≠ F.a j ∧
      AffineMap.lineMap (F.a i) (F.b i) t ≠ F.b j := by
    have hmem := lineMap_mem_openSegment ℝ (D.segmentStart i) (D.segmentFinish i) ht
    obtain ⟨ha, hb⟩ := hD.endpoints_avoid_interiors j i
    rw [F.lineMap]
    exact ⟨fun h => ha (mul_left_cancel₀ F.nonzero h ▸ hmem),
      fun h => hb (mul_left_cancel₀ F.nonzero h ▸ hmem)⟩
  have hcontact (k : D.SegmentIndex × Bool) (j : D.SegmentIndex)
      (hp : rayEndpoint D.segmentStart D.segmentFinish k ∈
        segment ℝ (D.segmentStart j) (D.segmentFinish j)) :
      D.segmentStart j = rayEndpoint D.segmentStart D.segmentFinish k ∨
        D.segmentFinish j = rayEndpoint D.segmentStart D.segmentFinish k := by
    by_contra! h
    have hopen := mem_openSegment_of_ne_left_right h.1 h.2 hp
    rcases k with ⟨k, tag⟩
    cases tag
    · exact (hD.endpoints_avoid_interiors k j).1 hopen
    · exact (hD.endpoints_avoid_interiors k j).2 hopen
  exact rayGermColor_ends_add_eq_crossings F.a F.b (fun j => x j.1) hc.height
    (F.even x hx) i (fun j _ _ => hnodes j)
    (fun j hji _ => F.regular_open_inter hD j i hji)
    (fun side => F.remote hcontact (i, side)) (fun side => hc.distinct (i, side))

private theorem Frame.sum_crossingParity (F : Frame D) (x : Fin G.edges.length → Bool)
    (e : Fin G.edges.length) (hsimple : (D.route e).IsSimple) :
    (∑ i : Fin (D.route e).segments, F.crossingParity x ⟨e, i⟩) =
      ∑ f : Fin G.edges.length, (if f = e then 0 else x f) *
        (D.route f).intersectionParity (D.route e) := by
  classical
  unfold Frame.crossingParity
  simp_rw [F.open_inter, Set.image_nonempty, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hfe : f = e
  · subst f
    rw [ite_eq_left rfl, zero_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hji : j = i
    · subst j
      simp
    · have hn : ¬(openSegment ℝ (D.segmentStart ⟨e, j⟩) (D.segmentFinish ⟨e, j⟩) ∩
          openSegment ℝ (D.segmentStart ⟨e, i⟩) (D.segmentFinish ⟨e, i⟩)).Nonempty := by
        rintro ⟨z, hj, hi⟩
        rw [openSegment_eq_image_lineMap] at hj hi
        obtain ⟨s, hs, hsz⟩ := hj
        obtain ⟨t, ht, htz⟩ := hi
        exact hji (hsimple.index_time_eq_of_eval_eq_of_mem_Ioo j i hs
          ⟨ht.1.le, ht.2.le⟩ (hsz.trans htz.symm)).1
      simp [hn, ← Bool.zero_eq_false]
  · simp only [Sigma.mk.injEq, hfe, false_and, ↓reduceIte,
      Route.intersectionParity, Finset.mul_sum, segmentStart, segmentFinish]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (x f * ·) (Bool.decide_congr Iff.rfl)

open Classical in
/-- A vertex-even edge selection on a regular polygonal drawing with simple routes has
clockwise-side colors on its darts. The sum across a route is its label plus the indexed
crossings with the other selected routes. The sum across an empty vertex sector is the
label of its first ray in counterclockwise order. -/
theorem HasRegularContacts.exists_dart_colors {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) :
    ∃ color : Dart G → Bool,
      (∀ e, color (e, false) + color (e, true) = x e +
        ∑ f : Fin G.edges.length, (if f = e then 0 else x f) *
          (D.route f).intersectionParity (D.route e)) ∧
      (∀ d, color d + color (r.rotate.symm d) = x d.1) := by
  classical
  obtain ⟨u, hu, hheight⟩ := exists_mul_im_injOn (endpointSet D)
  let F : Frame D := ⟨u, hu, hheight⟩
  have hc := F.contacts_of_regular hD hsimple
  exact ⟨fun d => F.color x (D.segmentEnd d),
    fun e => F.sum_crossingParity x e (hsimple e) ▸ F.color_route_ends_of_segment_crossings x e
      (fun i => F.crossingParity x ⟨e, i⟩) (fun i => F.color_regular_segment hD hc x hx ⟨e, i⟩)
      (F.color_bend hc x hx e),
    fun d => F.color_vertex hc hR x hx d (RotationSystem.vertex_mem hG d)⟩

private theorem faceColors_of_route_and_sector_colors {r : RotationSystem G}
    (x : Fin G.edges.length → Bool) (color : Dart G → Bool)
    (hedge : ∀ e, color (e, false) + color (e, true) = x e)
    (hsector : ∀ d, color d + color (r.rotate.symm d) = x d.1) :
    ∃ q : r.Face → Bool, r.faceBoundary q = x := by
  have edge : ∀ d : Dart G, color d + color d.reverse = x d.1
    | (e, false) => hedge e
    | (e, true) => (add_comm _ _).trans (hedge e)
  refine r.exists_faceColors_of_dartColors x (fun d => color d.reverse) (fun d => ?_) fun d => ?_
  · have step := add_left_cancel ((add_comm _ _).trans ((edge (r.rotate d).reverse).trans
      (hsector (r.rotate d).reverse.reverse).symm))
    simpa only [RotationSystem.faceNext, Dart.reverse_reverse, Equiv.symm_apply_apply] using step
  · rw [Dart.reverse_reverse, ← Bool.add_eq_xor, add_comm]
    exact edge d

/-- In a regular polygonal drawing with simple routes and even crossings between
every distinct edge pair, every vertex-even selection is an actual face boundary
of the clockwise rotation. -/
theorem HasRegularContacts.exists_faceColors_of_pairwise_even_crossings
    {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple)
    (heven : ∀ e f, e ≠ f → (D.route e).intersectionParity (D.route f) = false)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) :
    ∃ q : r.Face → Bool, r.faceBoundary q = x := by
  classical
  obtain ⟨color, he, hsector⟩ := hD.exists_dart_colors hsimple hR hG x hx
  apply faceColors_of_route_and_sector_colors x color _ hsector
  intro e
  rw [he]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun f _ => ?_)
  by_cases h : f = e
  · simp [h]
  · simp [h, heven f e h, ← Bool.zero_eq_false]

/-- Every vertex-even indexed edge label of an actual polygonal embedding is the
boundary of colors on the actual face quotient of the literally realized clockwise
rotation. The multiplier and all side transport are constructed internally from the
finite real-affine segments. No genus or topological separation hypothesis is used. -/
theorem IsEmbedding.exists_faceColors {G : Graph} {D : PolygonalDrawing G}
    (hD : D.IsEmbedding) {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) :
    ∃ q : r.Face → Bool, r.faceBoundary q = x := by
  classical
  obtain ⟨u, hu, hheight⟩ := exists_mul_im_injOn (endpointSet D)
  let F : Frame D := ⟨u, hu, hheight⟩
  have hc := F.contacts_of_embedding hD
  let color (d : Dart G) : Bool := F.color x (D.segmentEnd d)
  exact faceColors_of_route_and_sector_colors x color (F.color_route_ends hD hc x hx)
    (fun d => F.color_vertex hc hR x hx d (RotationSystem.vertex_mem hG d))

private noncomputable def Frame.rayColor (F : Frame D) (x : Fin G.edges.length → Bool)
    (z : ℂ) : Bool := rayParity F.a F.b (fun j => x j.1) (F.u * z)

open Classical in
private noncomputable def Frame.complementColor (F : Frame D) (x : Fin G.edges.length → Bool)
    (face : Set ℂ) : Bool := if h : face.Nonempty then F.rayColor x h.some else false

private theorem Frame.complementColor_eq (F : Frame D) (hD : D.IsEmbedding)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x) (z : ℂ) (hz : z ∉ D.support) :
    F.complementColor x (connectedComponentIn D.supportᶜ z) = F.rayColor x z := by
  classical
  let C := connectedComponentIn D.supportᶜ z
  have hmem : z ∈ C := mem_connectedComponentIn hz
  have hC : C.Nonempty := ⟨z, hmem⟩
  rw [Frame.complementColor, dite_eq_left hC]
  refine isPreconnected_connectedComponentIn.constant ?_ hC.some_mem hmem
  intro w hw
  have havoid (i : D.SegmentIndex) (_ : x i.1 = true) :
      F.u * w ∉ segment ℝ (F.a i) (F.b i) := by
    rw [segment_eq_image_lineMap]
    rintro ⟨t, ht, heq⟩
    rw [F.lineMap] at heq
    have hp := mul_left_cancel₀ F.nonzero heq
    exact connectedComponentIn_subset _ _ hw (mem_union_right _
      (mem_iUnion.mpr ⟨i.1, hp ▸ (D.route i.1).at_mem_support i.2 ht⟩))
  have hloc := eventually_rayParity_eq_of_even F.a F.b (fun j => x j.1)
    (F.height hD.simple) (F.even x hx) (F.u * w) havoid
  exact ((continuousAt_const.congr_of_eventuallyEq hloc).comp
    (show ContinuousAt (fun p : ℂ => F.u * p) w by fun_prop)).continuousWithinAt

private theorem Frame.side_at_horizontal_shift (F : Frame D) (hD : D.IsEmbedding)
    (i : D.SegmentIndex) (t s : ℝ) :
    let z := (D.route i.1).eval i.2 t
    let v := F.b i - F.a i
    D.segmentSide i (z + (s : ℂ) / F.u) = -(s * v.im) / Complex.normSq v := by
  let a := D.segmentStart i
  let b := D.segmentFinish i
  let z := (D.route i.1).eval i.2 t
  let v := F.b i - F.a i
  have hab := (hD.simple i.1).segment_ne i.2
  have hzero := (D.mem_range_lineMap_iff_side_eq_zero i hab.symm z).mp ⟨t, rfl⟩
  have hv : v = F.u * (b - a) := by simp only [v, Frame.a, Frame.b, mul_sub, a, b]
  change (((z + (s : ℂ) / F.u) - a) / (b - a)).im = _
  rw [show z + (s : ℂ) / F.u - a = (z - a) + (s : ℂ) / F.u by abel, add_div,
    Complex.add_im, show ((z - a) / (b - a)).im = 0 from hzero, zero_add, div_div, ← hv]
  change ((s : ℂ) / v).im = -(s * v.im) / Complex.normSq v
  simp only [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_div,
    zero_sub, neg_div]

private theorem Frame.side_colors (F : Frame D) (hD : D.IsEmbedding)
    (x : Fin G.edges.length → Bool) (hx : G.VertexEven x)
    (i : D.SegmentIndex) {left right : Set ℂ}
    (hleft : D.IsSegmentSideComponent i 1 left)
    (hright : D.IsSegmentSideComponent i (-1) right) :
    F.complementColor x left + F.complementColor x right = x i.1 := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [t], by norm_num [t]⟩
  let z := (D.route i.1).eval i.2 t
  let p (s : ℝ) := z + (s : ℂ) / F.u
  let v := F.b i - F.a i
  have hv : v.im ≠ 0 := sub_ne_zero.mpr (F.height hD.simple i).symm
  obtain ⟨R, hR, hball⟩ := hD.exists_segment_ball_support_eq i ht
  obtain ⟨L, hL, hl⟩ := hleft.2 t ht
  obtain ⟨S, hS, hr⟩ := hright.2 t ht
  let ε := min R (min L S)
  have hε : 0 < ε := lt_min hR (lt_min hL hS)
  have hpar := eventually_rayParity_add_horizontal F.a F.b (fun j => x j.1)
    (F.height hD.simple) i t ht (F.u * z) (F.lineMap i t).symm
    (fun j hj h => F.disjoint hD i j hj t ht ((F.lineMap i t).symm ▸ h))
  have hp0 : p 0 = z := by simp only [p, Complex.ofReal_zero, zero_div, add_zero]
  have hcont : Continuous p := by unfold p; fun_prop
  have hdist : ∀ᶠ s in 𝓝 0, p s ∈ Metric.ball z ε := by
    have he : Metric.ball z ε ∈ 𝓝 (p 0) :=
      hp0 ▸ Metric.ball_mem_nhds z hε
    exact hcont.continuousAt he
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (hdist.and hpar)
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsδ : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hs]; exact half_lt_self hδ
  have hnsδ : dist (-s) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, ← sub_zero (a := s), ← Real.dist_eq]
    exact hsδ
  obtain ⟨hp, hplus⟩ := hsmall hsδ
  obtain ⟨hn, hminus⟩ := hsmall hnsδ
  have hside (u : ℝ) : D.segmentSide i (p u) = -(u * v.im) / Complex.normSq v :=
    F.side_at_horizontal_shift hD i t u
  have hne : D.segmentSide i (p s) ≠ 0 := by
    rw [hside]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hs.ne' hv))
      (Complex.normSq_pos.mpr (fun h => hv (congrArg Complex.im h))).ne'
  have hopp : D.segmentSide i (p (-s)) = -D.segmentSide i (p s) := by
    rw [hside, hside, neg_mul, neg_neg, neg_div]
    simp only [neg_neg]
  have havoid {u : ℝ} (hb : p u ∈ Metric.ball z ε)
      (hside : D.segmentSide i (p u) ≠ 0) : p u ∉ D.support := by
    intro hmem
    have hreg := Metric.ball_subset_ball (min_le_left R (min L S)) hb
    have hlin := (Set.ext_iff.mp hball (p u)).mp ⟨hreg, hmem⟩
    exact hside ((D.mem_range_lineMap_iff_side_eq_zero i
      ((hD.simple i.1).segment_ne i.2).symm (p u)).mp hlin.2)
  have hpa := havoid hp hne
  have hna := havoid hn (hopp ▸ neg_ne_zero.mpr hne)
  have hscale (u : ℝ) : F.u * p u = F.u * z + (u : ℂ) := by
    dsimp only [p]
    rw [mul_add, mul_div_cancel₀ _ F.nonzero]
  have hcp := F.complementColor_eq hD x hx (p s) hpa
  have hcn := F.complementColor_eq hD x hx (p (-s)) hna
  rw [Frame.rayColor, hscale, hplus, ite_eq_right hs.not_gt, add_zero] at hcp
  rw [Frame.rayColor, hscale, hminus, ite_eq_left (neg_neg_of_pos hs)] at hcn
  have hcolorLeft {u : ℝ} (hb : p u ∈ Metric.ball z ε) (ha : p u ∉ D.support)
      (hpos : 0 < D.segmentSide i (p u)) :
      connectedComponentIn D.supportᶜ (p u) = left :=
    hl _ ⟨Metric.ball_subset_ball ((min_le_right R _).trans (min_le_left L S)) hb, ha⟩
      (by simpa only [mul_one] using hpos)
  have hcolorRight {u : ℝ} (hb : p u ∈ Metric.ball z ε) (ha : p u ∉ D.support)
      (hneg : D.segmentSide i (p u) < 0) :
      connectedComponentIn D.supportᶜ (p u) = right :=
    hr _ ⟨Metric.ball_subset_ball ((min_le_right R _).trans (min_le_right L S)) hb, ha⟩
      (by simpa only [mul_neg_one, neg_pos] using hneg)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hcolorRight hp hpa h] at hcp
    rw [hcolorLeft hn hna (hopp ▸ neg_pos.mpr h)] at hcn
    rw [hcp, hcn]
    exact add_comm _ _ |>.trans (by rw [← add_assoc, BooleanRing.add_self, zero_add])
  · rw [hcolorLeft hp hpa h] at hcp
    rw [hcolorRight hn hna (hopp ▸ neg_neg_of_pos h)] at hcn
    rw [hcp, hcn, ← add_assoc, BooleanRing.add_self, zero_add]

/-- Each vertex-even edge selection is the jump of a color on the actual complement
components. A dart's color is taken on the right of its entire route and is preserved by
the face successor. -/
private theorem IsEmbedding.exists_complement_component_colors (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ comp : G.Dart → Set ℂ,
      (∀ d (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (comp d)) ∧
      (∀ d, comp (r.faceNext d) = comp d) ∧
      ∀ x : Fin G.edges.length → Bool, G.VertexEven x →
        ∃ color : Set ℂ → Bool,
          ∀ e, color (comp (e, false)) + color (comp (e, true)) = x e := by
  classical
  obtain ⟨u, hu, hheight⟩ := exists_mul_im_injOn (endpointSet D)
  let F : Frame D := ⟨u, hu, hheight⟩
  obtain ⟨comp, hside, hnext⟩ := hD.exists_dart_components hR hG
  refine ⟨comp, hside, hnext, fun x hx => ⟨F.complementColor x, fun e => ?_⟩⟩
  rw [add_comm]
  exact F.side_colors hD x hx ⟨e, 0⟩ (hside (e, true) 0) (hside (e, false) 0)

/-- Within one graph component, two darts have the same adjacent plane-complement
component exactly when they lie in the same orbit of the realized face successor. -/
theorem IsEmbedding.exists_dart_components_sameFace_iff (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∃ comp : G.Dart → Set ℂ,
      (∀ d (i : Fin (D.route d.1).segments),
        D.IsSegmentSideComponent ⟨d.1, i⟩ (if d.2 then 1 else -1) (comp d)) ∧
      ∀ d e, RotationCertificate.SameComponent G d.vertex e.vertex →
        (comp d = comp e ↔ r.faceNext.SameCycle d e) := by
  classical
  obtain ⟨comp, hside, hnext, hcolor⟩ := hD.exists_complement_component_colors hR hG
  have hsem : Function.Semiconj comp r.faceNext (1 : Equiv.Perm (Set ℂ)) := hnext
  have hconst {a b : G.Dart} (hab : r.faceNext.SameCycle a b) : comp a = comp b :=
    Equiv.Perm.sameCycle_one.mp (hab.map_of_semiconj hsem)
  refine ⟨comp, hside, fun d e hde => ⟨fun h => ?_, hconst⟩⟩
  let q (F : r.Face) : Bool := decide (F = Quotient.mk _ d)
  obtain ⟨color, hcolor⟩ := hcolor _ (r.vertexEven_faceBoundary q)
  let diff (a : G.Dart) : Bool := color (comp a) + q (Quotient.mk _ a)
  have hconst' {a b : G.Dart} (hab : r.faceNext.SameCycle a b) : diff a = diff b := by
    unfold diff
    rw [hconst hab, show (Quotient.mk _ a : r.Face) = Quotient.mk _ b from Quotient.sound hab]
  have hreverse (a : G.Dart) : diff a = diff a.reverse := by
    have hjump : color (comp a) + color (comp a.reverse) = r.faceBoundary q a.1 := by
      rcases a with ⟨i, b⟩
      cases b
      · exact hcolor i
      · rw [add_comm]
        exact hcolor i
    rw [r.faceBoundary_dart, ← Bool.add_eq_xor] at hjump
    exact (by decide : ∀ a b c d : Bool, a + b = c + d → a + c = b + d) _ _ _ _ hjump
  let f (a : r.dualGraph.Dart) := diff (r.dualDartEquiv.symm a)
  have hv (a b : r.dualGraph.Dart) (hab : a.vertex = b.vertex) : f a = f b := by
    obtain ⟨a, rfl⟩ := r.dualDartEquiv.surjective a
    obtain ⟨b, rfl⟩ := r.dualDartEquiv.surjective b
    simp only [RotationSystem.vertex_dualDartEquiv] at hab
    simpa only [f, Equiv.symm_apply_apply] using hconst' ((r.faceId_eq_iff a b).mp hab)
  have ha (a : r.dualGraph.Dart) : f a = f a.reverse := by
    obtain ⟨a, rfl⟩ := r.dualDartEquiv.surjective a
    simpa only [f, ← RotationSystem.dualDartEquiv_reverse, Equiv.symm_apply_apply] using hreverse a
  have hdual := (r.sameComponent_dual_iff hG d e).mpr hde
  have heq : diff d = diff e := by
    simpa only [f, Equiv.symm_apply_apply] using Dart.eq_of_sameComponent f hv ha hdual
  have hq : q (Quotient.mk _ d) = q (Quotient.mk _ e) := by
    unfold diff at heq
    rw [h] at heq
    exact add_left_cancel heq
  have he : (Quotient.mk _ e : r.Face) = Quotient.mk _ d := by
    simpa only [q, decide_true, decide_eq_true_eq] using hq.symm
  exact Quotient.exact he.symm

end Cslib.Complexity.Graph.PolygonalDrawing
