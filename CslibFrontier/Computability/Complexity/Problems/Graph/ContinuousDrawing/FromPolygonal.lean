/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Foundations.Topology.ClosedBallSeparation

/-!
# Continuous drawings from polygonal drawings

Traversing each edge on equal time intervals for its listed segments keeps its
support and the named vertex positions. A polygonal embedding yields a continuous
embedding, with the two ends of a loop still allowed to coincide. Disjoint vertex
disks can be chosen with contacts along each original outgoing segment.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set
open Cslib.ForMathlib.Metric (radius_lt_of_closedBall_subset_ball)

variable {G : Graph} (P : PolygonalDrawing G)

/-- Traverse the listed segments of each edge on equal subintervals of its path time. -/
@[expose] noncomputable def toContinuousDrawing : ContinuousDrawing G where
  vertex := P.vertex
  route e := (P.route e).toPath.cast (P.endpoint_eq e false).symm (P.endpoint_eq e true).symm

/-- Traversing the segments leaves the placement of vertex names fixed. -/
@[simp] theorem toContinuousDrawing_vertex : P.toContinuousDrawing.vertex = P.vertex := by rfl

/-- Path evaluation at a normalized segment position recovers the original segment. -/
theorem toContinuousDrawing_route_extend (e : Fin G.edges.length) (i : Fin (P.route e).segments)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (P.toContinuousDrawing.route e).extend ((P.route e).position i t / (P.route e).segments) =
      (P.route e).eval i t :=
  (P.route e).toPath_extend_eq_eval i ht

/-- Traversing an edge preserves its full polygonal support. -/
theorem image_toContinuousDrawing_route_extend (e : Fin G.edges.length) :
    (P.toContinuousDrawing.route e).extend '' Icc 0 1 = (P.route e).support :=
  (P.route e).image_toPath_extend

/-- Traversing the edges preserves the support of the entire drawing, including isolates. -/
@[simp] theorem toContinuousDrawing_support : P.toContinuousDrawing.support = P.support := by
  simp only [ContinuousDrawing.support, PolygonalDrawing.support, toContinuousDrawing_vertex,
    image_toContinuousDrawing_route_extend]

private theorem exists_open_segment_evaluation (e : Fin G.edges.length) {x : ℝ}
    (hx : x ∈ Ioo 0 1) :
    ∃ (i : Fin (P.route e).segments) (t : ℝ), t ∈ Icc 0 1 ∧
      (∀ b, ¬(P.route e).AtEnd i t b) ∧
      (P.toContinuousDrawing.route e).extend x = (P.route e).eval i t := by
  obtain ⟨i, t, ht, hpos, he⟩ := (P.route e).exists_eval_toPath ⟨x, hx.1.le, hx.2.le⟩
  have hn : 0 < ((P.route e).segments : ℝ) := by positivity
  refine ⟨i, t, ht, ?_, (Path.extend_apply _ ⟨hx.1.le, hx.2.le⟩).trans he⟩
  intro b hb
  have hlo : 0 < ((P.route e).segments : ℝ) * x := mul_pos hn hx.1
  have hhi : ((P.route e).segments : ℝ) * x < (P.route e).segments :=
    mul_lt_of_lt_one_right hn hx.2
  cases b
  · exact hlo.ne' (hpos.trans hb)
  · exact hhi.ne (hpos.trans hb)

/-- Traversing an embedded polygonal drawing gives a continuous embedding, including loops. -/
theorem IsEmbedding.toContinuousDrawing {P : PolygonalDrawing G} (h : P.IsEmbedding) :
    P.toContinuousDrawing.IsEmbedding where
  vertices_injective := h.vertices_injective
  simple := by
    intro e x hx y hy he
    change (P.route e).toPath.extend x = (P.route e).toPath.extend y at he
    rcases (h.simple e).eq_or_ends_of_toPath_extend_eq
        ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ he with hxy | ⟨hx₀, _⟩ | ⟨hx₁, _⟩
    · exact hxy
    · exact (hx.1.ne' hx₀).elim
    · exact (hx.2.ne hx₁).elim
  vertex_contacts := by
    intro e x hx v hv he
    obtain ⟨i, t, ht, hi, heval⟩ := P.exists_open_segment_evaluation e hx
    obtain ⟨b, hb, _⟩ := h.vertex_contacts e i t ht v hv (heval.symm.trans he)
    exact hi b hb
  edge_contacts := by
    intro e f hne x y hx hy he
    obtain ⟨i, s, hs, hi, hxe⟩ := P.exists_open_segment_evaluation e hx
    obtain ⟨j, t, ht, _, hye⟩ := P.exists_open_segment_evaluation f hy
    obtain ⟨b, _, hb, _, _⟩ := h.edge_contacts e f hne i j s t hs ht
      (hxe.symm.trans (he.trans hye))
    exact hi b hb

/-- A polygonal embedding admits arbitrarily small vertex disks whose contact at each
dart lies on the original outgoing segment, at a strictly positive fraction of its germ.
Replacing these end portions by radial segments preserves the whole drawing support. -/
theorem IsEmbedding.exists_diskCuts_along_germs {P : PolygonalDrawing G} (h : P.IsEmbedding)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) {ε : ℝ} (hε : 0 < ε) :
    ∃ cuts : P.toContinuousDrawing.DiskCuts,
      (∀ v ∈ G.vertices, cuts.radius v < ε) ∧
      (∀ d : G.Dart, ∃ u ∈ Ioo (0 : ℝ) 1,
        cuts.contact d = P.vertex d.vertex + u • P.germ d) ∧
      cuts.support = P.support := by
  let n (e : Fin G.edges.length) : ℝ := (P.route e).segments
  have hn (e : Fin G.edges.length) : 1 ≤ n e := by
    dsimp only [n, Route.segments]
    exact_mod_cast Nat.le_add_left 1 (P.route e).bends
  have hp e : 0 < n e := zero_lt_one.trans_le (hn e)
  let window e := (3 * n e)⁻¹
  have hwindow (e : Fin G.edges.length) : window e ∈ Ioc 0 (1 / 3) := by
    change 0 < (3 * n e)⁻¹ ∧ (3 * n e)⁻¹ ≤ 1 / 3
    refine ⟨inv_pos.mpr (mul_pos (by norm_num) (hp e)), ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [hn e])
  let U (v : ℕ) := Metric.ball (P.vertex v) ε
  obtain ⟨cuts, hsmall, havoid⟩ := h.toContinuousDrawing.exists_diskCuts_within hG window hwindow
    (fun v => (U v)ᶜ) (fun _ => Metric.isOpen_ball.isClosed_compl)
    (fun _ _ => notMem_compl_iff.mpr (Metric.mem_ball_self hε))
  have hradius (v : ℕ) (hv : v ∈ G.vertices) : cuts.radius v < ε :=
    radius_lt_of_closedBall_subset_ball hε.le (fun _ hx =>
      notMem_compl_iff.mp (Set.disjoint_left.mp (havoid v hv) hx))
  have hscale (e : Fin G.edges.length) : n e * window e < 1 := by
    dsimp only [window]
    rw [← div_eq_mul_inv, div_lt_one (mul_pos (by norm_num) (hp e))]
    linarith [hp e]
  have heval (d : G.Dart) {a : ℝ} (ha : a ∈ Icc 0 (window d.1)) :
      (P.toContinuousDrawing.route d.1).extend (Route.endTime d.2 a) =
        P.vertex d.vertex + (n d.1 * a) • P.germ d := by
    rcases d with ⟨e, b⟩
    let q := P.route e
    have hu : n e * a ∈ Icc 0 1 :=
      ⟨mul_nonneg (hp e).le ha.1,
        ((mul_le_mul_iff_of_pos_left (hp e)).mpr ha.2).trans (hscale e).le⟩
    have htime : q.position (q.endSegment b) (Route.endTime b (n e * a)) / n e =
        Route.endTime b a := by
      rw [q.position_near_end, div_eq_iff (hp e).ne']
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Route.endTime] <;> ring
    have he := P.toContinuousDrawing_route_extend e (q.endSegment b) (Route.endTime_mem b hu)
    change (P.toContinuousDrawing.route e).extend
      (q.position (q.endSegment b) (Route.endTime b (n e * a)) / n e) = _ at he
    rw [htime, q.eval_near_end, P.endpoint_eq e b] at he
    exact he
  let endCut (d : G.Dart) := if d.2 then 1 - cuts.finish d.1 else cuts.start d.1
  have hcut (d : G.Dart) : endCut d ∈ Ioo 0 (window d.1) := by
    rcases d with ⟨e, b⟩
    cases b
    · exact ⟨(cuts.start_mem e).1, (hsmall e).1⟩
    · exact ⟨sub_pos.mpr (cuts.finish_mem e).2, by
        change 1 - cuts.finish e < window e
        linarith [(hsmall e).2]⟩
  have hcontact (d : G.Dart) :
      cuts.contact d = P.vertex d.vertex + (n d.1 * endCut d) • P.germ d := by
    have he := heval d ⟨(hcut d).1.le, (hcut d).2.le⟩
    have htime : Route.endTime d.2 (endCut d) =
        if d.2 then cuts.finish d.1 else cuts.start d.1 := by
      rcases d with ⟨e, b⟩
      cases b <;> simp [Route.endTime, endCut]
    rw [htime] at he
    exact he
  refine ⟨cuts, hradius, fun d => ⟨n d.1 * endCut d,
    ⟨mul_pos (hp _) (hcut d).1,
      (mul_lt_mul_of_pos_left (hcut d).2 (hp _)).trans (hscale _)⟩, hcontact d⟩, ?_⟩
  -- The radial segment is the image of the closed time segment cut off at this end.
  have hradial (d : G.Dart) :
      cuts.radialSegment d = (P.toContinuousDrawing.route d.1).extend ''
        segment ℝ (Route.endTime d.2 0) (Route.endTime d.2 (endCut d)) := by
    have htime (t : ℝ) :
        AffineMap.lineMap (Route.endTime d.2 0) (Route.endTime d.2 (endCut d)) t =
          Route.endTime d.2 (t * endCut d) := by
      rcases d with ⟨e, b⟩
      cases b <;> simp only [Route.endTime, ↓reduceIte, Bool.false_eq_true,
        AffineMap.lineMap_apply_ring'] <;> ring
    rw [ContinuousDrawing.DiskCuts.radialSegment, segment_eq_image_lineMap,
      segment_eq_image_lineMap, Set.image_image]
    apply Set.image_congr
    intro t ht
    have hle : t * endCut d ≤ endCut d := mul_le_of_le_one_left (hcut d).1.le ht.2
    rw [htime, heval d ⟨mul_nonneg ht.1 (hcut d).1.le, hle.trans (hcut d).2.le⟩,
      PolygonalDrawing.toContinuousDrawing_vertex, AffineMap.lineMap_apply_module', hcontact,
      add_sub_cancel_left, smul_smul, add_comm]
    congr 2
    ring
  have hstart (e : Fin G.edges.length) : cuts.radialSegment (e, false) =
      (P.toContinuousDrawing.route e).extend '' Icc 0 (cuts.start e) := by
    rw [hradial]
    exact congrArg ((P.toContinuousDrawing.route e).extend '' ·)
      (segment_eq_Icc (cuts.start_mem e).1.le)
  have hfinish (e : Fin G.edges.length) : cuts.radialSegment (e, true) =
      (P.toContinuousDrawing.route e).extend '' Icc (cuts.finish e) 1 := by
    rw [hradial]
    simp only [Route.endTime, endCut, ↓reduceIte, sub_zero, sub_sub_cancel,
      segment_eq_Icc', min_eq_right (cuts.finish_mem e).2.le,
      max_eq_left (cuts.finish_mem e).2.le]
  rw [← P.toContinuousDrawing_support, ContinuousDrawing.DiskCuts.support,
    ContinuousDrawing.support, iUnion_prod']
  have hends (e : Fin G.edges.length) : (⋃ b : Bool, cuts.radialSegment (e, b)) =
      cuts.radialSegment (e, true) ∪ cuts.radialSegment (e, false) := iSup_bool_eq
  simp only [hends, hstart, hfinish]
  rw [union_assoc, ← iUnion_union_distrib]
  congr 1
  apply iUnion_congr
  intro e
  let f := (P.toContinuousDrawing.route e).extend
  calc
    cuts.trimmed e ∪ (f '' Icc (cuts.finish e) 1 ∪ f '' Icc 0 (cuts.start e)) =
        (f '' Icc 0 (cuts.start e) ∪ cuts.trimmed e) ∪ f '' Icc (cuts.finish e) 1 := by ac_rfl
    _ = f '' Icc 0 1 := by
      change (f '' Icc 0 (cuts.start e) ∪ f '' Icc (cuts.start e) (cuts.finish e)) ∪
        f '' Icc (cuts.finish e) 1 = f '' Icc 0 1
      rw [← image_union, ← image_union,
        Icc_union_Icc_eq_Icc (cuts.start_mem e).1.le (cuts.trimmedTime_lt e).le,
        Icc_union_Icc_eq_Icc ((cuts.start_mem e).1.le.trans (cuts.trimmedTime_lt e).le)
          (cuts.finish_mem e).2.le]

end Cslib.Complexity.Graph.PolygonalDrawing
