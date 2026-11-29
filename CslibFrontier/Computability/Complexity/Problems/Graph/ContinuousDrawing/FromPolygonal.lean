/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath

/-!
# Continuous drawings from polygonal drawings

Traversing each edge on equal time intervals for its listed segments keeps its
support and the named vertex positions. A polygonal embedding yields a continuous
embedding, with the two ends of a loop still allowed to coincide.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal Set

variable {G : Graph} (P : PolygonalDrawing G)

/-- Traverse the listed segments of each edge on equal subintervals of its path time. -/
noncomputable def toContinuousDrawing : ContinuousDrawing G where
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

end Cslib.Complexity.Graph.PolygonalDrawing
