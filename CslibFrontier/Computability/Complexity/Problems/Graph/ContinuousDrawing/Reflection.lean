/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Reflection of continuous drawings

Complex conjugation preserves embedded routes and the parameters of vertex-disk cuts.
It reverses the local facial turns while preserving indexed edges and their endpoints.
This is an original construction.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set
open scoped ComplexConjugate

variable {G : Graph} {D : ContinuousDrawing G}

/-- Reflect the drawing across the real axis, keeping all vertex and edge indices. -/
@[expose] noncomputable def reflect (D : ContinuousDrawing G) : ContinuousDrawing G where
  vertex v := conj (D.vertex v)
  route e := (D.route e).map Complex.continuous_conj

/-- Each declared vertex has the conjugate of its original coordinate. -/
theorem reflect_vertex (D : ContinuousDrawing G) (v : ℕ) :
    D.reflect.vertex v = conj (D.vertex v) := rfl

/-- A reflected route follows the original edge with the same clamped parameter. -/
theorem reflect_route_extend (D : ContinuousDrawing G) (e : Fin G.edges.length)
    (t : ℝ) :
    (D.reflect.route e).extend t = conj ((D.route e).extend t) := by
  simp only [Path.extend, ContinuousMap.coe_mk, IccExtend_apply, reflect]
  exact congrFun ((D.route e).map_coe Complex.continuous_conj) _

/-- Reflection carries the whole support, including unused declared vertices, to its image. -/
theorem reflect_support (D : ContinuousDrawing G) : D.reflect.support = conj '' D.support := by
  simp only [support, image_union, image_iUnion, image_image]
  refine congrArg₂ (· ∪ ·) rfl (iUnion_congr fun e => ?_)
  exact image_congr fun t _ => D.reflect_route_extend e t

/-- The component of a reflected point outside the drawing is the reflected original region. -/
theorem reflect_connectedComponentIn (D : ContinuousDrawing G) {z : ℂ} (hz : z ∉ D.support) :
    connectedComponentIn D.reflect.supportᶜ (conj z) =
      conj '' connectedComponentIn D.supportᶜ z := by
  let c := Complex.conjLIE.toHomeomorph
  have h := (c.image_connectedComponentIn (s := D.supportᶜ) hz).symm
  rw [image_compl_eq c.bijective] at h
  rw [reflect_support]
  exact h

/-- Reflection takes embeddings to embeddings. -/
theorem IsEmbedding.reflect (h : D.IsEmbedding) : D.reflect.IsEmbedding where
  vertices_injective _ ha _ hb he :=
    h.vertices_injective ha hb (Complex.isometry_conj.injective he)
  simple e _ ht _ hu he := h.simple e ht hu (Complex.isometry_conj.injective
    (by simpa only [reflect_route_extend] using he))
  vertex_contacts e t ht v hv he := by
    rw [reflect_route_extend, reflect_vertex] at he
    exact h.vertex_contacts e t ht v hv (Complex.isometry_conj.injective he)
  edge_contacts e f hef t u ht hu he := h.edge_contacts e f hef t u ht hu
    (Complex.isometry_conj.injective (by simpa only [reflect_route_extend] using he))

namespace DiskCuts

/-- Reflect the disks and contacts with the same radii and edge parameters. -/
@[expose] noncomputable def reflect (cuts : D.DiskCuts) : D.reflect.DiskCuts where
  radius := cuts.radius
  start := cuts.start
  finish := cuts.finish
  radius_pos := cuts.radius_pos
  disks_disjoint v hv w hw hne := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    have h₁ : conj z ∈ closedBall (D.vertex v) (cuts.radius v) := by
      simpa only [mem_closedBall, reflect_vertex, Complex.dist_conj_comm] using hz
    have h₂ : conj z ∈ closedBall (D.vertex w) (cuts.radius w) := by
      simpa only [mem_closedBall, reflect_vertex, Complex.dist_conj_comm] using hz'
    exact Set.disjoint_left.mp (cuts.disks_disjoint v hv w hw hne) h₁ h₂
  start_mem := cuts.start_mem
  finish_mem := cuts.finish_mem
  start_sphere e := by
    rw [reflect_route_extend, mem_sphere]
    exact (Complex.dist_conj_conj _ _).trans (mem_sphere.mp (cuts.start_sphere e))
  finish_sphere e := by
    rw [reflect_route_extend, mem_sphere]
    exact (Complex.dist_conj_conj _ _).trans (mem_sphere.mp (cuts.finish_sphere e))
  outside e t ht v hv := by
    rw [reflect_route_extend]
    simpa only [mem_closedBall, reflect_vertex, Complex.dist_conj_conj] using
      cuts.outside e t ht v hv

/-- The contact of the reflected dart is the conjugate of its original contact. -/
theorem reflect_contact (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.reflect.contact d = conj (cuts.contact d) := by
  exact D.reflect_route_extend d.1 _

/-- The reflected ray has the negative of its original angle. -/
theorem reflect_direction (cuts : D.DiskCuts) (d : G.Dart) :
    cuts.reflect.direction d = -cuts.direction d := by
  rw [direction, direction, reflect_contact]
  change ((conj (cuts.contact d) - conj (D.vertex d.vertex)).arg :
    Real.Angle) = _
  rw [← map_sub, Complex.arg_conj_coe_angle]

/-- Traversing a turn in the opposite direction after reflection preserves its local
counterclockwise gap. This includes the full turn around a leaf. -/
theorem reflect_turn_reverse_iff (cuts : D.DiskCuts) (a b : G.Dart) :
    cuts.reflect.IsCounterclockwiseTurn b.reverse a.reverse ↔ cuts.IsCounterclockwiseTurn a b := by
  simp only [IsCounterclockwiseTurn, Dart.reverse_reverse, reflect_direction,
    Cslib.Polygonal.sbtw_angle_neg_reverse_iff]
  by_cases hab : a.reverse = b
  · subst b
    simp
  · simp only [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    constructor
    · rintro ⟨h, hc⟩
      exact ⟨h.symm, fun c hv => hc c (hv.trans h)⟩
    · rintro ⟨h, hc⟩
      exact ⟨h.symm, fun c hv => hc c (hv.trans h)⟩

end DiskCuts

end Cslib.Complexity.Graph.ContinuousDrawing
