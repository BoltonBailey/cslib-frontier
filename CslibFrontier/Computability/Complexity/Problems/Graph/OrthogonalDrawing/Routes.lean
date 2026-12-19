/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Foundations.Geometry.Orthogonal.Trim
public import CslibFrontier.Foundations.Geometry.Orthogonal
import Mathlib.Data.List.GetD

/-!
# Orientation-independent supplied incidence routes

Normalize each actual route from the second listed graph endpoint to the first. The
normalization preserves its complete real support, point and segment counts, wire cost,
proper orthogonality and continuous simplicity. Generic endpoint and exit-direction facts
are shared by the positive SAT drawing compiler and the polygonal embedding transport.
`SharedRouteEndpoint` states that a real point is an endpoint of both routes in either orientation.

These are the original finite-route normalization proofs extracted from the SAT compiler;
the graph and drawing representations, raw fallbacks and computations are unchanged.
-/

@[expose] public section

namespace Cslib.Complexity.Graph.OrthogonalDrawing

open Cslib.Orthogonal

/-- The point is the real image of an endpoint of both routes. -/
abbrev SharedRouteEndpoint (r s : Route) (p : ℝ × ℝ) : Prop :=
  ∃ a : Point, p = realPoint a ∧ (r.head? = some a ∨ r.getLast? = some a) ∧
    (s.head? = some a ∨ s.getLast? = some a)

/-- Reverse the order of the routes at a shared endpoint. -/
theorem SharedRouteEndpoint.symm {r s : Route} {p : ℝ × ℝ}
    (contact : SharedRouteEndpoint r s p) : SharedRouteEndpoint s r p := by
  obtain ⟨a, point, atR, atS⟩ := contact
  exact ⟨a, point, atS, atR⟩

/-- The second endpoint of a listed edge, with a fixed fallback for invalid indices. -/
def sourceStart (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) : Point :=
  Graph.drawingPosition G d (G.edges.getD i (0, 0)).2

/-- The first endpoint of a listed edge, with a fixed fallback for invalid indices. -/
def sourceFinish (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) : Point :=
  Graph.drawingPosition G d (G.edges.getD i (0, 0)).1

/-- Normalize the supplied incidence route to begin at its second listed endpoint. -/
def sourceRoute (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) : Route :=
  if (d.routes.getD i []).head? = some (sourceStart G d i) then d.routes.getD i []
  else (d.routes.getD i []).reverse

/-- Declared vertices with equal positions are equal in a valid drawing. -/
theorem drawingPosition_injOn {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {v w : ℕ} (hv : v ∈ G.vertices) (hw : w ∈ G.vertices)
    (he : Graph.drawingPosition G d v = Graph.drawingPosition G d w) : v = w := by
  have hi := hd.vertexCount ▸ List.idxOf_lt_length_of_mem hv
  have hj := hd.vertexCount ▸ List.idxOf_lt_length_of_mem hw
  simp only [Graph.drawingPosition, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at he
  exact (List.idxOf_inj hv).mp (hd.positionsNodup.getElem_inj_iff.mp he)

/-- Normalization preserves the complete continuous support of each supplied route. -/
theorem support_sourceRoute (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) :
    support (sourceRoute G d i) = support (d.routes.getD i []) := by
  unfold sourceRoute
  split
  · rfl
  · exact support_reverse _

/-- Normalization preserves the number of route points. -/
theorem length_sourceRoute (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) :
    (sourceRoute G d i).length = (d.routes.getD i []).length := by
  unfold sourceRoute
  split <;> simp

/-- Normalization preserves the number of segments. -/
theorem consecutivePairs_length_sourceRoute (G : Graph) (d : Graph.OrthogonalDrawing)
    (i : ℕ) :
    (sourceRoute G d i).consecutivePairs.length = (d.routes.getD i []).consecutivePairs.length := by
  unfold sourceRoute
  split
  · rfl
  · exact consecutivePairs_length_reverse _

/-- Normalization preserves the total Manhattan wire cost. -/
theorem wireLength_sourceRoute (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) :
    wireLength (sourceRoute G d i) = wireLength (d.routes.getD i []) := by
  unfold sourceRoute
  split
  · rfl
  · exact wireLength_reverse _

/-- The normalized route begins at the second endpoint and ends at the first. -/
theorem sourceRoute_endpoints {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    (sourceRoute G d i).head? = some (sourceStart G d i) ∧
      (sourceRoute G d i).getLast? = some (sourceFinish G d i) := by
  have he := hd.endpoints i hi
  dsimp only at he
  have hs : sourceStart G d i = Graph.drawingPosition G d G.edges[i].2 := by
    rw [sourceStart, List.getD_eq_getElem _ _ hi]
  have hf : sourceFinish G d i = Graph.drawingPosition G d G.edges[i].1 := by
    rw [sourceFinish, List.getD_eq_getElem _ _ hi]
  rw [← hs, ← hf] at he
  unfold sourceRoute
  split_ifs with hh
  · exact he.elim (fun ⟨h₁, h₂⟩ => ⟨hh, (Option.some.inj (h₁.symm.trans hh)) ▸ h₂⟩) id
  · exact he.elim
      (fun ⟨h₁, h₂⟩ => by simpa only [List.head?_reverse, List.getLast?_reverse] using ⟨h₂, h₁⟩)
      fun ⟨h₁, _⟩ => (hh h₁).elim

/-- The two listed endpoints occupy different points. -/
theorem sourceStart_ne_finish {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    sourceStart G d i ≠ sourceFinish G d i := by
  have hm := hd.endpointsDeclared _ (List.getElem_mem hi)
  rw [sourceStart, sourceFinish, List.getD_eq_getElem _ _ hi]
  exact fun h => hd.loopless _ (List.getElem_mem hi) (drawingPosition_injOn hd hm.1 hm.2 h.symm)

/-- Every normalized valid incidence has at least two listed points. -/
theorem sourceRoute_length_ge_two {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    2 ≤ (sourceRoute G d i).length := by
  have he := sourceRoute_endpoints hd hi
  rcases hr : sourceRoute G d i with _ | ⟨a, _ | ⟨b, r⟩⟩ <;> rw [hr] at he
  · simp at he
  · simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at he
    exact (sourceStart_ne_finish hd hi (he.1.symm.trans he.2)).elim
  · simp

/-- Normalization preserves proper orthogonality and continuous simplicity. -/
theorem sourceRoute_regular {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    IsOrthogonal (sourceRoute G d i) ∧ IsSimple (sourceRoute G d i) := by
  unfold sourceRoute
  split
  · exact ⟨hd.orthogonal i hi, hd.simple i hi⟩
  · exact ⟨(isOrthogonal_reverse_iff _).mpr (hd.orthogonal i hi),
      (isSimple_reverse_iff _).mpr (hd.simple i hi)⟩

/-- In the first-to-second direction, a normalized incidence has the listed endpoint
positions, remains orthogonal and simple, and has the supplied route's support. -/
theorem sourceRoute_reverse_spec {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    let r := (sourceRoute G d i).reverse
    (IsOrthogonal r ∧ IsSimple r) ∧
      (r.head? = some (G.drawingPosition d G.edges[i].1) ∧
        r.getLast? = some (G.drawingPosition d G.edges[i].2)) ∧
      support r = support (d.routes.getD i []) := by
  obtain ⟨start, finish⟩ := sourceRoute_endpoints hd hi
  obtain ⟨orthogonal, simple⟩ := sourceRoute_regular hd hi
  simp only [sourceStart, sourceFinish, List.getD_eq_getElem _ _ hi] at start finish
  exact ⟨⟨(isOrthogonal_reverse_iff _).mpr orthogonal, (isSimple_reverse_iff _).mpr simple⟩,
    ⟨List.head?_reverse.trans finish, List.getLast?_reverse.trans start⟩,
    (support_reverse _).trans (support_sourceRoute G d i)⟩

/-- If each declared vertex is incident to an edge, each listed position belongs to
the continuous support of a listed route. -/
theorem exists_route_of_mem_positions {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d)
    (incident : ∀ v ∈ G.vertices, ∃ e ∈ G.edges, v = e.1 ∨ v = e.2)
    {p : Point} (hp : p ∈ d.positions) : ∃ r ∈ d.routes, realPoint p ∈ support r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  have hv : i < G.vertices.length := hd.vertexCount ▸ hi
  have position : G.drawingPosition d G.vertices[i] = d.positions[i] := by
    rw [Graph.drawingPosition, hd.labelsNodup.idxOf_getElem, List.getD_eq_getElem _ _ hi]
  obtain ⟨e, he, atEnd⟩ := incident _ (List.getElem_mem hv)
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hr : j < d.routes.length := hd.edgeCount.symm ▸ hj
  refine ⟨d.routes.getD j [], ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ hr]
    exact List.getElem_mem hr
  · obtain ⟨_, ⟨start, finish⟩, trace⟩ := sourceRoute_reverse_spec hd hj
    rw [← trace, ← position]
    refine Or.inl ⟨_, ?_, rfl⟩
    rcases atEnd with eq | eq
    · rw [← eq] at start
      exact List.mem_of_mem_head? (by simp [start])
    · rw [← eq] at finish
      obtain ⟨hne, read⟩ := List.mem_getLast?_eq_getLast (by simp [finish] :
        G.drawingPosition d G.vertices[i] ∈ (sourceRoute G d j).reverse.getLast?)
      exact read ▸ List.getLast_mem hne

/-- A normalized incidence starts with its actual second endpoint and a proper next point. -/
theorem sourceRoute_shape {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i : ℕ} (hi : i < G.edges.length) :
    ∃ b r, sourceRoute G d i = sourceStart G d i :: b :: r := by
  obtain ⟨_ | ⟨b, r⟩, hr⟩ := List.head?_eq_some_iff.mp (sourceRoute_endpoints hd hi).1
  · have hlen := sourceRoute_length_ge_two hd hi
    simp [hr] at hlen
  · exact ⟨b, r, hr⟩

/-- The cardinal exit direction of a normalized source incidence. -/
def sourceDirection (G : Graph) (d : Graph.OrthogonalDrawing) (i : ℕ) : Point :=
  direction (sourceStart G d i) ((sourceRoute G d i).getD 1 (0, 0))

/-- Incidences at the same second endpoint leave in different cardinal directions. -/
theorem sourceDirection_ne {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing G d) {i j : ℕ}
    (hi : i < G.edges.length) (hj : j < G.edges.length) (hij : i ≠ j)
    (hc : G.edges[i].2 = G.edges[j].2) : sourceDirection G d i ≠ sourceDirection G d j := by
  obtain ⟨b, r, hr⟩ := sourceRoute_shape hd hi
  obtain ⟨c, s, hs⟩ := sourceRoute_shape hd hj
  have he : sourceStart G d i = sourceStart G d j := by grind [sourceStart]
  have ho₁ := (sourceRoute_regular hd hi).1
  have ho₂ := (sourceRoute_regular hd hj).1
  rw [hr] at ho₁
  rw [hs, ← he] at ho₂
  have h₁ := ho₁ (sourceStart G d i, b) (by simp [List.consecutivePairs])
  have h₂ := ho₂ (sourceStart G d i, c) (by simp [List.consecutivePairs])
  suffices sourceDirection G d i = direction (sourceStart G d i) b ∧
      sourceDirection G d j = direction (sourceStart G d i) c by
    rw [this.1, this.2]
    refine direction_ne_of_grid_contacts h₁ h₂ fun p hp hq => ?_
    have hp' : p ∈ support (d.routes.getD i []) := by
      rw [← support_sourceRoute, hr, support_cons_cons]
      exact Or.inl hp
    have hq' : p ∈ support (d.routes.getD j []) := by
      rw [← support_sourceRoute, hs, ← he, support_cons_cons]
      exact Or.inl hq
    obtain ⟨v, _, _, _, hv⟩ := hd.contacts i hi j hj hij p hp' hq'
    exact ⟨Graph.drawingPosition G d v, hv⟩
  simp [sourceDirection, hr, hs, he, List.getD]

end Cslib.Complexity.Graph.OrthogonalDrawing
