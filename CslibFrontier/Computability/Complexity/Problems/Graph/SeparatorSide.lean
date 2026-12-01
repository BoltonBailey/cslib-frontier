/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Dart
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import Mathlib.Data.Finset.Sort

/-!
# Indexed graph sides at two separator vertices

The side specified by an interior vertex set retains the declared interior and terminal
vertices. It takes all listed edges within this set that touch the interior, preserving
their occurrence order and end tags. Direct edges between the terminals are separate pieces.
-/

public section

namespace Cslib.Complexity.Graph

/-- The listed edge occurrences within the side that touch an interior vertex. -/
@[expose] def separatorSideEdges (G : Graph) (u v : ℕ) (S : Finset ℕ) :
    Finset (Fin G.edges.length) :=
  Finset.univ.filter fun e =>
    (Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S) ∧
      ∀ b : Bool, Dart.vertex (e, b) ∈ S ∨ Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v

/-- Membership tests the two original dart labels. -/
theorem mem_separatorSideEdges (G : Graph) (u v : ℕ) (S : Finset ℕ) (e : Fin G.edges.length) :
    e ∈ G.separatorSideEdges u v S ↔
      (Dart.vertex (e, false) ∈ S ∨ Dart.vertex (e, true) ∈ S) ∧
        ∀ b : Bool, Dart.vertex (e, b) ∈ S ∨ Dart.vertex (e, b) = u ∨ Dart.vertex (e, b) = v := by
  simp [separatorSideEdges]

/-- The side on an interior vertex set and two terminal vertices, with edges in
their original list order. -/
@[expose] noncomputable def separatorSide (G : Graph) (u v : ℕ) (S : Finset ℕ) : Graph :=
  let es := G.separatorSideEdges u v S
  ⟨G.vertices.filter (fun w => decide (w ∈ S ∨ w = u ∨ w = v)),
    List.ofFn fun i : Fin es.card => G.edges[es.orderEmbOfFin rfl i]⟩

/-- The side with a marker at edge index zero, directed from the first terminal to the second. -/
noncomputable abbrev separatorSideWithMarker (G : Graph) (u v : ℕ) (S : Finset ℕ) : Graph :=
  ⟨(G.separatorSide u v S).vertices, (u, v) :: (G.separatorSide u v S).edges⟩

/-- The side declares just the original names in the interior or at a terminal. -/
theorem mem_separatorSide_vertices (G : Graph) (u v : ℕ) (S : Finset ℕ) (w : ℕ) :
    w ∈ (G.separatorSide u v S).vertices ↔ w ∈ G.vertices ∧ (w ∈ S ∨ w = u ∨ w = v) := by
  simp [separatorSide]

/-- Each side position corresponds to one retained original edge occurrence. -/
@[expose] noncomputable def separatorSideEdgeEquiv (G : Graph) (u v : ℕ) (S : Finset ℕ) :
    Fin (G.separatorSide u v S).edges.length ≃ ↥(G.separatorSideEdges u v S) :=
  ((G.separatorSideEdges u v S).orderIsoOfFin List.length_ofFn.symm).toEquiv

/-- Retaining an edge retains the label at each end. -/
theorem vertex_separatorSideEdgeEquiv (G : Graph) (u v : ℕ) (S : Finset ℕ)
    (e : Fin (G.separatorSide u v S).edges.length) (b : Bool) :
    Dart.vertex (G := G) ((G.separatorSideEdgeEquiv u v S e).val, b) =
      Dart.vertex (G := G.separatorSide u v S) (e, b) := by
  have he : G.edges[(G.separatorSideEdgeEquiv u v S e).val] =
      (G.separatorSide u v S).edges[e] := by
    change G.edges[(G.separatorSideEdgeEquiv u v S e).val] =
      (List.ofFn fun i : Fin (G.separatorSideEdges u v S).card =>
        G.edges[(G.separatorSideEdges u v S).orderEmbOfFin rfl i])[e.val]
    rw [List.getElem_ofFn]
    rfl
  rw [Dart.edge_eq_vertices, Dart.edge_eq_vertices] at he
  cases b
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

/-- The side still declares every edge endpoint when the source graph does. -/
theorem separatorSide_endpoints_declared (G : Graph) (u v : ℕ) (S : Finset ℕ)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) :
    ∀ w ∈ (G.separatorSide u v S).incidenceVertices, w ∈ (G.separatorSide u v S).vertices := by
  let H := G.separatorSide u v S
  have hend (e : Fin H.edges.length) (b : Bool) : Dart.vertex (G := H) (e, b) ∈ H.vertices := by
    rw [← G.vertex_separatorSideEdgeEquiv u v S e b, G.mem_separatorSide_vertices]
    let i := G.separatorSideEdgeEquiv u v S e
    exact ⟨RotationSystem.vertex_mem hG (i.val, b),
      ((G.mem_separatorSideEdges u v S i.val).mp i.property).2 b⟩
  intro w hw
  obtain ⟨p, hp, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  change w ∈ [H.edges[i].1, H.edges[i].2] at hw
  rw [Dart.edge_eq_vertices] at hw
  rcases (by simpa using hw : w = _ ∨ w = _) with rfl | rfl
  · exact hend i false
  · exact hend i true

end Cslib.Complexity.Graph
