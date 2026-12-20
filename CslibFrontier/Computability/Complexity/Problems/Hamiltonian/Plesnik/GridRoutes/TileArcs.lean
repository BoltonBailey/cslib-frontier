/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import Mathlib.Data.List.GetD

/-!
# Oriented arcs of placed Plesník tiles

Orient a placed tile's template edges according to its planar orthogonal drawing and provide
entry/exit boundary arcs together with their vertex-incidence and cross-tile contact invariants.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph

variable {V : Type} {n : ℕ}

/-- A directed route of a placed tile, with the support of one of its listed edge routes. -/
structure PlacedPatch.Arc (tile : PlacedPatch V) (u v : ℕ) where
  /-- The route oriented from the first endpoint to the second. -/
  route : Route
  /-- The starting point is the tile's position of the source label. -/
  start : route.head? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing u)
  /-- The ending point is the tile's position of the destination label. -/
  finish : route.getLast? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing v)
  /-- The oriented route has nondegenerate orthogonal segments. -/
  orthogonal : IsOrthogonal route
  /-- The oriented route is simple. -/
  simple : IsSimple route
  /-- An occurrence of this ordered edge has exactly this continuous route support. -/
  listedSupport : ∃ i : Fin (patchTemplateGraph tile.instruction).edges.length,
    (patchTemplateGraph tile.instruction).edges[i.val] = (u, v) ∧
      support route = support (tile.drawing.routes.getD i.val [])

private def PlacedPatch.orient (tile : PlacedPatch V) (e : ℕ × ℕ)
    (mem : e ∈ (patchTemplateGraph tile.instruction).edges) : tile.Arc e.1 e.2 :=
  let G := patchTemplateGraph tile.instruction
  let i : Fin G.edges.length := ⟨G.edges.idxOf e, List.idxOf_lt_length_of_mem mem⟩
  have index : G.edges[i.val] = e := List.getElem_idxOf i.isLt
  have spec := Graph.OrthogonalDrawing.sourceRoute_reverse_spec tile.planar i.isLt
  { route := (Graph.OrthogonalDrawing.sourceRoute G tile.drawing i.val).reverse
    start := index ▸ spec.2.1.1
    finish := index ▸ spec.2.1.2
    orthogonal := spec.1.1
    simple := spec.1.2
    listedSupport := ⟨i, index, spec.2.2⟩ }

/-- A placed arc has the continuous support of a route listed in its tile drawing. -/
theorem PlacedPatch.Arc.supporting_route {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) :
    ∃ r ∈ tile.drawing.routes, support arc.route = support r := by
  obtain ⟨i, _, hs⟩ := arc.listedSupport
  have hi : i.val < tile.drawing.routes.length := tile.planar.edgeCount.symm ▸ i.isLt
  exact ⟨_, List.getElem_mem hi, by rwa [List.getD_eq_getElem _ _ hi] at hs⟩

/-- The oriented arc from a port's boundary source to its internal entry. -/
def PlacedPatch.entryArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (2 * i.val)
      (patchTerminalCount tile.instruction + (tile.instruction.entryOffset i).val) :=
  tile.orient _ (patchTemplate_port_edges _ i).1

/-- The oriented arc from a port's internal exit to its boundary target. -/
def PlacedPatch.exitArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (patchTerminalCount tile.instruction + (tile.instruction.exitOffset i).val)
      (2 * i.val + 1) :=
  tile.orient _ (patchTemplate_port_edges _ i).2

/-- A template vertex on a placed arc is one of its two oriented endpoints. -/
theorem PlacedPatch.Arc.incident_of_vertex_mem_support
    {tile : PlacedPatch V} {u v w : ℕ} (arc : tile.Arc u v)
    (hw : w ∈ (patchTemplateGraph tile.instruction).vertices)
    (h : realPoint (Graph.drawingPosition (patchTemplateGraph tile.instruction) tile.drawing w) ∈
      support arc.route) : w = u ∨ w = v := by
  obtain ⟨i, edge, support_eq⟩ := arc.listedSupport
  have ends := tile.planar.avoidsVertices i.val i.isLt w hw (support_eq ▸ h)
  rwa [edge] at ends

/-- A supported template vertex gives both the incident label and the oriented endpoint. -/
theorem PlacedPatch.Arc.contact_at_vertex {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc u v) (hw : w ∈ (patchTemplateGraph tile.instruction).vertices) {q : Point}
    (pos : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing w = q)
    (hit : realPoint q ∈ support arc.route) :
    (w = u ∨ w = v) ∧ (arc.route.head? = some q ∨ arc.route.getLast? = some q) := by
  have incident := arc.incident_of_vertex_mem_support hw (pos.symm ▸ hit)
  refine ⟨incident, ?_⟩
  rcases incident with rfl | rfl
  · exact Or.inl (arc.start.trans (congrArg some pos))
  · exact Or.inr (arc.finish.trans (congrArg some pos))

/-- A common disjointness bound for the listed local routes applies to their oriented arcs. -/
theorem PlacedPatch.Arc.disjoint_of_supporting_routes {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) {S : Set (ℝ × ℝ)}
    (apart : ∀ s ∈ tile.drawing.routes, Disjoint S (support s)) :
    Disjoint S (support arc.route) := by
  obtain ⟨s, hs, trace⟩ := arc.supporting_route
  exact trace ▸ apart s hs

/-- Distinct placed tile arcs can meet only at a common endpoint in the same tile.
The argument applies to internal arcs and to the terminal stubs of joined routes. -/
theorem placedPatches_arcs_contact (F : Formula n) {i j u v w z : ℕ}
    (hi : i < (placedPatches F).length) (hj : j < (placedPatches F).length)
    (r : (placedPatches F)[i].Arc u v) (s : (placedPatches F)[j].Arc w z)
    (ne : i ≠ j ∨ (u, v) ≠ (w, z)) {p : ℝ × ℝ}
    (hp : p ∈ support r.route) (hq : p ∈ support s.route) :
    i = j ∧ ∃ k ∈ (patchTemplateGraph (placedPatches F)[i].instruction).vertices,
      (k = u ∨ k = v) ∧ (k = w ∨ k = z) ∧
        p = realPoint ((patchTemplateGraph (placedPatches F)[i].instruction).drawingPosition
          (placedPatches F)[i].drawing k) := by
  by_cases eq : i = j
  · subst j
    obtain ⟨a, ea, sra⟩ := r.listedSupport
    obtain ⟨b, eb, ssb⟩ := s.listedSupport
    have distinct : a.val ≠ b.val := fun h =>
      (ne.resolve_left (fun h => h rfl)) (ea.symm.trans ((congrArg _ (Fin.ext h)).trans eb))
    obtain ⟨k, hk, hr, hs, atK⟩ := (placedPatches F)[i].planar.contacts
      a.val a.isLt b.val b.isLt distinct p (sra ▸ hp) (ssb ▸ hq)
    rw [ea] at hr
    rw [eb] at hs
    exact ⟨rfl, k, hk, hr, hs, atK⟩
  · obtain ⟨a, ha, traceA⟩ := r.supporting_route
    obtain ⟨b, hb, traceB⟩ := s.supporting_route
    exact (Set.disjoint_left.mp (placedPatches_routes_disjoint F hi hj eq ha hb)
      (traceA ▸ hp) (traceB ▸ hq)).elim

end Cslib.Complexity.Plesnik.Layout
