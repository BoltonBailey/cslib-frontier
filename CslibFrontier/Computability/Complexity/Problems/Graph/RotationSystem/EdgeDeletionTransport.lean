/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Equality
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletion
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import Mathlib.Data.List.GetD

/-!
# Edge deletion between explicit positional transports

A literal view of the source as a prefix plus its last edge allows deletion, followed by
endpoint-fiber and reversal preserving reindexing into an actual target graph. All numerical
genus obligations are discharged internally by deletion and transport. A nonloop edge can
also be deleted at its original index, retaining the vertex list, dart coordinates and the
literal successor rule on the remaining rotation.

Deleting an entire suffix retains the original edge indices and all face steps
whose two darts lie in the retained prefix.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

/-- The same indexed dart and end in a graph with extra edges appended. -/
@[expose] def edgePrefixDart (G : Graph) (suffix : List (ℕ × ℕ)) (d : Dart G) :
    Dart (⟨G.vertices, G.edges ++ suffix⟩ : Graph) :=
  (d.1.castLE (by simp), d.2)

/-- Appending edges keeps the endpoint of every original indexed dart. -/
theorem vertex_edgePrefixDart (G : Graph) (suffix : List (ℕ × ℕ)) (d : Dart G) :
    (edgePrefixDart G suffix d).vertex = d.vertex := by
  change (⟨G.vertices, G.edges ++ suffix⟩ : Graph).edgeEndpoint d.1.val d.2 =
    G.edgeEndpoint d.1.val d.2
  have hd := d.1.isLt
  have hl : d.1.val < (G.edges ++ suffix).length := by rw [List.length_append]; omega
  unfold Graph.edgeEndpoint
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hd, List.getElem_append_left hd]

/-- Drop an arbitrary trailing edge list from a genus-zero rotation, while keeping every
face step between darts on the retained edges. Auxiliary loops and edges in different
components are allowed. -/
theorem exists_deleteEdgeSuffix (G : Graph) (suffix : List (ℕ × ℕ))
    (r : RotationSystem (⟨G.vertices, G.edges ++ suffix⟩ : Graph))
    (hG : ∀ w ∈ (⟨G.vertices, G.edges ++ suffix⟩ : Graph).incidenceVertices, w ∈ G.vertices)
    (hr : r.NumericalGenusZero) :
    ∃ s : RotationSystem G, s.NumericalGenusZero ∧
      ∀ a b : Dart G, r.faceNext (edgePrefixDart G suffix a) = edgePrefixDart G suffix b →
        s.faceNext a = b := by
  induction suffix using List.reverseRecOn with
  | nil =>
    have hg : (⟨G.vertices, G.edges ++ []⟩ : Graph) = G := by simp
    let e := graphEqDartEquiv hg
    have hf (a b) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
      rw [vertex_graphEqDartEquiv, vertex_graphEqDartEquiv]
    have he : ∀ a, e a.reverse = (e a).reverse := reverse_graphEqDartEquiv hg
    have hDecl : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices := by
      simpa only [hg] using hG
    have hPrefix (a : Dart G) : e (edgePrefixDart G [] a) = a :=
      Prod.ext (Fin.ext (val_graphEqDartEquiv hg _)) (side_graphEqDartEquiv hg _)
    refine ⟨r.transport e hf, r.numericalGenusZero_transport e hf he hG hDecl hr, fun a b h => ?_⟩
    rw [← hPrefix a, ← hPrefix b, ← r.faceNext_transport e hf he, h]
  | append_singleton suffix edge ih =>
    let H : Graph := ⟨G.vertices, G.edges ++ suffix⟩
    have hg : (⟨G.vertices, G.edges ++ (suffix ++ [edge])⟩ : Graph) =
        lastEdgeGraph H edge.1 edge.2 := by
      rcases edge with ⟨u, v⟩
      simp only [H, lastEdgeGraph, List.append_assoc]
    let e := graphEqDartEquiv hg
    have hf (a b) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
      rw [vertex_graphEqDartEquiv, vertex_graphEqDartEquiv]
    have he : ∀ a, e a.reverse = (e a).reverse := reverse_graphEqDartEquiv hg
    have hDecl : ∀ w ∈ (lastEdgeGraph H edge.1 edge.2).incidenceVertices,
        w ∈ (lastEdgeGraph H edge.1 edge.2).vertices := by
      change ∀ w ∈ (lastEdgeGraph H edge.1 edge.2).incidenceVertices, w ∈ G.vertices
      simpa only [hg] using hG
    let t := r.transport e hf
    have ht : t.NumericalGenusZero := r.numericalGenusZero_transport e hf he hG hDecl hr
    have hPrefix (a : Dart G) : e (edgePrefixDart G (suffix ++ [edge]) a) =
        retainedLastEdgeDart H edge.1 edge.2 (edgePrefixDart G suffix a) :=
      Prod.ext (Fin.ext (val_graphEqDartEquiv hg _)) (side_graphEqDartEquiv hg _)
    obtain ⟨s, hs, hstep⟩ := ih t.deleteLastEdge (endpoints_declared_deleteLastEdge hDecl)
      (t.numericalGenusZero_deleteLastEdge hDecl ht)
    refine ⟨s, hs, fun a b h => hstep a b (t.faceNext_deleteLastEdge_of_step _ _ ?_)⟩
    rw [← hPrefix a, ← hPrefix b]
    exact (r.faceNext_transport e hf he _).symm.trans (congrArg e h)

/-- A source equality, last-edge deletion and explicit target dart map preserve numerical
genus. Neither endpoint name injection nor a connectedness/cofaciality hypothesis is needed.
Endpoint declaration is required only on the actual source and actual target graphs. -/
theorem numericalGenusZero_deleteLastEdge_transport {S G T : Graph} {u v : ℕ}
    (r : RotationSystem S) (h : S = lastEdgeGraph G u v) (e : Dart G ≃ Dart T)
    (hv : ∀ a b, (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex)
    (he : ∀ a, e a.reverse = (e a).reverse)
    (hS : ∀ w ∈ S.incidenceVertices, w ∈ S.vertices)
    (hT : ∀ w ∈ T.incidenceVertices, w ∈ T.vertices) (hr : r.NumericalGenusZero) :
    (((r.transport (graphEqDartEquiv h)
      (by intro a b; rw [vertex_graphEqDartEquiv, vertex_graphEqDartEquiv])).deleteLastEdge
        (G := G) (u := u) (v := v)).transport e hv).NumericalGenusZero := by
  cases h
  exact r.deleteLastEdge.numericalGenusZero_transport (H := T) e hv he
    (endpoints_declared_deleteLastEdge hS) hT (r.numericalGenusZero_deleteLastEdge hS hr)

/-- Delete one nonloop occurrence in a genus-zero rotation. The surviving darts lift to
their original endpoint names, end tags, and edge indices. Their clockwise successor is
the original one unless it hits a deleted dart, in which case it skips that dart. -/
theorem exists_numericalGenusZero_deleteNonloopEdge {G : Graph} (r : RotationSystem G)
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (hr : r.NumericalGenusZero)
    (i : Fin G.edges.length) (hi : Dart.vertex (G := G) (i, false) ≠ Dart.vertex (i, true)) :
    ∃ (H : Graph) (s : RotationSystem H) (lift : Dart H ↪ Dart G),
      H.vertices = G.vertices ∧ H.edges = G.edges.eraseIdx i.val ∧ s.NumericalGenusZero ∧
      (∀ d, (lift d).vertex = d.vertex ∧ (lift d).2 = d.2 ∧
        (lift d).1.val = if d.1.val < i.val then d.1.val else d.1.val + 1) ∧
      ∀ a b, s.rotate a = b ↔ r.rotate (lift a) = lift b ∨
        ∃ tag, r.rotate (lift a) = (i, tag) ∧ r.rotate (i, tag) = lift b := by
  obtain ⟨H, u, v, p, hV, hEdges, _, hcoord, hpos, hlast, hu, hv⟩ := G.exists_lastEdge_reindex i
  let E : Dart G ≃ Dart (lastEdgeGraph H u v) := p.prodCongr (Equiv.refl Bool)
  have hvertex (d : Dart G) : (E d).vertex = d.vertex := hcoord d.1 d.2
  have hf (a b : Dart G) : (E a).vertex = (E b).vertex ↔ a.vertex = b.vertex := by
    rw [hvertex, hvertex]
  have hL := endpoints_declared_edge_reindex p hcoord (fun w => by
    change w ∈ G.vertices ↔ w ∈ H.vertices
    rw [hV]) hG
  let t := r.transport E hf
  have ht : t.NumericalGenusZero :=
    r.numericalGenusZero_transport E hf (fun _ => rfl) hG hL hr
  let retain := retainedLastEdgeDart H u v
  let lift : Dart H ↪ Dart G := ⟨fun d => E.symm (retain d),
    fun _ _ h => Option.some.inj (Option.some.inj
      ((lastEdgeDartEquiv H u v).symm.injective (E.symm.injective h)))⟩
  have drop (tag : Bool) : E (i, tag) = lastEdgeDart H u v tag := by
    cases tag <;> exact Prod.ext hlast rfl
  refine ⟨H, t.deleteLastEdge, lift, hV, hEdges,
    t.numericalGenusZero_deleteLastEdge hL ht, ?_, ?_⟩
  · intro d
    have hx : (E (lift d)).vertex = (lift d).vertex := hvertex (lift d)
    rw [show E (lift d) = retain d from E.apply_symm_apply _] at hx
    refine ⟨hx.symm.trans (vertex_retainedLastEdgeDart H u v d), ?_, ?_⟩
    · rcases d with ⟨_, _ | _⟩ <;> rfl
    · have hne : (lift d).1 ≠ i := fun he => by
        have hp : p (p.symm (retain d).1) = p i := congrArg p he
        rw [p.apply_symm_apply, hlast] at hp
        exact (Nat.ne_of_lt d.1.isLt) (congrArg Fin.val hp)
      have hp := hpos (lift d).1 hne
      change (p (p.symm (retain d).1)).val = _ at hp
      rw [p.apply_symm_apply] at hp
      change d.1.val = if (lift d).1 < i then (lift d).1.val else (lift d).1.val - 1 at hp
      have hn : (lift d).1.val ≠ i.val := fun h => hne (Fin.ext h)
      split at hp <;> split_ifs <;> omega
  · intro a b
    have skip (x y : Dart (lastEdgeGraph H u v)) :
        t.rotate x = y ↔ r.rotate (E.symm x) = E.symm y := by
      change E (r.rotate (E.symm x)) = y ↔ _
      exact E.eq_symm_apply.symm
    have drop' (tag : Bool) : E.symm (lastEdgeDart H u v tag) = (i, tag) :=
      E.symm_apply_eq.mpr (drop tag).symm
    have lift_apply (d : Dart H) : E.symm (retainedLastEdgeDart H u v d) = lift d := rfl
    have hne : u ≠ v := by rwa [hu, hv]
    simpa only [skip, drop', lift_apply] using t.rotate_deleteLastEdge_eq_iff hne a b

end Cslib.Complexity.Graph.RotationSystem
