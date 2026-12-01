/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionTransport
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.GetD

/-!
# Retaining an oriented suffix of a rotation

Reindex the selected suffix before the auxiliary prefix, oriented by its selected darts.
Deleting the auxiliary list then preserves numerical genus zero and every face step
between the selected forward darts. This includes arbitrary input tags and loops.
-/

public section

namespace Cslib.Complexity.Graph.RotationSystem

open Equiv

/-- One edge per supplied dart, oriented from its vertex to the vertex of its reverse. -/
@[expose] def orientedEdgeGraph {G : Graph} {n : ℕ} (selected : Fin n → Dart G) : Graph :=
  ⟨G.vertices, List.ofFn fun i => ((selected i).vertex, (selected i).reverse.vertex)⟩

/-- The reindexed dart of an oriented edge, with `false` denoting its selected direction. -/
@[expose] def orientedEdgeDart {G : Graph} {n : ℕ} (selected : Fin n → Dart G)
    (i : Fin n) (tag : Bool) : Dart (orientedEdgeGraph selected) :=
  (i.cast (by simp [orientedEdgeGraph]), tag)

/-- Each oriented list entry has exactly the two endpoint names of the selected dart. -/
theorem vertex_orientedEdgeDart {G : Graph} {n : ℕ} (selected : Fin n → Dart G)
    (i : Fin n) (tag : Bool) :
    (orientedEdgeDart selected i tag).vertex =
      if tag then (selected i).reverse.vertex else (selected i).vertex := by
  change (orientedEdgeGraph selected).edgeEndpoint i.val tag = _
  unfold Graph.edgeEndpoint
  rw [List.getD_eq_getElem _ _ (by simpa only [orientedEdgeGraph, List.length_ofFn] using i.isLt)]
  simp only [orientedEdgeGraph, List.getElem_ofFn]

/-- Declared endpoints stay declared when retaining and orienting selected edges. -/
theorem orientedEdgeGraph_endpoints_declared {G : Graph} {n : ℕ} (selected : Fin n → Dart G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    ∀ v ∈ (orientedEdgeGraph selected).incidenceVertices,
      v ∈ (orientedEdgeGraph selected).vertices :=
  fun v hv => by
    obtain ⟨edge, hedge, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hedge
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact vertex_mem hG (selected i)
    · exact vertex_mem hG (selected i).reverse

/-- Retain a suffix of indexed edges with a prescribed orientation at each entry.
All face steps between the supplied forward darts carry over, and numerical genus zero
is preserved. -/
theorem exists_restrict_to_oriented_suffix {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero)
    {m n : ℕ} (selected : Fin n → Dart G) (hlen : G.edges.length = m + n)
    (hindex : ∀ i, (selected i).1.val = m + i.val) :
    ∃ t : RotationSystem (orientedEdgeGraph selected), t.NumericalGenusZero ∧
      ∀ i j, r.faceNext (selected i) = selected j →
        t.faceNext (orientedEdgeDart selected i false) = orientedEdgeDart selected j false := by
  let K := orientedEdgeGraph selected
  let extra := G.edges.take m
  let J : Graph := ⟨K.vertices, K.edges ++ extra⟩
  have hK : K.edges.length = n := List.length_ofFn
  have hExtra : extra.length = m := by
    simp only [extra, List.length_take, hlen, min_eq_left (Nat.le_add_right m n)]
  have hJ : J.edges.length = n + m := by
    change (K.edges ++ extra).length = _
    rw [List.length_append, hK, hExtra]
  let Coordinates := (Fin n × Bool) ⊕ (Fin m × Bool)
  let orient : Fin n × Bool ≃ Fin n × Bool :=
    Equiv.prodCongrRight fun i => if (selected i).2 then Equiv.swap false true else Equiv.refl _
  let source : Coordinates ≃ Dart G :=
    ((((Equiv.sumCongr orient (Equiv.refl _)).trans (Equiv.sumComm _ _)).trans
      (Equiv.sumProdDistrib _ _ _).symm).trans
      ((finSumFinEquiv.trans (finCongr hlen.symm)).prodCongr (Equiv.refl Bool)))
  let target : Coordinates ≃ Dart J :=
    (Equiv.sumProdDistrib _ _ _).symm.trans
      ((finSumFinEquiv.trans (finCongr hJ.symm)).prodCongr (Equiv.refl Bool))
  have sourceLeft (i : Fin n) (b : Bool) :
      source (.inl (i, b)) = if b then (selected i).reverse else selected i := by
    apply Prod.ext
    · apply Fin.ext
      cases b <;> exact (hindex i).symm
    · change (if (selected i).2 then Equiv.swap false true else Equiv.refl _) b = _
      cases h : (selected i).2 <;> cases b <;> simp [h, Dart.reverse]
  have sourceRight (i : Fin m) (b : Bool) :
      source (.inr (i, b)) = (⟨i.val, by rw [hlen]; omega⟩, b) := rfl
  have targetLeft (i : Fin n) (b : Bool) :
      target (.inl (i, b)) = edgePrefixDart K extra (orientedEdgeDart selected i b) := rfl
  have targetRight (i : Fin m) (b : Bool) :
      target (.inr (i, b)) = (⟨n + i.val, by rw [hJ]; omega⟩, b) := rfl
  have hvertices (z : Coordinates) : (target z).vertex = (source z).vertex := by
    rcases z with ⟨i, b⟩ | ⟨i, b⟩
    · rw [sourceLeft, targetLeft, vertex_edgePrefixDart, vertex_orientedEdgeDart]
      cases b <;> rfl
    · rw [sourceRight, targetRight]
      change J.edgeEndpoint (n + i.val) b = G.edgeEndpoint i.val b
      have hbefore : K.edges.length ≤ n + i.val := hK.symm ▸ Nat.le_add_right n i.val
      have hi : i.val < extra.length := hExtra.symm ▸ i.isLt
      have edge : J.edges.getD (n + i.val) (0, 0) = G.edges.getD i.val (0, 0) := by
        change (K.edges ++ extra).getD (n + i.val) (0, 0) = _
        rw [List.getD_append_right _ _ _ _ hbefore, hK, Nat.add_sub_cancel_left,
          List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
        simp only [extra, List.getElem_take]
      unfold Graph.edgeEndpoint
      rw [edge]
  let flip : Coordinates → Coordinates :=
    Sum.map (fun x => (x.1, !x.2)) (fun x => (x.1, !x.2))
  have hSource (z : Coordinates) : source (flip z) = (source z).reverse := by
    rcases z with ⟨i, b⟩ | ⟨i, b⟩
    · change source (.inl (i, !b)) = _
      rw [sourceLeft, sourceLeft]
      cases b <;> simp
    · rfl
  have hTarget (z : Coordinates) : target (flip z) = (target z).reverse := by
    rcases z with ⟨i, b⟩ | ⟨i, b⟩ <;> rfl
  let e := source.symm.trans target
  have hvertex (d : Dart G) : (e d).vertex = d.vertex := by
    obtain ⟨z, rfl⟩ := source.surjective d
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using hvertices z
  have hf (a b : Dart G) : (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    rw [hvertex, hvertex]
  have he (a : Dart G) : e a.reverse = (e a).reverse := by
    obtain ⟨z, rfl⟩ := source.surjective a
    rw [← hSource z]
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using hTarget z
  have hJDecl : ∀ v ∈ J.incidenceVertices, v ∈ K.vertices := by
    intro v hv
    obtain ⟨edge, hEdge, hv⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hEdge with h | h
    · exact orientedEdgeGraph_endpoints_declared selected hG v (List.mem_flatMap.mpr ⟨edge, h, hv⟩)
    · exact hG v (List.mem_flatMap.mpr ⟨edge, List.mem_of_mem_take h, hv⟩)
  have hchosen (i : Fin n) :
      e (selected i) = edgePrefixDart K extra (orientedEdgeDart selected i false) := by
    have hs : source (.inl (i, false)) = selected i := sourceLeft i false
    rw [← hs]
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using targetLeft i false
  let t := r.transport e hf
  have ht : t.NumericalGenusZero := r.numericalGenusZero_transport e hf he hG hJDecl hr
  obtain ⟨s, hs, hstep⟩ := exists_deleteEdgeSuffix K extra t hJDecl ht
  refine ⟨s, hs, fun i j h => hstep _ _ ?_⟩
  rw [← hchosen i, ← hchosen j, ← r.faceNext_transport e hf he, h]

end Cslib.Complexity.Graph.RotationSystem
