/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Acyclic.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Sides of tree edges

For an edge `uv` of a graph `T` on a finite vertex type, `SimpleGraph.edgeSide T u v` is the set of
vertices reachable from `u` once the edge `uv` is deleted. In a tree, the two sides of an edge
partition the vertices, a path crosses each of its edges from one side to the other, and a set that
no other tree edge crosses is a side. These are the fundamental cuts of a tree, used by Gomory–Hu
trees (`CslibFrontier.Algorithms.Lean.GomoryHu.Basic`).

## Main definitions

* `SimpleGraph.edgeSide`: the vertices reachable from `u` in `T` after deleting the edge `uv`.

## Main results

* `SimpleGraph.mem_edgeSide_swap`, `SimpleGraph.edgeSide_swap`: in a tree, the two sides of an
  edge are complementary.
* `SimpleGraph.mem_edgeSide_of_mem_darts`: along a path in a forest, the start and the end of the
  path lie on opposite sides of each edge of the path.
* `SimpleGraph.Reachable.mem_iff_of_forall_adj`: if no edge other than `uv` crosses a set, then
  no path avoiding `uv` crosses it.
* `SimpleGraph.edgeSide_eq_of_forall_adj`: a set containing `u`, missing `v` and crossed by no
  other tree edge is the side of `uv` containing `u`.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- The side of the edge `uv` containing `u` in a graph `T`: the vertices reachable from `u` once
the edge `s(u, v)` is deleted. For an edge `uv` of a tree, this is the component of `u` in
`T - uv`. -/
noncomputable def edgeSide (T : SimpleGraph V) (u v : V) : Finset V :=
  haveI := Classical.decPred fun x => (T.deleteEdges {s(u, v)}).Reachable u x
  Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable u x

variable {T : SimpleGraph V}

theorem mem_edgeSide {u v x : V} :
    x ∈ edgeSide T u v ↔ (T.deleteEdges {s(u, v)}).Reachable u x := by
  simp [edgeSide]

theorem mem_edgeSide_self (u v : V) : u ∈ edgeSide T u v :=
  mem_edgeSide.mpr (Reachable.refl u)

theorem notMem_edgeSide_of_isAcyclic (hT : T.IsAcyclic) {u v : V} (huv : T.Adj u v) :
    v ∉ edgeSide T u v := fun h =>
  (isAcyclic_iff_forall_adj_isBridge.mp hT huv) (mem_edgeSide.mp h)

/-- In a tree, the two sides of an edge partition the vertices. -/
theorem mem_edgeSide_swap (hT : T.IsTree) {u v : V} (huv : T.Adj u v) (x : V) :
    x ∈ edgeSide T v u ↔ x ∉ edgeSide T u v := by
  rw [mem_edgeSide, mem_edgeSide, Sym2.eq_swap]
  have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  refine ⟨fun hv hu => hbr (hu.trans hv.symm), fun hu => ?_⟩
  by_contra hv
  obtain ⟨p, hp⟩ := (hT.connected u x).exists_isPath
  exact hp.isTrail.notMem_edges_of_not_reachable hbr (fun h => hv h.symm)
    (p.mem_edges_of_not_reachable_deleteEdges hu)

/-- In a tree, the side of `vu` containing `v` is the complement of the side of `uv` containing
`u`. -/
theorem edgeSide_swap [DecidableEq V] (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    edgeSide T v u = (edgeSide T u v)ᶜ := by
  ext x
  simp [mem_edgeSide_swap hT huv x]

/-- Along a path in a forest, the start and the end of the path lie on the two sides of each of
its darts. -/
theorem mem_edgeSide_of_mem_darts (hT : T.IsAcyclic) {s t : V} {p : T.Walk s t}
    (hp : p.IsPath) {d : T.Dart} (hd : d ∈ p.darts) :
    s ∈ edgeSide T d.fst d.snd ∧ t ∉ edgeSide T d.fst d.snd := by
  have hbr := isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT d.adj)
  have key : ∀ a b (q : T.Walk a b), q.IsPath → ∀ d ∈ q.darts,
      (T.deleteEdges {s(d.fst, d.snd)}).Reachable d.fst a ∧
        (T.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd b := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a a' b haa' q ih =>
      rw [Walk.cons_isPath_iff, Walk.darts_cons]
      rintro ⟨hp1, hp2⟩ d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨.refl _, reachable_deleteEdges_iff_exists_walk.mpr
          ⟨q, fun h => hp2 (q.fst_mem_support_of_mem_edges h)⟩⟩
      · obtain ⟨h1, h2⟩ := ih hp1 d hd
        have hne : s(a, a') ≠ s(d.fst, d.snd) := fun h =>
          (Sym2.eq_iff.mp h).elim
            (fun ⟨h', _⟩ => hp2 (h' ▸ q.dart_fst_mem_support_of_mem_darts hd))
            fun ⟨h', _⟩ => hp2 (h' ▸ q.dart_snd_mem_support_of_mem_darts hd)
        have hadj : (T.deleteEdges {s(d.fst, d.snd)}).Adj a' a := by
          simpa only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_swap] using ⟨haa'.symm, hne⟩
        exact ⟨h1.trans hadj.reachable, h2⟩
  obtain ⟨h1, h2⟩ := key s t p hp d hd
  exact ⟨mem_edgeSide.mpr h1, fun h => hbr ((mem_edgeSide.mp h).trans h2.symm)⟩

omit [Fintype V] in
/-- If no edge of `T` other than `uv` crosses `S`, then deleting `uv` leaves no path across `S`. -/
theorem Reachable.mem_iff_of_forall_adj {u v x y : V} {S : Finset V}
    (h : (T.deleteEdges {s(u, v)}).Reachable x y)
    (hS : ∀ ⦃a b : V⦄, T.Adj a b → s(a, b) ≠ s(u, v) → (a ∈ S ↔ b ∈ S)) :
    x ∈ S ↔ y ∈ S := by
  rw [reachable_iff_reflTransGen] at h
  refine Relation.reflTransGen_le_of_equivalence_of_le
    ((Equivalence.of_isEquiv Iff).comap (fun a : V => a ∈ S)) ?_ x y h
  intro a b hab
  rw [deleteEdges_adj, Set.mem_singleton_iff] at hab
  exact hS hab.1 hab.2

/-- A criterion for the side of a tree edge: if `S` contains `u`, misses `v`, and no other edge of
the tree `T` crosses `S`, then `S` is the side of `uv` containing `u`. -/
theorem edgeSide_eq_of_forall_adj (hT : T.IsTree) {u v : V} (huv : T.Adj u v) {S : Finset V}
    (hu : u ∈ S) (hv : v ∉ S)
    (hS : ∀ ⦃x y : V⦄, T.Adj x y → s(x, y) ≠ s(u, v) → (x ∈ S ↔ y ∈ S)) :
    edgeSide T u v = S := by
  ext x
  constructor
  · intro hx
    exact ((mem_edgeSide.mp hx).mem_iff_of_forall_adj hS).mp hu
  · intro hx
    by_contra hx'
    have h := (mem_edgeSide_swap hT huv x).mpr hx'
    rw [mem_edgeSide, Sym2.eq_swap] at h
    exact hv ((h.mem_iff_of_forall_adj hS).mpr hx)

end SimpleGraph
