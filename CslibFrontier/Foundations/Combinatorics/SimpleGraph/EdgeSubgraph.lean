/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Finite.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Image

/-!
# Spanning subgraph induced by a finite set of edges

Given a simple graph `G : SimpleGraph V` and a finite subset of its edges `S : Finset G.edgeSet`,
`G.edgeSubgraph S` is the spanning subgraph on `V` retaining exactly the edges in `S`.

## Main definitions

* `SimpleGraph.edgeSubgraph`: spanning subgraph formed by a finite subset of edges of `G`.

## Main results

* `SimpleGraph.edgeSet_edgeSubgraph`: `(G.edgeSubgraph S).edgeSet = Subtype.val '' S`.
* `SimpleGraph.mem_edgeSet_edgeSubgraph`: `e.val ∈ (G.edgeSubgraph S).edgeSet ↔ e ∈ S`.
* `SimpleGraph.edgeSubgraph_adj`: adjacency characterization for `G.edgeSubgraph S`.
* `SimpleGraph.edgeSubgraph_empty`: `G.edgeSubgraph ∅ = ⊥`.
* `SimpleGraph.edgeSubgraph_le`: `G.edgeSubgraph S ≤ G`.
* `SimpleGraph.edgeSet_edgeSubgraph_finite`: `(G.edgeSubgraph S).edgeSet.Finite`.
* `SimpleGraph.card_edgeFinset_edgeSubgraph`: `(G.edgeSubgraph S).edgeFinset.card = S.card`.
-/

public section

namespace SimpleGraph

variable {V : Type*}

/-- The spanning subgraph of `G` formed by a finite subset `S` of its edges `G.edgeSet`. -/
def edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (S : Set G.edgeSet))

@[simp]
theorem edgeSet_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (G.edgeSubgraph S).edgeSet = Subtype.val '' (S : Set G.edgeSet) := by
  rw [edgeSubgraph, SimpleGraph.edgeSet_fromEdgeSet]
  refine Disjoint.sdiff_eq_left (Set.disjoint_left.2 ?_)
  rintro _ ⟨e, _, rfl⟩ hdiag
  exact G.not_isDiag_of_mem_edgeSet e.property hdiag

theorem mem_edgeSet_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) (e : G.edgeSet) :
    e.val ∈ (G.edgeSubgraph S).edgeSet ↔ e ∈ S := by
  rw [edgeSet_edgeSubgraph, Subtype.val_injective.mem_set_image, Finset.mem_coe]

theorem edgeSubgraph_adj (G : SimpleGraph V) (S : Finset G.edgeSet) {u v : V} :
    (G.edgeSubgraph S).Adj u v ↔ ∃ e ∈ S, e.val = s(u, v) := by
  rw [← SimpleGraph.mem_edgeSet, edgeSet_edgeSubgraph, Set.mem_image]
  simp only [Finset.mem_coe]

@[simp]
theorem edgeSubgraph_empty (G : SimpleGraph V) :
    G.edgeSubgraph ∅ = ⊥ := by
  simp [edgeSubgraph]

theorem edgeSubgraph_le (G : SimpleGraph V) (S : Finset G.edgeSet) :
    G.edgeSubgraph S ≤ G := by
  intro u v huv
  obtain ⟨e, -, heq⟩ := (G.edgeSubgraph_adj S).1 huv
  exact G.mem_edgeSet.1 (heq ▸ e.property)

theorem edgeSet_edgeSubgraph_finite (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (G.edgeSubgraph S).edgeSet.Finite := by
  rw [edgeSet_edgeSubgraph]
  exact S.finite_toSet.image Subtype.val

theorem card_edgeFinset_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet)
    [Fintype (G.edgeSubgraph S).edgeSet] :
    (G.edgeSubgraph S).edgeFinset.card = S.card := by
  classical
  have hEq : (G.edgeSubgraph S).edgeFinset = S.image Subtype.val := by
    ext z
    simp only [SimpleGraph.mem_edgeFinset, edgeSet_edgeSubgraph, Finset.mem_image,
      Set.mem_image, Finset.mem_coe]
  rw [hEq, Finset.card_image_of_injective _ Subtype.val_injective]

end SimpleGraph
