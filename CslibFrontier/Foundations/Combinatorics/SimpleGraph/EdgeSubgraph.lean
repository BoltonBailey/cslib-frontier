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
`Cslib.ForMathlib.SimpleGraph.edgeSubgraph G S` is the spanning subgraph on `V` retaining exactly
the edges in `S`.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.edgeSubgraph`: spanning subgraph formed by a finite subset of edges
  of `G`.
* `Cslib.ForMathlib.SimpleGraph.edgeFinsetOfSubgraph`: finset of edges of `G` lying in a subgraph
  `H`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.edgeSet_edgeSubgraph`:
  `(edgeSubgraph G S).edgeSet = Subtype.val '' S`.
* `Cslib.ForMathlib.SimpleGraph.mem_edgeSet_edgeSubgraph`:
  `e.val ∈ (edgeSubgraph G S).edgeSet ↔ e ∈ S`.
* `Cslib.ForMathlib.SimpleGraph.edgeSubgraph_adj`: adjacency characterization for
  `edgeSubgraph G S`.
* `Cslib.ForMathlib.SimpleGraph.edgeSubgraph_empty`: `edgeSubgraph G ∅ = ⊥`.
* `Cslib.ForMathlib.SimpleGraph.edgeSubgraph_le`: `edgeSubgraph G S ≤ G`.
* `Cslib.ForMathlib.SimpleGraph.edgeSet_edgeSubgraph_finite`: `(edgeSubgraph G S).edgeSet.Finite`.
* `Cslib.ForMathlib.SimpleGraph.card_edgeFinset_edgeSubgraph`:
  `(edgeSubgraph G S).edgeFinset.card = S.card`.
* `Cslib.ForMathlib.SimpleGraph.mem_edgeFinsetOfSubgraph`,
  `Cslib.ForMathlib.SimpleGraph.edgeSubgraph_edgeFinsetOfSubgraph`: membership and
  `edgeSubgraph G (edgeFinsetOfSubgraph G H) = H` for `H ≤ G`.
-/

public section

open _root_.SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- The spanning subgraph of `G` formed by a finite subset `S` of its edges `G.edgeSet`. -/
def edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) : SimpleGraph V :=
  fromEdgeSet (Subtype.val '' (S : Set G.edgeSet))

@[simp]
theorem edgeSet_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (edgeSubgraph G S).edgeSet = Subtype.val '' (S : Set G.edgeSet) := by
  rw [edgeSubgraph, edgeSet_fromEdgeSet]
  refine Disjoint.sdiff_eq_left (Set.disjoint_left.2 ?_)
  rintro _ ⟨e, _, rfl⟩ hdiag
  exact G.not_isDiag_of_mem_edgeSet e.property hdiag

theorem mem_edgeSet_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) (e : G.edgeSet) :
    e.val ∈ (edgeSubgraph G S).edgeSet ↔ e ∈ S := by
  rw [edgeSet_edgeSubgraph, Subtype.val_injective.mem_set_image, Finset.mem_coe]

theorem edgeSubgraph_adj (G : SimpleGraph V) (S : Finset G.edgeSet) {u v : V} :
    (edgeSubgraph G S).Adj u v ↔ ∃ e ∈ S, e.val = s(u, v) := by
  rw [← mem_edgeSet, edgeSet_edgeSubgraph, Set.mem_image]
  simp only [Finset.mem_coe]

@[simp]
theorem edgeSubgraph_empty (G : SimpleGraph V) :
    edgeSubgraph G ∅ = ⊥ := by
  simp [edgeSubgraph]

theorem edgeSubgraph_le (G : SimpleGraph V) (S : Finset G.edgeSet) :
    edgeSubgraph G S ≤ G := by
  intro u v huv
  obtain ⟨e, -, heq⟩ := (edgeSubgraph_adj G S).1 huv
  exact G.mem_edgeSet.1 (heq ▸ e.property)

theorem edgeSet_edgeSubgraph_finite (G : SimpleGraph V) (S : Finset G.edgeSet) :
    (edgeSubgraph G S).edgeSet.Finite := by
  rw [edgeSet_edgeSubgraph]
  exact S.finite_toSet.image Subtype.val

theorem card_edgeFinset_edgeSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet)
    [Fintype (edgeSubgraph G S).edgeSet] :
    (edgeSubgraph G S).edgeFinset.card = S.card := by
  classical
  have hEq : (edgeSubgraph G S).edgeFinset = S.image Subtype.val := by
    ext z
    simp only [mem_edgeFinset, edgeSet_edgeSubgraph, Finset.mem_image,
      Set.mem_image, Finset.mem_coe]
  rw [hEq, Finset.card_image_of_injective _ Subtype.val_injective]

open Classical in
/-- The finset of edges of `G` that lie in a subgraph `H`. -/
noncomputable def edgeFinsetOfSubgraph (G H : SimpleGraph V) [Fintype G.edgeSet] :
    Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => e.val ∈ H.edgeSet

@[simp]
theorem mem_edgeFinsetOfSubgraph (G H : SimpleGraph V) [Fintype G.edgeSet] (e : G.edgeSet) :
    e ∈ edgeFinsetOfSubgraph G H ↔ e.val ∈ H.edgeSet := by
  simp [edgeFinsetOfSubgraph]

theorem edgeSubgraph_edgeFinsetOfSubgraph {G H : SimpleGraph V} (hHG : H ≤ G)
    [Fintype G.edgeSet] :
    edgeSubgraph G (edgeFinsetOfSubgraph G H) = H := by
  apply edgeSet_inj.1
  rw [edgeSet_edgeSubgraph]
  ext e
  simp only [Set.mem_image, Finset.mem_coe, mem_edgeFinsetOfSubgraph]
  exact ⟨fun ⟨_, heH, h⟩ => h ▸ heH, fun heH => ⟨⟨e, edgeSet_mono hHG heH⟩, heH, rfl⟩⟩

end Cslib.ForMathlib.SimpleGraph
