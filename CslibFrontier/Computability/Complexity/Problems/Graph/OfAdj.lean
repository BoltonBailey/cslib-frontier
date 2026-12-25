/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Graphs from an adjacency test

`Graph.ofAdj vs adj` is the graph whose vertices are the positions of the list `vs`, with an edge
from `i` to `j` when `adj vs[i] vs[j]` holds (`Graph.ofAdj_adj`). The graph is polynomial-time when
the list and the test are (`Graph.computableInPolyTime_ofAdj`).

## Main definitions

* `Cslib.Complexity.Graph.ofAdj`: the graph on the positions of a list with a Boolean adjacency
  test.

## Main results

* `Cslib.Complexity.Graph.mem_ofAdj_edges`: the edges of `Graph.ofAdj vs adj`.
* `Cslib.Complexity.Graph.ofAdj_adj`: adjacency in `Graph.ofAdj vs adj`.
* `Cslib.Complexity.Graph.computableInPolyTime_ofAdj`: building the graph is polynomial-time.
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace Graph

variable {V : Type}

/-- The graph on the positions of `vs`, with an edge from `i` to `j` when `adj` holds of the
entries at `i` and `j`. -/
def ofAdj (vs : List V) (adj : V → V → Bool) : Graph :=
  ⟨List.range vs.length,
    vs.zipIdx.flatMap fun a => (vs.zipIdx.filter fun b => adj a.1 b.1).map fun b => (a.2, b.2)⟩

/-- The edges of `ofAdj vs adj`. -/
theorem mem_ofAdj_edges {vs : List V} {adj : V → V → Bool} {i j : ℕ} :
    (i, j) ∈ (ofAdj vs adj).edges ↔
      ∃ (hi : i < vs.length) (hj : j < vs.length), adj vs[i] vs[j] = true := by
  simp only [ofAdj, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq,
    List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, i'⟩, ha, ⟨b, j'⟩, ⟨hb, hadj⟩, rfl, rfl⟩
    simp only [List.getElem?_eq_some_iff] at ha hb
    obtain ⟨hi, rfl⟩ := ha
    obtain ⟨hj, rfl⟩ := hb
    exact ⟨hi, hj, hadj⟩
  · rintro ⟨hi, hj, hadj⟩
    exact ⟨⟨vs[i], i⟩, by simp [hi], ⟨vs[j], j⟩, ⟨by simp [hj], hadj⟩, rfl, rfl⟩

/-- Adjacency in `ofAdj vs adj`: distinct positions whose entries are adjacent in some
direction. -/
theorem ofAdj_adj {vs : List V} {adj : V → V → Bool} {i j : ℕ} :
    (ofAdj vs adj).toSimpleGraph.Adj i j ↔
      i ≠ j ∧ ∃ (hi : i < vs.length) (hj : j < vs.length),
        (adj vs[i] vs[j] || adj vs[j] vs[i]) = true := by
  rw [Graph.toSimpleGraph_adj, mem_ofAdj_edges, mem_ofAdj_edges]
  refine ⟨?_,
    fun ⟨hne, hi, hj, h⟩ => ⟨hne, (Bool.or_eq_true_iff.1 h).imp (⟨hi, hj, ·⟩) (⟨hj, hi, ·⟩)⟩⟩
  rintro ⟨hne, ⟨hi, hj, h⟩ | ⟨hj, hi, h⟩⟩ <;> exact ⟨hne, hi, hj, by simp [h]⟩

variable {γ : Type} {encIn : γ ↪ List Bool} {encV : V ↪ List Bool}

/-- **Building a graph from an adjacency test is polynomial-time**, for a list and a test
computed in polynomial time. -/
theorem computableInPolyTime_ofAdj {vs : γ → List V} {adj : γ → V → V → Bool}
    (hvs : ComputableInPolyTime vs encIn (encList encV))
    (hadj : ComputableInPolyTime (fun p : γ × (V × V) => adj p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encV encV)) encBool) :
    ComputableInPolyTime (fun a => ofAdj (vs a) (adj a)) encIn encGraph := by
  have hz : ComputableInPolyTime (fun a => (vs a).zipIdx) encIn (encList (encProd encV encUnary)) :=
    (ComputableInPolyTime.zipIdx encV).comp hvs
  have hb := ComputableInPolyTime.unary_to_binary
  have hlen : ComputableInPolyTime (fun a => (vs a).length) encIn encUnary := by fun_prop
  unfold ofAdj
  exact encGraph_mk_polyTime
    (by simpa using (show ComputableInPolyTime (fun a => (List.range (vs a).length).map id)
      encIn (encList encNat) by fun_prop))
    (by fun_prop)

end Graph

end Cslib.Complexity
