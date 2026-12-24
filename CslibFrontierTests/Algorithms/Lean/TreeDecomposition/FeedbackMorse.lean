/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Algorithms.Lean.TreeDecomposition.FeedbackMorse.Algorithm

/-!
# Ordinary-Import Regression Tests for Feedback Morse DP

Exercises `dpTable_eq_rfmoOpt` on a valid `SimpleGraph.EdgeNiceTree` join node with a nonempty
common bag `{0, 1}`, a shared backward arc `(1, 0)` present in both children, and forgotten
vertices `2` and `3` outside the common bag, plus boundary witnesses for self-loop order-induced
acyclicity, `listBackwardArcs` support restriction, and `IsConsistentRFMO` subset invariants.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.TreeDecomposition.FeedbackMorse

open Cslib.Algorithms.Lean.TreeDecomposition.FeedbackMorse
open Cslib.SimpleGraph

/-- **Self-loop boundary counterexample for order-induced acyclicity**: if a digraph `D` is allowed
to have a self-loop `(v, v)`, the strict total order on `Unit` has empty backward-arc set (an arc
matching, hence satisfying the feedback Morse order condition), yet reversing `backwardArcs` leaves
the self-loop intact so `D_{M(π)}` is not acyclic. -/
theorem order_induced_dag_selfLoop_counterexample :
    ∃ (D : _root_.Digraph Unit) (lt : Unit → Unit → Prop),
      MorseDigraph.IsFeedbackMorseOrder D lt ∧
      ¬ Relation.Acyclic
        (MorseDigraph.reverseArcs D (MorseDigraph.backwardArcs D lt)).Adj := by
  refine ⟨⊤, (· < ·), ?_, ?_⟩
  · refine ⟨inferInstance, ?_⟩
    have hbot : MorseDigraph.backwardArcs (⊤ : _root_.Digraph Unit) (· < ·) = ⊥ := by
      ext u v
      simp
    rw [hbot]
    exact MorseDigraph.IsArcMatching.bot ⊤
  · intro hacyc
    exact hacyc.irrefl ()
      (.single ((MorseDigraph.reverseArcs_adj _ _ () ()).mpr (Or.inl ⟨trivial, by simp⟩)))

private abbrev sharedBag : Finset (Fin 4) := {0, 1}

private def child (v : Fin 4) : EdgeNiceTree (Fin 4) :=
  .forget v <|
    .introduceVertex v <|
      .introduceEdge 1 0 <|
        .introduceVertex 1 <|
          .introduceVertex 0 .leaf

private def sharedBackwardArcJoinTree : EdgeNiceTree (Fin 4) :=
  .join (child 2) (child 3)

private theorem child_valid {v : Fin 4} (hv : v ∉ sharedBag) : DigraphValid (child v) := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [sharedBag, h])
  have hv1 : v ≠ 1 := fun h => hv (by simp [sharedBag, h])
  simp only [child, digraphValid_forget_iff, digraphValid_introduceVertex_iff,
    digraphValid_introduceEdge_iff, digraphValid_leaf,
    EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts, processedGraph_introduceVertex,
    processedGraph_leaf]
  simp [hv0, hv1]

private theorem sharedBackwardArcJoinTree_valid : DigraphValid sharedBackwardArcJoinTree := by
  rw [sharedBackwardArcJoinTree, digraphValid_join_iff]
  refine ⟨?_, ?_, ?_, child_valid (by decide), child_valid (by decide)⟩
  · decide
  · decide
  · intro u _ v _
    simp [child]

private theorem isVertexOrder_sharedBag :
    IsVertexOrder sharedBackwardArcJoinTree.bag ([0, 1] : List (Fin 4)) := by
  refine ⟨by decide, fun x => ?_⟩
  simp [sharedBackwardArcJoinTree, child, EdgeNiceTree.bag]
  omega

private theorem bagInternalMatched_shared :
    bagInternalMatched (processedGraph (child 2)) (child 2).bag ([0, 1] : List (Fin 4)) =
      sharedBag := by
  ext x
  unfold bagInternalMatched
  simp only [Finset.mem_filter, sharedBag, child, EdgeNiceTree.bag,
    processedGraph_forget, processedGraph_introduceVertex,
    processedGraph_introduceEdge, processedGraph_leaf,
    bot_sup_eq, singleArc_adj]
  fin_cases x <;> simp

private theorem dpTable_child {v : Fin 4} (hv : v ∉ sharedBag) (ω : Fin 4 → ℝ) :
    dpTable ω (child v) [0, 1] sharedBag = ((ω v : ℝ) : WithTop ℝ) := by
  have hv0 : v ≠ 0 := fun h => hv (by simp [sharedBag, h])
  have hv1 : v ≠ 1 := fun h => hv (by simp [sharedBag, h])
  have hchild : ∀ i ∈ Finset.range 3,
      min (dpTable ω (.introduceVertex v (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i v) sharedBag + (ω v : WithTop ℝ))
          (dpTable ω (.introduceVertex v (.introduceEdge 1 0
            (.introduceVertex 1 (.introduceVertex 0 .leaf))))
            (([0, 1] : List (Fin 4)).insertIdx i v) (insert v sharedBag)) =
        ((ω v : ℝ) : WithTop ℝ) := by
    intro i hi
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [Finset.mem_range] at hi
      omega
    rcases hi' with rfl | rfl | rfl <;>
      simp [dpTable, dpIntroVertex, dpIntroEdge, dpLeaf, sharedBag, EdgeNiceTree.bag,
        hv0, hv1, hv0.symm, hv1.symm]
  unfold child
  rw [dpTable, dpForgetVertex]
  change (Finset.range 3).inf _ = _
  rw [Finset.inf_congr rfl hchild]
  exact le_antisymm (Finset.inf_le (show 0 ∈ Finset.range 3 by decide))
    (Finset.le_inf fun _ _ => le_rfl)

/-- At a join node with nonempty common bag `{0, 1}` and shared backward arc `(1, 0)`,
`dpTable_eq_rfmoOpt` charges only the forgotten vertices `2` and `3` outside the common bag. -/
theorem rfmoOpt_sharedBackwardArcJoinTree_eq (ω : Fin 4 → ℝ) :
    rfmoOpt sharedBackwardArcJoinTree.subtreeVerts (processedGraph sharedBackwardArcJoinTree) ω
      sharedBackwardArcJoinTree.bag [0, 1] sharedBag = ((ω 2 + ω 3 : ℝ) : WithTop ℝ) := by
  have hU : sharedBag ⊆ sharedBackwardArcJoinTree.bag := by decide
  rw [← dpTable_eq_rfmoOpt ω sharedBackwardArcJoinTree_valid isVertexOrder_sharedBag hU]
  simp only [sharedBackwardArcJoinTree, dpTable, dpJoin, bagInternalMatched_shared,
    subset_rfl, ↓reduceIte, sdiff_self, Finset.bot_eq_empty, Finset.powerset_empty,
    Finset.inf_singleton, Finset.union_empty,
    dpTable_child (show (2 : Fin 4) ∉ sharedBag by decide),
    dpTable_child (show (3 : Fin 4) ∉ sharedBag by decide)]
  norm_cast

/-- Omitting the shared backward arc's endpoints from the boundary mask yields `⊤`. -/
theorem rfmoOpt_sharedBackwardArcJoinTree_empty (ω : Fin 4 → ℝ) :
    rfmoOpt sharedBackwardArcJoinTree.subtreeVerts (processedGraph sharedBackwardArcJoinTree) ω
      sharedBackwardArcJoinTree.bag [0, 1] ∅ = ⊤ := by
  rw [← dpTable_eq_rfmoOpt ω sharedBackwardArcJoinTree_valid isVertexOrder_sharedBag
    (Finset.empty_subset _)]
  simp only [sharedBackwardArcJoinTree, dpTable, dpJoin, bagInternalMatched_shared,
    sharedBag]
  have hne : ¬ ({0, 1} : Finset (Fin 4)) ⊆ ∅ := by decide
  simp [hne]

/-- Boundary witness for `listBackwardArcs` and `rfmoCost`: an incoming arc `1 → 0` from a vertex
`1 ∉ [0]` is not a backward arc of `[0]`, so vertex `0` remains unmatched and contributes `ω 0`
to `rfmoCost`, whereas `(1, 0)` is a backward arc of `[0, 1]`. -/
theorem listBackwardArcs_support_and_rfmoCost_boundary (ω : Fin 2 → ℝ) :
    let G : _root_.Digraph (Fin 2) := ⟨fun u v => u = 1 ∧ v = 0⟩
    ¬ (listBackwardArcs G [0]).Adj 1 0 ∧
    (listBackwardArcs G [0, 1]).Adj 1 0 ∧
    rfmoCost ω {0} ∅ G [0] = ω 0 := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact absurd h.2.1 (by decide)
  · exact ⟨⟨rfl, rfl⟩, by decide, by decide⟩
  · classical
    rw [rfmoCost_eq_sum]
    have hunm : MorseDigraph.IsUnmatched (listBackwardArcs G [0]) 0 := by
      rintro (⟨w, hw⟩ | ⟨u, hu⟩)
      · exact absurd hw.1.1 (by decide)
      · exact absurd (hu.1.1 ▸ hu.2.1) (by decide)
    simp only [Finset.sdiff_empty, Finset.filter_singleton, hunm, ↓reduceIte,
      Finset.sum_singleton]

/-- Boundary witness for `IsSubgraphFMO`: multiple incoming arcs `1 → 0` and `2 → 0` from outside
`W = {0}` do not enter `listBackwardArcs G [0]`, so `[0]` remains a valid feedback Morse order on
`({0}, G)`. -/
theorem isSubgraphFMO_ignores_outside_incoming_arcs :
    let G : _root_.Digraph (Fin 3) := ⟨fun u v => (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0)⟩
    IsSubgraphFMO ({0} : Finset (Fin 3)) G [0] := by
  intro G
  have hbot : listBackwardArcs G [0] = ⊥ := by
    ext u v
    simp only [listBackwardArcs_adj, Digraph.bot_adj, iff_false, not_and]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) hu _ <;> exact absurd hu (by decide)
  exact ⟨⟨by decide, fun x => by simp⟩, hbot ▸ MorseDigraph.IsArcMatching.bot G⟩

/-- Boundary witness for `IsConsistentRFMO`: a boundary mask `U = {0} ⊈ ∅ = X` is rejected even
when every element of `X = ∅` satisfies the membership equivalence vacuously. -/
theorem not_isConsistentRFMO_of_not_subset :
    ¬ IsConsistentRFMO ({0} : Finset (Fin 2)) ⊥ ∅ [] {0} [0] := by
  rintro ⟨_, _, _, hsub, _⟩
  exact Finset.notMem_empty (0 : Fin 2) (hsub (Finset.mem_singleton_self 0))

/-- Boundary witness for `IsConsistentRFMO`: a boundary vertex set `X = {0} ⊈ ∅ = W` is rejected
even when `g = π = []`, `U = ∅`, and `G = ⊥` satisfy all filtering and matching conditions. -/
theorem not_isConsistentRFMO_of_boundary_not_subset :
    ¬ IsConsistentRFMO (∅ : Finset (Fin 2)) ⊥ {0} [] ∅ [] := by
  rintro ⟨_, hXW, _, _, _⟩
  exact Finset.notMem_empty (0 : Fin 2) (hXW (Finset.mem_singleton_self 0))

end CslibFrontierTests.Algorithms.Lean.TreeDecomposition.FeedbackMorse
