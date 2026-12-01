/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.EdgeNice
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Fin.VecNotation

/-! # Edge-nice tree decomposition client tests

Ordinary `module` client tests (no `import all`, no `native_decide`) exercising:

1. Concrete `Cslib.SimpleGraph.EdgeNiceTree (Fin 3)` on `pathGraph 3`: a positive `LocalValid`
   witness, concrete `bag`, `subtreeVerts`, `subtreeEdges`, `width`, and `size`, bundled
   `EdgeNiceTreeDecomposition`, and negative `LocalValid` witnesses (including rejecting duplicate
   edge introduction in either orientation, non-edges, missing bag endpoints, and joins with
   overlapping introduced edges).
2. `Cslib.SimpleGraph.exists_edgeNiceTreeDecomposition` on `pathGraph 3`.
3. `Cslib.SimpleGraph.exists_pinnedEdgeNiceTree` pinning `{0, 2}` at the root bag on `pathGraph 3`.
-/

namespace CslibFrontierTests.EdgeNiceTreeDecomposition

open SimpleGraph Cslib.SimpleGraph

/-! ### 1. Concrete `EdgeNiceTree` positive and negative `LocalValid` witnesses -/

/-- A valid bottom-up `EdgeNiceTree` for `pathGraph 3` (`0 - 1 - 2`) introducing every vertex and
edge once and ending at `∅`. -/
public def validPath3EdgeNiceTree : EdgeNiceTree (Fin 3) :=
  .forget 1 (.forget 2 (.introduceEdge 1 2 (.introduceVertex 2
    (.forget 0 (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf)))))))

/-- Positive `LocalValid` witness on `pathGraph 3`. -/
public theorem validPath3EdgeNiceTree_localValid :
    validPath3EdgeNiceTree.LocalValid (pathGraph 3) := by
  simp only [validPath3EdgeNiceTree, EdgeNiceTree.LocalValid, EdgeNiceTree.bag,
    EdgeNiceTree.subtreeVerts, EdgeNiceTree.subtreeEdges]
  decide

example : validPath3EdgeNiceTree.bag = ∅ := by decide
example : validPath3EdgeNiceTree.subtreeVerts = Finset.univ := by decide
example : validPath3EdgeNiceTree.width = 1 := by decide
example : validPath3EdgeNiceTree.size = 9 := by decide
example : validPath3EdgeNiceTree.subtreeEdges = [s(1, 2), s(0, 1)] := rfl
example : validPath3EdgeNiceTree.subtreeEdges.Nodup :=
  validPath3EdgeNiceTree.subtreeEdges_nodup_of_localValid validPath3EdgeNiceTree_localValid

/-- Bundled `EdgeNiceTreeDecomposition` of `pathGraph 3` built from `validPath3EdgeNiceTree`. -/
public def path3EdgeNice : EdgeNiceTreeDecomposition (pathGraph 3) where
  tree := validPath3EdgeNiceTree
  localValid := validPath3EdgeNiceTree_localValid
  bag_root := by decide
  verts_eq := by decide
  edges_cover := by
    intro e
    refine Sym2.ind (fun u v => ?_) e
    fin_cases u <;> fin_cases v <;> decide

example : path3EdgeNice.width = 1 := by decide
example : path3EdgeNice.size = 9 := by decide

/-- Negative `LocalValid` witness: introducing the same edge `(0, 1)` twice is rejected. -/
public theorem not_localValid_duplicate_edge :
    ¬ (EdgeNiceTree.introduceEdge (0 : Fin 3) 1
        (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf)))).LocalValid
      (pathGraph 3) := by
  simp only [EdgeNiceTree.LocalValid, EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts,
    EdgeNiceTree.subtreeEdges]
  decide

/-- Negative `LocalValid` witness: introducing `(1, 0)` after `(0, 1)` is rejected because
edges are undirected (`Sym2`). -/
public theorem not_localValid_duplicate_edge_reversed :
    ¬ (EdgeNiceTree.introduceEdge (1 : Fin 3) 0
        (.introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf)))).LocalValid
      (pathGraph 3) := by
  simp only [EdgeNiceTree.LocalValid, EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts,
    EdgeNiceTree.subtreeEdges]
  decide

/-- Negative `LocalValid` witness: introducing a non-edge `(0, 2)` of `pathGraph 3` is rejected. -/
public theorem not_localValid_nonedge :
    ¬ (EdgeNiceTree.introduceEdge (0 : Fin 3) 2
        (.introduceVertex 2 (.introduceVertex 0 .leaf))).LocalValid (pathGraph 3) := by
  simp only [EdgeNiceTree.LocalValid, EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts,
    EdgeNiceTree.subtreeEdges]
  decide

/-- Negative `LocalValid` witness: introducing `(0, 1)` after forgetting `0` is rejected. -/
public theorem not_localValid_missing_endpoint :
    ¬ (EdgeNiceTree.introduceEdge (0 : Fin 3) 1
        (.forget 0 (.introduceVertex 1 (.introduceVertex 0 .leaf)))).LocalValid (pathGraph 3) := by
  simp only [EdgeNiceTree.LocalValid, EdgeNiceTree.bag, EdgeNiceTree.subtreeVerts,
    EdgeNiceTree.subtreeEdges]
  decide

/-- Negative `LocalValid` witness: joining subtrees that both introduce `s(0, 1)` is rejected. -/
public theorem not_localValid_join_shared_edge :
    let child : EdgeNiceTree (Fin 3) :=
      .introduceEdge 0 1 (.introduceVertex 1 (.introduceVertex 0 .leaf))
    ¬ (EdgeNiceTree.join child child).LocalValid (pathGraph 3) := by
  intro child h
  exact h.2.2.1 List.mem_cons_self List.mem_cons_self

/-! ### 2. `exists_edgeNiceTreeDecomposition` and `exists_pinnedEdgeNiceTree` on `pathGraph 3` -/

private def path3Rooted : (pathGraph 3).RootedTreeDecomposition 1 where
  parent := ![0, 0]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}]
  exists_mem_bag := by decide
  exists_adj_mem_bag := by decide
  top_unique := by decide

private theorem path3Rooted_width_eq_one : path3Rooted.toTreeDecomposition.width = 1 := by
  rw [RootedTreeDecomposition.width_toTreeDecomposition]
  refine le_antisymm (path3Rooted.width_le_iff.mpr (by decide)) ?_
  have hcard := path3Rooted.card_bag_le 0
  have h0 : (path3Rooted.bag 0).card = 2 := by decide
  omega

/-- `exists_edgeNiceTreeDecomposition` produces a width-`≤ 1`, size-`≤ 34` edge-nice tree
decomposition of `pathGraph 3` introducing every edge exactly once. -/
public theorem exists_edgeNiceTreeDecomposition_path3 :
    ∃ E : EdgeNiceTreeDecomposition (pathGraph 3),
      E.width ≤ 1 ∧ E.size ≤ 34 ∧ E.tree.subtreeEdges.Nodup := by
  obtain ⟨E, hEw, hEs⟩ := exists_edgeNiceTreeDecomposition path3Rooted.toTreeDecomposition
  have hcardV : Fintype.card (Fin 3) = 3 := by decide
  have hcardE : (pathGraph 3).edgeFinset.card = 2 := by decide
  rw [path3Rooted_width_eq_one] at hEw hEs
  rw [hcardV, hcardE] at hEs
  exact ⟨E, hEw, hEs, E.tree.subtreeEdges_nodup_of_localValid E.localValid⟩

/-- `exists_pinnedEdgeNiceTree` produces a valid edge-nice tree for `pathGraph 3` with root bag
`{0, 2}`, width `≤ 3`, and size `≤ 98`, introducing every edge exactly once. -/
public theorem exists_pinnedEdgeNiceTree_path3 :
    ∃ T : EdgeNiceTree (Fin 3),
      T.LocalValid (pathGraph 3) ∧
      T.bag = {0, 2} ∧
      T.subtreeVerts = Finset.univ ∧
      T.subtreeEdges.Nodup ∧
      (∀ e : Sym2 (Fin 3), e ∈ T.subtreeEdges ↔ e ∈ (pathGraph 3).edgeFinset) ∧
      T.width ≤ 3 ∧
      T.size ≤ 98 := by
  obtain ⟨T, hlv, hbag, hverts, hedges, hw, hsz⟩ :=
    exists_pinnedEdgeNiceTree path3Rooted.toTreeDecomposition (0 : Fin 3) 2 (by decide)
  have hcardV : Fintype.card (Fin 3) = 3 := by decide
  have hcardE : (pathGraph 3).edgeFinset.card = 2 := by decide
  rw [path3Rooted_width_eq_one] at hw hsz
  rw [hcardV, hcardE] at hsz
  exact ⟨T, hlv, hbag, hverts, T.subtreeEdges_nodup_of_localValid hlv, hedges, hw, hsz⟩

end CslibFrontierTests.EdgeNiceTreeDecomposition
