/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.BranchAndBound.Basic

/-!
# Collected results: General branch-and-bound certificate tree size and hardness bounds
-/

register_result "branch-and-bound-rank-le-hardness" where
  title := "Branch-and-bound rank lower bounds branch-and-bound hardness"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemma 1",
      locator := "§2, Lemma 1, p. 7 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.BBrank_le_BBhardness
  ]
  scope := "Generalizes Dey–Dubey–Molinaro Lemma 1 from polytopes to arbitrary bounded sets \
    P ⊆ ℝⁿ in the abstract integral split-disjunction certificate-tree model (BBTree.size counts \
    all tree nodes; BBTree.Solves matches Definition 1's three-clause pruning condition on \
    bounded sets). For every bounded P, exhibits a linear objective c with BBrank P ≤ \
    BBminSize P c ≤ BBhardness P. Covers the §2 framework lemma; the paper's downstream \
    exponential lower-bound constructions (§§4.1–7) are not formalized here."

register_result "branch-and-bound-affine-reduction" where
  title := "Monotonicity and integral affine hardness transfer for general branch-and-bound trees"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemmas 4–6 and Corollaries 2–4",
      locator := "§3, Lemma 4 and Corollary 2, p. 8; Lemma 5, pp. 8–9; Corollaries 3–4, p. 9; \
        Lemma 6, pp. 9–10 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.BBTree.eval_mono,
    Cslib.Algorithms.BranchAndBound.BBdepth_mono,
    Cslib.Algorithms.BranchAndBound.affine_simulation,
    Cslib.Algorithms.BranchAndBound.BBhardness_affine_le,
    Cslib.Algorithms.BranchAndBound.BBdepth_affine_le,
    Cslib.Algorithms.BranchAndBound.BBrank_affine_le
  ]
  scope := "Generalizes §3 of Dey–Dubey–Molinaro from polytopes to arbitrary sets (for \
    BBTree.eval_mono and affine_simulation) and bounded sets (for BBdepth_mono, \
    BBhardness_affine_le, BBdepth_affine_le, and BBrank_affine_le) under integral affine maps \
    f(x) = C x + d. BBdepth_affine_le takes x ∈ P and f.eval x ∉ integerHull (f.eval '' P), \
    dropping the implied x ∉ integerHull P hypothesis. Covers the §3 reduction framework; \
    concrete Flipping, Embedding, Duplication reductions and exponential lower-bound instances \
    (§§4.1–7) are not formalized here."

register_result "branch-and-bound-generalized-dadush-tiwari" where
  title := "Helly-based leaf and tree-size lower bound for branch-and-bound infeasibility proofs \
    (Generalized Dadush–Tiwari Lemma)"
  topic := "algorithms"
  sources := [
    { paper := DeyDubeyMolinaro2023,
      theorem := "Lemma 7 (Generalized Dadush–Tiwari Lemma)",
      locator := "§4, Lemma 7, p. 11 (arXiv:2103.09807v2)" }
  ]
  theorems := [
    Cslib.Algorithms.BranchAndBound.helly_infeas_leaf_lower_bound
  ]
  scope := "Generalizes Lemma 7 of Dey–Dubey–Molinaro (itself generalizing the Helly-based \
    branching lower bound of Dadush and Tiwari, CCC 2020) from polytopes to finite intersections \
    ⋂₀ C_P of arbitrary convex sets in ℝⁿ. Proves 0 < n, D.card ≤ n * t.numLeaves, and \
    2 * D.card / n - 1 ≤ t.size for every integral split-disjunction certificate tree t \
    certifying integer-infeasibility of ⋂₀ C_P when dropping any constraint in a critical \
    subfamily D ⊆ C_P restores integer feasibility. Covers the §4 framework lemma; the packing, \
    set-cover, cross-polytope, smoothed cross-polytope, and TSP lower bounds (§§4.1–7) are not \
    formalized here."
