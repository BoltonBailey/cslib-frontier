/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Reputation.RankingSystems
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary and instance tests for `CslibFrontier.GameTheory.Reputation.RankingSystems`

Exercises:
* PageRank fixed-point evaluation, symmetry, nontriviality, monotonicity, non-sybilproofness, and
  explicit 3-vertex edge-dropping manipulation (§27.5–27.5.1),
* Max-Flow monotonicity (§27.5),
* Exercise 27.8 fixed-incoming-edges separation (`Theorem 27.5` unchanged vs. `inBidirectedClique 3`
  beating `Theorem 27.7` at `K = 1`), and
* Exercise 27.9 exact uniform (`p = 1/2`) Sybil manipulation probabilities (`0 < 1/16 < 25/64`).
-/

public section

namespace CslibFrontierTests.GameTheory.RankingSystems

open Cslib.GameTheory.Reputation

/-- PageRank at `ε = 1/2` satisfies symmetry, nontriviality, fails `1`-rank-sybilproofness and
rank-strategyproofness, and admits an explicit 3-vertex dropping-edge rank reversal. -/
theorem test_pageRank_properties :
    GlobalRepFn.IsSymmetric (pageRankRep (1 / 2)) ∧
    GlobalRepFn.IsNontrivial (pageRankRep (1 / 2)) ∧
    ¬ GlobalRepFn.IsKRankSybilproof 1 (pageRankRep (1 / 2)) ∧
    ¬ GlobalRepFn.IsRankSybilproof (pageRankRep (1 / 2)) ∧
    ¬ GlobalRepFn.IsRankStrategyproof (pageRankRep (1 / 2)) :=
  ⟨isSymmetric_pageRankRep (1 / 2),
   isNontrivial_pageRankRep (by norm_num) (by norm_num),
   not_isKRankSybilproof_pageRankRep le_rfl (by norm_num) (by norm_num),
   not_isRankSybilproof_pageRankRep (by norm_num) (by norm_num),
   not_isRankStrategyproof_pageRankRep (by norm_num) (by norm_num)⟩

/-- Concrete monotonicity witnesses for Max-Flow and substochastic PageRank. -/
theorem test_monotonicity_witnesses :
    SeededRepFn.IsMonotonic maxFlowRep ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G G' : TrustGraph V)
      (_ : G.IsSubstochastic) (_ : G'.IsSubstochastic) (u v : V), u ≠ v →
      G.weight u v ≤ G'.weight u v →
      (∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) →
      ∀ w : V,
        (substochPageRank (1 / 2) G w < substochPageRank (1 / 2) G v →
          substochPageRank (1 / 2) G' w < substochPageRank (1 / 2) G' v) ∧
        (substochPageRank (1 / 2) G w ≤ substochPageRank (1 / 2) G v →
          substochPageRank (1 / 2) G' w ≤ substochPageRank (1 / 2) G' v) :=
  ⟨isMonotonic_maxFlowRep, fun _ _ hG hG' _ _ huv hle hother w =>
    isMonotonic_substochPageRank (by norm_num) (by norm_num) hG hG' huv hle hother w⟩

/-- Exercise 27.8 witness (`K = 1`): bidirected triangle membership `inBidirectedClique 3` is
symmetric, nontrivial, `1`-rank-sybilproof and `1`-value-sybilproof under fixed incoming edges, yet
fails unrestricted `1`-rank-sybilproofness (Theorem 27.7) and unbounded fixed-incoming
rank-sybilproofness (Theorem 27.5). -/
theorem test_ex27_8_triangle_separation :
    GlobalRepFn.IsSymmetric (inBidirectedClique 3) ∧
    GlobalRepFn.IsNontrivial (inBidirectedClique 3) ∧
    GlobalRepFn.IsFixedIncomingKRankSybilproof 1 (inBidirectedClique 3) ∧
    GlobalRepFn.IsFixedIncomingKValueSybilproof 1 (inBidirectedClique 3) ∧
    ¬ GlobalRepFn.IsKRankSybilproof 1 (inBidirectedClique 3) ∧
    ¬ GlobalRepFn.IsFixedIncomingRankSybilproof (inBidirectedClique 3) := by
  have hSym : GlobalRepFn.IsSymmetric (inBidirectedClique 3) := isSymmetric_inBidirectedClique 3
  have hNon : GlobalRepFn.IsNontrivial (inBidirectedClique 3) :=
    isNontrivial_inBidirectedClique (m := 3) (by omega)
  exact ⟨hSym, hNon,
    isFixedIncomingKRankSybilproof_inBidirectedClique 1,
    isFixedIncomingKValueSybilproof_inBidirectedClique 1,
    GlobalRepFn.not_isKRankSybilproof_of_isSymmetric le_rfl hSym hNon,
    GlobalRepFn.not_isFixedIncomingRankSybilproof_of_isSymmetric hSym hNon⟩

/-- Exercise 27.9 uniform (`p = 1 / 2`) exact probabilities on `Fin 3`:
Pathrank `= 0`, Max-Flow `= 1 / 16`, and PageRank (`ε = 1 / 2`) `= 25 / 64`. -/
theorem test_ex27_9_uniform_probabilities :
    (∑ c : Fin3EdgeConfig, erProbFin3 (1 / 2) c = 1) ∧
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded (fun G => pathrankRep G) (erGraphFin3 c) 0 1 2
        then erProbFin3 (1 / 2) c else 0)) = 0 ∧
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipSeeded maxFlowRep (erGraphFin3 c) 0 1 2
        then erProbFin3 (1 / 2) c else 0)) = 1 / 16 ∧
    (∑ c : Fin3EdgeConfig,
      (open scoped Classical in
        if CanSybilFlipGlobal (pageRankRep (1 / 2)) (erGraphFin3 c) 1 2
        then erProbFin3 (1 / 2) c else 0)) = 25 / 64 := by
  refine ⟨sum_erProbFin3_eq_one (1 / 2), erManipProb_pathrank_fin3 (1 / 2), ?_, ?_⟩
  · rw [erManipProb_maxFlow_fin3]; norm_num
  · rw [erManipProb_pageRank_fin3]; norm_num

end CslibFrontierTests.GameTheory.RankingSystems
