/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Reputation.RankingSystems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary and instance tests for `CslibFrontier.GameTheory.Reputation.RankingSystems`

Exercises:
* PageRank fixed-point evaluation, symmetry, nontriviality, non-sybilproofness, and explicit
  3-vertex edge-dropping manipulation (§27.5–27.5.1),
* the substochastic single-entry step, applied to adding an edge of weight `1 / 2` to the empty
  two-vertex graph, and its vacuity on rows that already sum to `1`,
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

/-- Max-Flow monotonicity and the single-entry step for substochastic PageRank. -/
theorem test_monotonicity_witnesses :
    SeededRepFn.IsMonotonic maxFlowRep ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G G' : TrustGraph V)
      (_ : G.IsSubstochastic) (_ : G'.IsSubstochastic) (u v : V),
      G.weight u v ≤ G'.weight u v →
      (∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) →
      ∀ w : V,
        (substochPageRank (1 / 2) G w < substochPageRank (1 / 2) G v →
          substochPageRank (1 / 2) G' w < substochPageRank (1 / 2) G' v) ∧
        (substochPageRank (1 / 2) G w ≤ substochPageRank (1 / 2) G v →
          substochPageRank (1 / 2) G' w ≤ substochPageRank (1 / 2) G' v) :=
  ⟨isMonotonic_maxFlowRep, fun _ _ hG hG' _ _ hle hother w =>
    substochPageRank_rank_le_of_single_entry_le (by norm_num) (by norm_num) hG hG' hle hother w⟩

/-- Two-vertex trust graph whose only edge is `0 → 1`, of weight `1 / 2`. -/
private noncomputable def halfEdge : TrustGraph (Fin 2) where
  weight i j := if i = 0 ∧ j = 1 then 1 / 2 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_diag i := by fin_cases i <;> simp

/-- A client of the single-entry step with a strict entry increase on an unsaturated row: adding the
edge `0 → 1` of weight `1 / 2` to the empty two-vertex graph, where `0` and `1` tie, leaves `0`
weakly below `1`. -/
example {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 ∧
      substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
        substochPageRank ε (TrustGraph.empty (Fin 2)) 1 ∧
      substochPageRank ε halfEdge 0 ≤ substochPageRank ε halfEdge 1 := by
  have hG : (TrustGraph.empty (Fin 2)).IsSubstochastic := fun u => by simp [TrustGraph.empty]
  have hG' : halfEdge.IsSubstochastic := fun u => by
    fin_cases u <;> norm_num [halfEdge, Fin.sum_univ_two]
  have hlt : (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 := by
    norm_num [TrustGraph.empty, halfEdge]
  have htie : substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
      substochPageRank ε (TrustGraph.empty (Fin 2)) 1 := by
    rw [substochPageRank_fixedPoint hε₀ hε₁ hG, substochPageRank_fixedPoint hε₀ hε₁ hG 1]
    simp [TrustGraph.empty]
  have hother : ∀ x y, (x, y) ≠ (0, 1) →
      halfEdge.weight x y = (TrustGraph.empty (Fin 2)).weight x y := by
    intro x y hxy
    simp_all [halfEdge, TrustGraph.empty]
  exact ⟨hlt, htie,
    (substochPageRank_rank_le_of_single_entry_le hε₀ hε₁ hG hG' hlt.le hother 0).2 htie.le⟩

/-- Boundary of the single-entry step: if row `u` of `G` already sums to `1`, no substochastic
`G'` has a strictly larger entry `(u, v)` and agrees with `G` elsewhere. In particular the step does
not cover changes between row-stochastic PageRank matrices. -/
example {V : Type} [Fintype V] [DecidableEq V] {G G' : TrustGraph V} {u v : V}
    (hrow : ∑ w, G.weight u w = 1) (hG' : G'.IsSubstochastic)
    (hother : ∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) :
    G'.weight u v ≤ G.weight u v := by
  have h := hG' u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h hrow
  have : ∑ x ∈ Finset.univ.erase v, G'.weight u x = ∑ x ∈ Finset.univ.erase v, G.weight u x :=
    Finset.sum_congr rfl fun x hx => hother u x fun e =>
      (Finset.mem_erase.1 hx).1 (Prod.mk.inj e).2
  linarith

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
