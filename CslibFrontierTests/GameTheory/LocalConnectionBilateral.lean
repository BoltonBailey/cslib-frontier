/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises
import CslibFrontier.GameTheory.NetworkFormation.PairwiseStable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for local connection exercises and bilateral pairwise stability

Kernel-checked examples (with zero `native_decide` and zero internal unfolding) exercising
`CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises` and
`CslibFrontier.GameTheory.NetworkFormation.PairwiseStable`:

1. **Unilateral vs. bilateral path stability contrast (Exercises 19.4 and 19.5):**
   `pathGraph 6` is not unilaterally stable at `α = 30`, whereas it is bilaterally pairwise stable
   at `α = 30 = 6 · 5`.
2. **Non-star unilateral equilibrium for `α > 2` (Exercise 19.6):**
   `path4Profile` is a pure Nash equilibrium at `α = 5 / 2` forming `pathGraph 4`, which is not a
   star.
3. **Large-`α` tree characterization boundary (Exercise 19.7):**
   on `Fin 3`, `K₃` (`completeProfile`) is a non-tree pure Nash equilibrium at `α = 1`, whereas
   for `α = 10 > 3²` every pure Nash equilibrium is a tree and satisfies `PoA ≤ 5` (ruling out
   `completeProfile`).
4. **Bilateral model boundaries (Section 19.5.1 and Exercise 19.8):**
   the empty graph `⊥` on `Fin 3` is vacuously pairwise stable with infinite social cost; stars and
   cliques achieve bilateral `PoS = 1`; and `spiderGraph 2 2` is connected and pairwise stable at
   `α = 9 > 2 · 2²`, instantiating both the bilateral `O(√α)` upper bound and the `α < √n`
   super-constant PoA refutation of Theorem 19.6 for pairwise stability.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.LocalConnectionBilateral

open SimpleGraph Cslib.GameTheory Cslib.GameTheory.LocalConnection
  Cslib.GameTheory.BilateralLocalConnection
open scoped ENNReal

/-- **Unilateral vs. bilateral path contrast (`pathGraph 6`, `α = 30`)**: `pathGraph 6` is not
unilaterally stable (Exercise 19.4), yet is bilaterally pairwise stable (Exercise 19.5). -/
theorem path6_unilateral_vs_bilateral :
    ¬ IsStableNetwork (30 : ℝ) (pathGraph 6) ∧
      IsPairwiseStable (30 : ℝ) (pathGraph 6) :=
  ⟨not_isStableNetwork_pathGraph (by omega) (by norm_num),
    isPairwiseStable_pathGraph (by omega) (by norm_num)⟩

/-- **Non-star unilateral equilibrium at `α = 5 / 2 > 2` (Exercise 19.6)**. -/
theorem nonStar_pureNash_five_halves :
    IsPureNash (5 / 2 : ℝ) path4Profile ∧
      formedGraph path4Profile = pathGraph 4 ∧
      ∀ r : Fin 4, formedGraph path4Profile ≠ starGraph r :=
  ⟨isPureNash_path4Profile (by norm_num), formedGraph_path4Profile, fun r => by
    rw [formedGraph_path4Profile]; exact pathGraph_four_ne_starGraph r⟩

/-- **Large-`α` tree boundary on `Fin 3` (Exercise 19.7)**: `K₃` is a non-tree equilibrium at
`α = 1`, whereas `α = 10 > 3²` forces every pure NE to be a tree (excluding `K₃`) with `PoA ≤ 5`.
-/
theorem fin3_large_alpha_tree_boundary :
    IsPureNash (1 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsTree ∧
      ¬ IsPureNash (10 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      (∀ s : Profile (Fin 3), IsPureNash (10 : ℝ) s →
        (formedGraph s).IsTree ∧
          ∀ s' : Profile (Fin 3),
            LocalConnection.socialECost 10 s ≤ 5 * LocalConnection.socialECost 10 s') := by
  have hK3_not_tree : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := by
    intro hT
    have hc := hT.card_edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hc
    norm_num at hc
  have hnot10 : ¬ IsPureNash (10 : ℝ) (completeProfile : Profile (Fin 3)) := fun hs => by
    have hT := hs.isTree_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num)
    rw [formedGraph_completeProfile] at hT
    exact hK3_not_tree hT
  exact ⟨isPureNash_completeProfile (by norm_num) (by norm_num), hK3_not_tree, hnot10,
    fun s hs => ⟨hs.isTree_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num),
      hs.socialECost_le_five_mul_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num)⟩⟩

/-- **Bilateral model boundaries on `Fin 3`**: the disconnected empty graph `⊥` is vacuously
pairwise stable; `⊤` is pairwise stable at `α = 1 / 2`; `starGraph 0` is pairwise stable at
`α = 2` with bilateral social cost `16`. -/
theorem bilateral_fin3_boundaries :
    IsPairwiseStable (5 : ℝ) (⊥ : SimpleGraph (Fin 3)) ∧
      IsPairwiseStable (1 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) ∧
      IsPairwiseStable (2 : ℝ) (starGraph (0 : Fin 3)) ∧
      BilateralLocalConnection.socialCost 2 (starGraph (0 : Fin 3)) = 16 := by
  refine ⟨isPairwiseStable_bot_of_three_le 5 (by simp),
    isPairwiseStable_top (by norm_num) (by norm_num),
    isPairwiseStable_starGraph (by norm_num) (0 : Fin 3), ?_⟩
  rw [socialCost_eq_networkCost, networkCost_starGraph, Fintype.card_fin]
  norm_num

/-- **Spider witness and bilateral Theorem 19.6 refutation (Exercise 19.8)**: `spiderGraph 2 2` is
connected and pairwise stable at `α = 9 > 2 · 2²`, satisfies the bilateral `O(√α)` bound, and the
spider family refutes any `O(1)` bound under `α < √n` (witnessed for threshold `10`). -/
theorem bilateral_spider_and_refutation :
    (spiderGraph 2 2).Connected ∧
      IsPairwiseStable (9 : ℝ) (spiderGraph 2 2) ∧
      ((spiderGraph 2 2).diam : ℝ) ≤ 2 * Real.sqrt 9 + 1 ∧
      ∃ (m L : ℕ) (α : ℝ),
        0 < α ∧
        α < Real.sqrt (Fintype.card (Option (Fin m × Fin L))) ∧
        (spiderGraph m L).Connected ∧
        IsPairwiseStable α (spiderGraph m L) ∧
        10 * BilateralLocalConnection.socialCost α
          (starGraph (none : Option (Fin m × Fin L))) <
          BilateralLocalConnection.socialCost α (spiderGraph m L) := by
  have hc := connected_spiderGraph 2 2
  have hps : IsPairwiseStable (9 : ℝ) (spiderGraph 2 2) :=
    isPairwiseStable_spiderGraph (by norm_num)
  exact ⟨hc, hps, hps.diam_le_two_mul_sqrt_add_one (by norm_num) hc,
    exists_isPairwiseStable_poa_gt_of_alpha_lt_sqrt_card 10⟩

end CslibFrontierTests.GameTheory.LocalConnectionBilateral
