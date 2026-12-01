/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.MachineLearning.OnlineLearning.SwapReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked examples and boundary tests for the black-box external-to-swap reduction

Ordinary-module client tests (compiled without `import all`) for `SwapReduction.lean`:

* **Black-box `swapMasterProb` with non-MW copies (`randGreedyProb`)**: verifies
  `isOnlineAlgorithm_swapMasterProb` and causality when instantiated on `randGreedyProb` (a
  non-multiplicative-weights `IsOnlineAlgorithm`), plus Theorem 4.15 via
  `swapMasterProb_swap_regret_le_card_mul` with capped Polynomial Weights (Corollary 4.16).
* **Stationary uniform vector on zero losses**: on zero losses every `mwFactor` copy plays uniform,
  so `swapMasterProb` plays `1 / N` on every action.
* **Exercise 4.6 (`swapMasterMW_swap_regret_le_sqrt`) across all regimes**:
  - small-horizon capped regime `T = 1 < 4 * N * ln N` on `Fin 3` (where `SwapRegret.lean`'s
    uncapped `blumMansour_swap_regret_le_sqrt` does not apply);
  - uncapped regime `T = 16 ≥ 4 * 2 * ln 2` on `Bool`;
  - degenerate boundaries `T = 0` and `N = 1` (`Unit`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SwapReduction

open Finset Matrix Real Cslib.MachineLearning.OnlineLearning.Experts

/-- Black-box causality on a non-MW learner: `swapMasterProb (fun _ => randGreedyProb)` is a
causal `IsOnlineAlgorithm`, so modifying future losses at `s ≥ 2` leaves round `2` invariant. -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ s < 2, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterProb (fun _ => randGreedyProb (ι := Fin 2)) ℓ 2 =
      swapMasterProb (fun _ => randGreedyProb (ι := Fin 2))
        (fun s i => if s < 2 then ℓ s i else 99) 2 :=
  (isOnlineAlgorithm_swapMasterProb (A := fun _ => randGreedyProb (ι := Fin 2))
    (fun _ => isOnlineAlgorithm_randGreedyProb)).congr hℓ fun s hs => by
      funext i
      simp only [hs, ↓reduceIte]

/-- Theorem 4.15 & Corollary 4.16 via the black-box `swapMasterProb_swap_regret_le_card_mul`:
plugging capped Polynomial Weights (`mw_regret_le_sqrt_of_mem_Icc`) directly into `swapMasterProb`
gives swap regret at most `N * (2 * √(T * ln N))`. -/
example (ℓ : ℕ → Fin 3 → ℝ) (hℓ : ∀ s < 5, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    let H : (ℕ → Fin 3 → ℝ) → ℕ → Fin 3 → ℝ :=
      prob (mwFactor (min √(log (Fintype.card (Fin 3)) / (5 : ℕ)) (1 / 2)))
    modRegret Set.univ (swapMasterProb (fun _ => H) ℓ) ℓ 5 ≤
      (Fintype.card (Fin 3) : ℝ) * (2 * √((5 : ℕ) * log (Fintype.card (Fin 3)))) := by
  intro H
  have hH : IsOnlineAlgorithm H :=
    isOnlineAlgorithm_prob (φ := mwFactor (min √(log (Fintype.card (Fin 3)) / (5 : ℕ)) (1 / 2)))
      fun x hx => by
        rw [mwFactor_apply]
        have hnn : 0 ≤ min √(log (Fintype.card (Fin 3)) / (5 : ℕ)) (1 / 2) :=
          le_min (sqrt_nonneg _) (by norm_num)
        have hle : min √(log (Fintype.card (Fin 3)) / (5 : ℕ)) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        nlinarith [hx.1, hx.2]
  exact swapMasterProb_swap_regret_le_card_mul hH
    (fun _ hc k => mw_regret_le_sqrt_of_mem_Icc hc k) hℓ

/-- On zero losses, every Polynomial Weights copy plays uniform, so the stationary vector played by
`swapMasterProb` is uniform (`1 / N`). -/
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : ℕ) (i : ι) :
    swapMasterProb (fun _ => prob (mwFactor (1 / 2))) (fun _ _ => 0) t i =
      1 / Fintype.card ι := by
  have hA : ∀ _j : ι, IsOnlineAlgorithm (prob (mwFactor (1 / 2)) : (ℕ → ι → ℝ) → ℕ → ι → ℝ) :=
    fun _ => isOnlineAlgorithm_prob (φ := mwFactor (1 / 2)) fun x hx => by
      rw [mwFactor_apply]
      linarith [hx.2]
  have h0 : ∀ s < t, ∀ k : ι, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ _ _ => ⟨le_rfl, zero_le_one⟩
  have hvec := congrFun (swapMasterProb_vecMul hA h0) i
  have hsum := (isOnlineAlgorithm_swapMasterProb hA).sum_eq_one h0
  simp only [vecMul_apply_eq_sum, swapMasterMatrix_apply, prob, potential, weight,
    swapMasterLoss_apply, mul_zero, mwFactor_apply, sub_zero, prod_const_one, sum_const,
    card_univ, nsmul_eq_mul, mul_one, ← sum_mul, hsum, one_mul] at hvec
  exact hvec.symm

/-- Exercise 4.6 (`swapMasterMW_swap_regret_le_sqrt`) in the small-horizon capped regime
`T = 1 < 4 * 3 * ln 3` on `Fin 3`, the uncapped regime `T = 16` on `Bool`, and at `T = 0`. -/
example (ℓ₃ : ℕ → Fin 3 → ℝ) (hℓ₃ : ∀ s < 1, ∀ i, ℓ₃ s i ∈ Set.Icc (0 : ℝ) 1)
    (ℓ₂ : ℕ → Bool → ℝ) (hℓ₂ : ∀ s < 16, ∀ i, ℓ₂ s i ∈ Set.Icc (0 : ℝ) 1) :
    (let η := min √((Fintype.card (Fin 3) : ℝ) * log (Fintype.card (Fin 3)) / (1 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₃) ℓ₃ 1 ≤
        2 * √((1 : ℕ) * (Fintype.card (Fin 3) * log (Fintype.card (Fin 3))))) ∧
    (let η := min √((Fintype.card Bool : ℝ) * log (Fintype.card Bool) / (16 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₂) ℓ₂ 16 ≤
        2 * √((16 : ℕ) * (Fintype.card Bool * log (Fintype.card Bool)))) ∧
    (let η := min √((Fintype.card Bool : ℝ) * log (Fintype.card Bool) / (0 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₂) ℓ₂ 0 ≤
        2 * √((0 : ℕ) * (Fintype.card Bool * log (Fintype.card Bool)))) :=
  ⟨swapMasterMW_swap_regret_le_sqrt hℓ₃,
    swapMasterMW_swap_regret_le_sqrt hℓ₂,
    swapMasterMW_swap_regret_le_sqrt (fun s hs => absurd hs (Nat.not_lt_zero s))⟩

/-- Single-action degenerate boundary `N = 1` (`Unit`, `T = 5`) for
`swapMasterMW_swap_regret_le_sqrt`: swap regret is `≤ 0`. -/
example (ℓ : ℕ → Unit → ℝ) (hℓ : ∀ s < 5, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    let η := min √((Fintype.card Unit : ℝ) * log (Fintype.card Unit) / (5 : ℕ)) (1 / 2)
    modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ) ℓ 5 ≤ 0 := by
  have h := swapMasterMW_swap_regret_le_sqrt hℓ
  simpa only [Fintype.card_unit, Nat.cast_one, log_one, mul_zero, sqrt_zero] using h

end CslibFrontierTests.SwapReduction
