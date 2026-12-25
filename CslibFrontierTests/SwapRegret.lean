/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.OnlineLearning.SwapReduction
import CslibFrontier.MachineLearning.OnlineLearning.SwapRegret

/-!
# Tests for swap regret and the black-box external-to-swap reduction

Concrete separations and boundary checks:
- Zero external regret with positive swap regret (`3`)
- Unique stationary vector of a 2-state Markov chain (`1/3, 2/3`)
- Zero-loss uniform behavior for `blumMansourProb` and `swapMasterProb`
- Non-MW causality (`randGreedyProb`) and degenerate `T = 0`, `T = 1` capped, and `N = 1` regimes
-/

namespace CslibFrontierTests.SwapRegret

open Finset Matrix Real Cslib.MachineLearning.OnlineLearning.Experts

private noncomputable def sepLoss (t : ℕ) : Fin 3 → ℝ :=
  if t = 0 then ![1, 0, 2] else if t = 1 then ![2, 1, 0] else ![0, 2, 1]

private noncomputable def sepPlay (t : ℕ) : Fin 3 → ℝ :=
  if t = 0 then ![1, 0, 0] else if t = 1 then ![0, 1, 0] else ![0, 0, 1]

-- Zero external regret across all actions `k : Fin 3`, yet swap regret `3` under cyclic swap.
example (k : Fin 3) :
    (∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t i ≤ ∑ t ∈ range 3, sepLoss t k) ∧
    (∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t i =
      ∑ t ∈ range 3, ∑ i, sepPlay t i * sepLoss t (![1, 2, 0] i) + 3) := by
  refine ⟨by fin_cases k <;> norm_num [sepPlay, sepLoss, sum_range_succ, Fin.sum_univ_three],
    by norm_num [sepPlay, sepLoss, sum_range_succ, Fin.sum_univ_three]⟩

-- Unique stationary distribution `(1/3, 2/3)` of `chain`.
private noncomputable def chain : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 4, 3 / 4]

example : stationaryVec chain 0 = 1 / 3 := by
  have hM : chain ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    exact ⟨fun i j => by fin_cases i <;> fin_cases j <;> norm_num [chain],
      fun i => by fin_cases i <;> norm_num [chain, Fin.sum_univ_two]⟩
  have h1 := sum_stationaryVec hM
  have h2 := congrFun (stationaryVec_vecMul hM) 0
  generalize stationaryVec chain = p at h1 h2 ⊢
  simp only [Fin.sum_univ_two] at h1
  simp [vecMul_apply_eq_sum, Fin.sum_univ_two, chain] at h2
  linarith

-- Against zero losses, both `blumMansourProb` and `swapMasterProb` play uniform `1 / N`.
example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (η : ℝ) (t : ℕ) (i : ι) :
    blumMansourProb η (fun _ _ => 0) t i = 1 / Fintype.card ι := by
  have h := congrFun (blumMansourProb_vecMul η (fun _ (_ : ι) => 0) t) i
  have h1 := sum_blumMansourProb η (fun _ (_ : ι) => (0 : ℝ)) t
  simp only [vecMul_apply_eq_sum, blumMansourMatrix_eq_prob, prob, potential, weight,
    blumMansourLoss_apply, mul_zero, hedgeFactor_apply, neg_zero, exp_zero, prod_const_one,
    sum_const, card_univ, nsmul_eq_mul, mul_one, ← sum_mul, h1, one_mul] at h
  exact h.symm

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

-- Causality on non-MW learner `randGreedyProb`.
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ s < 2, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    swapMasterProb (fun _ => randGreedyProb (ι := Fin 2)) ℓ 2 =
      swapMasterProb (fun _ => randGreedyProb (ι := Fin 2))
        (fun s i => if s < 2 then ℓ s i else 99) 2 :=
  (isOnlineAlgorithm_swapMasterProb (A := fun _ => randGreedyProb (ι := Fin 2))
    (fun _ => isOnlineAlgorithm_randGreedyProb)).congr hℓ fun s hs => by
      funext i
      simp only [hs, ↓reduceIte]

-- Capped `T = 1`, degenerate `T = 0`, and single-action `N = 1` boundaries.
example (ℓ₃ : ℕ → Fin 3 → ℝ) (hℓ₃ : ∀ s < 1, ∀ i, ℓ₃ s i ∈ Set.Icc (0 : ℝ) 1)
    (ℓ₁ : ℕ → Unit → ℝ) (hℓ₁ : ∀ s < 5, ∀ i, ℓ₁ s i ∈ Set.Icc (0 : ℝ) 1) :
    (let η := min √((Fintype.card (Fin 3) : ℝ) * log (Fintype.card (Fin 3)) / (1 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₃) ℓ₃ 1 ≤
        2 * √((1 : ℕ) * (Fintype.card (Fin 3) * log (Fintype.card (Fin 3))))) ∧
    (let η := min √((Fintype.card (Fin 3) : ℝ) * log (Fintype.card (Fin 3)) / (0 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₃) ℓ₃ 0 ≤ 0) ∧
    (let η := min √((Fintype.card Unit : ℝ) * log (Fintype.card Unit) / (5 : ℕ)) (1 / 2);
      modRegret Set.univ (swapMasterProb (fun _ => prob (mwFactor η)) ℓ₁) ℓ₁ 5 ≤ 0) := by
  refine ⟨swapMasterMW_swap_regret_le_sqrt hℓ₃, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_mul, sqrt_zero, mul_zero] using
      swapMasterMW_swap_regret_le_sqrt (ℓ := ℓ₃) (T := 0)
        (fun s hs => absurd hs (Nat.not_lt_zero s))
  · simpa only [Fintype.card_unit, Nat.cast_one, log_one, mul_zero, sqrt_zero] using
      swapMasterMW_swap_regret_le_sqrt hℓ₁

-- Causality of the Hedge-based `blumMansourProb` via `isOnlineAlgorithm_blumMansourProb`.
example (η : ℝ) (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ s < 2, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    blumMansourProb η ℓ 2 = blumMansourProb η (fun s i => if s < 2 then ℓ s i else 99) 2 :=
  (isOnlineAlgorithm_blumMansourProb (ι := Fin 2) η).congr hℓ fun s hs => by
    funext i
    simp only [hs, ↓reduceIte]

-- Uniform black-box reduction witness via `swapMasterProb_swap_regret_le_card_mul`:
-- plugging a constant uniform learner (with external regret at most `T` on `[0, 1]` losses)
-- into `swapMasterProb` yields swap regret at most `2 * T` on `Fin 2`.
example {T : ℕ} {ℓ : ℕ → Fin 2 → ℝ} (hℓ : ∀ s < T, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    let U : (ℕ → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ := fun _ _ _ => (1 / 2 : ℝ)
    modRegret Set.univ (swapMasterProb (fun _ => U) ℓ) ℓ T ≤ 2 * (T : ℝ) := by
  intro U
  have hU : IsOnlineAlgorithm U :=
    { nonneg := fun _ _ => by norm_num [U]
      sum_eq_one := fun _ => by norm_num [U, Fin.sum_univ_two]
      congr := fun _ _ => rfl }
  have hR : ∀ c : ℕ → Fin 2 → ℝ, (∀ s < T, ∀ i, c s i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ k : Fin 2, ∑ t ∈ range T, ∑ i, U c t i * c t i ≤ ∑ t ∈ range T, c t k + (T : ℝ) := by
    intro c hc k
    have h1 : ∑ t ∈ range T, ∑ i, U c t i * c t i ≤ (T : ℝ) :=
      (sum_le_card_nsmul _ _ 1 fun t ht => by
        have ht' := mem_range.mp ht
        simp only [U, Fin.sum_univ_two]
        linarith [(hc t ht' 0).2, (hc t ht' 1).2]).trans_eq (by simp)
    have h2 : 0 ≤ ∑ t ∈ range T, c t k :=
      sum_nonneg fun t ht => (hc t (mem_range.mp ht) k).1
    linarith
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    swapMasterProb_swap_regret_le_card_mul hU hR hℓ

-- Negative witness showing the algebraic helper `swap_regret_le_sum_regret` alone accepts
-- non-probability vectors (`p t i = -1`, `∑ i, p t i = -2`) as stationary inputs.
example :
    let p : ℕ → Fin 2 → ℝ := fun _ _ => -1
    let q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    (∀ t < 1, p t ᵥ* q t = p t) ∧ p 0 0 < 0 ∧ ∑ i : Fin 2, p 0 i ≠ 1 := by
  refine ⟨fun _ _ => by simp, by norm_num, by norm_num [Fin.sum_univ_two]⟩

end CslibFrontierTests.SwapRegret
