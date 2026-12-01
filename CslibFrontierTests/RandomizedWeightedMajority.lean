/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.MachineLearning.OnlineLearning.DoublingTrick
import CslibFrontier.MachineLearning.OnlineLearning.InternalRegret
import CslibFrontier.MachineLearning.OnlineLearning.RandomizedWeightedMajority
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked examples and boundary tests for generalized RWM, payoff PW, and the doubling trick

Ordinary-module client tests (compiled without `import all`) for:

* **Exercise 4.3 (`RandomizedWeightedMajority.lean`)**:
  - `rwmFactor` coincides with `mwFactor` on `{0, 1}`, strictly lies below `mwFactor` on `(0, 1)`,
    and equals `hedgeFactor (-log (1 - η))`;
  - `rwm_regret_le` and `rwm_regret_le_sqrt_of_mem_Icc` in both capped (`T = 1`) and uncapped
    (`T = 4`) regimes plus boundaries `T = 0` and `N = 1`;
  - `rwm_regret_le_sq_learner` and Exercise 4.8 dominated-action decay for `[0, 1]`-RWM via
    `rwmFactor_eq_hedgeFactor` + `sum_prob_hedgeFactor_le_of_dominated`;
  - boundary refutation `exists_rwm_gt_add_mul_sq_add_log` at `c = 1 / 2` showing generalized RWM
    violates Theorem 4.6's expert-side `η Q_k^T` display on `[0, 1]` losses.
* **Exercise 4.4 and §4.3.2 note (`MultiplicativeWeights.lean`)**:
  - `mw_gain_regret_le_sq` and `mw_gain_regret_le_sqrt_add_log` on signed `[-1, 1]` payoffs across
    the `Q = 0`, `Q ≤ 4 ln N`, `Q > 4 ln N`, and `N = 1` regimes;
  - `mw_regret_le_sqrt_loss_add_log` (`L_min`-tuned bound) plus a `Fin 2`, `L_min = 0` witness
    showing the additive `2 ln N` term cannot be omitted (correcting p. 85's parenthetical remark).
* **Doubling trick (`DoublingTrick.lean`)**:
  - `doublingPlay_epoch` at epoch boundaries `t = 0, 1, 2, 3`;
  - `isOnlineAlgorithm_doublingMW` composed with Theorem 4.1 (`exists_dynamic_regret_ge`);
  - `doublingMW_regret_le_sqrt` at non-power-of-two horizon `T = 5` and `T = 0`;
  - generic `doublingPlay_regret_le_sqrt` instantiated with `rwmFactor`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.RandomizedWeightedMajority

open Finset Real Cslib.MachineLearning.OnlineLearning.Experts

/-! ### Exercise 4.3: Generalized RWM on `[0, 1]` losses -/

/-- `rwmFactor` agrees with `mwFactor` on `{0, 1}` and is strictly smaller on `(0, 1)`. -/
example :
    rwmFactor (1 / 2) 0 = mwFactor (1 / 2) 0 ∧
      rwmFactor (1 / 2) 1 = mwFactor (1 / 2) 1 ∧
      rwmFactor (1 / 2) (1 / 2) < mwFactor (1 / 2) (1 / 2) := by
  refine ⟨rwmFactor_eq_mwFactor_of_binary (Or.inl rfl),
    rwmFactor_eq_mwFactor_of_binary (Or.inr rfl), ?_⟩
  rw [rwmFactor_apply, mwFactor_apply]
  have hsqrt : (1 - (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = √(1 / 2 : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sqrt_eq_rpow]
  rw [hsqrt]
  have hlt : √(1 / 2 : ℝ) < 3 / 4 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- `rwm_regret_le_sqrt_of_mem_Icc` in capped (`T = 1`), uncapped (`T = 4`), `T = 0`, and `N = 1`
regimes. -/
example (ℓ : ℕ → Bool → ℝ) (hℓ : ∀ s < 4, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) (i : Bool) :
    (∑ t ∈ range 1, ∑ j,
        prob (rwmFactor (min √(log (Fintype.card Bool) / (1 : ℕ)) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 1, ℓ t i + 2 * √((1 : ℕ) * log (Fintype.card Bool))) ∧
    (∑ t ∈ range 4, ∑ j,
        prob (rwmFactor (min √(log (Fintype.card Bool) / (4 : ℕ)) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 4, ℓ t i + 2 * √((4 : ℕ) * log (Fintype.card Bool))) ∧
    (∑ t ∈ range 0, ∑ j,
        prob (rwmFactor (min √(log (Fintype.card Bool) / (0 : ℕ)) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 0, ℓ t i + 2 * √((0 : ℕ) * log (Fintype.card Bool))) :=
  ⟨rwm_regret_le_sqrt_of_mem_Icc (fun s hs => hℓ s (by omega)) i,
    rwm_regret_le_sqrt_of_mem_Icc hℓ i,
    rwm_regret_le_sqrt_of_mem_Icc (fun s hs => absurd hs (Nat.not_lt_zero s)) i⟩

/-- Single-expert boundary `N = 1` (`Unit`) for `rwm_regret_le_sqrt_of_mem_Icc`. -/
example (ℓ : ℕ → Unit → ℝ) (hℓ : ∀ s < 5, ∀ i, ℓ s i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ t ∈ range 5, ∑ j : Unit,
        prob (rwmFactor (min √(log (Fintype.card Unit) / (5 : ℕ)) (1 / 2))) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 5, ℓ t () + 2 * √((5 : ℕ) * log (Fintype.card Unit)) :=
  rwm_regret_le_sqrt_of_mem_Icc hℓ ()

/-- `rwmFactor_eq_hedgeFactor` specializes Exercise 4.8's `sum_prob_hedgeFactor_le_of_dominated`
to `[0, 1]`-RWM against a mixed-dominated action on `Fin 3`. -/
example (T : ℕ) :
    let ℓ : ℕ → Fin 3 → ℝ := fun t =>
      if t % 2 = 0 then ![0, 1, 3 / 4] else ![1, 0, 3 / 4]
    ∑ t ∈ range T, prob (rwmFactor (1 / 2)) ℓ t 2 ≤
      1 / (1 - exp (-(-log (1 - 1 / 2) * (1 / 4 : ℝ)))) := by
  intro ℓ
  have hfun : rwmFactor (1 / 2) = hedgeFactor (-log (1 - 1 / 2)) :=
    funext fun x => rwmFactor_eq_hedgeFactor (by norm_num) x
  rw [hfun]
  have hrate : 0 < -log (1 - (1 / 2 : ℝ)) := neg_pos.mpr (log_neg (by norm_num) (by norm_num))
  exact sum_prob_hedgeFactor_le_of_dominated hrate (by norm_num)
    (y := ![1 / 2, 1 / 2, 0])
    (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])
    (fun s _ => by
      dsimp only [ℓ]
      by_cases he : s % 2 = 0 <;> norm_num [he, Fin.sum_univ_three])

/-- Boundary refutation for Exercise 4.3 at `c = 1 / 2`: generalized RWM violates Theorem 4.6's
expert-side `L_0^T + (1 / 2) Q_0^T + ln 2 / (1 / 2)` display on `[0, 1]` losses. -/
example :
    ∃ (T : ℕ) (ℓ : ℕ → Fin 2 → ℝ),
      (∀ t < T, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ t ∈ range T, ℓ t 0 + (1 / 2) * ∑ t ∈ range T, ℓ t 0 ^ 2 +
          log (Fintype.card (Fin 2)) / (1 / 2) <
        ∑ t ∈ range T, ∑ j, prob (rwmFactor (1 / 2)) ℓ t j * ℓ t j :=
  exists_rwm_gt_add_mul_sq_add_log (1 / 2)

/-! ### Exercise 4.4: Payoff-maximizing Polynomial Weights on `[-1, 1]` payoffs -/

/-- Alternating signed payoffs `(-1, 1), (1, -1), …` on `Fin 2`. -/
private def signedPayoff (t : ℕ) (i : Fin 2) : ℝ :=
  if t % 2 = 0 then (if i = 0 then -1 else 1) else (if i = 0 then 1 else -1)

private lemma signedPayoff_abs_le (t : ℕ) (i : Fin 2) : |signedPayoff t i| ≤ 1 := by
  unfold signedPayoff
  split_ifs <;> norm_num

/-- Exercise 4.4 on `signedPayoff` over `T = 4` (`Q_max = 4 > 4 ln 2`, uncapped regime) and on
zero payoffs (`Q_max = 0 ≤ 4 ln 2`, capped regime with `η = 1 / 2`). -/
example :
    (let η := if 4 * log (Fintype.card (Fin 2)) < (4 : ℝ) then
        √(log (Fintype.card (Fin 2)) / 4) else 1 / 2;
      (∑ t ∈ range 4, signedPayoff t 0) -
          ∑ t ∈ range 4, ∑ j, prob (mwFactor (-η)) signedPayoff t j * signedPayoff t j ≤
        2 * √((4 : ℝ) * log (Fintype.card (Fin 2))) + 2 * log (Fintype.card (Fin 2))) ∧
    (let η := if 4 * log (Fintype.card (Fin 2)) < (0 : ℝ) then
        √(log (Fintype.card (Fin 2)) / 0) else 1 / 2;
      (∑ _t ∈ range 4, (0 : ℝ)) -
          ∑ t ∈ range 4, ∑ j : Fin 2, prob (mwFactor (-η)) (fun _ _ => 0) t j * 0 ≤
        2 * √((0 : ℝ) * log (Fintype.card (Fin 2))) + 2 * log (Fintype.card (Fin 2))) := by
  refine ⟨mw_gain_regret_le_sqrt_add_log (by norm_num) (fun s _ i => signedPayoff_abs_le s i) 0 ?_,
    mw_gain_regret_le_sqrt_add_log (g := fun _ (_ : Fin 2) => (0 : ℝ)) (T := 4) le_rfl
      (fun _ _ _ => by norm_num) (0 : Fin 2) (by simp)⟩
  calc ∑ t ∈ range 4, signedPayoff t 0 ^ 2 ≤ ∑ _t ∈ range 4, (1 : ℝ) :=
        sum_le_sum fun t _ => by
          have h := signedPayoff_abs_le t 0
          rw [← sq_abs]
          nlinarith [abs_nonneg (signedPayoff t 0)]
    _ = 4 := by norm_num

/-- Exercise 4.4 degenerate single-expert boundary `N = 1` (`Unit`). -/
example (g : ℕ → Unit → ℝ) (hg : ∀ s < 3, ∀ i, |g s i| ≤ 1) :
    let η := if 4 * log (Fintype.card Unit) < (3 : ℝ) then
      √(log (Fintype.card Unit) / 3) else 1 / 2
    (∑ t ∈ range 3, g t ()) - ∑ t ∈ range 3, ∑ j : Unit, prob (mwFactor (-η)) g t j * g t j ≤
      2 * √((3 : ℝ) * log (Fintype.card Unit)) + 2 * log (Fintype.card Unit) :=
  mw_gain_regret_le_sqrt_add_log (by norm_num) hg () <| by
    calc ∑ t ∈ range 3, g t () ^ 2 ≤ ∑ _t ∈ range 3, (1 : ℝ) :=
          sum_le_sum fun t ht => by
            have h := hg t (mem_range.mp ht) ()
            rw [← sq_abs]
            nlinarith [abs_nonneg (g t ())]
      _ = 3 := by norm_num

/-- §4.3.2 note (`L_min`-tuned bound) and boundary witness showing the omitted `+ 2 ln N` on
p. 85 is required at `L_min = 0`: on constant binary losses `(0, 1)` over `T = 1` round,
`L_PW^1 = 1 / 2 > 0 = L_min + 2 √(L_min ln 2)`, while `1 / 2 ≤ 0 + 2 √(0 * ln 2) + 2 ln 2`. -/
example :
    let ℓ : ℕ → Fin 2 → ℝ := fun _ i => if i = 0 then 0 else 1
    let η := if 4 * log (Fintype.card (Fin 2)) < (0 : ℝ) then
      √(log (Fintype.card (Fin 2)) / 0) else 1 / 2
    (∑ t ∈ range 1, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j = 1 / 2) ∧
    ¬ (∑ t ∈ range 1, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 1, ℓ t 0 + 2 * √((0 : ℝ) * log (Fintype.card (Fin 2)))) ∧
    (∑ t ∈ range 1, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j ≤
      ∑ t ∈ range 1, ℓ t 0 + 2 * √((0 : ℝ) * log (Fintype.card (Fin 2))) +
        2 * log (Fintype.card (Fin 2))) := by
  intro ℓ η
  have hloss : ∑ t ∈ range 1, ∑ j, prob (mwFactor η) ℓ t j * ℓ t j = 1 / 2 := by
    simp only [range_one, sum_singleton, Fin.sum_univ_two, prob, potential, weight_zero,
      Fin.isValue, ℓ, ↓reduceIte, mul_zero, zero_add, mul_one,
      show ¬ (1 : Fin 2) = 0 by decide]
    norm_num
  refine ⟨hloss, ?_, ?_⟩
  · rw [hloss]
    norm_num [ℓ]
  · exact mw_regret_le_sqrt_loss_add_log le_rfl
      (fun _ _ i => by dsimp only [ℓ]; split_ifs <;> norm_num) 0 (by simp [ℓ])

/-! ### Doubling trick (`DoublingTrick.lean`) -/

/-- Epoch indexing check for `doublingPlay` at `t = 0, 1, 2, 3`: epochs `(0, 0)`, `(1, 0)`,
`(1, 1)`, and `(2, 0)`. -/
example (H : ℕ → (ℕ → Bool → ℝ) → ℕ → Bool → ℝ) (ℓ : ℕ → Bool → ℝ) :
    doublingPlay H ℓ 0 = H 1 (fun s => ℓ s) 0 ∧
      doublingPlay H ℓ 1 = H 2 (fun s => ℓ (1 + s)) 0 ∧
      doublingPlay H ℓ 2 = H 2 (fun s => ℓ (1 + s)) 1 ∧
      doublingPlay H ℓ 3 = H 4 (fun s => ℓ (3 + s)) 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using doublingPlay_epoch H ℓ (k := 0) (r := 0) (by decide)
  · simpa using doublingPlay_epoch H ℓ (k := 1) (r := 0) (by decide)
  · simpa using doublingPlay_epoch H ℓ (k := 1) (r := 1) (by decide)
  · simpa using doublingPlay_epoch H ℓ (k := 2) (r := 0) (by decide)

/-- Horizon-free `doublingMW` satisfies `doublingMW_regret_le_sqrt` at non-power-of-two horizon
`T = 5` and at `T = 0`, and satisfies Theorem 4.1 via `isOnlineAlgorithm_doublingMW`. -/
example (ℓ : ℕ → Fin 3 → ℝ) (hℓ : ∀ t < 5, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    (∑ t ∈ range 5, ∑ j, doublingMW ℓ t j * ℓ t j ≤
      ∑ t ∈ range 5, ℓ t i + (4 + 2 * √2) * √((5 : ℕ) * log (Fintype.card (Fin 3)))) ∧
    (∑ t ∈ range 0, ∑ j, doublingMW ℓ t j * ℓ t j ≤
      ∑ t ∈ range 0, ℓ t i + (4 + 2 * √2) * √((0 : ℕ) * log (Fintype.card (Fin 3)))) ∧
    (∃ (ℓ' : ℕ → Fin 3 → ℝ) (g : ℕ → Fin 3),
      (∀ t < 6, ∀ k, ℓ' t k = 0 ∨ ℓ' t k = 1) ∧
      (∑ t ∈ range 6, ℓ' t (g t) = 0) ∧
      (4 : ℝ) ≤ ∑ t ∈ range 6, ∑ k, doublingMW ℓ' t k * ℓ' t k) := by
  refine ⟨doublingMW_regret_le_sqrt hℓ i,
    doublingMW_regret_le_sqrt (fun t ht => absurd ht (Nat.not_lt_zero t)) i, ?_⟩
  obtain ⟨ℓ', g, h01, hg, hlb⟩ :=
    exists_dynamic_regret_ge (ι := Fin 3) isOnlineAlgorithm_doublingMW 6
  refine ⟨ℓ', g, h01, hg, ?_⟩
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hlb
  linarith

/-- Generic `doublingPlay_regret_le_sqrt` instantiated on generalized RWM (`rwmFactor`). -/
example (ℓ : ℕ → Fin 2 → ℝ) (hℓ : ∀ t < 5, ∀ i, ℓ t i ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    let H : ℕ → (ℕ → Fin 2 → ℝ) → ℕ → Fin 2 → ℝ :=
      fun m => prob (rwmFactor (min √(log (Fintype.card (Fin 2)) / m) (1 / 2)))
    ∑ t ∈ range 5, ∑ j, doublingPlay H ℓ t j * ℓ t j ≤
      ∑ t ∈ range 5, ℓ t i + (2 + √2) * (2 * √(log (Fintype.card (Fin 2)))) * √(5 : ℝ) := by
  intro H
  have hH : ∀ m, IsOnlineAlgorithm (H m) := fun m =>
    isOnlineAlgorithm_rwm (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  exact doublingPlay_regret_le_sqrt hH (by positivity)
    (fun m c hc k => (rwm_regret_le_sqrt_of_mem_Icc hc k).trans_eq <| by
      rw [sqrt_mul (Nat.cast_nonneg m)]; ring)
    hℓ i

end CslibFrontierTests.RandomizedWeightedMajority
