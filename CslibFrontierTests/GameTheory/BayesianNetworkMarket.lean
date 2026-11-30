/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.PredictionMarket.BayesianNetworkMarket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked witnesses for Bayesian-network-structured compact prediction markets

Non-vacuous concrete witnesses exercising `Cslib.GameTheory.PredictionMarket` across the `module`
export boundary:

* Exact security-count compression on a 4-node Markov chain `X_0 → X_1 → X_2 → X_3`: only `7`
  conditional securities (`1 + 2 + 2 + 2`) and `14` family securities versus `16 = 2^4` required
  for a complete Arrow–Debreu market (`complete_market_card_ge`).
* Normalization (`BNCPT.sum_jointProb_eq_one`) and exact CPT conditional-probability consistency
  (`BNCPT.sum_jointProb_event_eq`) on a concrete 2-node chain `X_0 → X_1`.
* Moral-DAG operational completeness (`cara_bnCond_operationallyComplete_of_isMoral`) for two
  heterogeneous CARA traders on the 2-node chain `X_0 → X_1`: exact budget balance, market
  clearing, Pareto optimality, and membership in `bnCondSpan`.
* Non-moral 3-node collider `X_0 → X_2 ← X_1`: `colliderDAG` fails `IsMoral`, has only `6`
  conditional securities, admits family-clique operational completeness
  (`cara_bnFamily_operationallyComplete`), yet fails pure conditional-security operational
  completeness (`collider_parentInteraction_notMem_bnCondSpan`,
  `collider_caraEq_notMem_bnCondSpan`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BayesianNetworkMarket

open Finset Cslib.GameTheory.PredictionMarket

/-! ### 4-node Markov chain compression (`7` conditional securities vs `16 = 2^4`) -/

/-- The 4-node Markov chain `X_0 → X_1 → X_2 → X_3`. -/
def chain4 : BayesNetDAG 4 where
  parents k := match k with
    | 0 => ∅
    | 1 => {0}
    | 2 => {1}
    | 3 => {2}
  acyclic k j hj := by
    match k with
    | 0 => simp at hj
    | 1 => simp only [mem_singleton] at hj; subst hj; decide
    | 2 => simp only [mem_singleton] at hj; subst hj; decide
    | 3 => simp only [mem_singleton] at hj; subst hj; decide

theorem chain4_isMoral : chain4.IsMoral :=
  BayesNetDAG.isMoral_of_card_parents_le_one fun k => by
    match k with
    | 0 => simp [chain4]
    | 1 => simp [chain4]
    | 2 => simp [chain4]
    | 3 => simp [chain4]

/-- On the 4-node Markov chain, `BNCondSecurity` has strictly fewer than `2^4 = 16` securities
(`7 < 16`, beating the `complete_market_card_ge` complete-market lower bound). -/
example :
    Fintype.card (BNCondSecurity chain4) = 7 ∧
      Fintype.card (BNFamilySecurity chain4) = 14 ∧
      Fintype.card (BNCondSecurity chain4) < 2 ^ 4 := by
  have hc : Fintype.card (BNCondSecurity chain4) = 7 := by
    rw [card_bnCondSecurity]
    simp [Fin.sum_univ_four, chain4]
  have hf : Fintype.card (BNFamilySecurity chain4) = 14 := by
    rw [card_bnFamilySecurity]
    simp [Fin.sum_univ_four, chain4]
  exact ⟨hc, hf, by omega⟩

/-! ### Concrete 2-node chain `X_0 → X_1`: CPT consistency and CARA operational completeness -/

/-- The 2-node chain `X_0 → X_1`. -/
def chain2 : BayesNetDAG 2 where
  parents k := match k with
    | 0 => ∅
    | 1 => {0}
  acyclic k j hj := by
    match k with
    | 0 => simp at hj
    | 1 => simp only [mem_singleton] at hj; subst hj; decide

theorem chain2_isMoral : chain2.IsMoral :=
  BayesNetDAG.isMoral_of_card_parents_le_one fun k => by
    match k with
    | 0 => simp [chain2]
    | 1 => simp [chain2]

/-- Two heterogeneous strictly positive CPTs on `chain2`. -/
noncomputable def chain2CPTs : Fin 2 → BNCPT chain2
  | 0 =>
    { prob := fun k d => match k with
        | 0 => 1 / 2
        | 1 => if d ⟨0, by simp [chain2]⟩ then 3 / 4 else 1 / 4 }
  | 1 =>
    { prob := fun k d => match k with
        | 0 => 1 / 3
        | 1 => if d ⟨0, by simp [chain2]⟩ then 2 / 3 else 1 / 5 }

theorem chain2CPTs_isPos (i : Fin 2) : (chain2CPTs i).IsPos := by
  intro k d
  fin_cases i
  · match k with
    | 0 => norm_num [chain2CPTs]
    | 1 => simp only [chain2CPTs]; split_ifs <;> norm_num
  · match k with
    | 0 => norm_num [chain2CPTs]
    | 1 => simp only [chain2CPTs]; split_ifs <;> norm_num

/-- Normalization and conditional consistency on `chain2` for trader 0's CPT: total probability
equals `1`, and the joint event `(X_0 = true, X_1 = true)` has probability `(3/4) * Pr(X_0 = true)`.
-/
example :
    ∑ ω : BNState 2, (chain2CPTs 0).jointProb ω = 1 ∧
      let dTrue : ParentConfig chain2 1 := fun _ => true
      ∑ ω ∈ univ.filter (fun ω : BNState 2 => restrictParents chain2 1 ω = dTrue ∧ ω 1 = true),
          (chain2CPTs 0).jointProb ω =
        (3 / 4 : ℝ) *
          ∑ ω ∈ univ.filter (fun ω : BNState 2 => restrictParents chain2 1 ω = dTrue),
            (chain2CPTs 0).jointProb ω := by
  refine ⟨(chain2CPTs 0).sum_jointProb_eq_one, ?_⟩
  intro dTrue
  have h := (chain2CPTs 0).sum_jointProb_event_eq 1 dTrue
  simpa [chain2CPTs, dTrue] using h

/-- Operational completeness on `chain2`: for CARA traders with risk tolerances `τ = (1, 2)` and
initial wealths `w₀ = (10, 5)`, the complete-market equilibrium allocation is Pareto optimal,
clears at aggregate wealth `15` in every state, and lies in the 3-security conditional span
`bnCondSpan chain2 price` at every price vector `price`. -/
example (price : BNCondSecurity chain2 → ℝ) :
    let τ : Fin 2 → ℝ := ![1, 2]
    let w₀ : Fin 2 → ℝ := ![10, 5]
    let P : Fin 2 → BNState 2 → ℝ := fun i => (chain2CPTs i).jointProb
    IsCARAParetoOptimal P τ w₀ (caraEqAllocation P τ w₀) ∧
      (∀ ω, ∑ i, caraEqAllocation P τ w₀ i ω = 15) ∧
      (∀ i, caraEqAllocation P τ w₀ i ∈ bnCondSpan chain2 price) := by
  intro τ w₀ P
  have hτ : ∀ i : Fin 2, 0 < τ i := fun i => by fin_cases i <;> norm_num [τ]
  obtain ⟨hpo, hmem⟩ :=
    cara_bnCond_operationallyComplete_of_isMoral chain2_isMoral chain2CPTs_isPos hτ w₀ price
  refine ⟨hpo, fun ω => (hpo.1 ω).trans (by norm_num [w₀, Fin.sum_univ_two]), hmem⟩

/-! ### Sharpness witness on the 3-node collider `X_0 → X_2 ← X_1` -/

/-- `colliderDAG` is not moral, has `6` conditional securities, and its parent interaction
`1_{X_0 ∧ X_1}` lies outside `bnCondSpan colliderDAG price` for every `price`. -/
example (price : BNCondSecurity colliderDAG → ℝ) :
    ¬ colliderDAG.IsMoral ∧
      Fintype.card (BNCondSecurity colliderDAG) = 6 ∧
      (fun ω : BNState 3 => if ω 0 && ω 1 then (1 : ℝ) else 0) ∉
        bnCondSpan colliderDAG price := by
  refine ⟨?_, ?_, collider_parentInteraction_notMem_bnCondSpan price⟩
  · intro hm
    have h01 := hm 2 0 (by simp [colliderDAG]) 1 (by simp [colliderDAG]) (by decide)
    simp [colliderDAG] at h01
  · rw [card_bnCondSecurity]
    simp [Fin.sum_univ_three, colliderDAG]

/-- Concrete 3-trader CARA separation on `colliderDAG`: family-clique securities span the
Pareto-optimal equilibrium whereas pure conditional securities do not. -/
example :
    ∃ (cpts : Fin 3 → BNCPT colliderDAG), (∀ i, (cpts i).IsPos) ∧
      (∀ i, caraEqAllocation (fun j => (cpts j).jointProb) (fun _ => 1) (fun _ => 0) i ∈
        bnFamilySpan colliderDAG) ∧
      (∀ price, caraEqAllocation (fun j => (cpts j).jointProb) (fun _ => 1) (fun _ => 0) 1 ∉
        bnCondSpan colliderDAG price) := by
  obtain ⟨cpts, hpos, hnot⟩ := collider_caraEq_notMem_bnCondSpan
  have hfam := (cara_bnFamily_operationallyComplete hpos (fun _ => one_pos) (fun _ => 0)).2
  exact ⟨cpts, hpos, hfam, hnot⟩

end CslibFrontierTests.BayesianNetworkMarket
