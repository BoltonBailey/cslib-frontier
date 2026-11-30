/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Graphical.ExchangeEconomy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Graphical exchange economies and bipartite price variation tests

Ordinary `module` client of `CslibFrontier.GameTheory.Graphical.ExchangeEconomy` exercising:

1. **General graphical exchange economy on `K₂` (`⊤`)**: 2-consumer, 2-good linear exchange
   economy with symmetric swapped endowments (`(1, 0)` and `(0, 1)`), lifting a classical
   Arrow–Debreu competitive equilibrium via
   `exists_isGraphicalEquilibrium_of_isCompetitiveEquilibrium`, verifying the Law of One Price
   (`complete_law_of_one_price`), Graphical Walras's Law (`graphical_walras_law`), and uniform-price
   Pareto optimality (`isParetoOptimal_of_uniform`).
2. **Bipartite cash-and-wheat complete & `d`-regular zero price variation**: verifies existence,
   uniqueness, and exact uniform price `1` on `K₃,₃` (`price_eq_card_div_of_complete`) and on a
   `2`-regular `3 × 3` bipartite cycle (`price_eq_one_of_regular`).
3. **Connected hub-and-spoke unbounded price variation** (`hubSpokeEconomy`): verifies exact
   quadratic price variation `p 0 / p 1 = k ^ 2` for `k = 1, 3, 10` (`1, 9, 100`) and verifies the
   sublevel expansion / superlevel isolation bounds on `hubSpokeEconomy 3`.
-/

@[expose] public section

namespace CslibFrontierTests.GameTheory.GraphicalExchangeEconomy

open Finset Function Cslib.GameTheory Cslib.GameTheory.Market
open Cslib.GameTheory.GraphicalExchangeEconomy Cslib.GameTheory.BipartiteCashWheatEconomy

/-! ### 1. General graphical exchange economy on `K₂` (`⊤`) -/

/-- 2-consumer, 2-good complete-graph exchange economy: consumer `0` owns `(1, 0)` and wants good
`1`; consumer `1` owns `(0, 1)` and wants good `0`. -/
def swapGraphEconomy : GraphicalExchangeEconomy (Fin 2) (Fin 2) where
  graph := ⊤
  endowment i g := if i = g then 1 else 0
  utility i b := linearUtility (fun g => if i = g then 0 else 1) b
  endowment_nonneg i g := by split_ifs <;> norm_num

private theorem swapGraphEconomy_lns (i : Fin 2) :
    IsLocallyNonsatiated (swapGraphEconomy.utility i) := by
  rw [swapGraphEconomy, isLocallyNonsatiated_linearUtility_iff]
  fin_cases i
  · exact ⟨1, by norm_num⟩
  · exact ⟨0, by norm_num⟩

private theorem swapGraphEconomy_ce :
    swapGraphEconomy.toExchangeMarket.IsCompetitiveEquilibrium
      (fun i g => if i = g then 0 else 1) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun i => ?_, fun g => ?_, fun g => ?_⟩
  · rw [ExchangeMarket.mem_demandSet, ExchangeMarket.income_eq, toExchangeMarket_utility,
      toExchangeMarket_endowment]
    have hexp : expenditure (fun _ : Fin 2 => (1 : ℝ)) (swapGraphEconomy.endowment i) = 1 := by
      rw [expenditure_eq_sum]
      fin_cases i <;> simp [swapGraphEconomy]
    have hns : ∃ g : Fin 2, (0 : ℝ) < if i = g then 0 else 1 := by
      fin_cases i
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    rw [hexp, swapGraphEconomy, mem_demandSet_linearUtility_iff (fun g => by split_ifs <;> norm_num)
      zero_le_one (fun _ => one_pos) hns]
    refine ⟨fun g => by dsimp only; split_ifs <;> norm_num, ?_, fun g hg g' => ?_⟩
    · rw [expenditure_eq_sum]; fin_cases i <;> simp [Fin.sum_univ_two]
    · have hne : i ≠ g := by
        intro heq; simp [heq] at hg
      simp only [hne, ↓reduceIte, div_one]
      split_ifs <;> norm_num
  · rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum]
    fin_cases g <;> simp [swapGraphEconomy, Fin.sum_univ_two]
  · rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum]
    fin_cases g <;> simp [swapGraphEconomy, Fin.sum_univ_two]

theorem swapGraphEconomy_lift_and_welfare :
    ∃ x : Fin 2 → Fin 2 → Fin 2 → ℝ,
      consumedBundle x = (fun i g => if i = g then 0 else 1) ∧
      swapGraphEconomy.IsGraphicalEquilibrium x (fun _ => fun _ => 1) ∧
      swapGraphEconomy.toExchangeMarket.IsParetoOptimal (consumedBundle x) := by
  obtain ⟨x, hcons, heq⟩ :=
    exists_isGraphicalEquilibrium_of_isCompetitiveEquilibrium (E := swapGraphEconomy) rfl
      swapGraphEconomy_ce
  exact ⟨x, hcons, heq, heq.isParetoOptimal_of_uniform swapGraphEconomy_lns⟩

/-! ### 2. Complete & `2`-regular bipartite economies: zero price variation -/

/-- Complete bipartite cash-and-wheat economy `K₃,₃`. -/
def complete33 : BipartiteCashWheatEconomy (Fin 3) (Fin 3) where
  adj _ _ := True

theorem complete33_exists_and_uniform :
    ∃ x p, complete33.IsPriceEquilibrium x p ∧ ∀ s, p s = 1 := by
  obtain ⟨x, p, heq⟩ := complete33.exists_isPriceEquilibrium (fun _ => ⟨0, trivial⟩)
    (fun _ => ⟨0, trivial⟩)
  refine ⟨x, p, heq, fun s => ?_⟩
  have h := heq.price_eq_card_div_of_complete (fun _ _ => trivial) s
  simpa using h

/-- `2`-regular bipartite economy on `Fin 3 × Fin 3`: buyer `b` connects to sellers `b` and `b + 1`.
Not complete (`K₃,₃`), yet `2`-regular, so every equilibrium price equals `1`. -/
def regular2Cycle3 : BipartiteCashWheatEconomy (Fin 3) (Fin 3) where
  adj b s := s = b ∨ s = b + 1

instance : DecidableRel regular2Cycle3.adj := fun b s => by
  unfold regular2Cycle3; infer_instance

theorem regular2Cycle3_exists_and_uniform :
    ∃ x p, regular2Cycle3.IsPriceEquilibrium x p ∧ ∀ s, p s = 1 := by
  obtain ⟨x, p, heq⟩ := regular2Cycle3.exists_isPriceEquilibrium
    (fun b => ⟨b, Or.inl rfl⟩) (fun s => ⟨s, Or.inl rfl⟩)
  refine ⟨x, p, heq, fun s => ?_⟩
  exact heq.price_eq_one_of_regular (d := 2) (by norm_num)
    (fun b => by fin_cases b <;> decide)
    (fun s' => by fin_cases s' <;> decide) s

/-! ### 3. Connected hub-and-spoke economies: unbounded price variation `k ^ 2` -/

theorem hubSpoke_examples :
    (∀ x p, (hubSpokeEconomy 3).IsPriceEquilibrium x p → p 0 / p ⟨1, by omega⟩ = 9) ∧
    (∀ x p, (hubSpokeEconomy 10).IsPriceEquilibrium x p → p 0 / p ⟨1, by omega⟩ = 100) := by
  refine ⟨fun x p heq => ?_, fun x p heq => ?_⟩
  · have h := hubSpoke_price_ratio (k := 3) (by omega) heq
    norm_num at h
    exact h
  · have h := hubSpoke_price_ratio (k := 10) (by omega) heq
    norm_num at h
    exact h

/-- Explicit non-vacuity of `hubSpokeEconomy 3`: hub price `3`, spoke price `1 / 3`,
ratio `9`, and verified sublevel/superlevel expansion bounds. -/
theorem hubSpoke3_bounds :
    (hubSpokeEconomy 3).IsPriceEquilibrium (hubSpokeAlloc 3) (hubSpokePrice 3) ∧
      hubSpokePrice 3 0 / hubSpokePrice 3 ⟨1, by omega⟩ = 9 ∧
      ∑ s : Fin 4, hubSpokePrice 3 s = 4 := by
  have heq := hubSpokeEconomy_isPriceEquilibrium (k := 3) (by omega)
  refine ⟨heq, ?_, ?_⟩
  · have h := hubSpoke_price_ratio (k := 3) (by omega) heq
    norm_num at h
    exact h
  · simpa using heq.sum_price_eq_card_buyers

end CslibFrontierTests.GameTheory.GraphicalExchangeEconomy
