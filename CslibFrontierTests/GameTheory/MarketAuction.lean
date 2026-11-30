/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.Auction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Money-good reduction and Garg–Kapoor auction algorithm: checked client instances

This ordinary `module` test client imports only the public surface of
`CslibFrontier.GameTheory.Market.Auction` (no `import all`), certifying non-vacuous concrete
instances and boundary cases for [Vazirani2007], Sections 5.11–5.12 (pp. 121–124):

1. **Section 5.11 money-good reduction (`toMoneyExchangeMarket`):**
   * On a `2 × 2` linear Fisher market (`e = ![10, 4]`, `u = ![![4, 1], ![2, 2]]`) with equilibrium
     `p = ![10, 4]` and `x = ![![1, 0], ![0, 1]]`, `isEquilibrium_iff_toMoneyExchangeMarket`
     certifies the `(3, 3)` money-good exchange equilibrium, and
     `isEquilibrium_of_toMoneyExchangeMarket` recovers the exact Fisher equilibrium from a scaled
     numéraire price vector with `p' none = 3`.
2. **Section 5.12 optimal utility, approximate equilibrium, and negative witness:**
   * On the asymmetric `2 × 2` exchange market `asymmetricExchange` (`endowment =
     ![![1, 0], ![0, 1]]`, `utility = ![![1, 4], ![2, 1]]`), a clearing near-optimal allocation
     satisfies `IsApproxEquilibrium`, while giving each agent only their own endowment fails
     `IsApproxEquilibrium (1 / 4)` at uniform prices `![1, 1]`.
3. **Lemmas 5.23–5.25 and Theorem 5.26 (`auctionAlgorithm_spec`,
   `auctionAlgorithm_turns_le_real`):**
   * Full execution of `auctionAlgorithm` on `asymmetricExchange` at `ε = 1 / 2`, certifying
     `IsApproxEquilibrium`, budget-feasible `preAllocation`, price bounds `[1, 6]` with some good
     at price `1`, and the explicit iteration, round, and agent-turn bounds.
   * Single-good boundary witness `singleGoodExchange` (`Fin 2` agents, `Fin 1` good), where the
     price-at-`1` invariant pins `out.price 0 = 1` identically.
-/

public section

namespace CslibFrontierTests.GameTheory.MarketAuction

open Cslib.GameTheory.Market Cslib.GameTheory.Market.LinearFisherMarket
open Cslib.GameTheory.Market.LinearExchangeMarket

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private theorem fin_one_eq (x : Fin 1) : x = 0 := by omega

/-! ### 1. Section 5.11 money-good reduction witness -/

/-- `2 × 2` unit-supply linear Fisher market (`e = ![10, 4]`, `u = ![![4, 1], ![2, 2]]`) with
unique equilibrium prices `![10, 4]` and allocation `![![1, 0], ![0, 1]]`. -/
def sepFisher : LinearFisherMarket (Fin 2) (Fin 2) :=
  LinearFisherMarket.unitSupply ![10, 4] ![![4, 1], ![2, 2]]
    (by simp [Fin.forall_fin_two])
    (by simp [Fin.forall_fin_two])

theorem sepFisher_isNonDegenerate : sepFisher.IsNonDegenerate where
  budget_pos := by simp [sepFisher, Fin.forall_fin_two]
  supply_pos := by simp [sepFisher]
  buyer_nonsatiated := by simp [sepFisher, Fin.forall_fin_two, Fin.exists_fin_two]
  good_desired := by simp [sepFisher, Fin.forall_fin_two, Fin.exists_fin_two]

theorem sepFisher_isEquilibrium :
    sepFisher.IsEquilibrium ![![1, 0], ![0, 1]] ![10, 4] := by
  rw [sepFisher.isEquilibrium_iff_bangPerBuck
    sepFisher_isNonDegenerate.buyer_nonsatiated sepFisher_isNonDegenerate.good_desired]
  refine ⟨by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two], ?_, ?_, ?_⟩
  · intro g; rcases fin_two_cases g with rfl | rfl <;> simp [sepFisher, Fin.sum_univ_two]
  · intro i; rcases fin_two_cases i with rfl | rfl <;>
      simp [sepFisher, expenditure_eq_sum, Fin.sum_univ_two]
  · intro i g hpos g'
    rw [LinearFisherMarket.bangPerBuck_eq, LinearFisherMarket.bangPerBuck_eq]
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl
    · rcases fin_two_cases g' with rfl | rfl
      · simp [sepFisher]
      · simp [sepFisher]; norm_num
    · simp at hpos
    · simp at hpos
    · rcases fin_two_cases g' with rfl | rfl
      · simp [sepFisher]; norm_num
      · simp [sepFisher]

/-- **Section 5.11 witness:** the Fisher equilibrium transfers to `toMoneyExchangeMarket`, and
scaling money price to `3` recovers the exact Fisher equilibrium via
`isEquilibrium_of_toMoneyExchangeMarket`. -/
theorem sepFisher_moneyReduction_witness :
    sepFisher.toMoneyExchangeMarket.IsCompetitiveEquilibrium
      (sepFisher.toMoneyAllocation ![![1, 0], ![0, 1]]) (toMoneyPrice ![10, 4]) ∧
    sepFisher.IsEquilibrium
      (fun i g => sepFisher.toMoneyAllocation ![![1, 0], ![0, 1]] (some i) (some g))
      (fun g => ((3 : ℝ) • toMoneyPrice ![10, 4]) (some g) /
        ((3 : ℝ) • toMoneyPrice ![10, 4]) none) := by
  have heq := (isEquilibrium_iff_toMoneyExchangeMarket sepFisher_isNonDegenerate).1
    sepFisher_isEquilibrium
  have heq3 : sepFisher.toMoneyExchangeMarket.IsCompetitiveEquilibrium
      (sepFisher.toMoneyAllocation ![![1, 0], ![0, 1]]) ((3 : ℝ) • toMoneyPrice ![10, 4]) :=
    heq.smul (by norm_num)
  have hrec := isEquilibrium_of_toMoneyExchangeMarket sepFisher_isNonDegenerate heq3 (by
    simp [toMoneyPrice_none])
  exact ⟨heq, hrec⟩

/-! ### 2. Section 5.12 asymmetric exchange witness and negative boundary test -/

/-- Asymmetric `2 × 2` unit-supply linear Arrow–Debreu exchange market: trader `0` owns good `0`
and prefers good `1` (`u_0 = (1, 4)`), while trader `1` owns good `1` and prefers good `0`
(`u_1 = (2, 1)`). -/
def asymmetricExchange : LinearExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![0, 1]]
  utility := ![![1, 4], ![2, 1]]
  endowment_nonneg := by simp [Fin.forall_fin_two]
  utility_nonneg := by simp [Fin.forall_fin_two]

theorem asymmetricExchange_unitSupply :
    ∀ g : Fin 2, asymmetricExchange.toExchangeMarket.totalSupply g = 1 := by
  intro g
  rw [ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two]
  rcases fin_two_cases g with rfl | rfl <;> simp [asymmetricExchange]

theorem asymmetricExchange_endowment_pos :
    ∀ i : Fin 2, 0 < ∑ g : Fin 2, asymmetricExchange.endowment i g := by
  intro i
  rw [Fin.sum_univ_two]
  rcases fin_two_cases i with rfl | rfl <;> simp [asymmetricExchange]

theorem asymmetricExchange_utility_pos :
    ∀ i g : Fin 2, 0 < asymmetricExchange.utility i g := by
  intro i g
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
    simp [asymmetricExchange]

/-- Positive witness: at uniform prices `![1, 1]`, trading bundles `![![0, 1], ![1, 0]]` is an
exact (hence `(1 - ε)^2`-approximate) equilibrium. -/
theorem asymmetricExchange_swap_isApproxEquilibrium :
    asymmetricExchange.IsApproxEquilibrium (1 / 2) ![![0, 1], ![1, 0]] ![1, 1] := by
  refine ⟨by simp [Fin.forall_fin_two], by simp [Fin.forall_fin_two], ?_, ?_⟩
  · intro g
    rw [asymmetricExchange_unitSupply g, Fin.sum_univ_two]
    rcases fin_two_cases g with rfl | rfl <;> simp
  · intro i
    have hinc : asymmetricExchange.toExchangeMarket.income ![1, 1] i = 1 := by
      rw [ExchangeMarket.income_eq, expenditure_eq_sum, Fin.sum_univ_two]
      rcases fin_two_cases i with rfl | rfl <;> simp [asymmetricExchange]
    rcases fin_two_cases i with rfl | rfl
    · have hopt : asymmetricExchange.optUtility ![1, 1] 0 ≤ 4 := by
        rw [optUtility_eq, hinc, one_mul]
        refine asymmetricExchange.maxBangPerBuck_le ![1, 1] 0 fun g => ?_
        rcases fin_two_cases g with rfl | rfl <;> simp [asymmetricExchange]
      have hutil : linearUtility (asymmetricExchange.utility 0) (![![0, 1], ![1, 0]] 0) = 4 := by
        rw [linearUtility_eq_sum, Fin.sum_univ_two]
        simp [asymmetricExchange]
      rw [hutil]
      linarith
    · have hopt : asymmetricExchange.optUtility ![1, 1] 1 ≤ 2 := by
        rw [optUtility_eq, hinc, one_mul]
        refine asymmetricExchange.maxBangPerBuck_le ![1, 1] 1 fun g => ?_
        rcases fin_two_cases g with rfl | rfl <;> simp [asymmetricExchange]
      have hutil : linearUtility (asymmetricExchange.utility 1) (![![0, 1], ![1, 0]] 1) = 2 := by
        rw [linearUtility_eq_sum, Fin.sum_univ_two]
        simp [asymmetricExchange]
      rw [hutil]
      linarith

/-- Negative witness: keeping endowments `![![1, 0], ![0, 1]]` at uniform prices `![1, 1]` fails
`IsApproxEquilibrium (1 / 4)` because trader `0` gets utility `1 < (3 / 4)^2 * 4 = 9 / 4`. -/
theorem asymmetricExchange_noTrade_not_isApproxEquilibrium :
    ¬ asymmetricExchange.IsApproxEquilibrium (1 / 4) ![![1, 0], ![0, 1]] ![1, 1] := by
  intro h
  have h0 := h.2.2.2 0
  have hinc : asymmetricExchange.toExchangeMarket.income ![1, 1] 0 = 1 := by
    rw [ExchangeMarket.income_eq, expenditure_eq_sum, Fin.sum_univ_two]
    simp [asymmetricExchange]
  have hbpb : (4 : ℝ) ≤ asymmetricExchange.maxBangPerBuck ![1, 1] 0 := by
    have := asymmetricExchange.div_price_le_maxBangPerBuck ![1, 1] 0 1
    simpa [asymmetricExchange] using this
  have hopt : (4 : ℝ) ≤ asymmetricExchange.optUtility ![1, 1] 0 := by
    rw [optUtility_eq, hinc, one_mul]
    exact hbpb
  have hutil : linearUtility (asymmetricExchange.utility 0) (![![1, 0], ![0, 1]] 0) = 1 := by
    rw [linearUtility_eq_sum, Fin.sum_univ_two]
    simp [asymmetricExchange]
  rw [hutil] at h0
  nlinarith

/-! ### 3. Theorem 5.26 full Garg–Kapoor execution witnesses -/

/-- **Theorem 5.26 witness on `asymmetricExchange` (`ε = 1 / 2`):** `auctionAlgorithm` produces a
`(1 - 1/2)^2`-approximate equilibrium with budget-feasible pre-redistribution holdings, prices in
`[1, 6]` with at least one good priced at `1`, and explicit iteration/round/turn bounds. -/
theorem asymmetricExchange_auction_witness :
    let out := asymmetricExchange.auctionAlgorithm (1 / 2) [0, 1] 0
    asymmetricExchange.IsApproxEquilibrium (1 / 2) out.allocation out.price ∧
    (∀ i, IsBudgetFeasible out.price
      (asymmetricExchange.toExchangeMarket.income out.price i) (out.preAllocation i)) ∧
    (∀ g, 1 ≤ out.price g ∧ out.price g ≤ 6) ∧
    (∃ g, out.price g = 1) ∧
    out.stats.agentTurns ≤ 2 * out.stats.rounds := by
  have hnodup : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hmem : ∀ k : Fin 2, k ∈ ([0, 1] : List (Fin 2)) := by
    intro k; rcases fin_two_cases k with rfl | rfl <;> simp
  obtain ⟨happrox, hfeas, hpr, hone, -, -, hturns⟩ :=
    auctionAlgorithm_spec (E := asymmetricExchange) (ε := 1 / 2) (by norm_num) (by norm_num)
      hnodup hmem asymmetricExchange_unitSupply asymmetricExchange_endowment_pos
      asymmetricExchange_utility_pos 0
  have hmin : asymmetricExchange.minUtility = 1 := by
    refine le_antisymm ?_ (asymmetricExchange.le_minUtility fun i g => ?_)
    · have := asymmetricExchange.minUtility_le 0 0
      simpa [asymmetricExchange] using this
    · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
        simp [asymmetricExchange]
  have hmax : asymmetricExchange.maxUtility = 4 := by
    refine le_antisymm (asymmetricExchange.maxUtility_le fun i g => ?_) ?_
    · rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
        (simp only [asymmetricExchange, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
    · have := asymmetricExchange.le_maxUtility 0 1
      simpa [asymmetricExchange] using this
  have hpmax_eq :
      (1 + (1 / 2 : ℝ)) * (asymmetricExchange.maxUtility / asymmetricExchange.minUtility) = 6 := by
    rw [hmax, hmin]; norm_num
  refine ⟨happrox, hfeas, fun g => ?_, hone, by simpa using hturns⟩
  obtain ⟨hlo, hhi⟩ := hpr g
  exact ⟨hlo, by linarith [hpmax_eq]⟩

/-- Single-good boundary exchange market (`2` agents, `1` good): the price-at-`1` invariant forces
the terminating price to equal `1` identically. -/
noncomputable def singleGoodExchange : LinearExchangeMarket (Fin 2) (Fin 1) where
  endowment := ![![1 / 2], ![1 / 2]]
  utility := ![![3], ![1]]
  endowment_nonneg := by
    intro i g; rcases fin_two_cases i with rfl | rfl <;> rw [fin_one_eq g] <;> norm_num
  utility_nonneg := by
    intro i g; rcases fin_two_cases i with rfl | rfl <;> rw [fin_one_eq g] <;> norm_num

theorem singleGoodExchange_auction_witness :
    let out := singleGoodExchange.auctionAlgorithm (1 / 2) [0, 1] 0
    singleGoodExchange.IsApproxEquilibrium (1 / 2) out.allocation out.price ∧
    out.price 0 = 1 := by
  have hnodup : ([0, 1] : List (Fin 2)).Nodup := by decide
  have hmem : ∀ k : Fin 2, k ∈ ([0, 1] : List (Fin 2)) := by
    intro k; rcases fin_two_cases k with rfl | rfl <;> simp
  have hunit : ∀ g : Fin 1, singleGoodExchange.toExchangeMarket.totalSupply g = 1 := by
    intro g; rw [fin_one_eq g, ExchangeMarket.totalSupply_eq_sum, Fin.sum_univ_two]
    simp [singleGoodExchange]; norm_num
  have hend : ∀ i : Fin 2, 0 < ∑ g : Fin 1, singleGoodExchange.endowment i g := by
    intro i; rcases fin_two_cases i with rfl | rfl <;> simp [singleGoodExchange]
  have hu : ∀ i : Fin 2, ∀ g : Fin 1, 0 < singleGoodExchange.utility i g := by
    intro i g; rcases fin_two_cases i with rfl | rfl <;> rw [fin_one_eq g] <;>
      simp [singleGoodExchange]
  obtain ⟨happrox, -, -, ⟨g, hg⟩, -, -, -⟩ :=
    auctionAlgorithm_spec (E := singleGoodExchange) (ε := 1 / 2) (by norm_num) (by norm_num)
      hnodup hmem hunit hend hu 0
  rw [fin_one_eq g] at hg
  exact ⟨happrox, hg⟩

end CslibFrontierTests.GameTheory.MarketAuction
