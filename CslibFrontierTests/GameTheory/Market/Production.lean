/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Market.CRSProduction
import CslibFrontier.GameTheory.Market.ProductionExistence
import Mathlib.Tactic.Positivity

set_option linter.privateModule false

/-!
# Tests for Arrow–Debreu production economies and the First Welfare Theorem

* **Robinson Crusoe economy (`robinsonCrusoe`):** one consumer, one firm, two goods (`0` = input
  corn/labor, `1` = produced good) with convex technology `y 1 ^ 2 ≤ -y 0` and utility `b 0 * b 1`,
  checking equilibrium, exact market clearing, Pareto optimality via
  `ProductionEconomy.IsCompetitiveEquilibrium.isParetoOptimal`, and core membership via
  `ProductionEconomy.IsCompetitiveEquilibrium.isInCore`.
* **Sharpness counterexample 1 (`satiatedEcon`):** with a satiated consumer, a competitive
  equilibrium need not be Pareto optimal.
* **Sharpness counterexample 2 (`nonProfitMaxEcon`):** with a locally nonsatiated consumer and a
  firm that fails to maximize profit, consumer demand optimality plus exact clearing fail even weak
  Pareto optimality.
* **Exchange-market bridge witness (`bridgeEx`):** verifies
  `ExchangeMarket.toProductionEconomy_isCompetitiveEquilibrium_iff`,
  `ExchangeMarket.toProductionEconomy_isParetoOptimal_iff`, and
  `ProductionEconomy.IsCompetitiveEquilibrium.isParetoOptimal`.
-/


namespace CslibFrontierTests.GameTheory.Market.Production

open Cslib.GameTheory.Market
open Finset

section RobinsonCrusoe

/-- Robinson Crusoe production economy: one consumer with endowment `![3, 0]` and utility
`b 0 * b 1`, and one firm converting good `0` into good `1` via `y 1 ^ 2 ≤ -y 0`. -/
def robinsonCrusoe : ProductionEconomy Unit Unit (Fin 2) where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility _ b := b 0 * b 1
  endowment _ := ![3, 0]
  productionSet _ := {y | y 0 ≤ 0 ∧ (0 ≤ y 1 → y 1 ^ 2 ≤ -y 0)}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem robinsonCrusoe_lns :
    ∀ i, IsLocallyNonsatiatedOn (robinsonCrusoe.consumptionSet i) (robinsonCrusoe.utility i) := by
  intro _ b hb ε hε
  let b' : Fin 2 → ℝ := ![b 0 + ε / 2, b 1 + ε / 2]
  refine ⟨b', fun g => by fin_cases g <;> dsimp [b'] <;> linarith [hb 0, hb 1], ?_, ?_⟩
  · intro g
    fin_cases g <;>
      · dsimp [b']
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
  · dsimp [robinsonCrusoe, b']
    nlinarith [hb 0, hb 1]

theorem robinsonCrusoe_isCompetitiveEquilibrium :
    robinsonCrusoe.IsCompetitiveEquilibrium
      (fun _ => ![2, 1]) (fun _ => ![-1, 1]) ![1, 2] := by
  refine ⟨fun g => by fin_cases g <;> norm_num, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [ProductionEconomy.mem_supplySet]
    refine ⟨⟨by norm_num, fun _ => by norm_num⟩, fun y' hy' => ?_⟩
    simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue]
    by_cases hy1 : 0 ≤ y' 1
    · have hsq := hy'.2 hy1
      nlinarith [sq_nonneg (y' 1 - 1)]
    · have hy0 : y' 0 ≤ 0 := hy'.1
      linarith
  · intro _
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, ?_⟩
    · simp only [ProductionEconomy.income_eq, robinsonCrusoe, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      norm_num
    · rintro b ⟨hb_nn, hb_exp⟩
      simp only [ProductionEconomy.income_eq, robinsonCrusoe, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hb_exp ⊢
      nlinarith [sq_nonneg (b 0 - 2 * b 1), hb_nn 0, hb_nn 1]
  · intro g
    fin_cases g
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
      norm_num
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
  · intro g
    fin_cases g
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]
      norm_num
    · simp [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
        robinsonCrusoe]

theorem robinsonCrusoe_isExactFeasible :
    robinsonCrusoe.IsExactFeasibleAllocation (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isExactFeasibleAllocation_of_price_pos
    fun g => by fin_cases g <;> norm_num

theorem robinsonCrusoe_isParetoOptimal :
    robinsonCrusoe.IsParetoOptimal (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isParetoOptimal robinsonCrusoe_lns

theorem robinsonCrusoe_isInCore :
    robinsonCrusoe.IsInCore (fun _ => ![2, 1]) (fun _ => ![-1, 1]) :=
  robinsonCrusoe_isCompetitiveEquilibrium.isInCore robinsonCrusoe_lns

end RobinsonCrusoe

section Counterexamples

/-- Two-consumer pure-exchange economy where consumer `0` is completely satiated (`u₀ ≡ 0`). -/
def satiatedEcon : ProductionEconomy (Fin 2) Empty Unit where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility i b := if i = 0 then 0 else b ()
  endowment _ _ := 1
  productionSet := Empty.elim
  share _ := Empty.elim
  share_nonneg _ j := j.elim
  share_sum j := j.elim

theorem satiatedEcon_isCompetitiveEquilibrium :
    satiatedEcon.IsCompetitiveEquilibrium (fun _ _ => 1) Empty.elim (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun j => j.elim, ?_, ?_, ?_⟩
  · intro i
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    fin_cases i
    · refine ⟨⟨fun _ => zero_le_one, ?_⟩, fun b _ => le_rfl⟩
      simp [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum]
    · refine ⟨⟨fun _ => zero_le_one, ?_⟩, fun b hb => ?_⟩
      · simp [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum]
      · simpa [satiatedEcon, ProductionEconomy.income_eq, expenditure_eq_sum] using hb.2
  · intro _
    simp [satiatedEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
      ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
  · intro _
    simp [satiatedEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
      ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]

theorem satiatedEcon_not_isParetoOptimal :
    ¬ satiatedEcon.IsParetoOptimal (fun _ _ => 1) Empty.elim := by
  rintro ⟨_, h⟩
  let x' : Fin 2 → Unit → ℝ := fun i _ => if i = 0 then 0 else 2
  refine h ⟨x', Empty.elim, ?_, ?_, 1, ?_⟩
  · refine ⟨fun i _ => by fin_cases i <;> norm_num [satiatedEcon, x'], fun j => j.elim, fun _ => ?_⟩
    simp [satiatedEcon, ProductionEconomy.totalSupply_eq, ProductionEconomy.totalEndowment_eq_sum,
      ProductionEconomy.totalProduction_eq_sum, Fin.sum_univ_two, x']
  · intro i
    fin_cases i <;> norm_num [satiatedEcon, x']
  · norm_num [satiatedEcon, x']

/-- Production economy where consumer utility is locally nonsatiated, exact clearing holds, and
the consumer maximizes utility, yet the firm fails to maximize profit and the allocation is not even
weakly Pareto optimal. -/
def nonProfitMaxEcon : ProductionEconomy Unit Unit (Fin 2) where
  consumptionSet _ := {b | ∀ g, 0 ≤ b g}
  utility _ b := b 0 + 2 * b 1
  endowment _ := ![1, 1]
  productionSet _ := {y | ∃ a ∈ Set.Icc (0 : ℝ) 1, y = ![-a, a]}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem nonProfitMaxEcon_failure_without_profitMax :
    (∀ i, IsLocallyNonsatiatedOn (nonProfitMaxEcon.consumptionSet i) (nonProfitMaxEcon.utility i)) ∧
    (∀ i, (fun _ => ![1, 1]) i ∈ nonProfitMaxEcon.demandSet ![1, 2] (fun _ => ![0, 0]) i) ∧
    (∀ g, nonProfitMaxEcon.excessDemand (fun _ => ![1, 1]) (fun _ => ![0, 0]) g = 0) ∧
    (![0, 0] ∉ nonProfitMaxEcon.supplySet ![1, 2] ()) ∧
    ¬ nonProfitMaxEcon.IsWeaklyParetoOptimal (fun _ => ![1, 1]) (fun _ => ![0, 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ b hb ε hε
    refine ⟨![b 0 + ε / 2, b 1], fun g => by fin_cases g <;> dsimp <;> linarith [hb 0, hb 1],
      fun g => by fin_cases g <;> dsimp <;> simp [abs_of_pos (half_pos hε), hε, half_lt_self hε],
      ?_⟩
    dsimp [nonProfitMaxEcon]
    linarith
  · intro _
    rw [ProductionEconomy.mem_demandSet, mem_demandSetOn]
    refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, ?_⟩
    · simp [nonProfitMaxEcon, ProductionEconomy.income_eq, expenditure_eq_sum, Fin.sum_univ_two]
    · rintro b ⟨_, hb_exp⟩
      simp only [nonProfitMaxEcon, ProductionEconomy.income_eq, Finset.univ_unique,
        Finset.sum_singleton, expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue] at hb_exp ⊢
      linarith
  · intro g
    fin_cases g <;>
      simp [nonProfitMaxEcon, ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
        ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
  · intro hsup
    rw [ProductionEconomy.mem_supplySet] at hsup
    have hy1 : ![-1, 1] ∈ nonProfitMaxEcon.productionSet () :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hle := hsup.2 ![-1, 1] hy1
    simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at hle
    norm_num at hle
  · rintro ⟨_, hnot⟩
    refine hnot ⟨fun _ => ![0, 2], fun _ => ![-1, 1], ?_, ?_⟩
    · refine ⟨fun _ g => by fin_cases g <;> norm_num, fun _ => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
      intro g
      fin_cases g
      · simp [nonProfitMaxEcon, ProductionEconomy.totalSupply_eq,
          ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
      · simp [nonProfitMaxEcon, ProductionEconomy.totalSupply_eq,
          ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum]
        norm_num
    · intro _
      dsimp [nonProfitMaxEcon]
      norm_num

end Counterexamples

section BridgeTest

/-- Symmetric 2-trader, 2-good exchange market testing `ExchangeMarket.toProductionEconomy`. -/
def bridgeEx : ExchangeMarket (Fin 2) (Fin 2) where
  endowment i := if i = 0 then ![2, 0] else ![0, 2]
  utility _ b := b 0 + b 1
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem bridgeEx_equilibrium_and_pareto :
    bridgeEx.toProductionEconomy.IsCompetitiveEquilibrium
      (fun _ => ![1, 1]) Empty.elim (fun _ => 1) ∧
    bridgeEx.IsParetoOptimal (fun _ => ![1, 1]) := by
  have heq : bridgeEx.IsCompetitiveEquilibrium (fun _ => ![1, 1]) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, ?_, ?_, ?_⟩
    · intro i
      rw [ExchangeMarket.mem_demandSet, Cslib.GameTheory.Market.mem_demandSet]
      refine ⟨⟨fun g => by fin_cases g <;> norm_num, ?_⟩, fun b hb => ?_⟩
      · fin_cases i <;>
          simp [bridgeEx, ExchangeMarket.income_eq, expenditure_eq_sum, Fin.sum_univ_two] <;>
          norm_num
      · have hexp := hb.2
        fin_cases i <;>
          simp [bridgeEx, ExchangeMarket.income_eq, expenditure_eq_sum,
            Fin.sum_univ_two] at hexp ⊢ <;>
          linarith
    · intro g
      fin_cases g <;>
        simp [bridgeEx, ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum,
          Fin.sum_univ_two]
    · intro g
      fin_cases g <;>
        simp [bridgeEx, ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum,
          Fin.sum_univ_two]
  have hlns : ∀ i, IsLocallyNonsatiated (bridgeEx.utility i) := by
    intro _ b hb ε hε
    refine ⟨![b 0 + ε / 2, b 1], fun g => by fin_cases g <;> dsimp <;> linarith [hb 0, hb 1],
      fun g => by fin_cases g <;> dsimp <;> simp [abs_of_pos (half_pos hε), hε, half_lt_self hε],
      ?_⟩
    dsimp [bridgeEx]
    linarith
  have heqProd :
      bridgeEx.toProductionEconomy.IsCompetitiveEquilibrium
        (fun _ => ![1, 1]) Empty.elim (fun _ => 1) :=
    (bridgeEx.toProductionEconomy_isCompetitiveEquilibrium_iff _ Empty.elim _).mpr heq
  exact ⟨heqProd,
    (bridgeEx.toProductionEconomy_isParetoOptimal_iff _ Empty.elim).mp
      (heqProd.isParetoOptimal fun i => by
        rw [ExchangeMarket.toProductionEconomy_consumptionSet,
          ExchangeMarket.toProductionEconomy_utility]
        exact hlns i)⟩

end BridgeTest

end CslibFrontierTests.GameTheory.Market.Production

/-!
# Constant-returns-to-scale production economies: checked witnesses and boundary tests

This test module imports only the public surface of `CslibFrontier.GameTheory.Market.CRSProduction`
(no `import all`) and exercises every headline theorem of [CodenottiVaradarajan2007], Section 6.6,
pp. 152–155:

1. **Closed-form unit cost functions (`§6.6.2`, p. 155):** verifies `le_unitCost_linearUtility_iff`
   (including both a satisfied and a violated output-price bound), `unitCost_cobbDouglasUtility`
   (at `a = ![1/2, 1/2]`, `π = ![1, 4]`, giving unit cost `4`), and `unitCost_cesUtility` (at
   `a = ![1, 1]`, `ρ = 1/2`, `π = ![1, 3]`, giving unit cost `3/4`).
2. **System `G` `(6.10)`–`(6.14)`, `ProductionEconomy` bridge, and `M ↔ M'` reduction:**
   constructs a 1-consumer, 1-producer, 2-good CRS economy `linearCRSProdEcon` (`f(z) = 2 z_0`
   producing good `1`, consumer endowment `![2, 0]`, utility `linearUtility ![1, 3]`), certifies a
   System `G` feasible solution, recovers `CRSProductionEconomy.IsEquilibrium` via
   `isEquilibrium_of_isSystemGFeasible`, transfers to `ProductionEconomy.IsCompetitiveEquilibrium`
   via `isEquilibrium_iff_toProductionEconomy`, checks `M → M'` and `M' → M` via
   `isEquilibrium_elimConsumerUtilities_of_isEquilibrium` and
   `isEquilibrium_of_elimConsumerUtilities`, and certifies the `π = exp ∘ ψ` solution via
   `isLogPriceFeasible_iff_isSystemGFeasible_exp`.
3. **Log-price convexity across linear, Cobb–Douglas, and CES (`0 < ρ < 1`) technologies:**
   instantiates `convex_setOf_isLogPriceFeasible` on an economy combining a `ρ = 1/2` CES producer
   and a linear consumer (using `convex_logPriceUnitCost_ces` and `convex_logPriceUnitCost_linear`).
-/


namespace CslibFrontierTests.GameTheory.Market.CRSProduction

open Cslib.GameTheory.Market
open Finset

/-! ### 1. Closed-form unit costs for linear, Cobb–Douglas, and CES (`0 < ρ < 1`) -/

theorem linear_unitCost_boundary :
    (2 : EReal) ≤ unitCost (linearUtility (![2, 1] : Fin 2 → ℝ)) ![4, 3] ∧
    ¬ ((3 : EReal) ≤ unitCost (linearUtility (![2, 1] : Fin 2 → ℝ)) ![4, 3]) := by
  have hπ : ∀ g : Fin 2, 0 ≤ (![4, 3] : Fin 2 → ℝ) g := fun g => by fin_cases g <;> norm_num
  constructor
  · change ((2 : ℝ) : EReal) ≤ _
    rw [le_unitCost_linearUtility_iff hπ (by norm_num)]
    intro g; fin_cases g <;> norm_num
  · change ¬ (((3 : ℝ) : EReal) ≤ _)
    rw [le_unitCost_linearUtility_iff hπ (by norm_num)]
    intro h
    have h0 := h 0
    norm_num at h0

theorem cobbDouglas_unitCost_witness :
    unitCost (cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ)) ![1, 4] = ((4 : ℝ) : EReal) := by
  rw [unitCost_cobbDouglasUtility
    (fun g => by fin_cases g <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (fun g => by fin_cases g <;> norm_num)]
  congr 1
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have h1 : ((1 : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) * ((4 : ℝ) / (1 / 2)) ^ (1 / 2 : ℝ) =
      ((1 / (1 / 2 : ℝ)) * (4 / (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
    (Real.mul_rpow (by norm_num) (by norm_num)).symm
  rw [h1]
  have h16 : (1 / (1 / 2 : ℝ)) * (4 / (1 / 2 : ℝ)) = (4 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [h16, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem ces_unitCost_witness :
    unitCost (cesUtility (![1, 1] : Fin 2 → ℝ) (1 / 2)) ![1, 3] = ((3 / 4 : ℝ) : EReal) := by
  rw [unitCost_cesUtility
    (fun g => by fin_cases g <;> norm_num)
    (by norm_num) (by norm_num)
    (fun g => by fin_cases g <;> norm_num)]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  have hσ : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [hσ]
  have h1 : (1 : ℝ) ^ (2 : ℝ) * (1 : ℝ) ^ ((1 : ℝ) - 2) +
      (1 : ℝ) ^ (2 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) - 2) = 4 / 3 := by
    have hneg1 : (1 : ℝ) - 2 = -1 := by norm_num
    rw [hneg1, Real.one_rpow, Real.rpow_neg_one, Real.rpow_neg_one]
    norm_num
  rw [h1]
  have hexp : (1 : ℝ) / (1 - 2) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-! ### 2. Concrete CRS production economy: System `G`, `ProductionEconomy`, and `M ↔ M'` -/

/-- One-consumer, one-producer, two-good linear CRS production economy:
consumer holds `![2, 0]` with utility `linearUtility ![1, 3]`; producer converts good `0` to good
`1` via `linearUtility ![2, 0]` (two units of good `1` per unit of good `0`). -/
def linearCRSProdEcon : CRSProductionEconomy Unit Unit (Fin 2) where
  endowment _ := ![2, 0]
  utility _ := linearUtility ![1, 3]
  endowment_nonneg _ g := by fin_cases g <;> norm_num
  outputGood _ := 1
  prodFn _ := linearUtility ![2, 0]

theorem linearCRSProdEcon_systemG_and_equilibria :
    let π' : Fin 2 ⊕ Unit → ℝ := Sum.elim ![2, 1] (fun _ => 1 / 3)
    let x' : Unit → ℝ := fun _ => 12
    let z' : Unit ⊕ Unit → Fin 2 → ℝ := Sum.elim (fun _ => ![2, 0]) (fun _ => ![0, 4])
    let q' : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => 4) (fun _ => 12)
    linearCRSProdEcon.IsSystemGFeasible π' x' z' q' ∧
    linearCRSProdEcon.IsEquilibrium (fun _ => ![0, 4]) (fun _ => ![2, 0]) (fun _ => 4) ![2, 1] ∧
    (linearCRSProdEcon.toProductionEconomy (fun _ _ => 1) (fun _ _ => zero_le_one)
      (fun _ => by simp)).IsCompetitiveEquilibrium
        (fun _ => ![0, 4]) (fun _ => (4 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) - ![2, 0]) ![2, 1] ∧
    linearCRSProdEcon.IsLogPriceFeasible
      (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3)) x' z' q' := by
  intro π' x' z' q'
  have hprod_hom : ∀ k : Unit, IsHomogeneousDegOne (linearCRSProdEcon.prodFn k) := fun _ =>
    isHomogeneousDegOne_linearUtility _
  have hutil_hom : ∀ i : Unit, IsHomogeneousDegOne (linearCRSProdEcon.utility i) := fun _ =>
    isHomogeneousDegOne_linearUtility _
  have hG : linearCRSProdEcon.IsSystemGFeasible π' x' z' q' := by
    refine ⟨fun g => by fin_cases g <;> norm_num [π'],
      fun _ => by norm_num [π'],
      fun _ => by norm_num [x'],
      fun k g => by cases k <;> fin_cases g <;> norm_num [z'],
      fun k => by cases k <;> norm_num [q'],
      fun _ => by
        simp [linearCRSProdEcon, expenditure_eq_sum, Fin.sum_univ_two, π', x']
        norm_num,
      fun _ => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two, q', z']
        norm_num,
      fun _ => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two, q', z']
        norm_num,
      fun _ => by
        have hcomp : π' ∘ Sum.inl = (![2, 1] : Fin 2 → ℝ) := funext fun _ => rfl
        rw [hcomp]
        change ((1 : ℝ) : EReal) ≤ unitCost (linearUtility ![2, 0]) ![2, 1]
        rw [le_unitCost_linearUtility_iff (fun g => by fin_cases g <;> norm_num) (by norm_num)]
        intro g; fin_cases g <;> norm_num,
      fun _ => by
        have hcomp : π' ∘ Sum.inl = (![2, 1] : Fin 2 → ℝ) := funext fun _ => rfl
        rw [hcomp]
        change ((1 / 3 : ℝ) : EReal) ≤ unitCost (linearUtility ![1, 3]) ![2, 1]
        rw [le_unitCost_linearUtility_iff (fun g => by fin_cases g <;> norm_num) (by norm_num)]
        intro g; fin_cases g <;> norm_num,
      fun g => by
        fin_cases g <;>
          simp [linearCRSProdEcon, CRSProductionEconomy.totalEndowment_eq_sum,
            CRSProductionEconomy.totalOutput_eq_sum, z', q'],
      fun _ => by norm_num [x', q']⟩
  have heq : linearCRSProdEcon.IsEquilibrium (fun _ => ![0, 4]) (fun _ => ![2, 0])
      (fun _ => 4) ![2, 1] :=
    linearCRSProdEcon.isEquilibrium_of_isSystemGFeasible hprod_hom hutil_hom hG
  have hprod_eq :
      (linearCRSProdEcon.toProductionEconomy (fun _ _ => 1) (fun _ _ => zero_le_one)
        (fun _ => by simp)).IsCompetitiveEquilibrium
          (fun _ => ![0, 4]) (fun _ => (4 : ℝ) • Pi.single (1 : Fin 2) (1 : ℝ) - ![2, 0])
          ![2, 1] := by
    refine (linearCRSProdEcon.isEquilibrium_iff_toProductionEconomy (fun _ _ => 1)
      (fun _ _ => zero_le_one) (fun _ => by simp) hprod_hom
      (fun _ b hb => by
        simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]; linarith [hb 0])
      (fun _ g => by fin_cases g <;> norm_num) (fun _ => by norm_num)
      (fun _ => by simp [linearCRSProdEcon, linearUtility_eq_sum, Fin.sum_univ_two]; norm_num)).1
      heq
  have hlog : linearCRSProdEcon.IsLogPriceFeasible
      (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3)) x' z' q' := by
    rw [linearCRSProdEcon.isLogPriceFeasible_iff_isSystemGFeasible_exp]
    have hexp_eq : (fun j : Fin 2 ⊕ Unit =>
        Real.exp (Sum.elim ![Real.log 2, 0] (fun _ => -Real.log 3) j)) = π' := by
      funext j
      cases j with
      | inl g =>
        fin_cases g
        · simp [π', Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        · simp [π']
      | inr _ =>
        simp [π', Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    rwa [hexp_eq]
  exact ⟨hG, heq, hprod_eq, hlog⟩

/-! ### 3. Mixed CES (`0 < ρ < 1`) + Linear log-price convexity witness -/

/-- Mixed CRS production economy: `ρ = 1/2` CES producer and linear consumer. -/
noncomputable def mixedCESCRSProdEcon : CRSProductionEconomy Unit Unit (Fin 2) where
  endowment _ := ![1, 1]
  utility _ := linearUtility ![1, 1]
  endowment_nonneg _ g := by fin_cases g <;> norm_num
  outputGood _ := 1
  prodFn _ := cesUtility ![1, 1] (1 / 2)

theorem mixedCESCRSProdEcon_convex_logPriceFeasible :
    Convex ℝ {v : (Fin 2 ⊕ Unit → ℝ) × (Unit → ℝ) × (Unit ⊕ Unit → Fin 2 → ℝ) × (Unit ⊕ Unit → ℝ) |
      let (ψ, x, z, q) := v; mixedCESCRSProdEcon.IsLogPriceFeasible ψ x z q} := by
  refine mixedCESCRSProdEcon.convex_setOf_isLogPriceFeasible
    (fun _ => concaveOn_cesUtility (fun g => by fin_cases g <;> norm_num)
      (by norm_num) (by norm_num))
    (fun _ => concaveOn_linearUtility _)
    (fun _ => convex_logPriceUnitCost_ces (fun g => by fin_cases g <;> norm_num)
      (by norm_num) (by norm_num) _)
    (fun _ => convex_logPriceUnitCost_linear (fun g => by fin_cases g <;> norm_num) _)

/-! ### 4. Regression witnesses for dormant CRS technologies (`unitCost = ⊤`) -/

/-- One-consumer, one-firm, one-good CRS economy with a linear utility consumer (`b ()`) and a
dormant CRS producer (`prodFn () _ = 0`). -/
def dormantCRSProdEcon : CRSProductionEconomy Unit Unit Unit where
  endowment _ _ := 1
  utility _ b := b ()
  endowment_nonneg _ _ := zero_le_one
  outputGood _ := ()
  prodFn _ _ := 0

/-- Positive and negative regression witnesses for dormant CRS technologies:
1. `unitCost` of the dormant producer equals `⊤` (not `0`),
2. `dormantCRSProdEcon` admits a strictly positive competitive equilibrium that is feasible for
   both `IsSystemGFeasible` and `IsLogPriceFeasible`,
3. no System `G` solution can assign positive output to the dormant firm. -/
theorem dormantCRSProdEcon_unitCost_top_and_feasible :
    unitCost (dormantCRSProdEcon.prodFn ()) (fun _ => 1) = ⊤ ∧
    dormantCRSProdEcon.IsSystemGFeasible (fun _ => 1) (fun _ => 1)
      (Sum.elim (fun _ _ => 0) (fun _ _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 1)) ∧
    dormantCRSProdEcon.IsLogPriceFeasible (fun _ => 0) (fun _ => 1)
      (Sum.elim (fun _ _ => 0) (fun _ _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 1)) ∧
    dormantCRSProdEcon.IsEquilibrium (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 1) ∧
    ∀ π x z q, dormantCRSProdEcon.IsSystemGFeasible π x z q → q (Sum.inl ()) = 0 := by
  have htop : unitCost (dormantCRSProdEcon.prodFn ()) (fun _ => 1) = ⊤ :=
    (unitCost_eq_top_iff _ _).2 fun _ _ => zero_lt_one
  have hutil_uc : ((1 : ℝ) : EReal) ≤ unitCost (dormantCRSProdEcon.utility ()) (fun _ => 1) := by
    refine (le_unitCost_iff_forall_mul_le (fun _ _ _ _ => by simp [dormantCRSProdEcon])
      (fun _ => zero_le_one) zero_le_one).2 fun z _ => ?_
    simp [dormantCRSProdEcon, expenditure_eq_sum]
  have hG : dormantCRSProdEcon.IsSystemGFeasible (fun _ => 1) (fun _ => 1)
      (Sum.elim (fun _ _ => 0) (fun _ _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 1)) :=
    ⟨fun _ => zero_le_one, fun _ => zero_lt_one, fun _ => zero_le_one,
      fun k _ => by cases k <;> norm_num, fun k => by cases k <;> norm_num,
      fun _ => by simp [dormantCRSProdEcon, expenditure_eq_sum],
      fun _ => by simp [dormantCRSProdEcon], fun _ => by simp [dormantCRSProdEcon],
      fun _ => htop.symm ▸ le_top, fun _ => hutil_uc,
      fun _ => by simp [dormantCRSProdEcon, CRSProductionEconomy.totalEndowment_eq_sum,
        CRSProductionEconomy.totalOutput_eq_sum],
      fun _ => le_rfl⟩
  have hL : dormantCRSProdEcon.IsLogPriceFeasible (fun _ => 0) (fun _ => 1)
      (Sum.elim (fun _ _ => 0) (fun _ _ => 1)) (Sum.elim (fun _ => 0) (fun _ => 1)) := by
    rw [dormantCRSProdEcon.isLogPriceFeasible_iff_isSystemGFeasible_exp]
    simpa only [Real.exp_zero] using hG
  have heq := dormantCRSProdEcon.isEquilibrium_of_isSystemGFeasible
    (fun _ _ _ _ _ => by simp [dormantCRSProdEcon])
    (fun _ _ _ _ _ => by simp [dormantCRSProdEcon]) hG
  refine ⟨htop, hG, hL, heq, fun π x z q h => ?_⟩
  exact le_antisymm (by simpa [dormantCRSProdEcon] using h.2.2.2.2.2.2.1 ())
    (h.2.2.2.2.1 (Sum.inl ()))

end CslibFrontierTests.GameTheory.Market.CRSProduction

/-!
# Arrow–Debreu equilibrium existence with production: checked witnesses and counterexamples

* **Diminishing-returns labor-and-good economy (`laborOutputEconomy`):** two consumers with
  non-orthant consumption sets `[-1, ∞) × [0, ∞)` (allowing negative labor supply up to `1` unit),
  fractional profit shares `1/3` and `2/3`, and a convex diminishing-returns firm `y 1 ^ 2 ≤ -y 0`;
  checks existence of a competitive equilibrium `(x, y, p)` via
  `ProductionEconomy.exists_isCompetitiveEquilibrium` with strictly positive prices, strictly
  positive firm profit, Pareto optimality, and share-weighted core membership.
* **Sharpness counterexample 1 (`reversibleTwoFirmEconomy`):** satisfies Arrow–Debreu Assumptions
  I.a, I.b (`Y ∩ ℝ_+^G = {0}`), and II except irreversibility I.c (`Y ∩ (-Y) = {0}` fails);
  attainable production is unbounded.
* **Sharpness counterexample 2 (`freeProductionEconomy`):** satisfies I.a and II–IV except no free
  production I.b (`Y ∩ ℝ_+^G = {0}` fails); no competitive equilibrium exists.
-/

namespace CslibFrontierTests.GameTheory.Market.ProductionExistence

open Cslib.GameTheory.Market
open Finset Set

section LaborOutputWitness

/-- Two-consumer, one-firm, two-good Arrow–Debreu production economy where good `0` may be supplied
as labor down to `-1` (`consumptionSet _ = [-1, ∞) × [0, ∞)`) and the firm transforms good `0` into
good `1` with diminishing returns `y 1 ^ 2 ≤ -y 0`. -/
noncomputable def laborOutputEconomy : ProductionEconomy (Fin 2) (Fin 1) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1}
  utility i x := match i with
    | 0 => x 0 + 2 * x 1
    | 1 => 2 * x 0 + x 1
  endowment i := match i with
    | 0 => ![1, 1]
    | 1 => ![1, 2]
  productionSet _ := {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0}
  share i _ := match i with
    | 0 => 1 / 3
    | 1 => 2 / 3
  share_nonneg i _ := by fin_cases i <;> norm_num
  share_sum _ := by norm_num [Fin.sum_univ_two]

private lemma isClosed_laborConsumptionSet :
    IsClosed {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1} :=
  (isClosed_Ici.preimage (continuous_apply 0)).inter (isClosed_Ici.preimage (continuous_apply 1))

private lemma convex_laborConsumptionSet :
    Convex ℝ {x : Fin 2 → ℝ | -1 ≤ x 0 ∧ 0 ≤ x 1} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hx.1, hy.1]

private lemma isClosed_diminishingProdSet :
    IsClosed {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} := by
  have hEq : {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} =
      ((fun y : Fin 2 → ℝ => y 0) ⁻¹' Iic 0) ∩
      ((fun y : Fin 2 → ℝ => (max 0 (y 1)) ^ 2 + y 0) ⁻¹' Iic 0) := by
    ext y
    simp only [mem_ofPred_eq, mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ => ⟨h0, by linarith⟩⟩
  rw [hEq]
  refine (isClosed_Iic.preimage (continuous_apply 0)).inter (isClosed_Iic.preimage ?_)
  exact ((continuous_const.max (continuous_apply 1)).pow 2).add (continuous_apply 0)

private lemma convex_diminishingProdSet :
    Convex ℝ {y : Fin 2 → ℝ | y 0 ≤ 0 ∧ (max 0 (y 1)) ^ 2 ≤ -y 0} := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.1)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.1), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hmax_le : max 0 (a * x 1 + b * y 1) ≤ a * max 0 (x 1) + b * max 0 (y 1) :=
    max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hmax_nn : 0 ≤ max 0 (a * x 1 + b * y 1) := le_max_left _ _
  have hsq_le : (max 0 (a * x 1 + b * y 1)) ^ 2 ≤ (a * max 0 (x 1) + b * max 0 (y 1)) ^ 2 :=
    pow_le_pow_left₀ hmax_nn hmax_le 2
  have hconv_sq : (a * max 0 (x 1) + b * max 0 (y 1)) ^ 2 ≤
      a * (max 0 (x 1)) ^ 2 + b * (max 0 (y 1)) ^ 2 := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (max 0 (x 1) - max 0 (y 1)))]
  have hy_lin : a * (max 0 (x 1)) ^ 2 + b * (max 0 (y 1)) ^ 2 ≤ -(a * x 0 + b * y 0) := by
    nlinarith [hx.2, hy.2]
  exact hsq_le.trans (hconv_sq.trans hy_lin)

theorem laborOutputEconomy_lns :
    ∀ i, IsLocallyNonsatiatedOn (laborOutputEconomy.consumptionSet i)
      (laborOutputEconomy.utility i) := by
  intro i x hx ε hε
  refine ⟨x + ![0, ε / 2], ⟨by simpa using hx.1, ?_⟩, fun g => ?_, ?_⟩
  · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [hx.2]
  · fin_cases g
    · simp [hε]
    · simp [abs_of_pos (half_pos hε), hε]
  · fin_cases i <;>
      · simp only [laborOutputEconomy, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith

theorem laborOutputEconomy_exists_equilibrium :
    ∃ (x : Fin 2 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      p ∈ priceSimplex (Fin 2) ∧ laborOutputEconomy.IsCompetitiveEquilibrium x y p ∧
      laborOutputEconomy.IsParetoOptimal x y ∧ laborOutputEconomy.IsInCore x y ∧
      0 < p 0 ∧ 0 < p 1 ∧ 0 < expenditure p (y 0) := by
  have htot : ∀ y : Fin 1 → Fin 2 → ℝ, ProductionEconomy.totalProduction y = y 0 := fun y => by
    ext g
    rw [ProductionEconomy.totalProduction_eq_sum]
    simp
  have hy1_le : ∀ y : Fin 2 → ℝ, y ∈ laborOutputEconomy.productionSet 0 → y 0 = 0 → y 1 ≤ 0 :=
    fun y hy hy0 => by
      have hsq : (max 0 (y 1)) ^ 2 ≤ 0 := by simpa [hy0] using hy.2
      have hm0 : max 0 (y 1) ≤ 0 := by nlinarith [le_max_left (0 : ℝ) (y 1)]
      exact (le_max_right _ _).trans hm0
  have hY_noFree : ∀ v ∈ laborOutputEconomy.aggregateProduction, (∀ g, 0 ≤ v g) → v = 0 := by
    rintro v hv_mem hv_nn
    rw [laborOutputEconomy.mem_aggregateProduction] at hv_mem
    rcases hv_mem with ⟨y, hy, rfl⟩
    rw [htot] at hv_nn ⊢
    have hv0 : y 0 0 = 0 := le_antisymm (hy 0).1 (hv_nn 0)
    have hv1 : y 0 1 = 0 := le_antisymm (hy1_le (y 0) (hy 0) hv0) (hv_nn 1)
    ext g
    fin_cases g <;> simp [hv0, hv1]
  have hY_irrev : ∀ v ∈ laborOutputEconomy.aggregateProduction,
      (-v) ∈ laborOutputEconomy.aggregateProduction → v = 0 := by
    rintro v hv_pos hv_neg
    rw [laborOutputEconomy.mem_aggregateProduction] at hv_pos hv_neg
    rcases hv_pos with ⟨y₁, hy₁, rfl⟩
    rcases hv_neg with ⟨y₂, hy₂, hneg⟩
    rw [htot] at hneg ⊢
    rw [htot] at hneg
    have hv0 : y₁ 0 0 = 0 := le_antisymm (hy₁ 0).1 (by
      have : y₂ 0 0 = -(y₁ 0 0) := (congr_fun hneg 0).symm
      linarith [(hy₂ 0).1])
    have hy20_eq : y₂ 0 0 = 0 := by
      have : y₂ 0 0 = -(y₁ 0 0) := (congr_fun hneg 0).symm
      simpa [hv0] using this
    have hv1 : y₁ 0 1 = 0 := le_antisymm (hy1_le (y₁ 0) (hy₁ 0) hv0) (by
      have : y₂ 0 1 = -(y₁ 0 1) := (congr_fun hneg 1).symm
      linarith [hy1_le (y₂ 0) (hy₂ 0) hy20_eq])
    ext g
    fin_cases g <;> simp [hv0, hv1]
  obtain ⟨x, y, p, hp_simplex, heq⟩ := laborOutputEconomy.exists_isCompetitiveEquilibrium
    (fun _ => isClosed_diminishingProdSet)
    (fun _ => convex_diminishingProdSet)
    (fun _ => ⟨le_rfl, by simp⟩)
    hY_noFree
    hY_irrev
    (fun _ => isClosed_laborConsumptionSet)
    (fun _ => convex_laborConsumptionSet)
    (fun _ => ⟨![-1, 0], fun x hx g => by
      fin_cases g
      · exact hx.1
      · exact hx.2⟩)
    (fun i => by
      fin_cases i
      · exact ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn
      · exact ((continuous_const.mul (continuous_apply 0)).add (continuous_apply 1)).continuousOn)
    (fun i x hx => by
      refine ⟨x + ![0, 1], ⟨by simpa using hx.1, ?_⟩, ?_⟩
      · simp only [Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [hx.2]
      · fin_cases i <;>
          · simp only [laborOutputEconomy, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith)
    (fun i x y _ _ hlt t ht_pos _ => by
      fin_cases i <;>
        · simp only [laborOutputEconomy, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
          nlinarith)
    (fun i => ⟨![0, 0], ⟨by norm_num, by norm_num⟩, fun g => by
      fin_cases i <;> fin_cases g <;> norm_num [laborOutputEconomy]⟩)
  have ⟨_, hsup, hdem, _, _⟩ := heq
  have ⟨hx0_feas, hx0_opt⟩ := mem_demandSetOn.1 (laborOutputEconomy.mem_demandSet.1 (hdem 0))
  have hx0_mem : x 0 ∈ laborOutputEconomy.consumptionSet 0 := hx0_feas.1
  have hp_pos : ∀ g : Fin 2, 0 < p g := fun g => by
    refine lt_of_le_of_ne (hp_simplex.1 g) ?_
    intro hpg_eq
    let x' : Fin 2 → ℝ := fun k => x 0 k + if k = g then 1 else 0
    have hx'_mem : x' ∈ laborOutputEconomy.consumptionSet 0 := by
      refine ⟨?_, ?_⟩ <;> dsimp [x'] <;> split_ifs <;> linarith [hx0_mem.1, hx0_mem.2]
    have hx'_exp : expenditure p x' ≤ laborOutputEconomy.income p y 0 := by
      have hexp_eq : expenditure p x' = expenditure p (x 0) := by
        fin_cases g <;>
          · dsimp at hpg_eq
            simp [x', expenditure_eq_sum, Fin.sum_univ_two, ← hpg_eq]
      exact hexp_eq ▸ hx0_feas.2
    have hu_lt : laborOutputEconomy.utility 0 (x 0) < laborOutputEconomy.utility 0 x' := by
      fin_cases g <;> simp [laborOutputEconomy, x']
    linarith [hx0_opt x' ⟨hx'_mem, hx'_exp⟩]
  have hp0_pos : 0 < p 0 := hp_pos 0
  have hp1_pos : 0 < p 1 := hp_pos 1
  have hprof_pos : 0 < expenditure p (y 0) := by
    let t : ℝ := p 1 / (2 * p 0)
    have ht_pos : 0 < t := div_pos hp1_pos (by linarith)
    let y' : Fin 2 → ℝ := ![-(t ^ 2), t]
    have hy'_mem : y' ∈ laborOutputEconomy.productionSet 0 := by
      refine ⟨?_, ?_⟩
      · dsimp [y']
        linarith [sq_nonneg t]
      · dsimp [y']
        rw [max_eq_right ht_pos.le]
        simp
    have hy'_exp : 0 < expenditure p y' := by
      have hmul : 2 * p 0 * t = p 1 := by
        dsimp [t]
        exact mul_div_cancel₀ (p 1) (by linarith)
      have hexp : expenditure p y' = p 1 * t / 2 := by
        simp only [y', expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        nlinarith [sq t]
      rw [hexp]
      positivity
    have hy_opt := (laborOutputEconomy.mem_supplySet.1 (hsup 0)).2 y' hy'_mem
    exact hy'_exp.trans_le hy_opt
  exact ⟨x, y, p, hp_simplex, heq, heq.isParetoOptimal laborOutputEconomy_lns,
    heq.isInCore laborOutputEconomy_lns, hp0_pos, hp1_pos, hprof_pos⟩

end LaborOutputWitness

section SharpnessCounterexamples

/-- Two-firm economy violating irreversibility `I.c` (`Y ∩ (-Y) = {0}`): firm `0` sells good `1`
for good `0` (`[-k, k]`), while firm `1` reverses the conversion (`[k, -k]`), allowing arbitrarily
large feasible production plans. -/
def reversibleTwoFirmEconomy : ProductionEconomy (Fin 1) (Fin 2) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | ∀ g, 0 ≤ x g}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  productionSet j := match j with
    | 0 => {y : Fin 2 → ℝ | y 0 + y 1 = 0 ∧ y 0 ≤ 0}
    | 1 => {y : Fin 2 → ℝ | y 0 + y 1 = 0 ∧ 0 ≤ y 0}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem reversibleTwoFirmEconomy_not_isBounded_attainableProduction :
    ¬ Bornology.IsBounded (reversibleTwoFirmEconomy.attainableProduction 0) := by
  intro hbd
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ)] at hbd
  obtain ⟨R, hR⟩ := hbd
  let k : ℝ := max 0 R + 1
  have hk_nn : 0 ≤ k := by positivity
  let x : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 0]
  let y : Fin 2 → Fin 2 → ℝ := fun j => match j with
    | 0 => ![-k, k]
    | 1 => ![k, -k]
  have hfeas : reversibleTwoFirmEconomy.IsFeasibleAllocation x y := by
    refine ⟨fun _ g => by fin_cases g <;> simp [x], fun j => ?_, fun g => ?_⟩
    · fin_cases j
      · refine ⟨by simp [y], ?_⟩
        simp only [y, Matrix.cons_val_zero]
        linarith
      · refine ⟨by simp [y], ?_⟩
        simp only [y, Matrix.cons_val_zero]
        linarith
    · have hprod : ProductionEconomy.totalProduction y g = 0 := by
        rw [ProductionEconomy.totalProduction_eq_sum, Fin.sum_univ_two]
        fin_cases g <;> simp [y]
      rw [reversibleTwoFirmEconomy.totalSupply_eq, hprod, add_zero,
        reversibleTwoFirmEconomy.totalEndowment_eq_sum]
      fin_cases g <;> simp [x, reversibleTwoFirmEconomy]
  have hy0_mem : (![-k, k] : Fin 2 → ℝ) ∈ reversibleTwoFirmEconomy.attainableProduction 0 :=
    (reversibleTwoFirmEconomy.mem_attainableProduction).2 ⟨x, y, hfeas, rfl⟩
  have hnorm_le : ‖(![-k, k] : Fin 2 → ℝ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hy0_mem
  have hk_le : k ≤ ‖(![-k, k] : Fin 2 → ℝ)‖ :=
    (Real.le_norm_self k).trans (norm_le_pi_norm (![-k, k] : Fin 2 → ℝ) 1)
  dsimp [k] at hk_le
  linarith [le_max_right (0 : ℝ) R]

/-- Single-firm economy violating no free production `I.b` (`Y ∩ ℝ_+^G = {0}`): the firm can
costlessly generate nonnegative output of any good, so profit has no maximum at any simplex price
vector and no competitive equilibrium exists. -/
def freeProductionEconomy : ProductionEconomy (Fin 1) (Fin 1) (Fin 2) where
  consumptionSet _ := {x : Fin 2 → ℝ | ∀ g, 0 ≤ x g}
  utility _ x := x 0 + x 1
  endowment _ := ![1, 1]
  productionSet _ := {y : Fin 2 → ℝ | ∀ g, 0 ≤ y g}
  share _ _ := 1
  share_nonneg _ _ := zero_le_one
  share_sum _ := by simp

theorem freeProductionEconomy_no_equilibrium :
    ∀ (x : Fin 1 → Fin 2 → ℝ) (y : Fin 1 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      p ∈ priceSimplex (Fin 2) → ¬ freeProductionEconomy.IsCompetitiveEquilibrium x y p := by
  intro x y p hp_simplex heq
  obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp_simplex
  have ⟨_, hsup_set, _, _, _⟩ := heq
  have hsup := freeProductionEconomy.mem_supplySet.1 (hsup_set 0)
  let y' : Fin 2 → ℝ := y 0 + Pi.single g₀ 1
  have hy'_mem : y' ∈ freeProductionEconomy.productionSet 0 := fun g => by
    dsimp [y']
    by_cases hg : g = g₀
    · subst hg
      simp only [Pi.single_eq_same]
      linarith [hsup.1 g]
    · simp only [Pi.single_eq_of_ne hg, add_zero]
      exact hsup.1 g
  have hexp_lt : expenditure p (y 0) < expenditure p y' := by
    have hsingle : expenditure p (Pi.single g₀ 1) = p g₀ := by
      rw [expenditure_eq_sum, Finset.sum_eq_single g₀ (fun g _ hg => by simp [hg]) (by simp)]
      simp
    have hadd : expenditure p y' = expenditure p (y 0) + expenditure p (Pi.single g₀ 1) :=
      expenditure_add p (y 0) (Pi.single g₀ 1)
    linarith
  linarith [hsup.2 y' hy'_mem]

end SharpnessCounterexamples

end CslibFrontierTests.GameTheory.Market.ProductionExistence
