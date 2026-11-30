/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.SpendingConstraint
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Spending-constraint and PLC Fisher markets: checked client instances

This ordinary `module` test client imports only the public surface of
`CslibFrontier.GameTheory.Market.SpendingConstraint` (no `import all`), certifying non-vacuous
witnesses and boundary cases for Exercises 5.3, 5.4, and 5.5 of [Vazirani2007] (pp. 133–134):

1. **Exercises 5.3(a)–(c) and 5.4 (`twoBuyerSpending`):**
   * A `2 × 2` spending-constraint market where buyer `0` has two decreasing-rate segments on good
     `0` (rates `6` and `2`, caps `4` and `4`) and one segment on good `1` (rate `4`, cap `4`),
     while buyer `1` values good `0` at rate `1` and good `1` at rate `6`.
   * At prices `p = ![4, 6]`, buyer `0` saturates her forced high-rate segment on good `0` (`$4`)
     and puts her remaining `$2` into good `1` (at threshold `α_0 = 2 / 3`), while buyer `1` spends
     all `$4` on good `1` (`α_1 = 1`).
   * Certifies `IsEquilibrium`, the Exercise 5.3(b)–(c) max-flow characterization
     (`exists_isEquilibrium_iff_isMaxRealFlow`), and Exercise 5.4 price uniqueness
     (`price_eq_of_isEquilibrium`).
2. **Exercise 5.5 fixed-point equivalence and PLC non-uniqueness (`nonUniquePLC`):**
   * A `1`-buyer (`budget = 2`), `2`-good (`supply = ![1, 1]`) separable PLC market where the buyer
     derives rate `10` on the first `1` unit of each good (`qtyCap = 1`).
   * Certifies that BOTH `![1, 1]` and `![3 / 2, 1 / 2]` are exact PLC equilibria (witnessing
     [Vazirani2007], p. 134: equilibrium prices for PLC utilities need not be unique) and that both
     are fixed points of `toSpendingConstraint` (`isEquilibriumPrice_iff_spendingFixedPoint`),
     while `![2, 1]` is not an equilibrium.
-/

public section

namespace CslibFrontierTests.GameTheory.SpendingConstraint

open Cslib.GameTheory.Market Cslib.GameTheory.Market.SpendingConstraintMarket
open Cslib.GameTheory.Market.PLCFisherMarket Cslib.Algorithms.Lean.MaxFlow

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private theorem fin_one_eq (x : Fin 1) : x = 0 := by omega

/-! ### 1. Exercises 5.3 and 5.4: two-buyer, two-good multi-segment spending-constraint market -/

/-- `2 × 2` spending-constraint market with equilibrium prices `![4, 6]`. -/
def twoBuyerSpending : SpendingConstraintMarket (Fin 2) (Fin 2) where
  budget := ![6, 4]
  supply := ![1, 1]
  segments i g :=
    match i, g with
    | 0, 0 => [⟨6, 4, by norm_num, by norm_num⟩, ⟨2, 4, by norm_num, by norm_num⟩]
    | 0, 1 => [⟨4, 4, by norm_num, by norm_num⟩]
    | 1, 0 => [⟨1, 4, by norm_num, by norm_num⟩]
    | 1, 1 => [⟨6, 4, by norm_num, by norm_num⟩]
  budget_nonneg := by simp [Fin.forall_fin_two]
  supply_nonneg := by simp [Fin.forall_fin_two]

def twoBuyerSpendingAlloc : (i : Fin 2) → twoBuyerSpending.Seg i → ℝ
  | 0, ⟨0, ⟨0, _⟩⟩ => 4
  | 0, ⟨0, ⟨1, _⟩⟩ => 0
  | 0, ⟨1, ⟨0, _⟩⟩ => 2
  | 1, ⟨0, ⟨0, _⟩⟩ => 0
  | 1, ⟨1, ⟨0, _⟩⟩ => 4

private theorem twoBuyerSpending_goodSpend_00 :
    twoBuyerSpending.goodSpend 0 (twoBuyerSpendingAlloc 0) 0 = 4 := by
  rw [goodSpend_eq]
  change ∑ k : Fin 2, twoBuyerSpendingAlloc 0 ⟨0, k⟩ = 4
  simp [Fin.sum_univ_two, twoBuyerSpendingAlloc]

private theorem twoBuyerSpending_goodSpend_01 :
    twoBuyerSpending.goodSpend 0 (twoBuyerSpendingAlloc 0) 1 = 2 := by
  rw [goodSpend_eq]
  change ∑ k : Fin 1, twoBuyerSpendingAlloc 0 ⟨1, k⟩ = 2
  simp [twoBuyerSpendingAlloc]

private theorem twoBuyerSpending_goodSpend_10 :
    twoBuyerSpending.goodSpend 1 (twoBuyerSpendingAlloc 1) 0 = 0 := by
  rw [goodSpend_eq]
  change ∑ k : Fin 1, twoBuyerSpendingAlloc 1 ⟨0, k⟩ = 0
  simp [twoBuyerSpendingAlloc]

private theorem twoBuyerSpending_goodSpend_11 :
    twoBuyerSpending.goodSpend 1 (twoBuyerSpendingAlloc 1) 1 = 4 := by
  rw [goodSpend_eq]
  change ∑ k : Fin 1, twoBuyerSpendingAlloc 1 ⟨1, k⟩ = 4
  simp [twoBuyerSpendingAlloc]

private theorem twoBuyerSpending_sum_0 :
    ∑ seg : twoBuyerSpending.Seg 0, twoBuyerSpendingAlloc 0 seg = 6 := by
  rw [← twoBuyerSpending.sum_goodSpend_eq_sum, Fin.sum_univ_two,
    twoBuyerSpending_goodSpend_00, twoBuyerSpending_goodSpend_01]
  norm_num

private theorem twoBuyerSpending_sum_1 :
    ∑ seg : twoBuyerSpending.Seg 1, twoBuyerSpendingAlloc 1 seg = 4 := by
  rw [← twoBuyerSpending.sum_goodSpend_eq_sum, Fin.sum_univ_two,
    twoBuyerSpending_goodSpend_10, twoBuyerSpending_goodSpend_11]
  norm_num

theorem twoBuyerSpending_isEquilibrium :
    twoBuyerSpending.IsEquilibrium twoBuyerSpendingAlloc ![4, 6] := by
  have hp : ∀ g : Fin 2, 0 < (![4, 6] : Fin 2 → ℝ) g := by simp [Fin.forall_fin_two]
  refine ⟨hp, fun i => ?_, fun i => ?_, fun g => ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · refine IsThresholdSpending.isOptimalSpending (α := 2 / 3) ⟨⟨?_, ?_⟩, by norm_num, ?_, ?_, ?_⟩
      · rintro ⟨g, k⟩
        rcases fin_two_cases g with rfl | rfl
        · fin_cases k <;> simp [twoBuyerSpendingAlloc, segCap_eq, twoBuyerSpending]
        · fin_cases k
          simp only [twoBuyerSpendingAlloc, segCap_eq, twoBuyerSpending]
          norm_num
      · rw [twoBuyerSpending_sum_0]; simp [twoBuyerSpending]
      · rintro ⟨g, k⟩ hgt
        rcases fin_two_cases g with rfl | rfl
        · fin_cases k
          · simp [twoBuyerSpendingAlloc, segCap_eq, twoBuyerSpending]
          · exfalso
            simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hgt
            norm_num at hgt
        · fin_cases k
          exfalso
          simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hgt
          norm_num at hgt
      · rintro ⟨g, k⟩ hlt
        rcases fin_two_cases g with rfl | rfl
        · fin_cases k
          · exfalso
            simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hlt
            norm_num at hlt
          · simp [twoBuyerSpendingAlloc]
        · fin_cases k
          exfalso
          simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hlt
          norm_num at hlt
      · intro _; rw [twoBuyerSpending_sum_0]; simp [twoBuyerSpending]
    · refine IsThresholdSpending.isOptimalSpending (α := 1) ⟨⟨?_, ?_⟩, by norm_num, ?_, ?_, ?_⟩
      · rintro ⟨g, k⟩
        rcases fin_two_cases g with rfl | rfl <;> fin_cases k <;>
          simp [twoBuyerSpendingAlloc, segCap_eq, twoBuyerSpending]
      · rw [twoBuyerSpending_sum_1]; simp [twoBuyerSpending]
      · rintro ⟨g, k⟩ hgt
        rcases fin_two_cases g with rfl | rfl <;> fin_cases k <;>
          (exfalso
           simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hgt
           norm_num at hgt)
      · rintro ⟨g, k⟩ hlt
        rcases fin_two_cases g with rfl | rfl
        · fin_cases k; simp [twoBuyerSpendingAlloc]
        · fin_cases k
          exfalso
          simp only [segBpb_eq, SpendingConstraintMarket.segRate_eq, twoBuyerSpending] at hlt
          norm_num at hlt
      · intro _; rw [twoBuyerSpending_sum_1]; simp [twoBuyerSpending]
  · rcases fin_two_cases i with rfl | rfl
    · rw [twoBuyerSpending_sum_0]; simp [twoBuyerSpending]
    · rw [twoBuyerSpending_sum_1]; simp [twoBuyerSpending]
  · rcases fin_two_cases g with rfl | rfl
    · rw [Fin.sum_univ_two, twoBuyerSpending_goodSpend_00, twoBuyerSpending_goodSpend_10]
      simp [twoBuyerSpending]
    · rw [Fin.sum_univ_two, twoBuyerSpending_goodSpend_01, twoBuyerSpending_goodSpend_11]
      simp [twoBuyerSpending]; norm_num

/-- **Exercise 5.3(b)–(c) and Exercise 5.4 witness:** `![4, 6]` passes the max-flow equilibrium
test, and any equilibrium price vector of `twoBuyerSpending` must equal `![4, 6]`. -/
theorem twoBuyerSpending_maxFlow_and_unique :
    IsMaxRealFlow (twoBuyerSpending.spendingFlowNetwork ![4, 6]) .source .sink
      (∑ i : Fin 2, twoBuyerSpending.remBudget ![4, 6] i) ∧
    ∀ s' p', twoBuyerSpending.IsEquilibrium s' p' → p' = ![4, 6] := by
  have hp : ∀ g : Fin 2, 0 < (![4, 6] : Fin 2 → ℝ) g := by simp [Fin.forall_fin_two]
  have hmf := ((twoBuyerSpending.exists_isEquilibrium_iff_isMaxRealFlow hp).1
    ⟨twoBuyerSpendingAlloc, twoBuyerSpending_isEquilibrium⟩).2.2
  refine ⟨hmf, fun s' p' heq' => ?_⟩
  refine price_eq_of_isEquilibrium (by simp [twoBuyerSpending, Fin.forall_fin_two]) (fun i => ?_)
    heq' twoBuyerSpending_isEquilibrium
  rcases fin_two_cases i with rfl | rfl
  · rw [posRateCapSum_eq, Fintype.sum_sigma, Fin.sum_univ_two]
    change _ ≤ (∑ k : Fin 2, _) + (∑ k : Fin 1, _)
    simp only [SpendingConstraintMarket.segRate_eq, segCap_eq, twoBuyerSpending,
      Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
  · rw [posRateCapSum_eq, Fintype.sum_sigma, Fin.sum_univ_two]
    change _ ≤ (∑ k : Fin 1, _) + (∑ k : Fin 1, _)
    simp only [SpendingConstraintMarket.segRate_eq, segCap_eq, twoBuyerSpending,
      Fin.sum_univ_one]
    norm_num

/-! ### 2. Exercise 5.5: PLC fixed-point characterization and non-uniqueness witness -/

/-- `1`-buyer (`budget = 2`), `2`-good (`supply = ![1, 1]`) separable PLC Fisher market where the
buyer values the first `1` unit of each good at marginal utility `10`. Both `![1, 1]` and
`![3 / 2, 1 / 2]` are exact PLC equilibria (witnessing non-uniqueness of PLC equilibrium prices,
[Vazirani2007], p. 134), and both are fixed points of `toSpendingConstraint`. -/
def nonUniquePLC : PLCFisherMarket (Fin 1) (Fin 2) where
  budget := ![2]
  supply := ![1, 1]
  segments _ _ := [⟨10, 1, by norm_num, by norm_num⟩]
  budget_nonneg := by simp
  supply_nonneg := by simp [Fin.forall_fin_two]

def nonUniquePLCAlloc : (i : Fin 1) → nonUniquePLC.Seg i → ℝ := fun _ _ => 1

theorem nonUniquePLC_isEquilibrium_of_sum_eq_two {p : Fin 2 → ℝ} (hp : ∀ g, 0 < p g)
    (hsum : p 0 + p 1 = 2) :
    nonUniquePLC.IsEquilibrium nonUniquePLCAlloc p := by
  refine ⟨hp, fun i => ?_, fun i => ?_, fun g => ?_⟩
  · rw [fin_one_eq i]
    refine ⟨⟨fun seg => ⟨by simp [nonUniquePLCAlloc], ?_⟩, ?_⟩, fun x' hx' => ?_⟩
    · rw [PLCFisherMarket.segQtyCap_eq]
      rcases seg with ⟨g, k⟩
      rcases fin_two_cases g with rfl | rfl <;> fin_cases k <;>
        simp [nonUniquePLCAlloc, nonUniquePLC]
    · rw [Fintype.sum_sigma, Fin.sum_univ_two]
      change (∑ _ : Fin 1, _) + (∑ _ : Fin 1, _) ≤ _
      simp only [Fin.sum_univ_one, nonUniquePLCAlloc, nonUniquePLC, mul_one, Matrix.cons_val_zero]
      linarith
    · rw [PLCFisherMarket.bundleUtility_eq, PLCFisherMarket.bundleUtility_eq, Fintype.sum_sigma,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : x' ⟨0, ⟨0, by simp [nonUniquePLC]⟩⟩ ≤ 1 := by
        have h := (hx'.1 ⟨0, ⟨0, by simp [nonUniquePLC]⟩⟩).2
        rw [PLCFisherMarket.segQtyCap_eq] at h
        simpa [nonUniquePLC] using h
      have h1 : x' ⟨1, ⟨0, by simp [nonUniquePLC]⟩⟩ ≤ 1 := by
        have h := (hx'.1 ⟨1, ⟨0, by simp [nonUniquePLC]⟩⟩).2
        rw [PLCFisherMarket.segQtyCap_eq] at h
        simpa [nonUniquePLC] using h
      change (∑ k : Fin 1, _) + (∑ k : Fin 1, _) ≤ (∑ k : Fin 1, _) + (∑ k : Fin 1, _)
      simp only [Fin.sum_univ_one, PLCFisherMarket.segRate_eq, nonUniquePLCAlloc, nonUniquePLC,
        mul_one]
      change (10 : ℝ) * x' ⟨0, ⟨0, by simp [nonUniquePLC]⟩⟩ +
        10 * x' ⟨1, ⟨0, by simp [nonUniquePLC]⟩⟩ ≤ 10 + 10
      linarith
  · rw [fin_one_eq i, Fintype.sum_sigma, Fin.sum_univ_two]
    change (∑ _ : Fin 1, _) + (∑ _ : Fin 1, _) = _
    simp only [Fin.sum_univ_one, nonUniquePLCAlloc, nonUniquePLC, mul_one, Matrix.cons_val_zero]
    exact hsum
  · rw [Fin.sum_univ_one, PLCFisherMarket.goodQty_eq]
    rcases fin_two_cases g with rfl | rfl <;>
      (change (∑ _ : Fin 1, _) = _; simp [nonUniquePLC, nonUniquePLCAlloc])

/-- **Exercise 5.5 witness:** `![1, 1]` and `![3 / 2, 1 / 2]` are two distinct PLC equilibrium
price vectors of `nonUniquePLC`, both are fixed points of `toSpendingConstraint`, and `![2, 1]`
fails to be a PLC equilibrium (and therefore fails to be a spending-constraint fixed point). -/
theorem nonUniquePLC_fixedPoint_and_nonuniqueness :
    (![1, 1] : Fin 2 → ℝ) ≠ ![3 / 2, 1 / 2] ∧
    (∃ s, (nonUniquePLC.toSpendingConstraint ![1, 1]).IsEquilibrium s ![1, 1]) ∧
    (∃ s, (nonUniquePLC.toSpendingConstraint ![3 / 2, 1 / 2]).IsEquilibrium s ![3 / 2, 1 / 2]) ∧
    ¬ ∃ x, nonUniquePLC.IsEquilibrium x ![2, 1] := by
  have hp1 : ∀ g : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) g := by simp [Fin.forall_fin_two]
  have hp2 : ∀ g : Fin 2, 0 < (![3 / 2, 1 / 2] : Fin 2 → ℝ) g := by
    intro g; rcases fin_two_cases g with rfl | rfl <;> norm_num
  have hne : (![1, 1] : Fin 2 → ℝ) ≠ ![3 / 2, 1 / 2] := by
    intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero] at h0
    norm_num at h0
  have heq1 : ∃ x, nonUniquePLC.IsEquilibrium x ![1, 1] :=
    ⟨nonUniquePLCAlloc, nonUniquePLC_isEquilibrium_of_sum_eq_two hp1 (by norm_num)⟩
  have heq2 : ∃ x, nonUniquePLC.IsEquilibrium x ![3 / 2, 1 / 2] :=
    ⟨nonUniquePLCAlloc, nonUniquePLC_isEquilibrium_of_sum_eq_two hp2 (by norm_num)⟩
  refine ⟨hne,
    (nonUniquePLC.isEquilibriumPrice_iff_spendingFixedPoint hp1).1 heq1,
    (nonUniquePLC.isEquilibriumPrice_iff_spendingFixedPoint hp2).1 heq2, ?_⟩
  rintro ⟨x, hx⟩
  have hfp := (nonUniquePLC.isEquilibriumPrice_iff_spendingFixedPoint (by
    simp [Fin.forall_fin_two])).1 ⟨x, hx⟩
  obtain ⟨s, hs⟩ := hfp
  have hsum := hs.sum_price_mul_supply
  rw [Fin.sum_univ_two, Fin.sum_univ_one] at hsum
  simp only [PLCFisherMarket.toSpendingConstraint_supply,
    PLCFisherMarket.toSpendingConstraint_budget, nonUniquePLC, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one] at hsum
  norm_num at hsum

end CslibFrontierTests.GameTheory.SpendingConstraint
