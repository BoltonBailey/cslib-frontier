/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.ZeroOneFisher
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Max-flow query bound for 0/1 linear Fisher markets: checked client instances

This ordinary `module` test client imports only the public surface of
`CslibFrontier.GameTheory.Market.ZeroOneFisher` (no `import all`), certifying non-vacuous
witnesses for its query bound (a step towards Exercise 5.1 of [Vazirani2007], p. 133):

1. **Multi-layer 0/1 Fisher market (`layeredZeroOneFisher`):**
   * `3` buyers (`budget = ![3, 6, 10]`), `2` unit-supply goods (`utility = ![![1, 0], ![1, 1],
     ![0, 1]]`). Buyer `0` desires only good `0`, buyer `2` desires only good `1`, and buyer `1`
     desires both.
   * At equilibrium `p = ![9, 10]` (two distinct price layers: good `0` freezes first at
     `p 0 = (3 + 6) / 1 = 9`, then good `1` freezes at `p 1 = 10`), buyers `0` and `1` spend
     exclusively on good `0`, and buyer `2` buys good `1`.
   * Certifies `zeroOneFisherProgram_spec` with `canonicalMaxFlowOracle`: exact `IsEquilibrium`,
     exact unique prices `![9, 10]` (by `price_eq_of_isEquilibrium`), at most `2` rounds, and at
     most `4` (`2 * 3 / 2 + 1`) max-flow oracle calls.
2. **Non-unit supply & non-integral budget witness (`fractionalZeroOneFisher`):**
   * `2` buyers with non-integral budgets `![3 / 2, 7 / 2]` and `2` goods with non-unit supplies
     `![1 / 2, 2]` (`utility = ![![1, 1], ![0, 1]]`), exercising general real positive budgets and
     supplies in `zeroOneFisherProgram_spec` (exact unique equilibrium prices `![2, 2]`).
-/

public section

namespace CslibFrontierTests.GameTheory.ZeroOneFisher

open Cslib.GameTheory.Market Cslib.GameTheory.Market.LinearFisherMarket

private theorem fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private theorem fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by omega

/-! ### 1. Multi-layer 3 × 2 0/1 Fisher witness -/

/-- `3`-buyer, `2`-good unit-supply `0/1` linear Fisher market with two distinct equilibrium price
layers `p = ![9, 10]`: buyers `0` and `1` split good `0` (`3 + 6 = 9`) and buyer `2` takes good
`1` (`10`). -/
def layeredZeroOneFisher : LinearFisherMarket (Fin 3) (Fin 2) :=
  LinearFisherMarket.unitSupply ![3, 6, 10] ![![1, 0], ![1, 1], ![0, 1]]
    (fun i => by rcases fin_three_cases i with rfl | rfl | rfl <;> norm_num)
    (fun i g => by
      rcases fin_three_cases i with rfl | rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
        norm_num)

theorem layeredZeroOneFisher_isNonDegenerate : layeredZeroOneFisher.IsNonDegenerate where
  budget_pos := fun i => by
    rcases fin_three_cases i with rfl | rfl | rfl <;> simp [layeredZeroOneFisher]
  supply_pos := by simp [layeredZeroOneFisher]
  buyer_nonsatiated := by
    intro i; rcases fin_three_cases i with rfl | rfl | rfl
    · exact ⟨0, by simp [layeredZeroOneFisher]⟩
    · exact ⟨0, by simp [layeredZeroOneFisher]⟩
    · exact ⟨1, by simp [layeredZeroOneFisher]⟩
  good_desired := by
    intro g; rcases fin_two_cases g with rfl | rfl
    · exact ⟨0, by simp [layeredZeroOneFisher]⟩
    · exact ⟨2, by simp [layeredZeroOneFisher]⟩

theorem layeredZeroOneFisher_isZeroOne : layeredZeroOneFisher.IsZeroOneUtilities := by
  intro i g
  rcases fin_three_cases i with rfl | rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
    simp [layeredZeroOneFisher]

private theorem layeredZeroOneFisher_exact_eq :
    layeredZeroOneFisher.IsEquilibrium ![![1 / 3, 0], ![2 / 3, 0], ![0, 1]] ![9, 10] := by
  rw [layeredZeroOneFisher.isEquilibrium_iff_bangPerBuck
    layeredZeroOneFisher_isNonDegenerate.buyer_nonsatiated
    layeredZeroOneFisher_isNonDegenerate.good_desired]
  refine ⟨by simp [Fin.forall_fin_two], ?_, ?_, ?_, ?_⟩
  · intro i g
    rcases fin_three_cases i with rfl | rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
      norm_num
  · intro g
    rcases fin_two_cases g with rfl | rfl
    · simp [layeredZeroOneFisher, Fin.sum_univ_three]; norm_num
    · simp [layeredZeroOneFisher, Fin.sum_univ_three]
  · intro i
    rcases fin_three_cases i with rfl | rfl | rfl
    · simp [layeredZeroOneFisher, expenditure_eq_sum, Fin.sum_univ_two]; norm_num
    · simp [layeredZeroOneFisher, expenditure_eq_sum, Fin.sum_univ_two]; norm_num
    · simp [layeredZeroOneFisher, expenditure_eq_sum, Fin.sum_univ_two]
  · intro i g hpos g'
    rw [bangPerBuck_eq, bangPerBuck_eq]
    rcases fin_three_cases i with rfl | rfl | rfl <;> rcases fin_two_cases g with rfl | rfl
    · rcases fin_two_cases g' with rfl | rfl <;> simp [layeredZeroOneFisher]
    · simp at hpos
    · rcases fin_two_cases g' with rfl | rfl
      · simp [layeredZeroOneFisher]
      · simp [layeredZeroOneFisher]; norm_num
    · simp at hpos
    · simp at hpos
    · rcases fin_two_cases g' with rfl | rfl <;> simp [layeredZeroOneFisher]

/-- Witness on `layeredZeroOneFisher`: `zeroOneFisherProgram` evaluated with
`canonicalMaxFlowOracle` outputs an exact equilibrium with exact unique prices `![9, 10]`, in at
most `2` rounds and at most `4` max-flow oracle calls. -/
theorem layeredZeroOneFisher_program_witness :
    let res := layeredZeroOneFisher.zeroOneFisherProgram.eval canonicalMaxFlowOracle
    layeredZeroOneFisher.IsEquilibrium res.allocation res.price ∧
    res.price = ![9, 10] ∧
    res.rounds ≤ 2 ∧
    layeredZeroOneFisher.zeroOneFisherProgram.countQueries canonicalMaxFlowOracle ≤ 4 := by
  obtain ⟨heq, hrounds, hq⟩ :=
    zeroOneFisherProgram_spec layeredZeroOneFisher_isNonDegenerate
      layeredZeroOneFisher_isZeroOne isValidMaxFlowOracle_canonical
  have hpr : (layeredZeroOneFisher.zeroOneFisherProgram.eval canonicalMaxFlowOracle).price =
      ![9, 10] :=
    price_eq_of_isEquilibrium layeredZeroOneFisher_isNonDegenerate heq layeredZeroOneFisher_exact_eq
  exact ⟨heq, hpr, by simpa using hrounds, by simpa using hq⟩

/-! ### 2. Non-integral budget and non-unit supply boundary witness -/

/-- `2 × 2` `0/1` linear Fisher market with fractional budgets `![3 / 2, 7 / 2]` and non-unit
supplies `![1 / 2, 2]`: both goods freeze together at uniform equilibrium price `![2, 2]`, with
buyer `0` receiving `(1 / 2, 1 / 4)` and buyer `1` receiving `(0, 7 / 4)`. -/
noncomputable def fractionalZeroOneFisher : LinearFisherMarket (Fin 2) (Fin 2) where
  budget := ![3 / 2, 7 / 2]
  supply := ![1 / 2, 2]
  utility := ![![1, 1], ![0, 1]]
  budget_nonneg := by intro i; rcases fin_two_cases i with rfl | rfl <;> norm_num
  supply_nonneg := by intro g; rcases fin_two_cases g with rfl | rfl <;> norm_num
  utility_nonneg := by simp [Fin.forall_fin_two]

theorem fractionalZeroOneFisher_program_witness :
    let res := fractionalZeroOneFisher.zeroOneFisherProgram.eval canonicalMaxFlowOracle
    fractionalZeroOneFisher.IsEquilibrium res.allocation res.price ∧
    res.price = ![2, 2] ∧
    fractionalZeroOneFisher.zeroOneFisherProgram.countQueries canonicalMaxFlowOracle ≤ 4 := by
  have hnd : fractionalZeroOneFisher.IsNonDegenerate :=
    { budget_pos := by
        intro i; rcases fin_two_cases i with rfl | rfl <;> norm_num [fractionalZeroOneFisher]
      supply_pos := by
        intro g; rcases fin_two_cases g with rfl | rfl <;> norm_num [fractionalZeroOneFisher]
      buyer_nonsatiated := by
        intro i; rcases fin_two_cases i with rfl | rfl
        · exact ⟨0, by simp [fractionalZeroOneFisher]⟩
        · exact ⟨1, by simp [fractionalZeroOneFisher]⟩
      good_desired := by
        intro g; rcases fin_two_cases g with rfl | rfl
        · exact ⟨0, by simp [fractionalZeroOneFisher]⟩
        · exact ⟨1, by simp [fractionalZeroOneFisher]⟩ }
  have h01 : fractionalZeroOneFisher.IsZeroOneUtilities := by
    intro i g
    rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
      simp [fractionalZeroOneFisher]
  obtain ⟨heq, -, hq⟩ := zeroOneFisherProgram_spec hnd h01 isValidMaxFlowOracle_canonical
  have hexact :
      fractionalZeroOneFisher.IsEquilibrium ![![1 / 2, 1 / 4], ![0, 7 / 4]] ![2, 2] := by
    rw [fractionalZeroOneFisher.isEquilibrium_iff_bangPerBuck
      hnd.buyer_nonsatiated hnd.good_desired]
    refine ⟨by simp [Fin.forall_fin_two], ?_, ?_, ?_, ?_⟩
    · intro i g
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl <;>
        norm_num
    · intro g
      rcases fin_two_cases g with rfl | rfl
      · simp [fractionalZeroOneFisher, Fin.sum_univ_two]
      · simp [fractionalZeroOneFisher, Fin.sum_univ_two]; norm_num
    · intro i
      rcases fin_two_cases i with rfl | rfl <;>
        (simp [fractionalZeroOneFisher, expenditure_eq_sum, Fin.sum_univ_two]; norm_num)
    · intro i g hpos g'
      rw [bangPerBuck_eq, bangPerBuck_eq]
      rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases g with rfl | rfl
      · rcases fin_two_cases g' with rfl | rfl <;> simp [fractionalZeroOneFisher]
      · rcases fin_two_cases g' with rfl | rfl <;> simp [fractionalZeroOneFisher]
      · simp at hpos
      · rcases fin_two_cases g' with rfl | rfl <;> simp [fractionalZeroOneFisher]
  have hpr : (fractionalZeroOneFisher.zeroOneFisherProgram.eval canonicalMaxFlowOracle).price =
      ![2, 2] := price_eq_of_isEquilibrium hnd heq hexact
  exact ⟨heq, hpr, by simpa using hq⟩

end CslibFrontierTests.GameTheory.ZeroOneFisher
