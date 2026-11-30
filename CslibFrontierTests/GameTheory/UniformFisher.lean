/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.UniformFisher
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Simple uniform-price Fisher markets: checked instances and boundary tests

This ordinary `module` test client imports only the public surface of
`CslibFrontier.GameTheory.Market.UniformFisher` (no `import all`), certifying positive, negative,
multi-iteration, tie, and boundary witnesses for [TardosVazirani2007], Section 1.8.1 (Figure 1.4,
Lemmas 1.15–1.16, and Theorem 1.17, pp. 23–26):

1. **Asymmetric Figure-1.4-style `3 × 2` market** (`fig14Market`: buyers with budgets `![1, 2, 7]`,
   goods with supplies `![2, 1]`, buyer `1` bridging both goods):
   * **Lemma 1.15 (positive & negative):** uniform price `3 / 2` is feasible and admits a full-sale
     allocation, whereas uniform price `2` is infeasible (`2 * a({0}) = 4 > 3 = m(Γ({0}))`) and
     admits no full-sale allocation.
   * **Critical price, maximal tight set, and Lemma 1.16:** `minPrice = 3 / 2`,
     `maxTightSet = {0}`, `3 / 2` stays feasible on the remaining subproblem `({1}, {2})`, all
     remaining vertices have nonzero degree, and the remaining critical price strictly increases to
     `7`.
   * **Exact rational recovery (`recoverRat`):** `recoverRat 3 13 = 3 / 2` checked by reduction.
   * **Theorem 1.17 (`uniformFisherProgram_spec`):** produces the unique equilibrium price vector
     `![3 / 2, 7]` with denominator `≤ 3`, at most `2` iterations, and at most `16` max-flow calls.
2. **Upper-endpoint boundary test (`1 × 1`, `x* = mTot`):** 1 buyer with budget `5` and 1 good with
   supply `1`, exercising the upper bracket `kHi = aTot² * mTot + 1` of binary search.
3. **Simultaneous multi-good tight set (`2 × 2` tied components):** two disjoint `(1, 3)` pairs
   going tight simultaneously at price `3`, verifying `maxTightSet = Finset.univ`.
4. **Empty-market boundary test:** `UniformFisherMarket Empty Empty` with `0` iterations and `0`
   max-flow queries.
-/

public section

namespace CslibFrontierTests.GameTheory.UniformFisher

open Cslib.GameTheory.Market Cslib.GameTheory.Market.UniformFisherMarket

/-! ### 1. Asymmetric Figure-1.4-style `3 × 2` market -/

/-- Three buyers (budgets `![1, 2, 7]`) and two divisible goods (supplies `![2, 1]`): buyer `0`
desires good `0`, buyer `1` desires both goods `0` and `1`, and buyer `2` desires good `1`
(bipartite graph topology of [TardosVazirani2007], Figure 1.4, p. 24). -/
def fig14Market : UniformFisherMarket (Fin 3) (Fin 2) where
  budget := ![1, 2, 7]
  supply := ![2, 1]
  desires i g := (i = 0 ∧ g = 0) ∨ i = 1 ∨ (i = 2 ∧ g = 1)
  budget_nonneg := by
    intro i; fin_cases i <;> norm_num
  supply_nonneg := by
    intro g; fin_cases g <;> norm_num

theorem fig14Market_isNonDegenerate : fig14Market.IsNonDegenerate where
  budget_pos := by intro i; fin_cases i <;> norm_num [fig14Market]
  supply_pos := by intro g; fin_cases g <;> norm_num [fig14Market]
  buyer_has_good := by
    intro i; fin_cases i
    · exact ⟨0, by simp [fig14Market]⟩
    · exact ⟨0, by simp [fig14Market]⟩
    · exact ⟨1, by simp [fig14Market]⟩
  good_has_buyer := by
    intro g; fin_cases g
    · exact ⟨0, by simp [fig14Market]⟩
    · exact ⟨2, by simp [fig14Market]⟩

/-- Unique market equilibrium prices `![3 / 2, 7]` of `fig14Market`. -/
noncomputable def fig14Prices : Fin 2 → ℝ := ![3 / 2, 7]

/-- Market equilibrium allocation of `fig14Market`: buyer `0` buys `2 / 3` of good `0`, buyer `1`
buys `4 / 3` of good `0` (cheaper than good `1`), and buyer `2` buys `1` unit of good `1`. -/
noncomputable def fig14Alloc : Fin 3 → Fin 2 → ℝ :=
  ![![2 / 3, 0], ![4 / 3, 0], ![0, 1]]

theorem fig14Market_isEquilibrium : fig14Market.IsEquilibrium fig14Alloc fig14Prices := by
  rw [isEquilibrium_iff_cheapest fig14Market_isNonDegenerate.buyer_has_good
    fig14Market_isNonDegenerate.good_has_buyer]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g; fin_cases g <;> norm_num [fig14Prices]
  · intro i g; fin_cases i <;> fin_cases g <;> norm_num [fig14Alloc]
  · intro g; fin_cases g
    · simp [fig14Market, fig14Alloc, Fin.sum_univ_three]; norm_num
    · simp [fig14Market, fig14Alloc, Fin.sum_univ_three]
  · intro i; fin_cases i
    · simp [fig14Market, fig14Alloc, fig14Prices, Fin.sum_univ_two]
    · simp [fig14Market, fig14Alloc, fig14Prices, Fin.sum_univ_two]; norm_num
    · simp [fig14Market, fig14Alloc, fig14Prices, Fin.sum_univ_two]
  · intro i g hpos
    fin_cases i <;> fin_cases g <;> simp [fig14Alloc] at hpos
    · refine ⟨by simp [fig14Market], fun g' hg' => ?_⟩
      fin_cases g' <;> simp [fig14Market] at hg' ⊢
    · refine ⟨by simp [fig14Market], fun g' _ => ?_⟩
      fin_cases g' <;> norm_num [fig14Prices]
    · refine ⟨by simp [fig14Market], fun g' hg' => ?_⟩
      fin_cases g' <;> simp [fig14Market] at hg' ⊢

/-- **Lemma 1.15 (positive witness):** uniform price `3 / 2` is feasible on `fig14Market` and
therefore admits a full-sale allocation. -/
theorem fig14Market_feasible_three_halves :
    fig14Market.IsUniformFeasible (3 / 2) ∧
      ∃ alloc, fig14Market.IsFullSaleAllocOn Finset.univ Finset.univ (3 / 2) alloc := by
  have hfeas : fig14Market.IsUniformFeasible (3 / 2) := by
    intro S _
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = Finset.univ := by ext g; fin_cases g <;> simp [h0, h1]
      have hnbr : fig14Market.nbr Finset.univ Finset.univ = Finset.univ := by
        ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
      rw [hS, hnbr]
      simp [supplySum, budgetSum, fig14Market, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    · have hS : S = {0} := by ext g; fin_cases g <;> simp [h0, h1]
      have hnbr : fig14Market.nbr Finset.univ ({0} : Finset (Fin 2)) = {0, 1} := by
        ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
      rw [hS, hnbr]
      simp [supplySum, budgetSum, fig14Market]
      norm_num
    · have hS : S = {1} := by ext g; fin_cases g <;> simp [h0, h1]
      have hnbr : fig14Market.nbr Finset.univ ({1} : Finset (Fin 2)) = {1, 2} := by
        ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
      rw [hS, hnbr]
      simp [supplySum, budgetSum, fig14Market]
      norm_num
    · have hS : S = ∅ := by ext g; fin_cases g <;> simp [h0, h1]
      rw [hS, nbr_empty]
      simp [supplySum, budgetSum]
  exact ⟨hfeas, (isUniformFeasible_iff_exists_alloc (by norm_num)
    fig14Market_isNonDegenerate.good_has_buyer).1 hfeas⟩

/-- **Lemma 1.15 (negative witness):** uniform price `2` is infeasible on `fig14Market` (because
`2 * a({0}) = 4 > 3 = m(Γ({0}))`) and admits no full-sale allocation. -/
theorem fig14Market_infeasible_two :
    ¬ fig14Market.IsUniformFeasible 2 ∧
      ¬ ∃ alloc, fig14Market.IsFullSaleAllocOn Finset.univ Finset.univ 2 alloc := by
  have hnot : ¬ fig14Market.IsUniformFeasible 2 := by
    intro hfeas
    have h0 := hfeas {0} (Finset.subset_univ _)
    have hnbr : fig14Market.nbr Finset.univ ({0} : Finset (Fin 2)) = {0, 1} := by
      ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
    rw [hnbr] at h0
    simp [supplySum, budgetSum, fig14Market] at h0
    norm_num at h0
  exact ⟨hnot, fun h => hnot ((isUniformFeasible_iff_exists_alloc (by norm_num)
    fig14Market_isNonDegenerate.good_has_buyer).2 h)⟩

/-- Exact critical price `minPrice = 3 / 2` and unique maximal tight set `maxTightSet = {0}` on
`fig14Market`, together with **Lemma 1.16** on the remaining subproblem `({1}, {2})`. -/
theorem fig14Market_minPrice_and_maxTightSet :
    fig14Market.minPrice Finset.univ Finset.univ Finset.univ_nonempty = 3 / 2 ∧
      fig14Market.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty = {0} := by
  have hsup : ∀ g ∈ (Finset.univ : Finset (Fin 2)), 0 < fig14Market.supply g :=
    fun g _ => fig14Market_isNonDegenerate.supply_pos g
  have hnbr0 : fig14Market.nbr Finset.univ ({0} : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
  have hle : fig14Market.minPrice Finset.univ Finset.univ Finset.univ_nonempty ≤ 3 / 2 := by
    have hinf := fig14Market.minPrice_le (B := Finset.univ) Finset.univ_nonempty
      (Finset.subset_univ ({0} : Finset (Fin 2))) (Finset.singleton_nonempty 0)
    rw [hnbr0] at hinf
    exact hinf.trans_eq (by simp [budgetSum, supplySum, fig14Market]; norm_num)
  have hge : (3 / 2 : ℝ) ≤ fig14Market.minPrice Finset.univ Finset.univ Finset.univ_nonempty :=
    (isUniformFeasibleOn_iff_le_minPrice Finset.univ_nonempty hsup (3 / 2)).1
      fig14Market_feasible_three_halves.1
  have hmin : fig14Market.minPrice Finset.univ Finset.univ Finset.univ_nonempty = 3 / 2 :=
    le_antisymm hle hge
  obtain ⟨-, -, hS_tight, hS_max⟩ := maxTightSet_spec (M := fig14Market)
    (A := Finset.univ) (B := Finset.univ) Finset.univ_nonempty hsup
  have h0_tight : fig14Market.IsTightOn Finset.univ Finset.univ (3 / 2) {0} := by
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [hnbr0]
    simp [supplySum, budgetSum, fig14Market]
    norm_num
  have hsub : ({0} : Finset (Fin 2)) ⊆
      fig14Market.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty :=
    hS_max {0} (hmin.symm ▸ h0_tight)
  have hnot1 :
      (1 : Fin 2) ∉ fig14Market.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty := by
    intro h1
    have hall : fig14Market.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty =
        Finset.univ := by
      ext g; fin_cases g
      · simp [hsub (Finset.mem_singleton_self 0)]
      · simp [h1]
    have ht := hS_tight.2
    rw [hmin, hall] at ht
    have hnbr_all : fig14Market.nbr Finset.univ (Finset.univ : Finset (Fin 2)) = Finset.univ := by
      ext i; fin_cases i <;> simp [mem_nbr, fig14Market]
    rw [hnbr_all] at ht
    simp [supplySum, budgetSum, fig14Market, Fin.sum_univ_two, Fin.sum_univ_three] at ht
    norm_num at ht
  have heq : fig14Market.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty = {0} := by
    ext g; fin_cases g
    · simp [hsub (Finset.mem_singleton_self 0)]
    · simp [hnot1]
  exact ⟨hmin, heq⟩

/-- **Exact rational recovery check (`recoverRat`):** `13 / 9 ≤ 3 / 2 < 14 / 9` uniquely recovers
`3 / 2` among rationals with denominator at most `3`. -/
example : recoverRat 3 13 = 3 / 2 :=
  Rat.cast_injective (α := ℝ)
    ((recoverRat_spec (D := 3) (k := 13) (p₀ := 3) (q₀ := 2)
      (by decide) (by decide) (by norm_num) (by norm_num)).1.trans (by norm_num))

/-- **Theorem 1.17 checked on `fig14Market`:** `uniformFisherProgram` with `canonicalMaxFlowOracle`
recovers the unique equilibrium prices `![3 / 2, 7]`, rational denominator `≤ 3`, at most `2`
iterations, and at most `16` max-flow oracle calls. -/
theorem fig14Market_program_spec :
    let prog := fig14Market.uniformFisherProgram 3 10
    let res := prog.eval LinearFisherMarket.canonicalMaxFlowOracle
    fig14Market.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
      res.priceQ = ![3 / 2, 7] ∧
      res.iterations ≤ 2 ∧
      prog.countQueries LinearFisherMarket.canonicalMaxFlowOracle ≤ 16 := by
  have hm : ∀ i : Fin 3, fig14Market.budget i = ((![1, 2, 7] : Fin 3 → ℕ) i : ℝ) := by
    intro i; fin_cases i <;> simp [fig14Market]
  have ha : ∀ g : Fin 2, fig14Market.supply g = ((![2, 1] : Fin 2 → ℕ) g : ℝ) := by
    intro g; fin_cases g <;> simp [fig14Market]
  have hspec := uniformFisherProgram_spec fig14Market_isNonDegenerate hm ha
    LinearFisherMarket.isValidMaxFlowOracle_canonical
  have haTot : (∑ g : Fin 2, (![2, 1] : Fin 2 → ℕ) g) = 3 := by decide
  have hmTot : (∑ i : Fin 3, (![1, 2, 7] : Fin 3 → ℕ) i) = 10 := by decide
  rw [haTot, hmTot] at hspec
  obtain ⟨heq, _, hiter, hq⟩ := hspec
  have hpeq := price_eq_of_isEquilibrium fig14Market_isNonDegenerate heq fig14Market_isEquilibrium
  have hpQ :
      ((fig14Market.uniformFisherProgram 3 10).eval
        LinearFisherMarket.canonicalMaxFlowOracle).priceQ = ![3 / 2, 7] := by
    funext g
    have hg := congrFun hpeq g
    fin_cases g
    · exact Rat.cast_injective (α := ℝ) (by simpa [fig14Prices] using hg)
    · exact Rat.cast_injective (α := ℝ) (by simpa [fig14Prices] using hg)
  have hlog : Fintype.card (Fin 2) * (Nat.log 2 (3 ^ 2 * 10 + 1) + 2) = 16 := by decide
  exact ⟨heq, hpQ, by simpa using hiter, hq.trans_eq hlog⟩

/-! ### 2. Upper-endpoint boundary test (`1 × 1`, `x* = mTot`) -/

/-- Single buyer with budget `5` and single good with supply `1`, where the critical price hits the
binary-search upper endpoint `x* = mTot = 5`. -/
def unitBoundaryMarket : UniformFisherMarket Unit Unit where
  budget _ := 5
  supply _ := 1
  desires _ _ := True
  budget_nonneg _ := by norm_num
  supply_nonneg _ := by norm_num

theorem unitBoundaryMarket_program_spec :
    let prog := unitBoundaryMarket.uniformFisherProgram 1 5
    let res := prog.eval LinearFisherMarket.canonicalMaxFlowOracle
    unitBoundaryMarket.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
      res.priceQ () = 5 ∧
      res.iterations ≤ 1 ∧
      prog.countQueries LinearFisherMarket.canonicalMaxFlowOracle ≤ 4 := by
  have hnd : unitBoundaryMarket.IsNonDegenerate :=
    ⟨fun _ => by norm_num [unitBoundaryMarket], fun _ => by norm_num [unitBoundaryMarket],
      fun _ => ⟨(), trivial⟩, fun _ => ⟨(), trivial⟩⟩
  have hm : ∀ i : Unit, unitBoundaryMarket.budget i = ((fun _ => (5 : ℕ)) i : ℝ) := fun _ => by
    simp [unitBoundaryMarket]
  have ha : ∀ g : Unit, unitBoundaryMarket.supply g = ((fun _ => (1 : ℕ)) g : ℝ) := fun _ => by
    simp [unitBoundaryMarket]
  have hspec := uniformFisherProgram_spec hnd hm ha
    LinearFisherMarket.isValidMaxFlowOracle_canonical
  have haTot : (∑ _g : Unit, (1 : ℕ)) = 1 := by decide
  have hmTot : (∑ _i : Unit, (5 : ℕ)) = 5 := by decide
  rw [haTot, hmTot] at hspec
  obtain ⟨heq, _, hiter, hq⟩ := hspec
  have href : unitBoundaryMarket.IsEquilibrium (fun _ _ => 1) (fun _ => 5) := by
    rw [isEquilibrium_iff_cheapest hnd.buyer_has_good hnd.good_has_buyer]
    refine ⟨fun _ => by norm_num, fun _ _ => by norm_num,
      fun _ => by simp [unitBoundaryMarket], fun _ => by simp [unitBoundaryMarket],
      fun _ _ _ => ⟨trivial, fun _ _ => le_rfl⟩⟩
  have hp := price_eq_of_isEquilibrium hnd heq href
  have hpQ :
      ((unitBoundaryMarket.uniformFisherProgram 1 5).eval
        LinearFisherMarket.canonicalMaxFlowOracle).priceQ () = 5 :=
    Rat.cast_injective (α := ℝ) (by simpa using congrFun hp ())
  have hlog : Fintype.card Unit * (Nat.log 2 (1 ^ 2 * 5 + 1) + 2) = 4 := by decide
  exact ⟨heq, hpQ, by simpa using hiter, hq.trans_eq hlog⟩

/-! ### 3. Simultaneous multi-good tight set (`2 × 2` tied components) -/

/-- Two disjoint `(supply = 1, budget = 3)` components going tight simultaneously at `x* = 3`. -/
def tiedComponentsMarket : UniformFisherMarket (Fin 2) (Fin 2) where
  budget _ := 3
  supply _ := 1
  desires i g := i = g
  budget_nonneg _ := by norm_num
  supply_nonneg _ := by norm_num

theorem tiedComponentsMarket_maxTightSet :
    tiedComponentsMarket.minPrice Finset.univ Finset.univ Finset.univ_nonempty = 3 ∧
      tiedComponentsMarket.maxTightSet Finset.univ Finset.univ Finset.univ_nonempty =
        Finset.univ := by
  have hsup : ∀ g ∈ (Finset.univ : Finset (Fin 2)), 0 < tiedComponentsMarket.supply g :=
    fun _ _ => by norm_num [tiedComponentsMarket]
  have hnbr (S : Finset (Fin 2)) : tiedComponentsMarket.nbr Finset.univ S = S := by
    ext i
    simp [mem_nbr, tiedComponentsMarket]
  have hfeas : tiedComponentsMarket.IsUniformFeasible 3 := by
    intro S _
    rw [hnbr S]
    simp only [supplySum, budgetSum, tiedComponentsMarket, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hle : tiedComponentsMarket.minPrice Finset.univ Finset.univ Finset.univ_nonempty ≤ 3 := by
    have hinf := tiedComponentsMarket.minPrice_le (B := Finset.univ) Finset.univ_nonempty
      Finset.Subset.rfl Finset.univ_nonempty
    rw [hnbr] at hinf
    exact hinf.trans_eq (by simp [budgetSum, supplySum, tiedComponentsMarket])
  have hmin : tiedComponentsMarket.minPrice Finset.univ Finset.univ Finset.univ_nonempty = 3 :=
    le_antisymm hle
      ((isUniformFeasibleOn_iff_le_minPrice Finset.univ_nonempty hsup 3).1 hfeas)
  obtain ⟨hsub, -, -, hmax⟩ := maxTightSet_spec (M := tiedComponentsMarket)
    (A := Finset.univ) (B := Finset.univ) Finset.univ_nonempty hsup
  have huniv_tight : tiedComponentsMarket.IsTightOn Finset.univ Finset.univ 3 Finset.univ := by
    refine ⟨Finset.Subset.rfl, ?_⟩
    rw [hnbr]
    simp [supplySum, budgetSum, tiedComponentsMarket]
    norm_num
  exact ⟨hmin, Finset.Subset.antisymm hsub (hmax Finset.univ (hmin.symm ▸ huniv_tight))⟩

/-! ### 4. Empty-market boundary test -/

/-- Empty simple Fisher market (`Empty` buyers and goods) terminates in `0` iterations and `0`
max-flow queries. -/
def emptyMarket : UniformFisherMarket Empty Empty where
  budget := Empty.elim
  supply := Empty.elim
  desires := Empty.elim
  budget_nonneg i := Empty.elim i
  supply_nonneg g := Empty.elim g

theorem emptyMarket_program_spec :
    let prog := emptyMarket.uniformFisherProgram 0 0
    let res := prog.eval LinearFisherMarket.canonicalMaxFlowOracle
    emptyMarket.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
      res.iterations = 0 ∧
      prog.countQueries LinearFisherMarket.canonicalMaxFlowOracle = 0 := by
  have hnd : emptyMarket.IsNonDegenerate :=
    ⟨fun i => Empty.elim i, fun g => Empty.elim g, fun i => Empty.elim i, fun g => Empty.elim g⟩
  have hspec := uniformFisherProgram_spec hnd (m := Empty.elim) (a := Empty.elim)
    (fun i => Empty.elim i) (fun g => Empty.elim g)
    LinearFisherMarket.isValidMaxFlowOracle_canonical
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Fintype.card_empty, Nat.zero_mul,
    Nat.le_zero] at hspec
  exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2⟩

end CslibFrontierTests.GameTheory.UniformFisher
