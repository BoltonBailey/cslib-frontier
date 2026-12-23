/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.GreedyKnapsack
import CslibFrontier.GameTheory.Mechanism.Knapsack
import CslibFrontier.GameTheory.Mechanism.VCG
import CslibFrontier.GameTheory.Mechanism.VCGLimits
import CslibFrontier.GameTheory.Mechanism.Vickrey
import CslibFrontier.GameTheory.Mechanism.VickreyVCG
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Mechanism design clients

Concrete Vickrey auctions (a strict winner and a tie), a non-monotone rule that is not
implementable, Myerson's payments for a continuous (linear) allocation rule, VCG payments in a
two-agent public project, VCG on single-item outcomes as the Vickrey auction, knapsack feasibility,
and nonvacuity of the existence theorems.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.MechanismDesign

open Cslib.GameTheory Cslib.GameTheory.SingleParameter

/-! ### Vickrey auction -/

section Vickrey

open SingleParameter.Vickrey

/-- On bids `(3, 5, 4)` bidder `1` wins, pays the second-highest bid `4`, and the others pay
nothing. -/
theorem vickrey_three_bids :
    Wins ![(3 : ℝ), 5, 4] 1 ∧ mechanism.payment ![(3 : ℝ), 5, 4] 1 = 4 ∧
      mechanism.payment ![(3 : ℝ), 5, 4] 0 = 0 ∧ mechanism.payment ![(3 : ℝ), 5, 4] 2 = 0 := by
  have hw : Wins ![(3 : ℝ), 5, 4] 1 := by
    intro j hj
    fin_cases j
    · norm_num
    · exact absurd rfl hj
    · norm_num
  have hother : ∀ j : Fin 3, j ≠ 1 → mechanism.payment ![(3 : ℝ), 5, 4] j = 0 := fun j hj => by
    change highestOtherBid _ j * allocation _ j = 0
    rw [allocation_eq_zero_iff.2 fun h => hj (h.unique hw), mul_zero]
  refine ⟨hw, ?_, hother 0 (by decide), hother 2 (by decide)⟩
  change highestOtherBid _ 1 * allocation _ 1 = 4
  rw [allocation_eq_one_iff.2 hw, mul_one]
  refine le_antisymm (highestOtherBid_le_iff.2 ⟨by norm_num, fun j hj => ?_⟩) ?_
  · fin_cases j
    · norm_num
    · exact absurd rfl hj
    · norm_num
  · exact le_of_eq_of_le (by norm_num)
      (le_highestOtherBid (b := ![(3 : ℝ), 5, 4]) (i := 1) (j := 2) (by decide))

/-- Ties go to the smallest index: on bids `(5, 5)` bidder `0` wins and pays `5`. -/
example : Wins ![(5 : ℝ), 5] 0 ∧ ¬ Wins ![(5 : ℝ), 5] 1 ∧
    mechanism.payment ![(5 : ℝ), 5] 0 = 5 := by
  have hw : Wins ![(5 : ℝ), 5] 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨le_rfl, fun h => absurd h (by decide)⟩
  refine ⟨hw, fun h => absurd (h.unique hw) (by decide), ?_⟩
  change highestOtherBid _ 0 * allocation _ 0 = 5
  rw [allocation_eq_one_iff.2 hw, mul_one]
  refine le_antisymm (highestOtherBid_le_iff.2 ⟨by norm_num, fun j hj => ?_⟩) ?_
  · fin_cases j
    · exact absurd rfl hj
    · norm_num
  · exact le_of_eq_of_le (by norm_num)
      (le_highestOtherBid (b := ![(5 : ℝ), 5]) (i := 0) (j := 1) (by decide))

/-- The Vickrey auction is DSIC, individually rational and welfare-maximizing on three bidders. -/
example : (mechanism (ι := Fin 3)).IsDSIC ∧ (mechanism (ι := Fin 3)).IsIR ∧
    IsWelfareMaximizing singleItemFeasible (allocation (ι := Fin 3)) :=
  ⟨mechanism_isDSIC, mechanism_isIR, isWelfareMaximizing_allocation⟩

end Vickrey

/-! ### Myerson's Lemma -/

/-- A single bidder who gets the item exactly when bidding at most `1`. -/
noncomputable def lowBidRule : (Unit → ℝ) → Unit → ℝ := fun b _ => if b () ≤ 1 then 1 else 0

/-- The rule `lowBidRule` is not monotone, so no payment rule makes it DSIC. -/
example : ¬ IsMonotone lowBidRule ∧ ¬ IsImplementable lowBidRule := by
  have h : ¬ IsMonotone lowBidRule := fun hm => by
    have h02 : (0 : ℝ) ≤ 2 := by norm_num
    have := hm () 0 le_rfl (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h02) h02
    norm_num [lowBidRule, Function.update_self] at this
  exact ⟨h, fun hi => h (isImplementable_iff_isMonotone.1 hi)⟩

/-- The linear allocation rule `xᵢ(b) = bᵢ` (a divisible good, allocation proportional to the
bid) is monotone; its Myerson payment is `bᵢ² / 2`, and with these payments it is DSIC. This is a
non-piecewise-constant instance of Myerson's Lemma. -/
example (b : Fin 2 → ℝ) (i : Fin 2) :
    myersonPayment (fun b i => b i) b i = b i ^ 2 / 2 ∧ IsMonotone (fun (b : Fin 2 → ℝ) i => b i) ∧
      (myerson fun (b : Fin 2 → ℝ) i => b i).IsDSIC := by
  have hm : IsMonotone (fun (b : Fin 2 → ℝ) i => b i) := fun i b _ z _ z' _ hzz' => by
    simpa only [Function.update_self] using hzz'
  refine ⟨?_, hm, myerson_isDSIC hm⟩
  simp only [myersonPayment, Function.update_self, integral_id]
  ring

/-! ### VCG -/

/-- A two-agent public project: build it (`true`) exactly when the reported welfare of building
is at least that of not building. -/
noncomputable def buildRule (b : Fin 2 → Bool → ℝ) : Bool :=
  decide (Mechanism.welfare b false ≤ Mechanism.welfare b true)

theorem buildRule_isWelfareMaximizing : Mechanism.IsWelfareMaximizing buildRule := by
  intro b ω
  unfold buildRule
  by_cases h : Mechanism.welfare b false ≤ Mechanism.welfare b true
  · rw [decide_eq_true h]
    cases ω
    · exact h
    · exact le_rfl
  · rw [decide_eq_false h]
    cases ω
    · exact le_rfl
    · exact (not_le.1 h).le

/-- Agent `0` values the project at `3` and agent `1` at `-1`. -/
noncomputable def projectValues : Fin 2 → Bool → ℝ := ![fun ω => if ω then 3 else 0,
  fun ω => if ω then -1 else 0]

/-- The project is built; the pivotal agent `0` pays its externality `1` and agent `1` pays
nothing. -/
example : buildRule projectValues = true ∧
    (Mechanism.vcg buildRule).payment projectValues 0 = 1 ∧
    (Mechanism.vcg buildRule).payment projectValues 1 = 0 := by
  have hb : buildRule projectValues = true := by
    simp only [buildRule, Mechanism.welfare, Fin.sum_univ_two, projectValues]
    norm_num
  have hpiv : ∀ i : Fin 2, Mechanism.clarkePivot i projectValues =
      max (∑ j ∈ Finset.univ.erase i, projectValues j true)
        (∑ j ∈ Finset.univ.erase i, projectValues j false) := fun i => by
    refine le_antisymm (Finset.sup'_le _ _ fun ω _ => ?_) (max_le ?_ ?_)
    · cases ω
      · exact le_max_right _ _
      · exact le_max_left _ _
    · exact Finset.le_sup' (fun ω => ∑ j ∈ Finset.univ.erase i, projectValues j ω)
        (Finset.mem_univ true)
    · exact Finset.le_sup' (fun ω => ∑ j ∈ Finset.univ.erase i, projectValues j ω)
        (Finset.mem_univ false)
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hpay : ∀ i, (Mechanism.vcg buildRule).payment projectValues i =
      Mechanism.clarkePivot i projectValues -
        ∑ j ∈ Finset.univ.erase i, projectValues j (buildRule projectValues) := fun _ => rfl
  refine ⟨hb, ?_, ?_⟩
  · rw [hpay, hpiv, hb, h0]
    simp only [Finset.sum_singleton]
    norm_num [projectValues]
  · rw [hpay, hpiv, hb, h1]
    simp only [Finset.sum_singleton]
    norm_num [projectValues]

/-- VCG with this outcome rule is DSIC, individually rational, with nonnegative payments. -/
example : (Mechanism.vcg buildRule).IsDSIC ∧ (Mechanism.vcg buildRule).IsIR ∧
    ∀ b i, 0 ≤ (Mechanism.vcg buildRule).payment b i :=
  ⟨Mechanism.vcg_isDSIC buildRule_isWelfareMaximizing,
    Mechanism.vcg_isIR buildRule_isWelfareMaximizing, Mechanism.vcg_payment_nonneg buildRule⟩

/-- Nonvacuity: a DSIC welfare-maximizing IR mechanism exists with three agents and three
outcomes. -/
example : ∃ M : Mechanism (Fin 3) (Fin 3), M.IsDSIC ∧ Mechanism.IsWelfareMaximizing M.outcome ∧
    M.IsIR ∧ ∀ b i, 0 ≤ M.payment b i :=
  Mechanism.exists_isDSIC_isWelfareMaximizing

/-- **Failure of VCG revenue monotonicity** (checked witness): there exist welfare-maximizing
two- and three-bidder VCG mechanisms on two items whose total revenue drops from `2` to `0` when a
third bidder with a nonnegative, normalized, monotone valuation is added. -/
example : ∃ (f₂ : (Fin 2 → (Fin 2 → Option (Fin 2)) → ℝ) → Fin 2 → Option (Fin 2))
    (f₃ : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3)),
    Mechanism.IsWelfareMaximizing f₂ ∧ Mechanism.IsWelfareMaximizing f₃ ∧
      ∑ i : Fin 2, (Mechanism.vcg f₂).payment Mechanism.revMonoVal2 i = 2 ∧
      ∑ i : Fin 3, (Mechanism.vcg f₃).payment Mechanism.revMonoVal3 i = 0 ∧
      ∑ i : Fin 3, (Mechanism.vcg f₃).payment Mechanism.revMonoVal3 i <
        ∑ i : Fin 2, (Mechanism.vcg f₂).payment Mechanism.revMonoVal2 i := by
  obtain ⟨f₂, hf₂⟩ := Mechanism.exists_isWelfareMaximizing
    (ι := Fin 2) (Ω := Fin 2 → Option (Fin 2))
  obtain ⟨f₃, hf₃⟩ := Mechanism.exists_isWelfareMaximizing
    (ι := Fin 3) (Ω := Fin 2 → Option (Fin 3))
  exact ⟨f₂, f₃, hf₂, hf₃, Mechanism.vcg_revenue_revMonoVal2 hf₂,
    Mechanism.vcg_revenue_revMonoVal3 hf₃, Mechanism.vcg_not_revenue_monotone hf₂ hf₃⟩

/-- **Vulnerability of VCG to bidder collusion** (checked witness): there exists a
welfare-maximizing VCG mechanism on two items where losing bidders `1` and `2` jointly overbidding
strictly increase both of their true utilities (`0 → 1`) and drop seller revenue (`2 → 0`). -/
example : ∃ f : (Fin 3 → (Fin 2 → Option (Fin 3)) → ℝ) → Fin 2 → Option (Fin 3),
    Mechanism.IsWelfareMaximizing f ∧
      Mechanism.collusionReport 0 = Mechanism.collusionTrueVal 0 ∧
      (Mechanism.vcg f).utility 1 (Mechanism.collusionTrueVal 1) Mechanism.collusionTrueVal = 0 ∧
      (Mechanism.vcg f).utility 1 (Mechanism.collusionTrueVal 1) Mechanism.collusionReport = 1 ∧
      (Mechanism.vcg f).utility 2 (Mechanism.collusionTrueVal 2) Mechanism.collusionTrueVal = 0 ∧
      (Mechanism.vcg f).utility 2 (Mechanism.collusionTrueVal 2) Mechanism.collusionReport = 1 ∧
      ∑ i : Fin 3, (Mechanism.vcg f).payment Mechanism.collusionTrueVal i = 2 ∧
      ∑ i : Fin 3, (Mechanism.vcg f).payment Mechanism.collusionReport i = 0 := by
  obtain ⟨f, hf⟩ := Mechanism.exists_isWelfareMaximizing
    (ι := Fin 3) (Ω := Fin 2 → Option (Fin 3))
  obtain ⟨ht1, ht2, htrev⟩ := Mechanism.vcg_collusion_truthful hf
  obtain ⟨hr1, hr2, hrrev⟩ := Mechanism.vcg_collusion_report hf
  exact ⟨f, hf, rfl, ht1, hr1, ht2, hr2, htrev, hrrev⟩

/-! ### VCG on single-item outcomes is the Vickrey auction -/

section VickreyVCG

open SingleParameter.Vickrey

/-- Run on linear valuations, VCG on single-item outcomes is a DSIC and individually rational
single-parameter mechanism, whatever its welfare-maximizing rule. -/
example {f : (Fin 3 → Option (Fin 3) → ℝ) → Option (Fin 3)}
    (hf : Mechanism.IsWelfareMaximizing f) :
    ((Mechanism.vcg f).toSingleParameter singleItem).IsDSIC ∧
      ((Mechanism.vcg f).toSingleParameter singleItem).IsIR :=
  ⟨(Mechanism.vcg_isDSIC hf).toSingleParameter _,
    (Mechanism.vcg_isIR hf).toSingleParameter singleItem_nonneg⟩

/-- With Vickrey's tie-breaking, VCG charges bidder `1` the second price `4` on bids `(3, 5, 4)`,
as the Vickrey auction does (`vickrey_three_bids`). -/
example : ∃ f : (Fin 3 → Option (Fin 3) → ℝ) → Option (Fin 3), Mechanism.IsWelfareMaximizing f ∧
    ((Mechanism.vcg f).toSingleParameter singleItem).payment ![(3 : ℝ), 5, 4] 1 = 4 := by
  obtain ⟨f, hf, h⟩ := exists_vcg_toSingleParameter_eq (ι := Fin 3)
  refine ⟨f, hf, ?_⟩
  rw [(h _ fun i => by fin_cases i <;> norm_num).2]
  exact vickrey_three_bids.2.1

/-- On bids `(3, 5, 4)` the Vickrey outcome gives the item to bidder `1`. -/
example : winner ![(3 : ℝ), 5, 4] = some 1 :=
  winner_eq_some vickrey_three_bids.1

end VickreyVCG

/-! ### Knapsack auctions -/

/-- With sizes `(2, 3)` and capacity `4`, the first bidder alone fits, both together do not, and
fractional allocations are excluded. -/
example : ![(1 : ℝ), 0] ∈ knapsackFeasible ![2, 3] 4 ∧
    ![(1 : ℝ), 1] ∉ knapsackFeasible ![2, 3] 4 ∧
    ![(1 / 2 : ℝ), 0] ∉ knapsackFeasible ![2, 3] 4 := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · simp only [Fin.sum_univ_two]
    norm_num
  · have := h.2
    simp only [Fin.sum_univ_two] at this
    norm_num at this
  · rcases h.1 0 with h0 | h0 <;> norm_num at h0

/-- Nonvacuity of the knapsack theorem for these sizes and capacity. -/
example : ∃ x, IsWelfareMaximizing (knapsackFeasible ![(2 : ℝ), 3] 4) x ∧
    (criticalBidMechanism x).IsDSIC ∧ (criticalBidMechanism x).IsIR ∧
    ∀ b, 0 ≤ b → ∀ i, criticalBid x b i * x b i = myersonPayment x b i :=
  exists_knapsack_isWelfareMaximizing _ (by norm_num)

end CslibFrontierTests.GameTheory.MechanismDesign

/-!
# Tests for the greedy 1/2-approximate DSIC knapsack auction

Concrete checked witnesses exercising `CslibFrontier.GameTheory.Mechanism.GreedyKnapsack`:

* **Step-3 switch witness (`step3_switch_witness`):** two bidders with capacity `W = 1`, bidder `0`
  having `(b₀, w₀) = (1, 1/4)` (bang-per-buck `4`) and bidder `1` having `(b₁, w₁) = (3, 1)`
  (bang-per-buck `3`). Step 2 selects only `{0}` (surplus `1`), while Step 3 switches to `{1}`
  (surplus `3`), achieving optimal welfare `3`; checks DSIC, IR, normalization, feasibility, and
  `two_mul_welfare_ge`.
* **Small-item `(1 - α)`-approximation witness (`small_items_witness`):** three equal-size bidders
  `w = ![1/3, 1/3, 1/3]` with `W = 1` and `α = 1/3`, instantiating
  `one_sub_mul_welfare_le_prefixValue`.
-/


namespace CslibFrontierTests.GameTheory.GreedyKnapsack

open Cslib.GameTheory.SingleParameter Cslib.GameTheory.SingleParameter.GreedyKnapsack

/-! ### 1. Step-3 switch witness (small high-density bidder vs large valuable bidder) -/

private noncomputable def weights2 : Fin 2 → ℝ := ![1 / 4, 1]
private def bids2 : Fin 2 → ℝ := ![1, 3]

private theorem weights2_pos : ∀ i : Fin 2, 0 < weights2 i := fun i => by
  fin_cases i <;> norm_num [weights2]

private theorem weights2_fit : ∀ i : Fin 2, weights2 i ≤ 1 := fun i => by
  fin_cases i <;> norm_num [weights2]

/-- On `w = ![1/4, 1]`, `b = ![1, 3]`, `W = 1`: bidder `0` has higher bang-per-buck (`4 > 3`) so
`prefixWinners = {0}` (surplus `1`), while `singleWinners = {1}` (surplus `3`). Step 3 selects
bidder `1`, achieving optimal surplus `3`, and `mechanism weights2 1` is DSIC, IR, and
normalized. -/
theorem step3_switch_witness :
    (mechanism weights2 1).IsDSIC ∧
    (mechanism weights2 1).IsIR ∧
    (mechanism weights2 1).IsNormalized ∧
    allocation weights2 1 bids2 ∈ knapsackFeasible weights2 1 ∧
    allocation weights2 1 bids2 0 = 0 ∧
    allocation weights2 1 bids2 1 = 1 ∧
    ∀ y ∈ knapsackFeasible weights2 1,
      ∑ i : Fin 2, bids2 i * y i ≤ 2 * ∑ i : Fin 2, bids2 i * allocation weights2 1 bids2 i := by
  have hdsic := mechanism_isDSIC weights2_pos 1
  have hir := mechanism_isIR weights2 1
  have hnorm := mechanism_isNormalized weights2 1
  have hfeas := allocation_mem_knapsackFeasible (fun i => (weights2_pos i).le) zero_le_one bids2
  have hdb01 : Cslib.GameTheory.PriorityOrder.Beats (fun i => bids2 i / weights2 i) 0 1 :=
    Or.inl (by norm_num [weights2, bids2])
  have hndb10 : ¬ Cslib.GameTheory.PriorityOrder.Beats (fun i => bids2 i / weights2 i) 1 0 := by
    rintro (h | ⟨h, _⟩) <;> norm_num [weights2, bids2] at h
  have hdp0 : densityPrefix weights2 bids2 0 = {0} := by
    ext j; match j with
    | 0 => simp [densityPrefix]
    | 1 => simp [densityPrefix, hndb10]
  have hdp1 : densityPrefix weights2 bids2 1 = Finset.univ := by
    ext j; match j with
    | 0 => simp [densityPrefix, hdb01]
    | 1 => simp [densityPrefix]
  have hpre : prefixWinners weights2 1 bids2 = {0} := by
    ext j; match j with
    | 0 =>
      simp only [prefixWinners, Finset.mem_filter, Finset.mem_univ, true_and, hdp0,
        Finset.sum_singleton, Finset.mem_singleton, iff_true]
      norm_num [weights2]
    | 1 =>
      simp only [prefixWinners, Finset.mem_filter, Finset.mem_univ, true_and, hdp1,
        Fin.sum_univ_two, Finset.mem_singleton]
      constructor
      · intro h; norm_num [weights2] at h
      · intro h; exact absurd h (by decide)
  have hsing : singleWinners weights2 1 bids2 = {1} := by
    ext j; match j with
    | 0 =>
      simp only [singleWinners, Finset.mem_filter, Finset.mem_univ, true_and, IsBestSingle,
        Finset.mem_singleton]
      constructor
      · intro h
        have h01 := h.2 1 (by norm_num [weights2]) (by decide)
        rcases h01 with hlt | ⟨heq, _⟩
        · norm_num [bids2] at hlt
        · norm_num [bids2] at heq
      · intro h; exact absurd h (by decide)
    | 1 =>
      simp only [singleWinners, Finset.mem_filter, Finset.mem_univ, true_and, IsBestSingle,
        Finset.mem_singleton, iff_true]
      refine ⟨by norm_num [weights2], fun k _ hk1 => ?_⟩
      match k with
      | 0 => exact Or.inl (by norm_num [bids2])
      | 1 => exact absurd rfl hk1
  have hgw : greedyWinners weights2 1 bids2 = {1} := by
    simp only [greedyWinners, hpre, hsing, Finset.sum_singleton]
    have hlt : ¬ bids2 1 ≤ bids2 0 := by norm_num [bids2]
    exact ite_eq_right hlt
  have ha0 : allocation weights2 1 bids2 0 = 0 := by simp [allocation, hgw]
  have ha1 : allocation weights2 1 bids2 1 = 1 := by simp [allocation, hgw]
  refine ⟨hdsic, hir, hnorm, hfeas, ha0, ha1, fun y hy => ?_⟩
  exact two_mul_welfare_ge weights2_pos weights2_fit
    (fun i => by fin_cases i <;> norm_num [bids2]) hy

/-! ### 2. Small-item `(1 - α)`-approximation check -/

private noncomputable def weights3 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
private def bids3 : Fin 3 → ℝ := ![4, 3, 2]

/-- With `W = 1`, `α = 1/3`, and `w = ![1/3, 1/3, 1/3]`, step 2 alone (`prefixWinners`) achieves
at least `2/3` of optimal welfare on every knapsack-feasible allocation. -/
theorem small_items_witness :
    ∀ y ∈ knapsackFeasible weights3 1,
      (1 - (1 / 3 : ℝ)) * ∑ i : Fin 3, bids3 i * y i ≤
        ∑ j ∈ prefixWinners weights3 1 bids3, bids3 j := fun y hy =>
  one_sub_mul_welfare_le_prefixValue
    (fun i => by fin_cases i <;> norm_num [weights3])
    zero_lt_one (by norm_num)
    (fun i => by fin_cases i <;> norm_num [weights3])
    (fun i => by fin_cases i <;> norm_num [bids3])
    hy

end CslibFrontierTests.GameTheory.GreedyKnapsack
