/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.BalancedFlow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A max-flow query bound for 0/1 linear Fisher markets

This module gives a max-flow oracle program for linear Fisher markets with `0/1` utilities
(`∀ i g, M.utility i g = 0 ∨ M.utility i g = 1`). If the market is non-degenerate
(`M.IsNonDegenerate`: positive budgets and supplies, every buyer desires some good and every good is
desired by some buyer) and the oracle answers every query on nonnegative capacities with a maximum
flow (`IsValidMaxFlowOracle`), then the program computes an exact equilibrium with at most
`n (n + 1) / 2 + 1 = O(n²)` max-flow queries (`n = |G|`), independently of buyer budgets and good
supplies. It is a step towards Exercise 5.1 of [Vazirani2007] (Chapter 5, p. 133), which asks for a
strongly polynomial algorithm, and does not prove that running-time claim: a `FreeM` program is
charged only for its queries, so its real arithmetic and other work are not bounded here. The
running time remains open under #7789.

## Algorithm

Unlike the general linear DPSV algorithm (`CslibFrontier.GameTheory.Market.DPSVAlgorithm`,
Theorem 5.22), which depends logarithmically on `M = ∑ e_i` and `U = max u_{i g}`, under `0/1`
utilities every buyer's bang-per-buck on a desired good `g` is simply `1 / p_g`, so buyers always
prefer their cheapest desired goods. Raising prices uniformly on the remaining active goods `A ⊆ G`
above the previously frozen price threshold `prevPrice` decouples frozen buyers (who desire at least
one frozen good in `G \ A` priced `≤ prevPrice`) from active buyers (`activeBuyers A`). Each round
invokes `LinearFisherMarket.findTightSetProgram` (`CslibFrontier.GameTheory.Market.BalancedFlow`,
Lemma 5.11) on `A` at auxiliary prices `p_cur g = if g ∈ A then prevPrice + 1 else p g` to find
the exact minimum tight ratio `x*` and maximal tight set `S* ⊆ A` in at most `|A|` max-flow oracle
calls, freezes `p g := x* * (prevPrice + 1) > prevPrice` on `S*`, and removes `S*` from `A`.
Because `|A|` strictly shrinks by `|S*| ≥ 1` in every round, all goods freeze in at most `n` rounds
and at most `n (n + 1) / 2` max-flow calls; one final max-flow call on `M.equalityNetwork p*`
recovers an exact equilibrium allocation by Lemma 5.2 (`isEquilibrium_of_isMaxRealFlow`).

## Main definitions

* `Cslib.GameTheory.Market.LinearFisherMarket.IsZeroOneUtilities`: predicate `∀ i g, M.utility i g
  = 0 ∨ M.utility i g = 1`.
* `Cslib.GameTheory.Market.LinearFisherMarket.ZeroOneResult`: equilibrium allocation, equilibrium
  price vector, and number of peeling rounds executed.
* `Cslib.GameTheory.Market.LinearFisherMarket.zeroOneFisherProgram`: tight-set
  peeling program in `Cslib.FreeM (MaxFlowQuery I G)` for `0/1` linear Fisher markets.

## Main results

* `Cslib.GameTheory.Market.LinearFisherMarket.zeroOneFisherProgram_spec`: a step towards
  Exercise 5.1 ([Vazirani2007], p. 133), not its running-time claim: for every non-degenerate `0/1`
  linear Fisher market (with arbitrary positive real budgets and supplies) and every valid max-flow
  oracle `oracle`, `zeroOneFisherProgram` computes an exact market equilibrium in at most
  `Fintype.card G` peeling rounds and at most `Fintype.card G * (Fintype.card G + 1) / 2 + 1`
  max-flow queries.

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Finset Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut
open Cslib (FreeM)

universe u

section ZeroOne

variable {I G : Type u}

/-- A linear Fisher market has **`0/1` utilities** ([Vazirani2007], Exercise 5.1, p. 133) if every
marginal utility `M.utility i g` is either `0` or `1`. -/
@[expose] def IsZeroOneUtilities (M : LinearFisherMarket I G) : Prop :=
  ∀ (i : I) (g : G), M.utility i g = 0 ∨ M.utility i g = 1

/-- Output of the `0/1` linear Fisher market program `zeroOneFisherProgram`. -/
structure ZeroOneResult (I G : Type u) where
  /-- Exact equilibrium allocation. -/
  allocation : I → G → ℝ
  /-- Exact equilibrium price vector. -/
  price : G → ℝ
  /-- Number of tight-set peeling rounds executed. -/
  rounds : ℕ

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Auxiliary price vector setting active goods `g ∈ A` to `prevPrice + 1` while keeping frozen
goods `g ∉ A` at their frozen prices `p g`. -/
private def auxPrice (A : Finset G) (p : G → ℝ) (prevPrice : ℝ) (g : G) : ℝ :=
  if g ∈ A then prevPrice + 1 else p g

/-- Buyers who desire at least one frozen good `g ∉ A`. -/
private noncomputable def frozenBuyers (M : LinearFisherMarket I G) (A : Finset G) : Finset I :=
  open scoped Classical in
  Finset.univ.filter fun i => ∃ g ∉ A, M.utility i g = 1

/-- Peeling loop for `0/1` linear Fisher markets: while active goods `A` remain, invoke
`findTightSetProgram` on `A` at `auxPrice A p prevPrice`, freeze `S*` at `x* * (prevPrice + 1)`,
and remove `S*` from `A`. -/
private noncomputable def zeroOnePriceLoop (M : LinearFisherMarket I G) :
    ℕ → Finset G → (G → ℝ) → ℝ → FreeM (MaxFlowQuery I G) ((G → ℝ) × ℕ)
  | 0, _, p, _ => pure (p, 0)
  | fuel + 1, A, p, prevPrice =>
      if A = ∅ then pure (p, 0)
      else do
        let pCur := auxPrice A p prevPrice
        let res ← M.findTightSetProgram pCur A
        let newPrice := res.1 * (prevPrice + 1)
        let p' := fun g => if g ∈ res.2 then newPrice else p g
        let tail ← zeroOnePriceLoop M fuel (A \ res.2) p' newPrice
        pure (tail.1, tail.2 + 1)

/-- Tight-set peeling program for `0/1` linear Fisher markets (after [Vazirani2007], Exercise 5.1,
p. 133): iteratively peels tight subsets of goods via `findTightSetProgram` in at most `|G|` rounds
and `|G| (|G| + 1) / 2` max-flow oracle calls, then runs one final max-flow call on
`M.equalityNetwork p*` to compute an exact equilibrium allocation. -/
noncomputable def zeroOneFisherProgram (M : LinearFisherMarket I G) :
    FreeM (MaxFlowQuery I G) (ZeroOneResult I G) := do
  let pr ← zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0
  let pStar := pr.1
  let F ← FreeM.lift (MaxFlowQuery.maxFlow (M.equalityNetwork pStar))
  pure { allocation := moneyFlowToAlloc (ofRealFlow F) pStar, price := pStar, rounds := pr.2 }

/-- Loop invariant maintained across peeling rounds of `zeroOnePriceLoop`. -/
private structure ZeroOneInv (M : LinearFisherMarket I G) (A : Finset G) (p : G → ℝ)
    (prevPrice : ℝ) : Prop where
  prev_nonneg : 0 ≤ prevPrice
  frozen_price : ∀ g ∉ A, 0 < p g ∧ p g ≤ prevPrice
  frozen_clear : M.goodValue p (Finset.univ \ A) = M.budgetSum (frozenBuyers M A)
  frozen_inv : ∀ S ⊆ Finset.univ \ A,
    M.goodValue p S ≤ M.budgetSum (M.buyerNeighborhood (auxPrice A p prevPrice) S)
  active_gap : ∀ S ⊆ A, S.Nonempty →
    prevPrice * (∑ g ∈ S, M.supply g) <
      M.budgetSum ((Finset.univ \ frozenBuyers M A).filter fun i => ∃ g ∈ S, M.utility i g = 1)

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
/-- In a `0/1` non-degenerate market, any positive utility equals `1`. -/
private theorem utility_eq_one_of_pos {M : LinearFisherMarket I G} (h01 : M.IsZeroOneUtilities)
    {i : I} {g : G} (hpos : 0 < M.utility i g) : M.utility i g = 1 :=
  (h01 i g).resolve_left hpos.ne'

/-- Under `ZeroOneInv`, for any active subset `S ⊆ A`, `buyerNeighborhood (auxPrice A p prevPrice)`
on `S` is precisely the set of non-frozen buyers desiring some good in `S`. -/
private theorem buyerNeighborhood_auxPrice_active {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {A : Finset G} {p : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M A p prevPrice)
    {S : Finset G} (hSA : S ⊆ A) :
    M.buyerNeighborhood (auxPrice A p prevPrice) S =
      (Finset.univ \ frozenBuyers M A).filter fun i => ∃ g ∈ S, M.utility i g = 1 := by
  classical
  have hprev1_pos : 0 < prevPrice + 1 := by linarith [hinv.prev_nonneg]
  ext i
  rw [mem_buyerNeighborhood, Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨g, hgS, heq⟩
    have hgA : g ∈ A := hSA hgS
    have hpg : auxPrice A p prevPrice g = prevPrice + 1 := by simp [auxPrice, hgA]
    have hnot_froz : i ∉ frozenBuyers M A := by
      intro hfroz
      simp only [frozenBuyers, Finset.mem_filter, Finset.mem_univ, true_and] at hfroz
      obtain ⟨g₀, hg₀A, hu₀⟩ := hfroz
      obtain ⟨hp₀_pos, hp₀_le⟩ := hinv.frozen_price g₀ hg₀A
      have hle := heq g₀
      rw [bangPerBuck_eq, bangPerBuck_eq, hpg] at hle
      have hpg₀ : auxPrice A p prevPrice g₀ = p g₀ := by simp [auxPrice, hg₀A]
      rw [hpg₀, hu₀] at hle
      have hu_le : M.utility i g ≤ 1 := by
        rcases h01 i g with h0 | h1 <;> linarith
      have h1 : 1 / (prevPrice + 1) < 1 / p g₀ :=
        one_div_lt_one_div_of_lt hp₀_pos (by linarith)
      have h2 : M.utility i g / (prevPrice + 1) ≤ 1 / (prevPrice + 1) :=
        div_le_div_of_nonneg_right hu_le hprev1_pos.le
      linarith
    have hu1 : M.utility i g = 1 := by
      rcases h01 i g with h0 | h1
      · exfalso
        obtain ⟨g₁, hg₁_pos⟩ := hnd.buyer_nonsatiated i
        have hg₁_one : M.utility i g₁ = 1 := utility_eq_one_of_pos h01 hg₁_pos
        have hg₁A : g₁ ∈ A := by
          by_contra hnotA
          exact hnot_froz (Finset.mem_filter.2 ⟨Finset.mem_univ i, g₁, hnotA, hg₁_one⟩)
        have hle := heq g₁
        rw [bangPerBuck_eq, bangPerBuck_eq, hpg, h0, zero_div] at hle
        have hpg₁ : auxPrice A p prevPrice g₁ = prevPrice + 1 := by simp [auxPrice, hg₁A]
        rw [hpg₁, hg₁_one] at hle
        exact not_lt_of_ge hle (div_pos one_pos hprev1_pos)
      · exact h1
    exact ⟨⟨Finset.mem_univ i, hnot_froz⟩, g, hgS, hu1⟩
  · rintro ⟨⟨_, hnot_froz⟩, g, hgS, hu1⟩
    have hgA : g ∈ A := hSA hgS
    have hpg : auxPrice A p prevPrice g = prevPrice + 1 := by simp [auxPrice, hgA]
    refine ⟨g, hgS, fun g' => ?_⟩
    rw [bangPerBuck_eq, bangPerBuck_eq, hpg, hu1]
    by_cases hg'A : g' ∈ A
    · have hpg' : auxPrice A p prevPrice g' = prevPrice + 1 := by simp [auxPrice, hg'A]
      rw [hpg']
      have hu'_le : M.utility i g' ≤ 1 := by rcases h01 i g' with h0 | h1 <;> linarith
      exact div_le_div_of_nonneg_right hu'_le hprev1_pos.le
    · have hu'0 : M.utility i g' = 0 := by
        rcases h01 i g' with h0 | h1
        · exact h0
        · exfalso
          exact hnot_froz (Finset.mem_filter.2 ⟨Finset.mem_univ i, g', hg'A, h1⟩)
      rw [hu'0, zero_div]
      exact div_nonneg zero_le_one hprev1_pos.le

/-- Under `ZeroOneInv`, for any frozen subset `S ⊆ univ \ A`, `buyerNeighborhood` at `auxPrice`
consists solely of frozen buyers, and remains unchanged if prices on `A` are modified to values
strictly above `prevPrice`. -/
private theorem buyerNeighborhood_frozen_eq {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {A : Finset G} {p p' : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M A p prevPrice)
    (hagree : ∀ g ∉ A, p' g = p g) (hgt : ∀ g ∈ A, prevPrice < p' g)
    {S : Finset G} (hSf : S ⊆ Finset.univ \ A) :
    M.buyerNeighborhood p' S = M.buyerNeighborhood (auxPrice A p prevPrice) S ∧
      M.buyerNeighborhood p' S ⊆ frozenBuyers M A := by
  classical
  have hprev1_pos : 0 < prevPrice + 1 := by linarith [hinv.prev_nonneg]
  have hp'_pos : ∀ g, 0 < p' g := fun g => by
    by_cases hg : g ∈ A
    · linarith [hgt g hg, hinv.prev_nonneg]
    · rw [hagree g hg]; exact (hinv.frozen_price g hg).1
  have haux_pos : ∀ g, 0 < auxPrice A p prevPrice g := fun g => by
    by_cases hg : g ∈ A
    · simp [auxPrice, hg, hprev1_pos]
    · simp [auxPrice, hg, (hinv.frozen_price g hg).1]
  have hmem_iff : ∀ (q : G → ℝ) (_hq_agree : ∀ g ∉ A, q g = p g)
      (_hq_gt : ∀ g ∈ A, prevPrice < q g) (i : I),
      i ∈ M.buyerNeighborhood q S ↔
        i ∈ frozenBuyers M A ∧ ∃ g ∈ S, M.utility i g = 1 ∧
          ∀ g' ∉ A, M.utility i g' = 1 → p g ≤ p g' := by
    intro q hq_agree hq_gt i
    rw [mem_buyerNeighborhood]
    constructor
    · rintro ⟨g, hgS, heq⟩
      have hgA : g ∉ A := (Finset.mem_sdiff.1 (hSf hgS)).2
      obtain ⟨hpg_pos, hpg_le⟩ := hinv.frozen_price g hgA
      have hu1 : M.utility i g = 1 := by
        rcases h01 i g with h0 | h1
        · exfalso
          obtain ⟨g₁, hg₁_pos⟩ := hnd.buyer_nonsatiated i
          have hg₁_one : M.utility i g₁ = 1 := utility_eq_one_of_pos h01 hg₁_pos
          have hq₁_pos : 0 < q g₁ := by
            by_cases h1A : g₁ ∈ A
            · linarith [hq_gt g₁ h1A, hinv.prev_nonneg]
            · rw [hq_agree g₁ h1A]; exact (hinv.frozen_price g₁ h1A).1
          have hle := heq g₁
          rw [bangPerBuck_eq, bangPerBuck_eq, h0, zero_div, hg₁_one] at hle
          exact not_lt_of_ge hle (div_pos one_pos hq₁_pos)
        · exact h1
      refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ i, g, hgA, hu1⟩, g, hgS, hu1,
        fun g' hg'A hu' => ?_⟩
      have hle := heq g'
      rw [bangPerBuck_eq, bangPerBuck_eq, hq_agree g hgA, hq_agree g' hg'A, hu1, hu'] at hle
      exact (one_div_le_one_div (hinv.frozen_price g' hg'A).1 hpg_pos).1 hle
    · rintro ⟨_, g, hgS, hu1, hmin⟩
      have hgA : g ∉ A := (Finset.mem_sdiff.1 (hSf hgS)).2
      obtain ⟨hpg_pos, hpg_le⟩ := hinv.frozen_price g hgA
      refine ⟨g, hgS, fun g' => ?_⟩
      rw [bangPerBuck_eq, bangPerBuck_eq, hq_agree g hgA, hu1]
      rcases h01 i g' with h0 | h1
      · rw [h0, zero_div]; exact div_nonneg zero_le_one hpg_pos.le
      · rw [h1]
        by_cases hg'A : g' ∈ A
        · exact one_div_le_one_div_of_le hpg_pos (hpg_le.trans (hq_gt g' hg'A).le)
        · rw [hq_agree g' hg'A]
          exact one_div_le_one_div_of_le hpg_pos (hmin g' hg'A h1)
  have heq : M.buyerNeighborhood p' S = M.buyerNeighborhood (auxPrice A p prevPrice) S := by
    ext i
    rw [hmem_iff p' hagree hgt i,
      hmem_iff (auxPrice A p prevPrice) (fun g hg => by simp [auxPrice, hg])
        (fun g hg => by simp [auxPrice, hg]) i]
  have hsub : M.buyerNeighborhood p' S ⊆ frozenBuyers M A := fun i hi =>
    ((hmem_iff p' hagree hgt i).1 hi).1
  exact ⟨heq, hsub⟩

private theorem zeroOneInv_empty {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {p : G → ℝ} {prevPrice : ℝ} (hinv : ZeroOneInv M ∅ p prevPrice) :
    (∀ g, 0 < p g) ∧ M.goodValue p Finset.univ = M.budgetSum Finset.univ ∧
      M.SatisfiesInvariant p := by
  have hp_pos : ∀ g, 0 < p g := fun g => (hinv.frozen_price g (by simp)).1
  have haux_eq : auxPrice ∅ p prevPrice = p := by funext g; simp [auxPrice]
  have hfb : frozenBuyers M ∅ = Finset.univ := by
    ext i
    simp only [frozenBuyers, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      Finset.notMem_empty, not_false_eq_true]
    obtain ⟨g, hg⟩ := hnd.buyer_nonsatiated i
    exact ⟨g, utility_eq_one_of_pos h01 hg⟩
  have hclear : M.goodValue p Finset.univ = M.budgetSum Finset.univ := by
    simpa [hfb] using hinv.frozen_clear
  have hsat : M.SatisfiesInvariant p := by
    rw [satisfiesInvariant_iff (fun g => (hp_pos g).le)]
    intro S
    have h := hinv.frozen_inv S (by simp)
    rwa [haux_eq] at h
  exact ⟨hp_pos, hclear, hsat⟩

private theorem zeroOnePriceLoop_spec {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    ∀ (fuel : ℕ) (A : Finset G) (p : G → ℝ) (prevPrice : ℝ)
      (_hinv : ZeroOneInv M A p prevPrice) (_hcard : A.card ≤ fuel),
      let res := (zeroOnePriceLoop M fuel A p prevPrice).eval oracle
      (∀ g, 0 < res.1 g) ∧
      M.goodValue res.1 Finset.univ = M.budgetSum Finset.univ ∧
      M.SatisfiesInvariant res.1 ∧
      res.2 ≤ A.card ∧
      (zeroOnePriceLoop M fuel A p prevPrice).countQueries oracle ≤
        A.card * (A.card + 1) / 2 := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro A p prevPrice hinv hcard
    have hA : A = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    subst hA
    obtain ⟨hp_pos, hclear, hsat⟩ := zeroOneInv_empty hnd h01 hinv
    exact ⟨hp_pos, hclear, hsat, le_rfl, by simp [zeroOnePriceLoop, FreeM.countQueries]⟩
  | succ fuel ih =>
    intro A p prevPrice hinv hcard
    by_cases hA_empty : A = ∅
    · subst hA_empty
      have hres : zeroOnePriceLoop M (fuel + 1) ∅ p prevPrice = pure (p, 0) := by
        simp [zeroOnePriceLoop]
      rw [hres]
      obtain ⟨hp_pos, hclear, hsat⟩ := zeroOneInv_empty hnd h01 hinv
      exact ⟨hp_pos, hclear, hsat, le_rfl, by simp [FreeM.countQueries]⟩
    · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.1 hA_empty
      set pCur := auxPrice A p prevPrice
      have hprev1_pos : 0 < prevPrice + 1 := by linarith [hinv.prev_nonneg]
      have hpCur_pos : ∀ g ∈ A, 0 < pCur g * M.supply g := fun g hg => by
        simp only [pCur, auxPrice, hg, ↓reduceIte]
        exact mul_pos hprev1_pos (hnd.supply_pos g)
      obtain ⟨hft_eval, hft_q⟩ := findTightSetProgram_spec hA_ne hpCur_pos horacle
      set xRatio := M.minTightRatio pCur A hA_ne
      set SStar := M.tightSetAtMinRatio pCur A hA_ne
      obtain ⟨hS_sub, hS_ne, hS_tight, hS_max⟩ := tightSetAtMinRatio_spec hA_ne hpCur_pos
      set newPrice := xRatio * (prevPrice + 1)
      set A' := A \ SStar
      set p' : G → ℝ := fun g => if g ∈ SStar then newPrice else p g
      have hgoodVal_S : ∀ S ⊆ A, M.goodValue pCur S = (prevPrice + 1) * ∑ g ∈ S, M.supply g := by
        intro S hSA
        rw [goodValue, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        simp [pCur, auxPrice, hSA hg]
      have hsup_SStar_pos : 0 < ∑ g ∈ SStar, M.supply g := by
        obtain ⟨g₀, hg₀⟩ := hS_ne
        exact lt_of_lt_of_le (hnd.supply_pos g₀)
          (Finset.single_le_sum (fun g _ => M.supply_nonneg g) hg₀)
      have hprev_lt_new : prevPrice < newPrice := by
        have hgap := hinv.active_gap SStar hS_sub hS_ne
        rw [← buyerNeighborhood_auxPrice_active hnd h01 hinv hS_sub] at hgap
        rw [← hS_tight, hgoodVal_S SStar hS_sub] at hgap
        have hmul : prevPrice * ∑ g ∈ SStar, M.supply g < newPrice * ∑ g ∈ SStar, M.supply g := by
          simpa [newPrice, mul_assoc] using hgap
        exact lt_of_mul_lt_mul_right hmul hsup_SStar_pos.le
      have hnew_pos : 0 < newPrice := lt_of_le_of_lt hinv.prev_nonneg hprev_lt_new
      have hfb' : frozenBuyers M A' = frozenBuyers M A ∪ M.buyerNeighborhood pCur SStar := by
        rw [buyerNeighborhood_auxPrice_active hnd h01 hinv hS_sub]
        ext i
        simp only [frozenBuyers, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, A']
        constructor
        · rintro ⟨g, hgA', hu1⟩
          by_cases hf : ∃ g₀ ∉ A, M.utility i g₀ = 1
          · exact Or.inl hf
          · right
            refine ⟨hf, g, ?_, hu1⟩
            by_cases hgA : g ∈ A
            · by_contra hgS
              exact hgA' ⟨hgA, hgS⟩
            · exact absurd ⟨g, hgA, hu1⟩ hf
        · rintro (⟨g, hgA, hu1⟩ | ⟨_, g, hgS, hu1⟩)
          · exact ⟨g, fun h => hgA h.1, hu1⟩
          · exact ⟨g, fun h => h.2 hgS, hu1⟩
      have hdisj_fb : Disjoint (frozenBuyers M A) (M.buyerNeighborhood pCur SStar) := by
        rw [buyerNeighborhood_auxPrice_active hnd h01 hinv hS_sub]
        rw [Finset.disjoint_left]
        intro i hi hmem
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hmem).1).2 hi
      have hinv' : ZeroOneInv M A' p' newPrice := by
        have hfrozen'_eq : Finset.univ \ A' = (Finset.univ \ A) ∪ SStar := by
          ext g
          simp only [A', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hgS : g ∈ SStar
          · simp [hgS]
          · simp [hgS]
        have hdisj_fS : Disjoint (Finset.univ \ A) SStar := by
          rw [Finset.disjoint_left]
          intro g hg hf
          exact (Finset.mem_sdiff.1 hg).2 (hS_sub hf)
        refine ⟨hnew_pos.le, ?_, ?_, ?_, ?_⟩
        · intro g hgA'
          by_cases hgS : g ∈ SStar
          · simp [p', hgS, hnew_pos]
          · have hgA : g ∉ A := fun h => hgA' (Finset.mem_sdiff.2 ⟨h, hgS⟩)
            obtain ⟨hp_pos, hp_le⟩ := hinv.frozen_price g hgA
            simp only [p', hgS, ↓reduceIte]
            exact ⟨hp_pos, hp_le.trans hprev_lt_new.le⟩
        · rw [hfrozen'_eq, goodValue, Finset.sum_union hdisj_fS, hfb', budgetSum,
            Finset.sum_union hdisj_fb]
          have h1 : ∑ g ∈ Finset.univ \ A, p' g * M.supply g = M.goodValue p (Finset.univ \ A) := by
            refine Finset.sum_congr rfl fun g hg => ?_
            have hgS : g ∉ SStar := Finset.disjoint_left.1 hdisj_fS hg
            simp [p', hgS]
          have h2 : ∑ g ∈ SStar, p' g * M.supply g =
              M.budgetSum (M.buyerNeighborhood pCur SStar) := by
            calc ∑ g ∈ SStar, p' g * M.supply g
                = newPrice * ∑ g ∈ SStar, M.supply g := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun g hg => by simp [p', hg]
              _ = xRatio * M.goodValue pCur SStar := by
                    rw [hgoodVal_S SStar hS_sub]; simp only [newPrice]; ring
              _ = M.budgetSum (M.buyerNeighborhood pCur SStar) := hS_tight
          rw [h1, h2, hinv.frozen_clear]
          rfl
        · intro S hSf'
          set S₁ := S ∩ (Finset.univ \ A)
          set S₂ := S ∩ SStar
          have hS_union : S = S₁ ∪ S₂ := by
            ext g
            simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter]
            constructor
            · intro hg
              have hmem := hfrozen'_eq ▸ hSf' hg
              rcases Finset.mem_union.1 hmem with h1 | h2
              · exact Or.inl ⟨hg, h1⟩
              · exact Or.inr ⟨hg, h2⟩
            · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
          have hdisj_S12 : Disjoint S₁ S₂ :=
            hdisj_fS.mono Finset.inter_subset_right Finset.inter_subset_right
          set pCur' := auxPrice A' p' newPrice
          have hpCur'_agree : ∀ g ∉ A, pCur' g = p g := by
            intro g hgA
            have hgA' : g ∉ A' := fun h => hgA (Finset.mem_sdiff.1 h).1
            have hgS : g ∉ SStar := fun h => hgA (hS_sub h)
            simp [pCur', auxPrice, hgA', p', hgS]
          have hpCur'_gt : ∀ g ∈ A, prevPrice < pCur' g := by
            intro g hgA
            by_cases hgS : g ∈ SStar
            · have hgA' : g ∉ A' := fun h => (Finset.mem_sdiff.1 h).2 hgS
              simp [pCur', auxPrice, hgA', p', hgS, hprev_lt_new]
            · have hgA' : g ∈ A' := Finset.mem_sdiff.2 ⟨hgA, hgS⟩
              simp only [pCur', auxPrice, hgA', ↓reduceIte]
              linarith
          obtain ⟨hnb1_eq, hnb1_sub⟩ := buyerNeighborhood_frozen_eq hnd h01 hinv
            hpCur'_agree hpCur'_gt Finset.inter_subset_right
          have hnb2_sub : M.buyerNeighborhood pCur S₂ ⊆ M.buyerNeighborhood pCur' S₂ := by
            intro i hi
            rw [buyerNeighborhood_auxPrice_active hnd h01 hinv
              (Finset.inter_subset_right.trans hS_sub)] at hi
            obtain ⟨hi_nf, g, hgS₂, hu1⟩ := Finset.mem_filter.1 hi
            have hi_nf' : i ∉ frozenBuyers M A := (Finset.mem_sdiff.1 hi_nf).2
            have hgSStar : g ∈ SStar := (Finset.mem_inter.1 hgS₂).2
            have hgA' : g ∉ A' := fun h => (Finset.mem_sdiff.1 h).2 hgSStar
            have hpg' : pCur' g = newPrice := by simp [pCur', auxPrice, hgA', p', hgSStar]
            rw [mem_buyerNeighborhood]
            refine ⟨g, hgS₂, fun g' => ?_⟩
            rw [bangPerBuck_eq, bangPerBuck_eq, hpg', hu1]
            rcases h01 i g' with h0 | h1
            · rw [h0, zero_div]; exact div_nonneg zero_le_one hnew_pos.le
            · rw [h1]
              have hg'A : g' ∈ A := by
                by_contra hnotA
                exact hi_nf' (Finset.mem_filter.2 ⟨Finset.mem_univ i, g', hnotA, h1⟩)
              have hle_p : newPrice ≤ pCur' g' := by
                by_cases hg'S : g' ∈ SStar
                · have hg'A' : g' ∉ A' := fun h => (Finset.mem_sdiff.1 h).2 hg'S
                  simp [pCur', auxPrice, hg'A', p', hg'S]
                · have hg'A' : g' ∈ A' := Finset.mem_sdiff.2 ⟨hg'A, hg'S⟩
                  simp [pCur', auxPrice, hg'A']
              exact one_div_le_one_div_of_le hnew_pos hle_p
          have hdisj_nb :
              Disjoint (M.buyerNeighborhood pCur' S₁) (M.buyerNeighborhood pCur S₂) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have hf1 : i ∈ frozenBuyers M A := hnb1_sub hi1
            have hsub2 : M.buyerNeighborhood pCur S₂ ⊆ M.buyerNeighborhood pCur SStar := by
              intro j hj
              rw [mem_buyerNeighborhood] at hj ⊢
              obtain ⟨g, hg, he⟩ := hj
              exact ⟨g, (Finset.mem_inter.1 hg).2, he⟩
            exact Finset.disjoint_left.1 hdisj_fb hf1 (hsub2 hi2)
          have hgv1 : M.goodValue p' S₁ ≤ M.budgetSum (M.buyerNeighborhood pCur' S₁) := by
            have heq_gv : M.goodValue p' S₁ = M.goodValue p S₁ := by
              refine Finset.sum_congr rfl fun g hg => ?_
              have hgS : g ∉ SStar := Finset.disjoint_left.1 hdisj_fS (Finset.mem_inter.1 hg).2
              simp [p', hgS]
            rw [heq_gv, hnb1_eq]
            exact hinv.frozen_inv S₁ Finset.inter_subset_right
          have hgv2 : M.goodValue p' S₂ ≤ M.budgetSum (M.buyerNeighborhood pCur S₂) := by
            have hS₂A : S₂ ⊆ A := Finset.inter_subset_right.trans hS_sub
            have heq_gv : M.goodValue p' S₂ = xRatio * M.goodValue pCur S₂ := by
              calc M.goodValue p' S₂
                  = newPrice * ∑ g ∈ S₂, M.supply g := by
                      rw [goodValue, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun g hg => by
                        simp [p', (Finset.mem_inter.1 hg).2]
                _ = xRatio * M.goodValue pCur S₂ := by
                      rw [hgoodVal_S S₂ hS₂A]; simp only [newPrice]; ring
            rw [heq_gv]
            exact minTightRatio_mul_goodValue_le hA_ne hpCur_pos hS₂A
          have hunion_sub : M.buyerNeighborhood pCur' S₁ ∪ M.buyerNeighborhood pCur S₂ ⊆
              M.buyerNeighborhood pCur' S := by
            intro i hi
            rw [hS_union]
            rcases Finset.mem_union.1 hi with h1 | h2
            · rw [mem_buyerNeighborhood] at h1 ⊢
              obtain ⟨g, hg, he⟩ := h1
              exact ⟨g, Finset.mem_union_left _ hg, he⟩
            · have h2' := hnb2_sub h2
              rw [mem_buyerNeighborhood] at h2' ⊢
              obtain ⟨g, hg, he⟩ := h2'
              exact ⟨g, Finset.mem_union_right _ hg, he⟩
          calc M.goodValue p' S
              = M.goodValue p' S₁ + M.goodValue p' S₂ := by
                  rw [hS_union, goodValue, Finset.sum_union hdisj_S12]; rfl
            _ ≤ M.budgetSum (M.buyerNeighborhood pCur' S₁) +
                  M.budgetSum (M.buyerNeighborhood pCur S₂) := add_le_add hgv1 hgv2
            _ = M.budgetSum (M.buyerNeighborhood pCur' S₁ ∪ M.buyerNeighborhood pCur S₂) := by
                  rw [budgetSum, budgetSum, budgetSum, ← Finset.sum_union hdisj_nb]
            _ ≤ M.budgetSum (M.buyerNeighborhood pCur' S) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
                    fun i _ _ => M.budget_nonneg i
        · intro S hSA' hSne
          have hSA : S ⊆ A := hSA'.trans Finset.sdiff_subset
          have hdisj_SS : Disjoint SStar S := by
            rw [Finset.disjoint_right]
            intro g hgS
            exact (Finset.mem_sdiff.1 (hSA' hgS)).2
          have hU_sub : SStar ∪ S ⊆ A := Finset.union_subset hS_sub hSA
          have hU_not_sub : ¬ (SStar ∪ S ⊆ SStar) := by
            intro hsub
            obtain ⟨g, hgS⟩ := hSne
            exact (Finset.mem_sdiff.1 (hSA' hgS)).2 (hsub (Finset.mem_union_right _ hgS))
          have hle_U := minTightRatio_mul_goodValue_le hA_ne hpCur_pos hU_sub
          have hne_U : xRatio * M.goodValue pCur (SStar ∪ S) ≠
              M.budgetSum (M.buyerNeighborhood pCur (SStar ∪ S)) :=
            fun heq => hU_not_sub (hS_max (SStar ∪ S) hU_sub heq)
          have hlt_U : xRatio * M.goodValue pCur (SStar ∪ S) <
              M.budgetSum (M.buyerNeighborhood pCur (SStar ∪ S)) :=
            lt_of_le_of_ne hle_U hne_U
          have hnb_split : M.buyerNeighborhood pCur (SStar ∪ S) =
              M.buyerNeighborhood pCur SStar ∪
                ((Finset.univ \ frozenBuyers M A').filter fun i => ∃ g ∈ S, M.utility i g = 1) := by
            rw [buyerNeighborhood_auxPrice_active hnd h01 hinv hU_sub,
              buyerNeighborhood_auxPrice_active hnd h01 hinv hS_sub, hfb',
              buyerNeighborhood_auxPrice_active hnd h01 hinv hS_sub]
            ext i
            simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_union, not_or]
            constructor
            · rintro ⟨hnf, g, hgU, hu1⟩
              rcases hgU with hg1 | hg2
              · exact Or.inl ⟨hnf, g, hg1, hu1⟩
              · by_cases h1 : ∃ g₁ ∈ SStar, M.utility i g₁ = 1
                · exact Or.inl ⟨hnf, h1⟩
                · exact Or.inr ⟨⟨hnf, fun h => h1 h.2⟩, g, hg2, hu1⟩
            · rintro (⟨hnf, g, hg1, hu1⟩ | ⟨⟨hnf, _⟩, g, hg2, hu1⟩)
              · exact ⟨hnf, g, Or.inl hg1, hu1⟩
              · exact ⟨hnf, g, Or.inr hg2, hu1⟩
          have hdisj_nbU : Disjoint (M.buyerNeighborhood pCur SStar)
              ((Finset.univ \ frozenBuyers M A').filter fun i => ∃ g ∈ S, M.utility i g = 1) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            have hf' : i ∈ frozenBuyers M A' := hfb'.symm ▸ Finset.mem_union_right _ hi1
            exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi2).1).2 hf'
          rw [hnb_split, budgetSum, Finset.sum_union hdisj_nbU, hgoodVal_S (SStar ∪ S) hU_sub,
            Finset.sum_union hdisj_SS] at hlt_U
          have hS_eq' : xRatio * ((prevPrice + 1) * ∑ g ∈ SStar, M.supply g) =
              ∑ i ∈ M.buyerNeighborhood pCur SStar, M.budget i := by
            rw [← hgoodVal_S SStar hS_sub]; exact hS_tight
          have hexp : xRatio * ((prevPrice + 1) * (∑ x ∈ SStar, M.supply x + ∑ x ∈ S, M.supply x)) =
              xRatio * ((prevPrice + 1) * ∑ x ∈ SStar, M.supply x) +
                xRatio * ((prevPrice + 1) * ∑ x ∈ S, M.supply x) := by ring
          have hgoal : newPrice * ∑ g ∈ S, M.supply g =
              xRatio * ((prevPrice + 1) * ∑ g ∈ S, M.supply g) := by
            simp only [newPrice]; ring
          rw [hgoal, budgetSum]
          linarith
      have hcard_lt : A'.card < A.card := by
        have hsub : A' ⊂ A := Finset.sdiff_ssubset hS_sub hS_ne
        exact Finset.card_lt_card hsub
      have hcard' : A'.card ≤ fuel := by omega
      obtain ⟨hp_pos, hclear, hsat, hrounds, hq_tail⟩ := ih A' p' newPrice hinv' hcard'
      have hstep_eq : zeroOnePriceLoop M (fuel + 1) A p prevPrice = (do
          let res ← M.findTightSetProgram pCur A
          let newPrice := res.1 * (prevPrice + 1)
          let p' := fun g => if g ∈ res.2 then newPrice else p g
          let tail ← zeroOnePriceLoop M fuel (A \ res.2) p' newPrice
          pure (tail.1, tail.2 + 1)) := by
        simp [zeroOnePriceLoop, hA_empty, pCur]
      rw [hstep_eq]
      have heval : (zeroOnePriceLoop M (fuel + 1) A p prevPrice).eval oracle =
          ((zeroOnePriceLoop M fuel A' p' newPrice).eval oracle |>.1,
           ((zeroOnePriceLoop M fuel A' p' newPrice).eval oracle |>.2) + 1) := by
        rw [hstep_eq]
        simp [FreeM.eval_bind, hft_eval, A', p', newPrice]
      have hcount : (zeroOnePriceLoop M (fuel + 1) A p prevPrice).countQueries oracle =
          (M.findTightSetProgram pCur A).countQueries oracle +
            (zeroOnePriceLoop M fuel A' p' newPrice).countQueries oracle := by
        rw [hstep_eq]
        simp [FreeM.countQueries_bind, hft_eval, A', p', newPrice]
      rw [← hstep_eq, heval, hcount]
      have htri : A.card + A'.card * (A'.card + 1) / 2 ≤ A.card * (A.card + 1) / 2 := by
        have hk : A'.card ≤ A.card - 1 := by omega
        have h1 : A'.card * (A'.card + 1) ≤ (A.card - 1) * A.card := by
          have : A'.card + 1 ≤ A.card := by omega
          exact Nat.mul_le_mul hk this
        have h2 : A'.card * (A'.card + 1) / 2 ≤ (A.card - 1) * A.card / 2 :=
          Nat.div_le_div_right h1
        have h3 : 2 * A.card + (A.card - 1) * A.card = A.card * (A.card + 1) := by
          cases hAc : A.card with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel]; ring
        omega
      exact ⟨hp_pos, hclear, hsat, by omega, le_trans (Nat.add_le_add hft_q hq_tail) htri⟩

/-- Step towards Exercise 5.1 of [Vazirani2007] (Chapter 5, p. 133), not its running-time claim: a
bound on the max-flow queries of one program. For every non-degenerate `0/1` linear Fisher market
`M` (with arbitrary positive real budgets and supplies) and any valid max-flow oracle `oracle`,
`M.zeroOneFisherProgram` computes an exact market equilibrium in at most `|G|` peeling rounds and at
most `|G| (|G| + 1) / 2 + 1 = O(|G|²)` max-flow queries. Only queries are counted; arithmetic and
other work are not, and the running time remains open under #7789. -/
theorem zeroOneFisherProgram_spec {M : LinearFisherMarket I G}
    (hnd : M.IsNonDegenerate) (h01 : M.IsZeroOneUtilities)
    {oracle : {ι : Type u} → MaxFlowQuery I G ι → ι}
    (horacle : IsValidMaxFlowOracle oracle) :
    let res := M.zeroOneFisherProgram.eval oracle
    M.IsEquilibrium res.allocation res.price ∧
    res.rounds ≤ Fintype.card G ∧
    M.zeroOneFisherProgram.countQueries oracle ≤
      Fintype.card G * (Fintype.card G + 1) / 2 + 1 := by
  classical
  have hinit : ZeroOneInv M Finset.univ (fun _ => 0) 0 := by
    refine ⟨le_rfl, fun _ h => absurd (Finset.mem_univ _) h, ?_, ?_, ?_⟩
    · have hfb0 : frozenBuyers M Finset.univ = ∅ := by
        ext i; simp [frozenBuyers]
      simp [goodValue, budgetSum, hfb0]
    · intro S hS
      have hS0 : S = ∅ := by simpa using hS
      subst hS0
      simp only [goodValue, budgetSum, Finset.sum_empty]
      exact Finset.sum_nonneg fun i _ => M.budget_nonneg i
    · intro S _ hSne
      obtain ⟨g₀, hg₀⟩ := hSne
      obtain ⟨i₀, hi₀⟩ := hnd.good_desired g₀
      have hi₀_one : M.utility i₀ g₀ = 1 := utility_eq_one_of_pos h01 hi₀
      have hfb0 : frozenBuyers M Finset.univ = ∅ := by
        ext i; simp [frozenBuyers]
      have hmem : i₀ ∈ (Finset.univ \ frozenBuyers M Finset.univ).filter
          fun i => ∃ g ∈ S, M.utility i g = 1 := by
        simp only [hfb0, Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨g₀, hg₀, hi₀_one⟩
      rw [zero_mul, budgetSum]
      exact lt_of_lt_of_le (hnd.budget_pos i₀)
        (Finset.single_le_sum (fun i _ => M.budget_nonneg i) hmem)
  obtain ⟨hp_pos, hclear, hsat, hrounds, hq_loop⟩ :=
    zeroOnePriceLoop_spec hnd h01 horacle (Fintype.card G) Finset.univ (fun _ => 0) 0 hinit
      (by simp)
  set pr := (zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0).eval oracle
  set pStar := pr.1
  have hW_nn : ∀ u v, 0 ≤ M.equalityNetwork pStar u v :=
    M.equalityNetwork_nonneg fun g => (hp_pos g).le
  obtain ⟨hF_feas, hF_max⟩ := horacle (M.equalityNetwork pStar) hW_nn
  have hsrc : cutWeight (M.equalityNetwork pStar) ({.source} : Finset (FlowVertex I G)) =
      minRealCutBetween (M.equalityNetwork pStar) .source .sink := hsat
  have hsink : cutWeight (M.equalityNetwork pStar)
      (Finset.univ \ ({.sink} : Finset (FlowVertex I G))) =
      minRealCutBetween (M.equalityNetwork pStar) .source .sink := by
    rw [← hsrc, cutWeight_equalityNetwork_source, cutWeight_equalityNetwork_sink]
    exact hclear.symm
  have heq : M.IsEquilibrium
      (moneyFlowToAlloc (ofRealFlow (oracle (.maxFlow (M.equalityNetwork pStar)))) pStar) pStar :=
    isEquilibrium_of_isMaxRealFlow hp_pos hnd.buyer_nonsatiated hnd.good_desired hsrc hsink
      hF_feas hF_max
  have heval : M.zeroOneFisherProgram.eval oracle =
      { allocation := moneyFlowToAlloc
          (ofRealFlow (oracle (.maxFlow (M.equalityNetwork pStar)))) pStar
        price := pStar
        rounds := pr.2 } := by
    simp [zeroOneFisherProgram, FreeM.eval_bind, FreeM.eval_lift, pr, pStar]
  have hcount : M.zeroOneFisherProgram.countQueries oracle =
      (zeroOnePriceLoop M (Fintype.card G) Finset.univ (fun _ => 0) 0).countQueries oracle + 1 := by
    simp [zeroOneFisherProgram, FreeM.countQueries_bind, FreeM.countQueries_lift]
  rw [heval, hcount]
  refine ⟨heq, by simpa using hrounds, ?_⟩
  have hcard_univ : (Finset.univ : Finset G).card = Fintype.card G := Finset.card_univ
  rw [hcard_univ] at hq_loop
  omega

end ZeroOne

end Cslib.GameTheory.Market.LinearFisherMarket
