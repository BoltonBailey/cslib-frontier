/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.GameTheory.Market.BalancedFlow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple uniform-price Fisher markets and iterative tight-set market clearing

This module formalizes the bipartite simple market model and iterative price-raising / binary-search
market-clearing algorithm of [TardosVazirani2007], Section 1.8.1 (Figure 1.4, Lemmas 1.15–1.16, and
Theorem 1.17, pp. 23–26).

In a **simple bipartite Fisher market** (`UniformFisherMarket I G`), each buyer `i : I` has a
nonnegative money budget `budget i` (`m_i`) and access to a subset of goods `{g | desires i g}`
(`S_i ⊆ A`), while each divisible good `g : G` has nonnegative supply `supply g` (`a_j`). Buyers are
indifferent among the goods they have access to and seek to maximize the total quantity of desired
goods purchased; equivalently, `UniformFisherMarket.toLinearFisherMarket` embeds the market into
`LinearFisherMarket I G` with `{0, 1}` marginal utilities. At positive prices `p`, buyer `i`'s
optimal bundles are the budget-exhausting allocations supported on the cheapest goods in `S_i`
(`UniformFisherMarket.isEquilibrium_iff_cheapest`), and equilibrium prices are unique
(`UniformFisherMarket.price_eq_of_isEquilibrium`).

## Main definitions

* `Cslib.GameTheory.Market.UniformFisherMarket`: bipartite Fisher market with buyer budgets, good
  supplies, and bipartite desire relation `desires`.
* `Cslib.GameTheory.Market.UniformFisherMarket.IsNonDegenerate`: positive budgets and supplies with
  nonzero degree for every buyer and every good ([TardosVazirani2007], Section 1.8.1, p. 23).
* `Cslib.GameTheory.Market.UniformFisherMarket.toLinearFisherMarket`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsEquilibrium`: embedding into `LinearFisherMarket`
  and market-clearing equilibrium.
* `Cslib.GameTheory.Market.UniformFisherMarket.supplySum`,
  `Cslib.GameTheory.Market.UniformFisherMarket.budgetSum`,
  `Cslib.GameTheory.Market.UniformFisherMarket.nbr`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsUniformFeasibleOn`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsUniformFeasible`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsTightOn`: Hall-type feasibility and tight sets
  ([TardosVazirani2007], Section 1.8.1, pp. 23–24).
* `Cslib.GameTheory.Market.UniformFisherMarket.flowNetwork`,
  `Cslib.GameTheory.Market.UniformFisherMarket.IsFullSaleAllocOn`: the bipartite money-flow network
  `N(x)` of Figure 1.4 and full-sale allocations at uniform price `x`.
* `Cslib.GameTheory.Market.UniformFisherMarket.minPrice`,
  `Cslib.GameTheory.Market.UniformFisherMarket.maxTightSet`: critical uniform price
  `x* = min_{∅ ≠ S ⊆ A} m(Γ(S)) / a(S)` and unique maximal tight set `S*`.
* `Cslib.GameTheory.Market.recoverRat`: exact recovery of a rational number with denominator at
  most `D` from its `1 / D²`-width binary-search bracket.
* `Cslib.GameTheory.Market.UniformFisherResult`,
  `Cslib.GameTheory.Market.UniformFisherMarket.findCriticalPriceProgram`,
  `Cslib.GameTheory.Market.UniformFisherMarket.uniformFisherProgram`: iterative binary-search and
  max-flow market-clearing algorithm in `Cslib.FreeM (LinearFisherMarket.MaxFlowQuery I G)`.

## Main results

* `Cslib.GameTheory.Market.UniformFisherMarket.isEquilibrium_iff_cheapest`,
  `Cslib.GameTheory.Market.UniformFisherMarket.price_eq_of_isEquilibrium`: cheapest-desired-goods
  characterization and uniqueness of equilibrium prices.
* `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_source_minCut`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_maxFlow_eq`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_iff_exists_alloc`,
  `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasible_iff_exists_alloc`: **Lemma 1.15**
  ([TardosVazirani2007], Section 1.8.1, p. 24): a uniform price `x ≥ 0` is feasible iff `{.source}`
  is a min-cut in `N(x)`, iff max-flow saturates `x · a(A)`, iff all goods can be sold to
  interested buyers within budget.
* `Cslib.GameTheory.Market.UniformFisherMarket.maxTightSet_spec`,
  `Cslib.GameTheory.Market.UniformFisherMarket.cutGoods_maxMinCut_eq_maxTightSet`: uniqueness of
  the maximal tight set `S*` and its residual-graph recovery `S* = A \ W` ([TardosVazirani2007],
  Section 1.8.1, p. 25).
* `Cslib.GameTheory.Market.UniformFisherMarket.isUniformFeasibleOn_sdiff_maxTightSet`,
  `Cslib.GameTheory.Market.UniformFisherMarket.nonzero_degree_sdiff_maxTightSet`,
  `Cslib.GameTheory.Market.UniformFisherMarket.minPrice_lt_minPrice_sdiff`: **Lemma 1.16**
  ([TardosVazirani2007], Section 1.8.1, p. 25): feasibility of `x*` and nonzero vertex degrees on
  the induced subgraph `(A \ S*, B \ Γ(S*))`, plus strict price increase across iterations.
* `Cslib.GameTheory.Market.UniformFisherMarket.uniformFisherProgram_spec`: equilibrium correctness,
  exact rationality (`(priceQ g).den ≤ ∑ g, a g`), `≤ |G|` iteration bound, and polynomial max-flow
  oracle query bound `≤ |G| * (Nat.log 2 ((∑ g, a g)² * (∑ i, m i) + 1) + 2)` in `Cslib.FreeM`,
  formalizing the mathematical and query-complexity content of **Theorem 1.17**
  ([TardosVazirani2007], Section 1.8.1, pp. 25–26; a machine-level bit-complexity runtime bound is
  tracked separately under #7789).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007]
* [V. V. Vazirani, *Combinatorial Algorithms for Market Equilibria*][Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Cslib (FreeM)
open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Query (lowerBoundBy eval_lowerBoundBy countQueries_lowerBoundBy_le)
open Cslib.WeightedCut

/-- A **simple bipartite Fisher market** ([TardosVazirani2007], Section 1.8.1, p. 23): buyers
`i : I` have money budgets `budget i`, divisible goods `g : G` have supplies `supply g`, and each
buyer `i` is interested equally in all goods `g` satisfying `desires i g`. -/
structure UniformFisherMarket (I G : Type*) where
  /-- Money budget `m_i` possessed by buyer `i`. -/
  budget : I → ℝ
  /-- Supply `a_j` of divisible good `j`. -/
  supply : G → ℝ
  /-- Bipartite desire relation: `desires i g` iff good `g ∈ S_i` is accessible to buyer `i`. -/
  desires : I → G → Prop
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace UniformFisherMarket

/-! ### Basic structure, linear-Fisher embedding, and equilibrium characterization -/

section Basic

variable {I G : Type*}

/-- Non-degeneracy conditions of [TardosVazirani2007], Section 1.8.1, p. 23: strictly positive
budgets and supplies, every buyer desires at least one good, and every good has at least one
interested buyer. -/
structure IsNonDegenerate (M : UniformFisherMarket I G) : Prop where
  /-- Every buyer has a strictly positive budget (`m_i ≠ 0`). -/
  budget_pos : ∀ i : I, 0 < M.budget i
  /-- Every good has strictly positive supply (`a_j ≠ 0`). -/
  supply_pos : ∀ g : G, 0 < M.supply g
  /-- Every buyer has access to at least one good (`S_i ≠ ∅`). -/
  buyer_has_good : ∀ i : I, ∃ g : G, M.desires i g
  /-- Every good is desired by at least one buyer. -/
  good_has_buyer : ∀ g : G, ∃ i : I, M.desires i g

/-- Embed a `UniformFisherMarket` into `LinearFisherMarket` with `{0, 1}` marginal utilities
`u i g = 1` if `desires i g` and `0` otherwise. -/
noncomputable def toLinearFisherMarket (M : UniformFisherMarket I G) :
    LinearFisherMarket I G where
  budget := M.budget
  supply := M.supply
  utility i g := open scoped Classical in if M.desires i g then 1 else 0
  budget_nonneg := M.budget_nonneg
  supply_nonneg := M.supply_nonneg
  utility_nonneg i g := by classical split_ifs <;> norm_num

@[simp]
theorem toLinearFisherMarket_budget (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.budget = M.budget := by rfl

@[simp]
theorem toLinearFisherMarket_supply (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.supply = M.supply := by rfl

theorem toLinearFisherMarket_utility_pos_iff (M : UniformFisherMarket I G) (i : I) (g : G) :
    0 < M.toLinearFisherMarket.utility i g ↔ M.desires i g := by
  classical
  simp only [toLinearFisherMarket]
  split_ifs with h <;> simp [h]

theorem toLinearFisherMarket_isNonDegenerate_iff (M : UniformFisherMarket I G) :
    M.toLinearFisherMarket.IsNonDegenerate ↔ M.IsNonDegenerate := by
  constructor
  · rintro ⟨hb, hs, hbg, hgb⟩
    exact ⟨hb, hs,
      fun i => let ⟨g, hg⟩ := hbg i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).1 hg⟩,
      fun g => let ⟨i, hi⟩ := hgb g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).1 hi⟩⟩
  · rintro ⟨hb, hs, hbg, hgb⟩
    exact ⟨hb, hs,
      fun i => let ⟨g, hg⟩ := hbg i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).2 hg⟩,
      fun g => let ⟨i, hi⟩ := hgb g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).2 hi⟩⟩

/-- Market-clearing equilibrium `(x, p)` of `M`, inherited from `M.toLinearFisherMarket`. -/
@[expose] def IsEquilibrium [Fintype I] [Fintype G] (M : UniformFisherMarket I G)
    (x : I → G → ℝ) (p : G → ℝ) : Prop :=
  M.toLinearFisherMarket.IsEquilibrium x p

/-- **Cheapest-desired-goods characterization of equilibrium** ([TardosVazirani2007],
Section 1.8.1, p. 23): when every buyer desires some good and every good has an interested buyer,
`(x, p)` is a market equilibrium iff prices are strictly positive, bundles are nonnegative, every
good clears (`∑ i, x i g = supply g`), every buyer exhausts her budget (`∑ g, p g * x i g =
budget i`), and every buyer only purchases cheapest goods among those she desires. -/
theorem isEquilibrium_iff_cheapest [Fintype I] [Fintype G] {M : UniformFisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ}
    (hbuyer : ∀ i : I, ∃ g : G, M.desires i g) (hgood : ∀ g : G, ∃ i : I, M.desires i g) :
    M.IsEquilibrium x p ↔
      (∀ g : G, 0 < p g) ∧
      (∀ (i : I) (g : G), 0 ≤ x i g) ∧
      (∀ g : G, ∑ i : I, x i g = M.supply g) ∧
      (∀ i : I, ∑ g : G, p g * x i g = M.budget i) ∧
      ∀ (i : I) (g : G), 0 < x i g → M.desires i g ∧ ∀ g' : G, M.desires i g' → p g ≤ p g' := by
  classical
  have hbuyer' : ∀ i : I, ∃ g : G, 0 < M.toLinearFisherMarket.utility i g := fun i =>
    let ⟨g, hg⟩ := hbuyer i; ⟨g, (M.toLinearFisherMarket_utility_pos_iff i g).2 hg⟩
  have hgood' : ∀ g : G, ∃ i : I, 0 < M.toLinearFisherMarket.utility i g := fun g =>
    let ⟨i, hi⟩ := hgood g; ⟨i, (M.toLinearFisherMarket_utility_pos_iff i g).2 hi⟩
  rw [IsEquilibrium, LinearFisherMarket.isEquilibrium_iff_bangPerBuck hbuyer' hgood']
  simp only [toLinearFisherMarket_supply, toLinearFisherMarket_budget, expenditure_eq_sum]
  refine and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall₃_congr fun i g _ => ?_
  constructor
  · intro hmax
    have hdes : M.desires i g := by
      obtain ⟨g₀, hg₀⟩ := hbuyer i
      have hle := hmax g₀
      simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hg₀, ↓reduceIte] at hle
      by_contra hnot
      simp only [hnot, ↓reduceIte, zero_div] at hle
      exact (div_pos one_pos (hp g₀)).not_ge hle
    refine ⟨hdes, fun g' hg' => ?_⟩
    have hle := hmax g'
    simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hdes, hg',
      ↓reduceIte] at hle
    exact (one_div_le_one_div (hp g') (hp g)).1 hle
  · rintro ⟨hdes, hcheap⟩ g'
    simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket, hdes, ↓reduceIte]
    split_ifs with hg'
    · exact (one_div_le_one_div (hp g') (hp g)).2 (hcheap g' hg')
    · rw [zero_div]
      exact (div_pos one_pos (hp g)).le

/-- **Uniqueness of equilibrium prices** ([TardosVazirani2007], Section 1.8.1, p. 23;
[Vazirani2007], Theorem 5.1): in a non-degenerate simple bipartite Fisher market, all market
equilibria have the same price vector. -/
theorem price_eq_of_isEquilibrium [Fintype I] [Fintype G] {M : UniformFisherMarket I G}
    (hnd : M.IsNonDegenerate) {x₁ x₂ : I → G → ℝ} {p₁ p₂ : G → ℝ}
    (h₁ : M.IsEquilibrium x₁ p₁) (h₂ : M.IsEquilibrium x₂ p₂) : p₁ = p₂ :=
  LinearFisherMarket.price_eq_of_isEquilibrium
    (M.toLinearFisherMarket_isNonDegenerate_iff.2 hnd) h₁ h₂

end Basic

/-! ### Bipartite neighborhoods, uniform feasibility, and Lemma 1.15 -/

section FeasibilityAndLemma115

variable {I G : Type*}

/-- Total supply `a(S) = ∑ g ∈ S, supply g` of goods in `S` ([TardosVazirani2007], Section 1.8.1,
p. 23). -/
@[expose] def supplySum (M : UniformFisherMarket I G) (S : Finset G) : ℝ :=
  ∑ g ∈ S, M.supply g

/-- Total money `m(T) = ∑ i ∈ T, budget i` of buyers in `T` ([TardosVazirani2007], Section 1.8.1,
p. 23). -/
@[expose] def budgetSum (M : UniformFisherMarket I G) (T : Finset I) : ℝ :=
  ∑ i ∈ T, M.budget i

/-- Restricted bipartite neighborhood `Γ_B(S) = {i ∈ B | ∃ g ∈ S, desires i g}`
([TardosVazirani2007], Section 1.8.1, pp. 23–25). -/
noncomputable def nbr (M : UniformFisherMarket I G) (B : Finset I) (S : Finset G) : Finset I :=
  LinearFisherMarket.bipNbr B (fun g i => M.desires i g) S

/-- Full-market neighborhood `Γ(S) = {i | ∃ g ∈ S, desires i g}` ([TardosVazirani2007],
Section 1.8.1, p. 23). -/
noncomputable def neighborhood [Fintype I] (M : UniformFisherMarket I G) (S : Finset G) :
    Finset I :=
  M.nbr Finset.univ S

theorem mem_nbr {M : UniformFisherMarket I G} {B : Finset I} {S : Finset G} {i : I} :
    i ∈ M.nbr B S ↔ i ∈ B ∧ ∃ g ∈ S, M.desires i g :=
  LinearFisherMarket.mem_bipNbr

theorem nbr_subset {M : UniformFisherMarket I G} (B : Finset I) (S : Finset G) :
    M.nbr B S ⊆ B := fun _ hi => (mem_nbr.1 hi).1

theorem nbr_empty (M : UniformFisherMarket I G) (B : Finset I) : M.nbr B ∅ = ∅ :=
  LinearFisherMarket.bipNbr_empty B _

/-- Feasibility of a uniform price `x` on active goods `A` and active buyers `B`:
`∀ S ⊆ A, x * a(S) ≤ m(Γ_B(S))` ([TardosVazirani2007], Section 1.8.1, p. 24). -/
@[expose] def IsUniformFeasibleOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) : Prop :=
  ∀ S ⊆ A, x * M.supplySum S ≤ M.budgetSum (M.nbr B S)

/-- Feasibility of a uniform price `x` on the full market ([TardosVazirani2007], Section 1.8.1,
p. 24). -/
@[expose] def IsUniformFeasible [Fintype I] [Fintype G] (M : UniformFisherMarket I G)
    (x : ℝ) : Prop :=
  M.IsUniformFeasibleOn Finset.univ Finset.univ x

/-- Tightness of a subset `S ⊆ A` at uniform price `x` on `(A, B)`:
`x * a(S) = m(Γ_B(S))` ([TardosVazirani2007], Section 1.8.1, p. 24). -/
@[expose] def IsTightOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) (S : Finset G) : Prop :=
  S ⊆ A ∧ x * M.supplySum S = M.budgetSum (M.nbr B S)

/-- The bipartite money-flow network `N(x)` on active goods `A` and buyers `B`
([TardosVazirani2007], Section 1.8.1, Figure 1.4, p. 24): source-to-good capacity `x * supply g`,
buyer-to-sink capacity `budget i`, and non-binding bipartite arc capacity on desired pairs. -/
noncomputable def flowNetwork (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) :
    LinearFisherMarket.FlowVertex I G → LinearFisherMarket.FlowVertex I G → ℝ :=
  LinearFisherMarket.bipCap A B (fun g => x * M.supply g) M.budget (fun g i => M.desires i g)

theorem flowNetwork_nonneg {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I} {x : ℝ}
    (hx : 0 ≤ x) (u v : LinearFisherMarket.FlowVertex I G) :
    0 ≤ M.flowNetwork A B x u v :=
  LinearFisherMarket.bipCap_nonneg (fun g _ => mul_nonneg hx (M.supply_nonneg g))
    (fun i _ => M.budget_nonneg i) u v

/-- A full-sale allocation at uniform price `x` on active goods `A` and buyers `B`: nonnegative,
supported on desired pairs in `B × A`, completely selling every good in `A`, and respecting every
buyer's budget at uniform price `x` ([TardosVazirani2007], Lemma 1.15, p. 24). -/
@[expose] def IsFullSaleAllocOn (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) (alloc : I → G → ℝ) : Prop :=
  (∀ i g, 0 ≤ alloc i g) ∧
  (∀ i g, 0 < alloc i g → i ∈ B ∧ g ∈ A ∧ M.desires i g) ∧
  (∀ g ∈ A, ∑ i ∈ B, alloc i g = M.supply g) ∧
  (∀ i ∈ B, ∑ g ∈ A, x * alloc i g ≤ M.budget i)

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

theorem cutWeight_flowNetwork_source (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (x : ℝ) :
    cutWeight (M.flowNetwork A B x) ({.source} : Finset (LinearFisherMarket.FlowVertex I G)) =
      x * M.supplySum A := by
  rw [flowNetwork, LinearFisherMarket.cutWeight_bipCap_source, supplySum, Finset.mul_sum]

/-- **Lemma 1.15 (min-cut form)** ([TardosVazirani2007], Section 1.8.1, p. 24): for `x ≥ 0`,
uniform price `x` is feasible on `(A, B)` iff `{.source}` is a minimum `s`–`t` cut in `N(x)`. -/
theorem isUniformFeasibleOn_iff_source_minCut {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x) :
    M.IsUniformFeasibleOn A B x ↔
      cutWeight (M.flowNetwork A B x) ({.source} : Finset (LinearFisherMarket.FlowVertex I G)) =
        minRealCutBetween (M.flowNetwork A B x) .source .sink := by
  rw [flowNetwork, LinearFisherMarket.source_minCut_bipCap_iff
    (fun g _ => mul_nonneg hx (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i)]
  simp only [IsUniformFeasibleOn, supplySum, budgetSum, nbr, Finset.mul_sum]

omit [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (max-flow saturation form)** ([TardosVazirani2007], Section 1.8.1, p. 24): for
`x ≥ 0` and any maximum `s`–`t` flow `F` in `N(x)`, uniform price `x` is feasible on `(A, B)` iff
`F` has value `x * a(A)`. -/
theorem isUniformFeasibleOn_iff_maxFlow_eq {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hFmax : IsMaxRealFlow (M.flowNetwork A B x) .source .sink (realNetOut F .source)) :
    M.IsUniformFeasibleOn A B x ↔ realNetOut F .source = x * M.supplySum A := by
  classical
  have hval : realNetOut F .source = minRealCutBetween (M.flowNetwork A B x) .source .sink :=
    IsGreatest.unique hFmax (isMaxRealFlow_minRealCutBetween (M.flowNetwork_nonneg hx) (by simp))
  rw [isUniformFeasibleOn_iff_source_minCut hx, cutWeight_flowNetwork_source, ← hval, eq_comm]

omit [DecidableEq I] [DecidableEq G] in
/-- At any feasible uniform price `x ≥ 0`, every maximum `s`–`t` flow in `N(x)` saturates all
source-to-good arcs in `A`. -/
private theorem maxFlow_sat_goods {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x) (hfeas : M.IsUniformFeasibleOn A B x)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B x) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B x) .source .sink (realNetOut F .source)) :
    ∀ g ∈ A, ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g i = x * M.supply g := by
  have hval := (isUniformFeasibleOn_iff_maxFlow_eq hx hFmax).1 hfeas
  obtain ⟨hf_bip, -, -, hFval⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  intro g hg
  have hdiff : ∑ g' ∈ A, (x * M.supply g' - ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g' i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    change x * M.supplySum A - ∑ g' ∈ A, ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g' i = 0
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun g' hg' =>
    sub_nonneg.2 (hf_bip.2.2.1 g' hg')).1 hdiff g hg
  linarith

omit [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (allocation form on `(A, B)`)** ([TardosVazirani2007], Section 1.8.1, p. 24):
assuming every good in `A` has an interested buyer in `B`, a uniform price `x ≥ 0` is feasible iff
all goods in `A` can be completely sold to interested buyers in `B` within their budgets. -/
theorem isUniformFeasibleOn_iff_exists_alloc [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} {x : ℝ} (hx : 0 ≤ x)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) :
    M.IsUniformFeasibleOn A B x ↔ ∃ alloc : I → G → ℝ, M.IsFullSaleAllocOn A B x alloc := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  classical
  constructor
  · intro hfeas
    rcases hx.eq_or_lt with rfl | hx_pos
    · choose witness hwB hwD using hgood
      refine ⟨fun i g => if h : g ∈ A then if i = witness g h then M.supply g else 0 else 0,
        fun i g => ?_, fun i g hpos => ?_, fun g hg => ?_, fun i _ => ?_⟩
      · dsimp only
        split_ifs
        · exact M.supply_nonneg g
        · exact le_rfl
        · exact le_rfl
      · dsimp only at hpos
        split_ifs at hpos with hg hi
        · subst hi; exact ⟨hwB g hg, hg, hwD g hg⟩
        · exact (lt_irrefl (0 : ℝ) hpos).elim
        · exact (lt_irrefl (0 : ℝ) hpos).elim
      · simp only [hg, ↓reduceDIte, Finset.sum_ite_eq', hwB g hg, ↓reduceIte]
      · simp only [zero_mul, Finset.sum_const_zero, M.budget_nonneg i]
    · obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx_pos.le) .source .sink
      obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
      have hsatG := maxFlow_sat_goods hx_pos.le hfeas hF hFmax
      set f := LinearFisherMarket.ofRealFlow F
      refine ⟨fun i g => f g i / x, fun i g => div_nonneg (hf_bip.1 g i) hx_pos.le,
        fun i g hpos => ?_, fun g hg => ?_, fun i hi => ?_⟩
      · have hfg : 0 < f g i := (div_pos_iff_of_pos_right hx_pos).1 hpos
        obtain ⟨hgA, hiB, hdes⟩ := hf_bip.2.1 g i hfg
        exact ⟨hiB, hgA, hdes⟩
      · rw [← Finset.sum_div, hsatG g hg, mul_div_cancel_left₀ _ hx_pos.ne']
      · calc
          ∑ g ∈ A, x * (f g i / x) = ∑ g ∈ A, f g i :=
            Finset.sum_congr rfl fun g _ => mul_div_cancel₀ _ hx_pos.ne'
          _ ≤ M.budget i := hf_bip.2.2.2 i hi
  · rintro ⟨alloc, hnn, hsupp, hclear, hbud⟩ S hSA
    have hzero : ∀ i ∈ B, ∀ g ∈ S, i ∉ M.nbr B S → alloc i g = 0 := by
      intro i hiB g hgS hnot
      refine le_antisymm (not_lt.1 fun hpos => hnot ?_) (hnn i g)
      exact mem_nbr.2 ⟨hiB, g, hgS, (hsupp i g hpos).2.2⟩
    calc
      x * M.supplySum S = ∑ g ∈ S, ∑ i ∈ B, x * alloc i g := by
        rw [supplySum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [← Finset.mul_sum, hclear g (hSA hg)]
      _ = ∑ i ∈ B, ∑ g ∈ S, x * alloc i g := Finset.sum_comm
      _ = ∑ i ∈ M.nbr B S, ∑ g ∈ S, x * alloc i g := by
        symm
        refine Finset.sum_subset (M.nbr_subset B S) fun i hiB hnot => ?_
        exact Finset.sum_eq_zero fun g hgS => by rw [hzero i hiB g hgS hnot, mul_zero]
      _ ≤ ∑ i ∈ M.nbr B S, ∑ g ∈ A, x * alloc i g :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hSA
          fun g _ _ => mul_nonneg hx (hnn i g)
      _ ≤ M.budgetSum (M.nbr B S) :=
        Finset.sum_le_sum fun i hi => hbud i (M.nbr_subset B S hi)

omit [DecidableEq I] [DecidableEq G] in
/-- **Lemma 1.15 (full-market statement)** ([TardosVazirani2007], Section 1.8.1, p. 24). -/
theorem isUniformFeasible_iff_exists_alloc {M : UniformFisherMarket I G} {x : ℝ} (hx : 0 ≤ x)
    (hgood : ∀ g : G, ∃ i : I, M.desires i g) :
    M.IsUniformFeasible x ↔
      ∃ alloc : I → G → ℝ, M.IsFullSaleAllocOn Finset.univ Finset.univ x alloc :=
  isUniformFeasibleOn_iff_exists_alloc hx fun g _ =>
    let ⟨i, hi⟩ := hgood g; ⟨i, Finset.mem_univ i, hi⟩

end FeasibilityAndLemma115

/-! ### Critical price `x*`, maximal tight set `S*`, residual cut, and Lemma 1.16 -/

section TightSetsAndLemma116

variable {I G : Type*}

/-- Critical uniform price `x* = min_{∅ ≠ S ⊆ A} m(Γ_B(S)) / a(S)`: the largest feasible uniform
price on `(A, B)` ([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
noncomputable def minPrice (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (hA : A.Nonempty) : ℝ :=
  (A.powerset.filter Finset.Nonempty).inf'
    (⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩ :
      (A.powerset.filter Finset.Nonempty).Nonempty)
    fun S => M.budgetSum (M.nbr B S) / M.supplySum S

/-- Union of all tight sets `S ⊆ A` at the critical price `x* = M.minPrice A B hA`; this is the
unique maximal tight set `S*` ([TardosVazirani2007], Section 1.8.1, p. 25). -/
noncomputable def maxTightSet [DecidableEq G] (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (hA : A.Nonempty) : Finset G :=
  open scoped Classical in
  (A.powerset.filter fun S => M.IsTightOn A B (M.minPrice A B hA) S).biUnion id

private theorem supplySum_pos {M : UniformFisherMarket I G} {A S : Finset G}
    (hsup : ∀ g ∈ A, 0 < M.supply g) (hSA : S ⊆ A) (hS : S.Nonempty) :
    0 < M.supplySum S := by
  obtain ⟨g₀, hg₀⟩ := hS
  exact (hsup g₀ (hSA hg₀)).trans_le
    (Finset.single_le_sum (fun g hg => (hsup g (hSA hg)).le) hg₀)

theorem minPrice_le {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) {S : Finset G} (hSA : S ⊆ A) (hS : S.Nonempty) :
    M.minPrice A B hA ≤ M.budgetSum (M.nbr B S) / M.supplySum S :=
  Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hS⟩)

theorem minPrice_nonneg {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    0 ≤ M.minPrice A B hA := by
  refine Finset.le_inf' _ _ fun S hS => ?_
  obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
  exact div_nonneg (Finset.sum_nonneg fun i _ => M.budget_nonneg i)
    (supplySum_pos hsup (Finset.mem_powerset.1 hSA) hSne).le

theorem minPrice_pos {M : UniformFisherMarket I G} {A : Finset G} {B : Finset I}
    (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) (hbud : ∀ i ∈ B, 0 < M.budget i)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) :
    0 < M.minPrice A B hA := by
  refine (Finset.lt_inf'_iff _).2 fun S hS => ?_
  obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
  have hSA' : S ⊆ A := Finset.mem_powerset.1 hSA
  obtain ⟨g₀, hg₀⟩ := hSne
  obtain ⟨i₀, hi₀B, hi₀D⟩ := hgood g₀ (hSA' hg₀)
  have hi₀_mem : i₀ ∈ M.nbr B S := mem_nbr.2 ⟨hi₀B, g₀, hg₀, hi₀D⟩
  have hbud_pos : 0 < M.budgetSum (M.nbr B S) :=
    (hbud i₀ hi₀B).trans_le
      (Finset.single_le_sum (fun i _ => M.budget_nonneg i) hi₀_mem)
  exact div_pos hbud_pos (supplySum_pos hsup hSA' ⟨g₀, hg₀⟩)

/-- Uniform price `x` is feasible on `(A, B)` if and only if `x ≤ M.minPrice A B hA`
([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
theorem isUniformFeasibleOn_iff_le_minPrice {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) (x : ℝ) :
    M.IsUniformFeasibleOn A B x ↔ x ≤ M.minPrice A B hA := by
  constructor
  · intro hfeas
    refine Finset.le_inf' _ _ fun S hS => ?_
    obtain ⟨hSA, hSne⟩ := Finset.mem_filter.1 hS
    have hSA' : S ⊆ A := Finset.mem_powerset.1 hSA
    exact (le_div_iff₀ (supplySum_pos hsup hSA' hSne)).2 (hfeas S hSA')
  · intro hx S hSA
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [supplySum, budgetSum, nbr_empty]
    · have hle : M.minPrice A B hA ≤ M.budgetSum (M.nbr B S) / M.supplySum S :=
        Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSA, hSne⟩)
      exact (le_div_iff₀ (supplySum_pos hsup hSA hSne)).1 (hx.trans hle)

private theorem budgetSum_nbr_union_add_inter_le [DecidableEq G]
    (M : UniformFisherMarket I G) (B : Finset I) (S₁ S₂ : Finset G) :
    M.budgetSum (M.nbr B (S₁ ∪ S₂)) + M.budgetSum (M.nbr B (S₁ ∩ S₂)) ≤
      M.budgetSum (M.nbr B S₁) + M.budgetSum (M.nbr B S₂) := by
  classical
  have hunion : M.nbr B (S₁ ∪ S₂) = M.nbr B S₁ ∪ M.nbr B S₂ :=
    LinearFisherMarket.bipNbr_union B _ S₁ S₂
  have hinter : M.budgetSum (M.nbr B (S₁ ∩ S₂)) ≤ M.budgetSum (M.nbr B S₁ ∩ M.nbr B S₂) :=
    Finset.sum_le_sum_of_subset_of_nonneg (LinearFisherMarket.bipNbr_inter_subset B _ S₁ S₂)
      fun i _ _ => M.budget_nonneg i
  have hmod : M.budgetSum (M.nbr B S₁ ∪ M.nbr B S₂) + M.budgetSum (M.nbr B S₁ ∩ M.nbr B S₂) =
      M.budgetSum (M.nbr B S₁) + M.budgetSum (M.nbr B S₂) :=
    Finset.sum_union_inter
  rw [hunion]
  linarith

/-- **Unique maximal tight set specification** ([TardosVazirani2007], Section 1.8.1, p. 25):
`S* = M.maxTightSet A B hA` is nonempty, contained in `A`, tight at `x* = M.minPrice A B hA`, and
contains every tight subset of `A` at `x*`. -/
theorem maxTightSet_spec [DecidableEq G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    let xStar := M.minPrice A B hA
    let SStar := M.maxTightSet A B hA
    SStar ⊆ A ∧ SStar.Nonempty ∧ M.IsTightOn A B xStar SStar ∧
      ∀ S : Finset G, M.IsTightOn A B xStar S → S ⊆ SStar := by
  classical
  intro xStar SStar
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  have hsubA : SStar ⊆ A := by
    intro g hg
    obtain ⟨S, hS, hgS⟩ := Finset.mem_biUnion.1 hg
    exact Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 hgS
  have hmax_sub : ∀ S : Finset G, M.IsTightOn A B xStar S → S ⊆ SStar := fun S hS g hg =>
    Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hS.1, hS⟩, hg⟩
  have hne : SStar.Nonempty := by
    obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf'
      ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩
      (fun S => M.budgetSum (M.nbr B S) / M.supplySum S)
    obtain ⟨hS₀A, hS₀ne⟩ := Finset.mem_filter.1 hS₀_mem
    have hS₀A' : S₀ ⊆ A := Finset.mem_powerset.1 hS₀A
    have htight : M.IsTightOn A B xStar S₀ :=
      ⟨hS₀A', (eq_div_iff (supplySum_pos hsup hS₀A' hS₀ne).ne').1 hS₀_eq⟩
    exact hS₀ne.mono (hmax_sub S₀ htight)
  have hunion : ∀ S₁ S₂ : Finset G, M.IsTightOn A B xStar S₁ → M.IsTightOn A B xStar S₂ →
      M.IsTightOn A B xStar (S₁ ∪ S₂) := by
    intro S₁ S₂ h₁ h₂
    refine ⟨Finset.union_subset h₁.1 h₂.1, ?_⟩
    have hval : M.supplySum (S₁ ∪ S₂) + M.supplySum (S₁ ∩ S₂) =
        M.supplySum S₁ + M.supplySum S₂ := Finset.sum_union_inter
    have hvalx : xStar * M.supplySum (S₁ ∪ S₂) + xStar * M.supplySum (S₁ ∩ S₂) =
        xStar * M.supplySum S₁ + xStar * M.supplySum S₂ := by
      rw [← mul_add, ← mul_add, hval]
    have hsub_u := hfeas (S₁ ∪ S₂) (Finset.union_subset h₁.1 h₂.1)
    have hsub_i := hfeas (S₁ ∩ S₂) (Finset.inter_subset_left.trans h₁.1)
    have hnbr := budgetSum_nbr_union_add_inter_le M B S₁ S₂
    linarith [h₁.2, h₂.2]
  have htight_SStar : M.IsTightOn A B xStar SStar := by
    have hbi : ∀ (F : Finset (Finset G)), (∀ S ∈ F, M.IsTightOn A B xStar S) →
        M.IsTightOn A B xStar (F.biUnion id) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨Finset.empty_subset A, by simp [supplySum, budgetSum, nbr_empty]⟩
      | @insert S F _ ih =>
        intro hF
        rw [Finset.biUnion_insert]
        exact hunion S (F.biUnion id) (hF S (Finset.mem_insert_self S F))
          (ih fun T hT => hF T (Finset.mem_insert_of_mem hT))
    exact hbi _ fun S hS => (Finset.mem_filter.1 hS).2
  exact ⟨hsubA, hne, htight_SStar, hmax_sub⟩

variable [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- **Residual-graph recovery of the maximal tight set `S*`** ([TardosVazirani2007],
Section 1.8.1, p. 25): for any maximum `s`–`t` flow `F` in `N(x*)`, the goods in `A` that cannot
reach `t` in the residual graph of `F` (`A \ W`) equal `M.maxTightSet A B hA`. -/
theorem cutGoods_maxMinCut_eq_maxTightSet {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink
      (realNetOut F .source)) :
    LinearFisherMarket.cutGoods A (maxMinCut (M.flowNetwork A B (M.minPrice A B hA)) F .sink) =
      M.maxTightSet A B hA := by
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set W := M.flowNetwork A B xStar
  set X := maxMinCut W F .sink
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  have hW_nn : ∀ u v, 0 ≤ W u v := M.flowNetwork_nonneg hx0
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  have hsrc_min : cutWeight W ({.source} : Finset (LinearFisherMarket.FlowVertex I G)) =
      minRealCutBetween W .source .sink :=
    (isUniformFeasibleOn_iff_source_minCut hx0).1 hfeas
  have hmin_eq : minRealCutBetween W .source .sink = xStar * M.supplySum A := by
    rw [← hsrc_min, cutWeight_flowNetwork_source]
  obtain ⟨hSStar_sub, -, hSStar_tight, hSStar_max⟩ := maxTightSet_spec (B := B) hA hsup
  apply Finset.Subset.antisymm
  · -- `cutGoods A X` is tight at `x*`, hence `⊆ S*`.
    set T := LinearFisherMarket.cutGoods A X
    have hTA : T ⊆ A := Finset.filter_subset _ _
    have hsX := source_mem_maxMinCut hF hFmax (by simp)
    have htX := sink_notMem_maxMinCut W F .sink
    have hX_min : cutWeight W X = minRealCutBetween W .source .sink :=
      cutWeight_maxMinCut hW_nn (by simp) hF hFmax
    have hnc := LinearFisherMarket.no_cross_of_minCut
      (fun g _ => mul_nonneg hx0 (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i) hsX htX hX_min
    have hcw : cutWeight W X =
        (∑ g ∈ A \ T, xStar * M.supply g) + ∑ i ∈ LinearFisherMarket.cutBuyers B X, M.budget i :=
      LinearFisherMarket.cutWeight_bipCap_of_no_cross
        (a := fun g => xStar * M.supply g) (b := M.budget) hsX htX hnc
    have hnbr_sub : M.nbr B T ⊆ LinearFisherMarket.cutBuyers B X := by
      intro i hi
      obtain ⟨hiB, g, hgT, hdes⟩ := mem_nbr.1 hi
      by_contra hnot
      exact hnc g hgT i (Finset.mem_sdiff.2 ⟨hiB, hnot⟩) hdes
    have hbud_le : M.budgetSum (M.nbr B T) ≤
        ∑ i ∈ LinearFisherMarket.cutBuyers B X, M.budget i :=
      Finset.sum_le_sum_of_subset_of_nonneg hnbr_sub fun i _ _ => M.budget_nonneg i
    have hsplit : xStar * M.supplySum A =
        (∑ g ∈ A \ T, xStar * M.supply g) + xStar * M.supplySum T := by
      rw [supplySum, supplySum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hTA]
    have hT_tight : M.IsTightOn A B xStar T :=
      ⟨hTA, le_antisymm (hfeas T hTA) (by linarith [hX_min, hmin_eq, hcw, hbud_le, hsplit])⟩
    exact hSStar_max T hT_tight
  · -- `mkCut S* (Γ_B(S*))` is a min-cut, hence `⊆ X`, giving `S* ⊆ cutGoods A X`.
    set Y := LinearFisherMarket.mkCut SStar (M.nbr B SStar)
    have hcutG_Y : LinearFisherMarket.cutGoods A Y = SStar := by
      ext g
      simp only [LinearFisherMarket.cutGoods, Finset.mem_filter, Y,
        LinearFisherMarket.good_mem_mkCut_iff, and_iff_right_iff_imp]
      exact fun hg => hSStar_sub hg
    have hcutB_Y : LinearFisherMarket.cutBuyers B Y = M.nbr B SStar := by
      ext i
      simp only [LinearFisherMarket.cutBuyers, Finset.mem_filter, Y,
        LinearFisherMarket.buyer_mem_mkCut_iff, and_iff_right_iff_imp]
      exact fun hi => M.nbr_subset B SStar hi
    have hnc_Y : ∀ g ∈ LinearFisherMarket.cutGoods A Y,
        ∀ i ∈ B \ LinearFisherMarket.cutBuyers B Y, ¬ M.desires i g := by
      intro g hg i hi hdes
      rw [hcutG_Y] at hg
      rw [Finset.mem_sdiff, hcutB_Y, mem_nbr] at hi
      exact hi.2 ⟨hi.1, g, hg, hdes⟩
    have hcw_Y : cutWeight W Y = minRealCutBetween W .source .sink := by
      have hW_bip : W = LinearFisherMarket.bipCap A B (fun g => xStar * M.supply g) M.budget
          (fun g i => M.desires i g) := rfl
      rw [hmin_eq, hW_bip, LinearFisherMarket.cutWeight_bipCap_of_no_cross
        (LinearFisherMarket.source_mem_mkCut _ _) (LinearFisherMarket.sink_notMem_mkCut _ _) hnc_Y,
        hcutG_Y, hcutB_Y]
      have hsplit : xStar * M.supplySum A =
          (∑ g ∈ A \ SStar, xStar * M.supply g) + xStar * M.supplySum SStar := by
        rw [supplySum, supplySum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_union Finset.disjoint_sdiff.symm, Finset.sdiff_union_of_subset hSStar_sub]
      change (∑ g ∈ A \ SStar, xStar * M.supply g) + M.budgetSum (M.nbr B SStar) = _
      linarith [hSStar_tight.2]
    have hY_sub_X : Y ⊆ X :=
      subset_maxMinCut_of_minCut hW_nn (by simp) hF hFmax
        (LinearFisherMarket.source_mem_mkCut _ _) (LinearFisherMarket.sink_notMem_mkCut _ _) hcw_Y
    intro g hg
    exact Finset.mem_filter.2
      ⟨hSStar_sub hg, hY_sub_X ((LinearFisherMarket.good_mem_mkCut_iff _ _ g).2 hg)⟩

/-- **Tight-set saturation and decoupling of any maximum flow at `x*`** ([TardosVazirani2007],
Section 1.8.1, proof of Lemma 1.16, p. 25): in any maximum `s`–`t` flow `F` of `N(x*)`,
every good in `A` is saturated, every buyer in `Γ_B(S*)` exhausts her budget entirely on `S*`,
no flow crosses from `A \ S*` to `Γ_B(S*)`, and consequently all flow from `A \ S*` enters
`B \ Γ_B(S*)`. -/
theorem maxFlow_tightSet_spec {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    {F : LinearFisherMarket.FlowVertex I G × LinearFisherMarket.FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink F)
    (hFmax : IsMaxRealFlow (M.flowNetwork A B (M.minPrice A B hA)) .source .sink
      (realNetOut F .source)) :
    let xStar := M.minPrice A B hA
    let SStar := M.maxTightSet A B hA
    let TStar := M.nbr B SStar
    let f := LinearFisherMarket.ofRealFlow F
    (∀ g ∈ A, ∑ i ∈ B, f g i = xStar * M.supply g) ∧
    (∀ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budget i) ∧
    (∀ g ∈ A \ SStar, ∀ i ∈ TStar, f g i = 0) ∧
    (∀ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i = xStar * M.supply g) := by
  intro xStar SStar TStar f
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  have hfeas : M.IsUniformFeasibleOn A B xStar :=
    (isUniformFeasibleOn_iff_le_minPrice hA hsup xStar).2 le_rfl
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨hSStar_sub, -, hSStar_tight, -⟩ := maxTightSet_spec hA hsup
  have hTStar_sub : TStar ⊆ B := M.nbr_subset B SStar
  have hsatG : ∀ g ∈ A, ∑ i ∈ B, f g i = xStar * M.supply g :=
    maxFlow_sat_goods hx0 hfeas hF hFmax
  have hzero_S_out : ∀ g ∈ SStar, ∀ i ∈ B, i ∉ TStar → f g i = 0 := by
    intro g hgS i hiB hiNot
    refine le_antisymm (not_lt.1 fun hpos => hiNot ?_) (hf_bip.1 g i)
    exact mem_nbr.2 ⟨hiB, g, hgS, (hf_bip.2.1 g i hpos).2.2⟩
  have hsum_ST : ∑ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budgetSum TStar := by
    calc
      ∑ i ∈ TStar, ∑ g ∈ SStar, f g i = ∑ g ∈ SStar, ∑ i ∈ TStar, f g i := Finset.sum_comm
      _ = ∑ g ∈ SStar, ∑ i ∈ B, f g i :=
        Finset.sum_congr rfl fun g hgS =>
          Finset.sum_subset hTStar_sub fun i hiB hiNot => hzero_S_out g hgS i hiB hiNot
      _ = xStar * M.supplySum SStar := by
        rw [supplySum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g hgS => hsatG g (hSStar_sub hgS)
      _ = M.budgetSum TStar := hSStar_tight.2
  have hsum_AT_le : ∑ i ∈ TStar, ∑ g ∈ A, f g i ≤ M.budgetSum TStar :=
    Finset.sum_le_sum fun i hi => hf_bip.2.2.2 i (hTStar_sub hi)
  have hsum_S_le_A : ∀ i ∈ TStar, ∑ g ∈ SStar, f g i ≤ ∑ g ∈ A, f g i := fun i _ =>
    Finset.sum_le_sum_of_subset_of_nonneg hSStar_sub fun g _ _ => hf_bip.1 g i
  have hsatT : ∀ i ∈ TStar, ∑ g ∈ SStar, f g i = M.budget i := by
    intro i hi
    have hle : ∀ i' ∈ TStar, ∑ g ∈ SStar, f g i' ≤ M.budget i' := fun i' hi' =>
      (hsum_S_le_A i' hi').trans (hf_bip.2.2.2 i' (hTStar_sub hi'))
    have hdiff : ∑ i' ∈ TStar, (M.budget i' - ∑ g ∈ SStar, f g i') = 0 := by
      rw [Finset.sum_sub_distrib]
      change M.budgetSum TStar - ∑ i' ∈ TStar, ∑ g ∈ SStar, f g i' = 0
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i' hi' => sub_nonneg.2 (hle i' hi')).1
      hdiff i hi
    linarith
  have hzero_cross : ∀ g ∈ A \ SStar, ∀ i ∈ TStar, f g i = 0 := by
    intro g hg i hi
    have hsum_rem : ∑ g' ∈ A \ SStar, f g' i = 0 := by
      have hsplit : ∑ g' ∈ A, f g' i = (∑ g' ∈ A \ SStar, f g' i) + ∑ g' ∈ SStar, f g' i :=
        (Finset.sum_sdiff hSStar_sub).symm
      have hnn_rem : 0 ≤ ∑ g' ∈ A \ SStar, f g' i := Finset.sum_nonneg fun g' _ => hf_bip.1 g' i
      linarith [hf_bip.2.2.2 i (hTStar_sub hi), hsatT i hi]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun g' _ => hf_bip.1 g' i).1 hsum_rem g hg
  have hsat_rem : ∀ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i = xStar * M.supply g := by
    intro g hg
    have hsplit : ∑ i ∈ B, f g i = (∑ i ∈ B \ TStar, f g i) + ∑ i ∈ TStar, f g i :=
      (Finset.sum_sdiff hTStar_sub).symm
    have hT0 : ∑ i ∈ TStar, f g i = 0 := Finset.sum_eq_zero fun i hi => hzero_cross g hg i hi
    linarith [hsatG g (Finset.mem_sdiff.1 hg).1]
  exact ⟨hsatG, hsatT, hzero_cross, hsat_rem⟩

omit [Fintype I] [Fintype G] in
/-- **Lemma 1.16 (part 1)** ([TardosVazirani2007], Section 1.8.1, p. 25): the critical price `x*`
remains feasible for the subproblem restricted to goods `A \ S*` and buyers `B \ Γ_B(S*)`. -/
theorem isUniformFeasibleOn_sdiff_maxTightSet [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g) :
    M.IsUniformFeasibleOn (A \ M.maxTightSet A B hA) (B \ M.nbr B (M.maxTightSet A B hA))
      (M.minPrice A B hA) := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set TStar := M.nbr B SStar
  have hx0 : 0 ≤ xStar := minPrice_nonneg hA hsup
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx0) .source .sink
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨-, -, -, hsat_rem⟩ := maxFlow_tightSet_spec hA hsup hF hFmax
  set f := LinearFisherMarket.ofRealFlow F
  -- Restrict `f` to `(A \ S*, B \ T*)` and apply Lemma 1.15.
  let fRem : G → I → ℝ := fun g i => if g ∈ A \ SStar ∧ i ∈ B \ TStar then f g i else 0
  have hfRem : LinearFisherMarket.IsBipFlow (A \ SStar) (B \ TStar)
      (fun g => xStar * M.supply g) M.budget (fun g i => M.desires i g) fRem := by
    refine ⟨fun g i => by dsimp only [fRem]; split_ifs <;> [exact hf_bip.1 g i; exact le_rfl],
      fun g i hpos => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · dsimp only [fRem] at hpos
      split_ifs at hpos with hgi
      · exact ⟨hgi.1, hgi.2, (hf_bip.2.1 g i hpos).2.2⟩
      · exact (lt_irrefl (0 : ℝ) hpos).elim
    · have heq : ∑ i ∈ B \ TStar, fRem g i = ∑ i ∈ B \ TStar, f g i :=
        Finset.sum_congr rfl fun i hi => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
      rw [heq, hsat_rem g hg]
    · calc
        ∑ g ∈ A \ SStar, fRem g i = ∑ g ∈ A \ SStar, f g i :=
          Finset.sum_congr rfl fun g hg => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
        _ ≤ ∑ g ∈ A, f g i := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun g _ _ => hf_bip.1 g i
        _ ≤ M.budget i := hf_bip.2.2.2 i (Finset.mem_sdiff.1 hi).1
  have hFRem := LinearFisherMarket.isFeasibleRealFlow_toRealFlow
    (fun g _ => mul_nonneg hx0 (M.supply_nonneg g)) (fun i _ => M.budget_nonneg i) hfRem
  have hval : realNetOut (LinearFisherMarket.toRealFlow fRem) .source =
      xStar * M.supplySum (A \ SStar) := by
    rw [LinearFisherMarket.realNetOut_toRealFlow]
    have hsum1 : ∑ g : G, ∑ i : I, fRem g i = ∑ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i := by
      calc
        ∑ g : G, ∑ i : I, fRem g i = ∑ g ∈ A \ SStar, ∑ i : I, fRem g i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg =>
            Finset.sum_eq_zero fun i _ => by simp only [fRem, hg, false_and, ↓reduceIte]
        _ = ∑ g ∈ A \ SStar, ∑ i ∈ B \ TStar, f g i :=
          Finset.sum_congr rfl fun g hg => by
            calc
              ∑ i : I, fRem g i = ∑ i ∈ B \ TStar, fRem g i := by
                symm
                exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
                  simp only [fRem, hi, and_false, ↓reduceIte]
              _ = ∑ i ∈ B \ TStar, f g i :=
                Finset.sum_congr rfl fun i hi => by simp only [fRem, hg, hi, and_self, ↓reduceIte]
    rw [hsum1, supplySum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => hsat_rem g hg
  rw [isUniformFeasibleOn_iff_source_minCut hx0]
  have hle_min : realNetOut (LinearFisherMarket.toRealFlow fRem) .source ≤
      minRealCutBetween (M.flowNetwork (A \ SStar) (B \ TStar) xStar) .source .sink :=
    (isMaxRealFlow_minRealCutBetween (M.flowNetwork_nonneg hx0) (by simp)).2
      ⟨LinearFisherMarket.toRealFlow fRem, hFRem, rfl⟩
  rw [hval, ← cutWeight_flowNetwork_source M (A \ SStar) (B \ TStar) xStar] at hle_min
  exact le_antisymm hle_min
    (minRealCutBetween_le_cutWeight _ (Finset.mem_singleton_self _) (by simp))

omit [Fintype I] [Fintype G] in
/-- **Lemma 1.16 (part 2)** ([TardosVazirani2007], Section 1.8.1, p. 25): in the subgraph induced
on `(A \ S*, B \ Γ_B(S*))`, every remaining good has an interested remaining buyer and every
remaining buyer desires at least one remaining good. -/
theorem nonzero_degree_sdiff_maxTightSet [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    (hsup : ∀ g ∈ A, 0 < M.supply g) (hbud : ∀ i ∈ B, 0 < M.budget i)
    (hgood : ∀ g ∈ A, ∃ i ∈ B, M.desires i g) (hbuyer : ∀ i ∈ B, ∃ g ∈ A, M.desires i g) :
    let SStar := M.maxTightSet A B hA
    let TStar := M.nbr B SStar
    (∀ g ∈ A \ SStar, ∃ i ∈ B \ TStar, M.desires i g) ∧
    (∀ i ∈ B \ TStar, ∃ g ∈ A \ SStar, M.desires i g) := by
  cases nonempty_fintype I
  cases nonempty_fintype G
  intro SStar TStar
  set xStar := M.minPrice A B hA
  have hx_pos : 0 < xStar := minPrice_pos hA hsup hbud hgood
  obtain ⟨F, hF, hFmax⟩ := exists_isMaxRealFlow (M.flowNetwork_nonneg hx_pos.le) .source .sink
  obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
  obtain ⟨-, -, -, hsat_rem⟩ := maxFlow_tightSet_spec hA hsup hF hFmax
  constructor
  · intro g hg
    have hgA : g ∈ A := (Finset.mem_sdiff.1 hg).1
    have hpos : (0 : ℝ) < ∑ i ∈ B \ TStar, LinearFisherMarket.ofRealFlow F g i := by
      rw [hsat_rem g hg]
      exact mul_pos hx_pos (hsup g hgA)
    have hlt : ∑ _i ∈ B \ TStar, (0 : ℝ) <
        ∑ i ∈ B \ TStar, LinearFisherMarket.ofRealFlow F g i := by
      simpa using hpos
    obtain ⟨i, hi, hfi⟩ := Finset.exists_lt_of_sum_lt hlt
    exact ⟨i, hi, (hf_bip.2.1 g i hfi).2.2⟩
  · intro i hi
    obtain ⟨hiB, hiNot⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨g, hgA, hdes⟩ := hbuyer i hiB
    refine ⟨g, Finset.mem_sdiff.2 ⟨hgA, fun hgS => hiNot (mem_nbr.2 ⟨hiB, g, hgS, hdes⟩)⟩, hdes⟩

omit [Fintype I] [Fintype G] in
/-- **Strict price increase across iterations** ([TardosVazirani2007], Section 1.8.1, proof of
Theorem 1.17, p. 25): if `A \ S*` is nonempty, its critical price strictly exceeds `x*`. -/
theorem minPrice_lt_minPrice_sdiff [Finite I] [Finite G] {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty) (hsup : ∀ g ∈ A, 0 < M.supply g)
    (hA' : (A \ M.maxTightSet A B hA).Nonempty) :
    M.minPrice A B hA <
      M.minPrice (A \ M.maxTightSet A B hA) (B \ M.nbr B (M.maxTightSet A B hA)) hA' := by
  set xStar := M.minPrice A B hA
  set SStar := M.maxTightSet A B hA
  set TStar := M.nbr B SStar
  set A' := A \ SStar
  set B' := B \ TStar
  have hsup' : ∀ g ∈ A', 0 < M.supply g := fun g hg => hsup g (Finset.mem_sdiff.1 hg).1
  have hfeas' := isUniformFeasibleOn_sdiff_maxTightSet (B := B) hA hsup
  have hle : xStar ≤ M.minPrice A' B' hA' :=
    (isUniformFeasibleOn_iff_le_minPrice hA' hsup' xStar).1 hfeas'
  refine lt_of_le_of_ne hle fun heq => ?_
  obtain ⟨hSStar_sub, -, hSStar_tight, hSStar_max⟩ := maxTightSet_spec hA hsup
  obtain ⟨hT_sub, hT_ne, hT_tight, -⟩ := maxTightSet_spec hA' hsup'
  set T := M.maxTightSet A' B' hA'
  have hT_disj : Disjoint SStar T := Finset.disjoint_sdiff.mono_right hT_sub
  have hnbr_disj : Disjoint TStar (M.nbr B' T) :=
    Finset.disjoint_sdiff.mono_right (M.nbr_subset B' T)
  have hnbr_union : M.nbr B (SStar ∪ T) = TStar ∪ M.nbr B' T := by
    ext i
    simp only [mem_nbr, Finset.mem_union, TStar, B', Finset.mem_sdiff]
    constructor
    · rintro ⟨hiB, g, hgS | hgT, hdes⟩
      · exact Or.inl ⟨hiB, g, hgS, hdes⟩
      · by_cases hiT : ∃ g' ∈ SStar, M.desires i g'
        · exact Or.inl ⟨hiB, hiT⟩
        · exact Or.inr ⟨⟨hiB, fun h => hiT h.2⟩, g, hgT, hdes⟩
    · rintro (⟨hiB, g, hgS, hdes⟩ | ⟨⟨hiB, _⟩, g, hgT, hdes⟩)
      · exact ⟨hiB, g, Or.inl hgS, hdes⟩
      · exact ⟨hiB, g, Or.inr hgT, hdes⟩
  have hunion_tight : M.IsTightOn A B xStar (SStar ∪ T) := by
    refine ⟨Finset.union_subset hSStar_sub (hT_sub.trans Finset.sdiff_subset), ?_⟩
    rw [supplySum, Finset.sum_union hT_disj, mul_add, hnbr_union, budgetSum,
      Finset.sum_union hnbr_disj]
    have hT_eq : xStar * M.supplySum T = M.budgetSum (M.nbr B' T) := by
      rw [heq]; exact hT_tight.2
    change xStar * M.supplySum SStar + xStar * M.supplySum T =
      M.budgetSum TStar + M.budgetSum (M.nbr B' T)
    linarith [hSStar_tight.2]
  have hsub_SStar : T ⊆ SStar :=
    Finset.subset_union_right.trans (hSStar_max (SStar ∪ T) hunion_tight)
  obtain ⟨g, hgT⟩ := hT_ne
  exact Finset.disjoint_left.1 hT_disj (hsub_SStar hgT) hgT

end TightSetsAndLemma116

end UniformFisherMarket

/-! ### Exact rational recovery from a `1 / D²` binary-search bracket -/

section RationalRecovery

/-- Exact recovery of a nonnegative rational number `p / q` with denominator `1 ≤ q ≤ D` from the
integer bracket `[k / D², (k + 1) / D²)`: finds the first `q ∈ {1, …, D}` whose ceiling numerator
`p = ⌈k * q / D²⌉ = (k * q + D² - 1) / D²` satisfies `p * D² < (k + 1) * q`. -/
@[expose] def recoverRat (D k : ℕ) : ℚ :=
  let D2 := D ^ 2
  match ((List.range D).map (· + 1)).find? fun q =>
      decide (((k * q + D2 - 1) / D2) * D2 < (k + 1) * q) with
  | some q => ((((k * q + D2 - 1) / D2 : ℕ) : ℚ)) / (q : ℚ)
  | none => 0

/-- **Uniqueness and exact recovery of rationals with denominator `≤ D`**: if `1 ≤ q₀ ≤ D` and
`k / D² ≤ p₀ / q₀ < (k + 1) / D²`, then `recoverRat D k` equals `p₀ / q₀` and has reduced
denominator at most `D`. -/
theorem recoverRat_spec {D k p₀ q₀ : ℕ} (hq₀_pos : 1 ≤ q₀) (hq₀_le : q₀ ≤ D)
    (hlo : (k : ℝ) / ((D ^ 2 : ℕ) : ℝ) ≤ (p₀ : ℝ) / (q₀ : ℝ))
    (hhi : (p₀ : ℝ) / (q₀ : ℝ) < ((k + 1 : ℕ) : ℝ) / ((D ^ 2 : ℕ) : ℝ)) :
    (recoverRat D k : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) ∧ (recoverRat D k).den ≤ D := by
  have hD_pos : 1 ≤ D := hq₀_pos.trans hq₀_le
  set D2 := D ^ 2
  have hD2_pos : 0 < D2 := by positivity
  have hD2_real : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hq₀_real : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
  have hlo_nat : k * q₀ ≤ p₀ * D2 := by
    have hmul : (k : ℝ) * (q₀ : ℝ) ≤ (p₀ : ℝ) * (D2 : ℝ) := by
      rwa [div_le_div_iff₀ hD2_real hq₀_real] at hlo
    exact_mod_cast hmul
  have hhi_nat : p₀ * D2 < (k + 1) * q₀ := by
    have hmul : (p₀ : ℝ) * (D2 : ℝ) < ((k + 1 : ℕ) : ℝ) * (q₀ : ℝ) := by
      rwa [div_lt_div_iff₀ hq₀_real hD2_real] at hhi
    exact_mod_cast hmul
  have hq₀_le_D2 : q₀ ≤ D2 := by
    calc q₀ ≤ D := hq₀_le
      _ = D * 1 := (Nat.mul_one D).symm
      _ ≤ D * D := Nat.mul_le_mul_left D hD_pos
      _ = D2 := (sq D).symm
  let pred : ℕ → Bool := fun q => decide (((k * q + D2 - 1) / D2) * D2 < (k + 1) * q)
  have hq₀_mem : q₀ ∈ (List.range D).map (· + 1) := by
    rw [List.mem_map]
    exact ⟨q₀ - 1, List.mem_range.2 (by omega), by omega⟩
  have hq₀_pred : pred q₀ = true := by
    have hdiv_eq : (k * q₀ + D2 - 1) / D2 = p₀ := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD2_pos).2 (by
          rw [Nat.succ_mul]; omega))
      · exact (Nat.le_div_iff_mul_le hD2_pos).2 (by
          rw [Nat.add_mul, one_mul] at hhi_nat; omega)
    simp only [pred, hdiv_eq, decide_eq_true_eq]
    exact hhi_nat
  have hfind_ne : ((List.range D).map (· + 1)).find? pred ≠ none := fun hnone => by
    have := List.find?_eq_none.1 hnone q₀ hq₀_mem
    simp [hq₀_pred] at this
  obtain ⟨q, hq_find⟩ := Option.ne_none_iff_exists'.1 hfind_ne
  have hq_mem : q ∈ (List.range D).map (· + 1) := List.mem_of_find?_eq_some hq_find
  have hq_pred : pred q = true := List.find?_some hq_find
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq_mem
  have hq_pos : 1 ≤ r + 1 := Nat.succ_pos r
  have hq_le : r + 1 ≤ D := List.mem_range.1 hr
  set q' := r + 1
  set p := (k * q' + D2 - 1) / D2
  have hp_hi : p * D2 < (k + 1) * q' := of_decide_eq_true hq_pred
  have hp_lo : k * q' ≤ p * D2 := by
    have hmod : D2 * p + (k * q' + D2 - 1) % D2 = k * q' + D2 - 1 :=
      Nat.div_add_mod (k * q' + D2 - 1) D2
    rw [Nat.mul_comm] at hmod
    have hmod_lt : (k * q' + D2 - 1) % D2 < D2 := Nat.mod_lt _ hD2_pos
    omega
  have hqq₀_le : q' * q₀ ≤ D2 := by
    calc q' * q₀ ≤ D * D := Nat.mul_le_mul hq_le hq₀_le
      _ = D2 := (sq D).symm
  have hcross : p * q₀ = p₀ * q' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : (p * q₀ + 1) * D2 ≤ p₀ * q' * D2 := Nat.mul_le_mul_right D2 hlt
      nlinarith
    · have hstep : (p₀ * q' + 1) * D2 ≤ p * q₀ * D2 := Nat.mul_le_mul_right D2 hgt
      nlinarith
  have hrec_eq : recoverRat D k = (p : ℚ) / (q' : ℚ) := by
    dsimp only [recoverRat]
    rw [show (fun q => decide ((k * q + D ^ 2 - 1) / D ^ 2 * D ^ 2 < (k + 1) * q)) = pred from rfl,
      hq_find]
  have hq'_real : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq_pos
  have hval : (recoverRat D k : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) := by
    rw [hrec_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
      div_eq_div_iff hq'_real.ne' hq₀_real.ne']
    exact_mod_cast hcross
  have hden : (recoverRat D k).den ≤ D := by
    rw [hrec_eq]
    have hdvd : ((p : ℚ) / (q' : ℚ)).den ∣ q' := by
      have hdivInt : ((p : ℚ) / (q' : ℚ)) = Rat.divInt (p : ℤ) (q' : ℤ) := by
        rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
      rw [hdivInt]
      exact Int.natCast_dvd_natCast.1 (Rat.den_dvd (p : ℤ) q')
    exact (Nat.le_of_dvd hq_pos hdvd).trans hq_le
  exact ⟨hval, hden⟩

end RationalRecovery

/-! ### Theorem 1.17: Binary-search and max-flow market-clearing algorithm -/

/-- Output of the iterative simple-market clearing algorithm ([TardosVazirani2007], Section 1.8.1,
Theorem 1.17, pp. 25–26): goods allocation, exact rational clearing prices, and number of tight-set
iterations executed. -/
structure UniformFisherResult (I G : Type*) where
  /-- Allocation `alloc i g` of good `g` assigned to buyer `i`. -/
  alloc : I → G → ℝ
  /-- Exact rational equilibrium prices `priceQ g`. -/
  priceQ : G → ℚ
  /-- Number of tight-set iterations executed. -/
  iterations : ℕ

namespace UniformFisherMarket

section Algorithm

variable {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]

/-- Single feasibility probe at rational uniform price `k / denom` using one max-flow oracle call
([TardosVazirani2007], Section 1.8.1, pp. 24–25). -/
noncomputable def probeFeasible (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (denom k : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) Bool := do
  let x : ℝ := (k : ℝ) / (denom : ℝ)
  let F ← FreeM.lift (.maxFlow (M.flowNetwork A B x))
  pure (open scoped Classical in decide (realNetOut F .source = x * M.supplySum A))

/-- **Binary search for the critical uniform price `x*`** ([TardosVazirani2007], Section 1.8.1,
pp. 25–26): bisects `[0, aTot² * mTot + 1)` via `Cslib.Query.lowerBoundBy` using at most
`Nat.log 2 (aTot² * mTot + 1) + 1` max-flow oracle calls and recovers the exact rational `x*` via
`recoverRat`. -/
noncomputable def findCriticalPriceProgram (M : UniformFisherMarket I G)
    (A : Finset G) (B : Finset I) (aTot mTot : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) ℚ := do
  let kHi ← lowerBoundBy (M.probeFeasible A B (aTot ^ 2)) 0 (aTot ^ 2 * mTot + 1)
  pure (recoverRat aTot (kHi - 1))

omit [DecidableEq I] [DecidableEq G] in
private theorem exists_nat_ratio_minPrice {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (ha_pos : ∀ g, 0 < a g) :
    ∃ (p₀ q₀ : ℕ), 1 ≤ q₀ ∧ q₀ ≤ ∑ g : G, a g ∧ p₀ ≤ ∑ i : I, m i ∧
      M.minPrice A B hA = (p₀ : ℝ) / (q₀ : ℝ) := by
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hA⟩⟩
    (fun S => M.budgetSum (M.nbr B S) / M.supplySum S)
  obtain ⟨hS₀A, hS₀ne⟩ := Finset.mem_filter.1 hS₀_mem
  refine ⟨∑ i ∈ M.nbr B S₀, m i, ∑ g ∈ S₀, a g, ?_, ?_, ?_, ?_⟩
  · obtain ⟨g₀, hg₀⟩ := hS₀ne
    exact (ha_pos g₀).trans_le (Finset.single_le_sum (fun g _ => Nat.zero_le (a g)) hg₀)
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ S₀)
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ (M.nbr B S₀))
  · unfold minPrice
    rw [hS₀_eq, budgetSum, supplySum]
    simp only [hm, ha, Nat.cast_sum]

omit [DecidableEq I] [DecidableEq G] in
/-- Specification of `findCriticalPriceProgram`: recovers the exact rational critical price `x*`
with denominator at most `aTot = ∑ g, a g` in at most `Nat.log 2 (aTot² * mTot + 1) + 1` max-flow
oracle calls. -/
theorem findCriticalPriceProgram_spec {M : UniformFisherMarket I G}
    {A : Finset G} {B : Finset I} (hA : A.Nonempty)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (ha_pos : ∀ g, 0 < a g)
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    let xQ := (M.findCriticalPriceProgram A B aTot mTot).eval oracle
    (xQ : ℝ) = M.minPrice A B hA ∧
      xQ.den ≤ aTot ∧
      (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle ≤
        Nat.log 2 (aTot ^ 2 * mTot + 1) + 1 := by
  classical
  intro aTot mTot xQ
  have hsup : ∀ g ∈ A, 0 < M.supply g := fun g _ => by rw [ha g]; exact_mod_cast ha_pos g
  obtain ⟨p₀, q₀, hq₀_pos, hq₀_le, hp₀_le, hmin_eq⟩ := exists_nat_ratio_minPrice hA hm ha ha_pos
  have haTot_pos : 1 ≤ aTot := hq₀_pos.trans hq₀_le
  set D2 := aTot ^ 2
  have hD2_pos : 0 < D2 := by positivity
  have hD2_real : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast hD2_pos
  have hprobe_eval (k : ℕ) :
      (M.probeFeasible A B D2 k).eval oracle =
        decide ((k : ℝ) / (D2 : ℝ) ≤ M.minPrice A B hA) := by
    have hx0 : 0 ≤ (k : ℝ) / (D2 : ℝ) := div_nonneg (Nat.cast_nonneg k) hD2_real.le
    have hF_spec := horacle (M.flowNetwork A B ((k : ℝ) / (D2 : ℝ))) (M.flowNetwork_nonneg hx0)
    change (FreeM.lift (.maxFlow _) >>= fun _ => pure _).eval oracle = _
    rw [FreeM.eval_liftBind, FreeM.eval_pure]
    rw [decide_eq_decide, ← isUniformFeasibleOn_iff_maxFlow_eq hx0 hF_spec.2,
      isUniformFeasibleOn_iff_le_minPrice hA hsup]
  have hprobe_count (k : ℕ) : (M.probeFeasible A B D2 k).countQueries oracle ≤ 1 := by
    change (FreeM.lift (.maxFlow _) >>= fun _ => pure _).countQueries oracle ≤ 1
    rw [FreeM.countQueries_liftBind, FreeM.countQueries_pure]
  set hi := D2 * mTot + 1
  set t : ℕ → Bool := fun k => (M.probeFeasible A B D2 k).eval oracle
  have hmono : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ < hi → t k₂ = true → t k₁ = true := by
    intro k₁ k₂ _ hk₁₂ _ hk₂
    simp only [t, hprobe_eval, decide_eq_true_eq] at hk₂ ⊢
    exact (div_le_div_of_nonneg_right (Nat.cast_le.2 hk₁₂) hD2_real.le).trans hk₂
  obtain ⟨_, hkHi_le, hk_true, hk_false⟩ := lowerBound_spec t hmono
  set kHi := lowerBound t 0 hi
  have ht0 : t 0 = true := by
    simp only [t, hprobe_eval, Nat.cast_zero, zero_div, decide_eq_true_eq]
    exact minPrice_nonneg hA hsup
  have hkHi_pos : 1 ≤ kHi := by
    by_contra h0
    have hk0 : kHi = 0 := by omega
    have hf0 := hk_false 0 (by omega) (by omega)
    rw [ht0] at hf0
    exact Bool.noConfusion hf0
  have hlo_bracket : ((kHi - 1 : ℕ) : ℝ) / (D2 : ℝ) ≤ (p₀ : ℝ) / (q₀ : ℝ) := by
    have htr := hk_true (kHi - 1) (Nat.zero_le _) (by omega)
    simp only [t, hprobe_eval, decide_eq_true_eq] at htr
    rwa [← hmin_eq]
  have hhi_bracket : (p₀ : ℝ) / (q₀ : ℝ) < (((kHi - 1) + 1 : ℕ) : ℝ) / (D2 : ℝ) := by
    have hq₀_real : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    rcases lt_or_eq_of_le (show kHi ≤ hi by simpa [Nat.max_eq_right (Nat.zero_le hi)] using hkHi_le)
      with hlt | heq
    · have hfl := hk_false kHi le_rfl hlt
      simp only [t, hprobe_eval, decide_eq_false_iff_not, not_le] at hfl
      rw [Nat.sub_add_cancel hkHi_pos, ← hmin_eq]
      exact hfl
    · rw [Nat.sub_add_cancel hkHi_pos, heq]
      have hle_m : (p₀ : ℝ) / (q₀ : ℝ) ≤ (mTot : ℝ) := by
        rw [div_le_iff₀ hq₀_real]
        have hp_le : (p₀ : ℝ) ≤ (mTot : ℝ) := by exact_mod_cast hp₀_le
        have hq_ge : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_pos
        nlinarith
      have hm_lt : (mTot : ℝ) < (hi : ℝ) / (D2 : ℝ) := by
        rw [lt_div_iff₀ hD2_real]
        have : (hi : ℝ) = (D2 : ℝ) * (mTot : ℝ) + 1 := by simp [hi]
        linarith
      exact hle_m.trans_lt hm_lt
  obtain ⟨hrec_val, hrec_den⟩ := recoverRat_spec hq₀_pos hq₀_le hlo_bracket hhi_bracket
  have heval_eq : xQ = recoverRat aTot (kHi - 1) := by
    change (lowerBoundBy _ 0 hi >>= fun _ => pure _).eval oracle = _
    rw [FreeM.eval_bind, eval_lowerBoundBy, FreeM.eval_pure]
  have hcount_le : (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle ≤
      Nat.log 2 (aTot ^ 2 * mTot + 1) + 1 := by
    change (lowerBoundBy _ 0 hi >>= fun _ => pure _).countQueries oracle ≤ _
    rw [FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    have hlb := countQueries_lowerBoundBy_le oracle (M.probeFeasible A B D2) (c := 1)
      (lo := 0) (hi := hi) fun k _ _ => hprobe_count k
    simpa [hi, D2, one_mul] using hlb
  exact ⟨by rw [heval_eq, hrec_val, hmin_eq], by rw [heval_eq]; exact hrec_den, hcount_le⟩

/-- Iterative tight-set peeling loop in `FreeM (LinearFisherMarket.MaxFlowQuery I G)`
([TardosVazirani2007], Section 1.8.1, pp. 25–26): at each step finds the critical uniform price
`x*` via binary search, computes a max-flow `F` in `N(x*)`, extracts the maximal tight set
`S* = A \ W` from the residual graph of `F`, settles prices and allocations on `(S*, Γ_B(S*))`, and
recurses on `(A \ S*, B \ Γ_B(S*))`. -/
private noncomputable def uniformFisherLoop (M : UniformFisherMarket I G) (aTot mTot : ℕ) :
    ℕ → Finset G → Finset I → (I → G → ℝ) → (G → ℚ) → ℕ →
    FreeM (LinearFisherMarket.MaxFlowQuery I G) (UniformFisherResult I G)
  | 0, _, _, alloc, priceQ, iters => pure ⟨alloc, priceQ, iters⟩
  | fuel + 1, A, B, alloc, priceQ, iters =>
    if A = ∅ then pure ⟨alloc, priceQ, iters⟩
    else do
      let xQ ← M.findCriticalPriceProgram A B aTot mTot
      let x : ℝ := (xQ : ℝ)
      let W := M.flowNetwork A B x
      let F ← FreeM.lift (.maxFlow W)
      let SStar := LinearFisherMarket.cutGoods A (maxMinCut W F .sink)
      let TStar := M.nbr B SStar
      let alloc' : I → G → ℝ := fun i g =>
        if g ∈ SStar ∧ i ∈ TStar then LinearFisherMarket.ofRealFlow F g i / x else alloc i g
      let priceQ' : G → ℚ := fun g => if g ∈ SStar then xQ else priceQ g
      M.uniformFisherLoop aTot mTot fuel (A \ SStar) (B \ TStar) alloc' priceQ' (iters + 1)

/-- **Iterative market-clearing program** ([TardosVazirani2007], Section 1.8.1, Theorem 1.17,
pp. 25–26) for a simple bipartite Fisher market with total supply `aTot` and total budget `mTot`. -/
noncomputable def uniformFisherProgram (M : UniformFisherMarket I G) (aTot mTot : ℕ) :
    FreeM (LinearFisherMarket.MaxFlowQuery I G) (UniformFisherResult I G) :=
  M.uniformFisherLoop aTot mTot (Fintype.card G) Finset.univ Finset.univ 0 0 0

/-- Loop invariant for `uniformFisherLoop` tracking settled goods/buyers and active subproblem
`(A, B)`. -/
private structure LoopInv (M : UniformFisherMarket I G) (aTot : ℕ)
    (A : Finset G) (B : Finset I) (alloc : I → G → ℝ) (priceQ : G → ℚ) (prevPrice : ℝ) : Prop where
  good_deg : ∀ g ∈ A, ∃ i ∈ B, M.desires i g
  buyer_deg : ∀ i ∈ B, ∃ g ∈ A, M.desires i g
  buyer_no_old : ∀ i ∈ B, ∀ g ∉ A, ¬ M.desires i g
  prev_lt : ∀ hA : A.Nonempty, prevPrice < M.minPrice A B hA
  alloc_nn : ∀ i g, 0 ≤ alloc i g
  alloc_zero_A : ∀ i, ∀ g ∈ A, alloc i g = 0
  alloc_zero_B : ∀ i ∈ B, ∀ g, alloc i g = 0
  settled_price : ∀ g ∉ A, 0 < (priceQ g : ℝ) ∧ (priceQ g : ℝ) ≤ prevPrice ∧ (priceQ g).den ≤ aTot
  settled_good : ∀ g ∉ A, ∑ i : I, alloc i g = M.supply g
  settled_buyer_exp : ∀ i ∉ B, ∑ g : G, (priceQ g : ℝ) * alloc i g = M.budget i
  settled_buyer_opt : ∀ i ∉ B, ∀ g : G, 0 < alloc i g →
    M.desires i g ∧ ∀ g' ∉ A, M.desires i g' → (priceQ g : ℝ) ≤ (priceQ g' : ℝ)

omit [DecidableEq I] [DecidableEq G] in
/-- When `A = ∅`, `LoopInv` forces `B = ∅` and certifies that `(alloc, priceQ)` is a rational
market equilibrium. -/
private theorem loopInv_empty_spec {M : UniformFisherMarket I G} {aTot : ℕ}
    {A : Finset G} {B : Finset I} {alloc : I → G → ℝ} {priceQ : G → ℚ} {prevPrice : ℝ}
    (hnd_buyer : ∀ i : I, ∃ g : G, M.desires i g)
    (hnd_good : ∀ g : G, ∃ i : I, M.desires i g)
    (hA_empty : A = ∅) (hinv : LoopInv M aTot A B alloc priceQ prevPrice) :
    M.IsEquilibrium alloc (fun g => (priceQ g : ℝ)) ∧
      ∀ g : G, 0 < priceQ g ∧ (priceQ g).den ≤ aTot := by
  have hB_empty : B = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
    obtain ⟨g, hgA, -⟩ := hinv.buyer_deg i hi
    rw [hA_empty] at hgA
    exact Finset.notMem_empty g hgA
  have hnotA : ∀ g : G, g ∉ A := fun g => by rw [hA_empty]; exact Finset.notMem_empty g
  have hnotB : ∀ i : I, i ∉ B := fun i => by rw [hB_empty]; exact Finset.notMem_empty i
  exact ⟨(isEquilibrium_iff_cheapest hnd_buyer hnd_good).2
    ⟨fun g => (hinv.settled_price g (hnotA g)).1, hinv.alloc_nn,
      fun g => hinv.settled_good g (hnotA g),
      fun i => hinv.settled_buyer_exp i (hnotB i),
      fun i g hpos =>
        let ⟨hd, hc⟩ := hinv.settled_buyer_opt i (hnotB i) g hpos
        ⟨hd, fun g' hg' => hc g' (hnotA g') hg'⟩⟩,
    fun g => ⟨by exact_mod_cast (hinv.settled_price g (hnotA g)).1,
      (hinv.settled_price g (hnotA g)).2.2⟩⟩

private theorem uniformFisherLoop_spec {M : UniformFisherMarket I G}
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    (hm_pos : ∀ i, 0 < m i) (ha_pos : ∀ g, 0 < a g)
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle)
    (hnd_buyer : ∀ i : I, ∃ g : G, M.desires i g)
    (hnd_good : ∀ g : G, ∃ i : I, M.desires i g) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    ∀ (fuel : ℕ) (A : Finset G) (B : Finset I) (alloc : I → G → ℝ) (priceQ : G → ℚ)
      (iters : ℕ) (prevPrice : ℝ),
      A.card ≤ fuel →
      LoopInv M aTot A B alloc priceQ prevPrice →
      let prog := M.uniformFisherLoop aTot mTot fuel A B alloc priceQ iters
      let res := prog.eval oracle
      M.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
        (∀ g : G, 0 < res.priceQ g ∧ (res.priceQ g).den ≤ aTot) ∧
        res.iterations ≤ iters + A.card ∧
        prog.countQueries oracle ≤ A.card * (Nat.log 2 (aTot ^ 2 * mTot + 1) + 2) := by
  intro aTot mTot fuel
  have hsup_all : ∀ g : G, 0 < M.supply g := fun g => by rw [ha g]; exact_mod_cast ha_pos g
  have hbud_all : ∀ i : I, 0 < M.budget i := fun i => by rw [hm i]; exact_mod_cast hm_pos i
  induction fuel with
  | zero =>
    intro A B alloc priceQ iters prevPrice hcard hinv
    have hA_empty : A = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    obtain ⟨heq, hrat⟩ := loopInv_empty_spec hnd_buyer hnd_good hA_empty hinv
    exact ⟨heq, hrat, by simp only [uniformFisherLoop, FreeM.eval_pure]; omega, Nat.zero_le _⟩
  | succ k ih =>
    intro A B alloc priceQ iters prevPrice hcard hinv
    by_cases hA_empty : A = ∅
    · obtain ⟨heq, hrat⟩ := loopInv_empty_spec hnd_buyer hnd_good hA_empty hinv
      have hres_eq : (M.uniformFisherLoop aTot mTot (k + 1) A B alloc priceQ iters).eval oracle =
          ⟨alloc, priceQ, iters⟩ := by
        simp [uniformFisherLoop, hA_empty]
      have hq_eq : (M.uniformFisherLoop aTot mTot (k + 1) A B alloc priceQ iters).countQueries
          oracle = 0 := by
        simp [uniformFisherLoop, hA_empty]
      dsimp only
      rw [hres_eq, hq_eq]
      exact ⟨heq, hrat, by dsimp only; omega, Nat.zero_le _⟩
    · have hA_ne : A.Nonempty := Finset.ne_empty_iff_nonempty.1 hA_empty
      obtain ⟨hxQ_eq, hxQ_den, hq_bs⟩ :=
        findCriticalPriceProgram_spec hA_ne hm ha ha_pos horacle
      set xQ := (M.findCriticalPriceProgram A B aTot mTot).eval oracle
      set xStar : ℝ := M.minPrice A B hA_ne
      have hxStar_pos : 0 < xStar :=
        minPrice_pos hA_ne (fun g _ => hsup_all g) (fun i _ => hbud_all i) hinv.good_deg
      have hprev_lt_x : prevPrice < xStar := hinv.prev_lt hA_ne
      set W := M.flowNetwork A B (xQ : ℝ)
      have hW_eq : W = M.flowNetwork A B xStar := by rw [← hxQ_eq]
      have hW_nn : ∀ u v, 0 ≤ W u v := by
        rw [hW_eq]; exact M.flowNetwork_nonneg hxStar_pos.le
      set F := oracle (.maxFlow W)
      have hF_spec := horacle W hW_nn
      have hF : IsFeasibleRealFlow (M.flowNetwork A B xStar) .source .sink F := by
        rw [← hW_eq]; exact hF_spec.1
      have hFmax :
          IsMaxRealFlow (M.flowNetwork A B xStar) .source .sink (realNetOut F .source) := by
        rw [← hW_eq]; exact hF_spec.2
      have hSStar_eq : LinearFisherMarket.cutGoods A (maxMinCut W F .sink) =
          M.maxTightSet A B hA_ne := by
        rw [hW_eq]
        exact cutGoods_maxMinCut_eq_maxTightSet hA_ne (fun g _ => hsup_all g) hF hFmax
      set SStar := M.maxTightSet A B hA_ne
      set TStar := M.nbr B SStar
      obtain ⟨hSStar_sub, hSStar_ne, -, -⟩ := maxTightSet_spec hA_ne (fun g _ => hsup_all g)
      have hTStar_sub : TStar ⊆ B := M.nbr_subset B SStar
      obtain ⟨hf_bip, -, -, -⟩ := LinearFisherMarket.isBipFlow_ofRealFlow hF
      obtain ⟨hsatG, hsatT, -, -⟩ := maxFlow_tightSet_spec hA_ne (fun g _ => hsup_all g) hF hFmax
      set A' := A \ SStar
      set B' := B \ TStar
      let alloc' : I → G → ℝ := fun i g =>
        if g ∈ SStar ∧ i ∈ TStar then LinearFisherMarket.ofRealFlow F g i / (xQ : ℝ) else alloc i g
      let priceQ' : G → ℚ := fun g => if g ∈ SStar then xQ else priceQ g
      have hA'_card_add : A'.card + SStar.card = A.card :=
        Finset.card_sdiff_add_card_eq_card hSStar_sub
      have hSStar_card_pos : 1 ≤ SStar.card := Finset.card_pos.2 hSStar_ne
      have hA'_card_le : A'.card ≤ k := by omega
      have hdeg' := nonzero_degree_sdiff_maxTightSet hA_ne (fun g _ => hsup_all g)
        (fun i _ => hbud_all i) hinv.good_deg hinv.buyer_deg
      have hinv' : LoopInv M aTot A' B' alloc' priceQ' xStar := by
        refine ⟨hdeg'.1, hdeg'.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hiB' g hgNotA' hdes
          obtain ⟨hiB, hiNotT⟩ := Finset.mem_sdiff.1 hiB'
          by_cases hgA : g ∈ A
          · have hgS : g ∈ SStar := by
              by_contra hnot
              exact hgNotA' (Finset.mem_sdiff.2 ⟨hgA, hnot⟩)
            exact hiNotT (mem_nbr.2 ⟨hiB, g, hgS, hdes⟩)
          · exact hinv.buyer_no_old i hiB g hgA hdes
        · intro hA'_ne
          exact minPrice_lt_minPrice_sdiff hA_ne (fun g _ => hsup_all g) hA'_ne
        · intro i g
          dsimp only [alloc']
          split_ifs
          · rw [hxQ_eq]; exact div_nonneg (hf_bip.1 g i) hxStar_pos.le
          · exact hinv.alloc_nn i g
        · intro i g hgA'
          obtain ⟨hgA, hgNotS⟩ := Finset.mem_sdiff.1 hgA'
          simp only [alloc', hgNotS, false_and, ↓reduceIte]
          exact hinv.alloc_zero_A i g hgA
        · intro i hiB' g
          obtain ⟨hiB, hiNotT⟩ := Finset.mem_sdiff.1 hiB'
          simp only [alloc', hiNotT, and_false, ↓reduceIte]
          exact hinv.alloc_zero_B i hiB g
        · intro g hgNotA'
          by_cases hgS : g ∈ SStar
          · simp only [priceQ', hgS, ↓reduceIte, hxQ_eq]
            exact ⟨hxStar_pos, le_rfl, hxQ_den⟩
          · have hgNotA : g ∉ A := fun hgA => hgNotA' (Finset.mem_sdiff.2 ⟨hgA, hgS⟩)
            simp only [priceQ', hgS, ↓reduceIte]
            obtain ⟨hpos, hle, hden⟩ := hinv.settled_price g hgNotA
            exact ⟨hpos, hle.trans hprev_lt_x.le, hden⟩
        · intro g hgNotA'
          by_cases hgS : g ∈ SStar
          · have hgA : g ∈ A := hSStar_sub hgS
            have hterm (i : I) : alloc' i g =
                if i ∈ TStar then LinearFisherMarket.ofRealFlow F g i / xStar else 0 := by
              dsimp only [alloc']
              by_cases hiT : i ∈ TStar
              · simp [hgS, hiT, hxQ_eq]
              · simp [hgS, hiT, hinv.alloc_zero_A i g hgA]
            simp_rw [hterm]
            rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
            have hT_eq_B : ∑ i ∈ TStar, LinearFisherMarket.ofRealFlow F g i =
                ∑ i ∈ B, LinearFisherMarket.ofRealFlow F g i := by
              refine Finset.sum_subset hTStar_sub fun i hiB hiNotT => ?_
              refine le_antisymm (not_lt.1 fun hpos => hiNotT ?_) (hf_bip.1 g i)
              exact mem_nbr.2 ⟨hiB, g, hgS, (hf_bip.2.1 g i hpos).2.2⟩
            rw [hT_eq_B, hsatG g hgA, mul_div_cancel_left₀ _ hxStar_pos.ne']
          · have hgNotA : g ∉ A := fun hgA => hgNotA' (Finset.mem_sdiff.2 ⟨hgA, hgS⟩)
            have hterm (i : I) : alloc' i g = alloc i g := by simp [alloc', hgS]
            simp_rw [hterm]
            exact hinv.settled_good g hgNotA
        · intro i hiNotB'
          by_cases hiT : i ∈ TStar
          · have hiB : i ∈ B := hTStar_sub hiT
            have hterm (g : G) : (priceQ' g : ℝ) * alloc' i g =
                if g ∈ SStar then LinearFisherMarket.ofRealFlow F g i else 0 := by
              dsimp only [priceQ', alloc']
              by_cases hgS : g ∈ SStar
              · simp only [hgS, hiT, and_self, ↓reduceIte, hxQ_eq]
                exact mul_div_cancel₀ _ hxStar_pos.ne'
              · simp only [hgS, false_and, ↓reduceIte, hinv.alloc_zero_B i hiB g, mul_zero]
            simp_rw [hterm]
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            exact hsatT i hiT
          · have hiNotB : i ∉ B := fun hiB => hiNotB' (Finset.mem_sdiff.2 ⟨hiB, hiT⟩)
            have hterm (g : G) : (priceQ' g : ℝ) * alloc' i g = (priceQ g : ℝ) * alloc i g := by
              dsimp only [priceQ', alloc']
              simp only [hiT, and_false, ↓reduceIte]
              split_ifs with hgS
              · simp [hinv.alloc_zero_A i g (hSStar_sub hgS)]
              · rfl
            simp_rw [hterm]
            exact hinv.settled_buyer_exp i hiNotB
        · intro i hiNotB' g hpos
          by_cases hiT : i ∈ TStar
          · have hiB : i ∈ B := hTStar_sub hiT
            have hgS : g ∈ SStar := by
              by_contra hgNotS
              simp only [alloc', hgNotS, false_and, ↓reduceIte, hinv.alloc_zero_B i hiB g] at hpos
              exact lt_irrefl (0 : ℝ) hpos
            have hfg_pos : 0 < LinearFisherMarket.ofRealFlow F g i := by
              simp only [alloc', hgS, hiT, and_self, ↓reduceIte, hxQ_eq] at hpos
              exact (div_pos_iff_of_pos_right hxStar_pos).1 hpos
            refine ⟨(hf_bip.2.1 g i hfg_pos).2.2, fun g' hg'NotA' hg'des => ?_⟩
            have hg'S : g' ∈ SStar := by
              by_contra hg'NotS
              have hg'NotA : g' ∉ A := fun hg'A => hg'NotA' (Finset.mem_sdiff.2 ⟨hg'A, hg'NotS⟩)
              exact hinv.buyer_no_old i hiB g' hg'NotA hg'des
            simp only [priceQ', hgS, hg'S, ↓reduceIte, le_rfl]
          · have hiNotB : i ∉ B := fun hiB => hiNotB' (Finset.mem_sdiff.2 ⟨hiB, hiT⟩)
            have halloc_eq : alloc' i g = alloc i g := by simp [alloc', hiT]
            rw [halloc_eq] at hpos
            have hgNotA : g ∉ A := fun hgA => by linarith [hinv.alloc_zero_A i g hgA]
            have hgNotS : g ∉ SStar := fun hgS => hgNotA (hSStar_sub hgS)
            obtain ⟨hdes, hcheap⟩ := hinv.settled_buyer_opt i hiNotB g hpos
            refine ⟨hdes, fun g' hg'NotA' hg'des => ?_⟩
            simp only [priceQ', hgNotS, ↓reduceIte]
            by_cases hg'S : g' ∈ SStar
            · simp only [hg'S, ↓reduceIte, hxQ_eq]
              exact (hinv.settled_price g hgNotA).2.1.trans hprev_lt_x.le
            · simp only [hg'S, ↓reduceIte]
              have hg'NotA : g' ∉ A := fun hg'A => hg'NotA' (Finset.mem_sdiff.2 ⟨hg'A, hg'S⟩)
              exact hcheap g' hg'NotA hg'des
      obtain ⟨hih_eq, hih_rat, hih_iter, hih_q⟩ :=
        ih A' B' alloc' priceQ' (iters + 1) xStar hA'_card_le hinv'
      have heval_step :
          (M.uniformFisherLoop aTot mTot (k + 1) A B alloc priceQ iters).eval oracle =
            (M.uniformFisherLoop aTot mTot k A' B' alloc' priceQ' (iters + 1)).eval oracle := by
        rw [uniformFisherLoop, ite_eq_right hA_empty, FreeM.eval_bind]
        change (FreeM.lift (.maxFlow W) >>= fun F' => _).eval oracle = _
        rw [FreeM.eval_liftBind]
        change (M.uniformFisherLoop aTot mTot k
          (A \ LinearFisherMarket.cutGoods A (maxMinCut W F .sink))
          (B \ M.nbr B (LinearFisherMarket.cutGoods A (maxMinCut W F .sink)))
          (fun i g => if g ∈ LinearFisherMarket.cutGoods A (maxMinCut W F .sink) ∧
              i ∈ M.nbr B (LinearFisherMarket.cutGoods A (maxMinCut W F .sink)) then
            LinearFisherMarket.ofRealFlow F g i / (xQ : ℝ) else alloc i g)
          (fun g => if g ∈ LinearFisherMarket.cutGoods A (maxMinCut W F .sink) then
            xQ else priceQ g)
          (iters + 1)).eval oracle = _
        rw [hSStar_eq]
      have hcount_step :
          (M.uniformFisherLoop aTot mTot (k + 1) A B alloc priceQ iters).countQueries oracle =
            (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle + 1 +
              (M.uniformFisherLoop aTot mTot k A' B' alloc' priceQ' (iters + 1)).countQueries
                oracle := by
        rw [uniformFisherLoop, ite_eq_right hA_empty, FreeM.countQueries_bind]
        change (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle +
          (FreeM.lift (.maxFlow W) >>= fun F' => _).countQueries oracle = _
        rw [FreeM.countQueries_liftBind]
        change (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle +
          (1 + (M.uniformFisherLoop aTot mTot k
            (A \ LinearFisherMarket.cutGoods A (maxMinCut W F .sink))
            (B \ M.nbr B (LinearFisherMarket.cutGoods A (maxMinCut W F .sink)))
            (fun i g => if g ∈ LinearFisherMarket.cutGoods A (maxMinCut W F .sink) ∧
                i ∈ M.nbr B (LinearFisherMarket.cutGoods A (maxMinCut W F .sink)) then
              LinearFisherMarket.ofRealFlow F g i / (xQ : ℝ) else alloc i g)
            (fun g => if g ∈ LinearFisherMarket.cutGoods A (maxMinCut W F .sink) then
              xQ else priceQ g)
            (iters + 1)).countQueries oracle) = _
        rw [hSStar_eq]
        exact (Nat.add_assoc _ _ _).symm
      dsimp only
      rw [heval_step, hcount_step]
      refine ⟨hih_eq, hih_rat, by omega, ?_⟩
      set Q := Nat.log 2 (aTot ^ 2 * mTot + 1) + 2
      have hq_bs' : (M.findCriticalPriceProgram A B aTot mTot).countQueries oracle ≤
          Nat.log 2 (aTot ^ 2 * mTot + 1) + 1 := hq_bs
      have hmul_step : Q + A'.card * Q ≤ A.card * Q := by
        have hle : A'.card + 1 ≤ A.card := by omega
        calc
          Q + A'.card * Q = (A'.card + 1) * Q := by ring
          _ ≤ A.card * Q := Nat.mul_le_mul_right Q hle
      omega

/-- **Theorem 1.17 (equilibrium correctness, rationality, and max-flow query complexity)**
([TardosVazirani2007], Section 1.8.1, pp. 25–26): for every non-degenerate simple bipartite Fisher
market with integer budgets `m : I → ℕ` and integer supplies `a : G → ℕ` (total supply
`aTot = ∑ g, a g` and total budget `mTot = ∑ i, m i`), evaluating `M.uniformFisherProgram aTot mTot`
against any valid max-flow oracle computes:
1. an exact market equilibrium `(res.alloc, fun g => (res.priceQ g : ℝ))`,
2. positive rational equilibrium prices with denominator at most `aTot`,
3. in at most `Fintype.card G` tight-set iterations, and
4. using at most `Fintype.card G * (Nat.log 2 (aTot² * mTot + 1) + 2)` max-flow oracle queries.

Note: this certifies equilibrium correctness, exact rationality, and the polynomial max-flow oracle
query bound in `Cslib.FreeM` (analogous to `LinearFisherMarket.dpsvProgram_spec` for Theorem 5.22);
a machine-level Word-RAM / Turing-machine bit-complexity bound is tracked separately under #7789. -/
theorem uniformFisherProgram_spec {M : UniformFisherMarket I G}
    (hnd : M.IsNonDegenerate)
    {m : I → ℕ} {a : G → ℕ}
    (hm : ∀ i, M.budget i = (m i : ℝ)) (ha : ∀ g, M.supply g = (a g : ℝ))
    {oracle : {ι : Type} → LinearFisherMarket.MaxFlowQuery I G ι → ι}
    (horacle : LinearFisherMarket.IsValidMaxFlowOracle oracle) :
    let aTot := ∑ g : G, a g
    let mTot := ∑ i : I, m i
    let prog := M.uniformFisherProgram aTot mTot
    let res := prog.eval oracle
    M.IsEquilibrium res.alloc (fun g => (res.priceQ g : ℝ)) ∧
      (∀ g : G, 0 < res.priceQ g ∧ (res.priceQ g).den ≤ aTot) ∧
      res.iterations ≤ Fintype.card G ∧
      prog.countQueries oracle ≤ Fintype.card G * (Nat.log 2 (aTot ^ 2 * mTot + 1) + 2) := by
  intro aTot mTot prog res
  have hm_pos : ∀ i, 0 < m i := fun i => by
    have h := hnd.budget_pos i
    rw [hm i] at h
    exact_mod_cast h
  have ha_pos : ∀ g, 0 < a g := fun g => by
    have h := hnd.supply_pos g
    rw [ha g] at h
    exact_mod_cast h
  have hinv0 : LoopInv M aTot Finset.univ Finset.univ 0 0 0 := by
    refine ⟨fun g _ => let ⟨i, hi⟩ := hnd.good_has_buyer g; ⟨i, Finset.mem_univ i, hi⟩,
      fun i _ => let ⟨g, hg⟩ := hnd.buyer_has_good i; ⟨g, Finset.mem_univ g, hg⟩,
      fun _ _ g hg => absurd (Finset.mem_univ g) hg,
      fun hA => minPrice_pos hA (fun g _ => hnd.supply_pos g) (fun i _ => hnd.budget_pos i)
        (fun g _ => let ⟨i, hi⟩ := hnd.good_has_buyer g; ⟨i, Finset.mem_univ i, hi⟩),
      fun _ _ => le_rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun g hg => absurd (Finset.mem_univ g) hg,
      fun g hg => absurd (Finset.mem_univ g) hg,
      fun i hi => absurd (Finset.mem_univ i) hi,
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  have hspec := uniformFisherLoop_spec hm ha hm_pos ha_pos horacle
    hnd.buyer_has_good hnd.good_has_buyer (Fintype.card G) Finset.univ Finset.univ 0 0 0 0
    (by simp) hinv0
  simpa [prog, res, uniformFisherProgram, Finset.card_univ, zero_add] using hspec

end Algorithm

end UniformFisherMarket

end Cslib.GameTheory.Market
