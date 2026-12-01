/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graphical exchange economies and bipartite price variation

This module formalizes **graphical exchange economies** from [Kearns2007], §7.5 (pp. 176–177,
originating in Kakade, Kearns, and Ortiz 2004 and Kakade, Kearns, Ortiz, Pemantle, and Suri 2005),
bridging directly to `Cslib.GameTheory.Market.ExchangeMarket` and
`Cslib.GameTheory.Market.LinearFisherMarket`.

## General graphical exchange economies

A `GraphicalExchangeEconomy I G` equips an `ExchangeMarket I G` (endowments and utilities over
divisible goods `G`) with an undirected trade graph `graph : SimpleGraph I`: consumer `i` may trade
only within its closed neighborhood `i = j ∨ graph.Adj i j` (no resale / one-shot trade,
[Kearns2007], §7.5, p. 176). Sellers post local good–consumer prices `p : I → G → ℝ`, and
rationality requires every buyer `i` to purchase each good `g` solely from closed-neighborhood
sellers offering the minimum local price `minNeighborPrice p i g`.

* `GraphicalExchangeEconomy.localExpenditure_eq_minNeighborPrice`: minimum-price rationality makes
  each consumer's bilateral spending equal `expenditure (E.minNeighborPrice p i)` on
  `consumedBundle x i`.
* `GraphicalExchangeEconomy.graphical_walras_law`: Walras's law under local nonsatiation.
* `GraphicalExchangeEconomy.complete_law_of_one_price`: on the complete graph `⊤`, all sellers with
  positive sales of a good must post the same price.
* `GraphicalExchangeEconomy.toCompetitiveEquilibrium_of_uniform`,
  `GraphicalExchangeEconomy.exists_isGraphicalEquilibrium_of_isCompetitiveEquilibrium`: exact
  correspondence between uniform-price graphical equilibria on `⊤` and classical Arrow–Debreu
  competitive equilibria (`ExchangeMarket.IsCompetitiveEquilibrium`), together with Pareto
  optimality (`isParetoOptimal_of_uniform`).

## Bipartite cash-and-wheat economies and price variation

In the bipartite cash-and-wheat model of [Kearns2007], §7.5 (p. 177), buyers `B` each hold `1` unit
of cash and value only wheat, while sellers `S` each hold `1` unit of wheat and value only cash,
trading across a bipartite graph `adj : B → S → Prop`.

* `BipartiteCashWheatEconomy.toLinearFisherMarket` and
  `BipartiteCashWheatEconomy.isPriceEquilibrium_iff_linearFisher`: exact equivalence with
  `Cslib.GameTheory.Market.LinearFisherMarket` (unit budgets, unit supplies, `{0, 1}` adjacency
  utilities), immediately yielding **existence** (`exists_isPriceEquilibrium`) and **uniqueness of
  equilibrium prices** (`price_eq_of_isPriceEquilibrium`) whenever no vertex is isolated.
* `BipartiteCashWheatEconomy.card_buyerNeighbors_le_sum_price` and
  `BipartiteCashWheatEconomy.sum_price_le_card_lockedBuyers`: graph-expansion lower and upper
  bounds on equilibrium seller prices via sublevel and superlevel sets.
* `BipartiteCashWheatEconomy.price_eq_one_of_hall_expansion`,
  `BipartiteCashWheatEconomy.price_eq_one_of_regular`,
  `BipartiteCashWheatEconomy.price_eq_card_div_of_complete`: complete bipartite and `d`-regular
  (`d ≥ 1`) equal-size bipartite networks have **zero price variation** (`p s = 1` for all `s`).
* `BipartiteCashWheatEconomy.hubSpokeEconomy` and `BipartiteCashWheatEconomy.hubSpoke_price_ratio`:
  an explicit connected `(k + 1) × (k + 1)` tree bipartite family whose unique equilibrium attains
  unbounded price variation `p 0 / p 1 = k ^ 2`.

## References

* [M. Kearns, *Graphical Games*, Chapter 7, §7.5, pp. 176–177][Kearns2007] (citing S. Kakade,
  M. Kearns, and L. Ortiz, COLT 2004, and S. Kakade, M. Kearns, L. Ortiz, R. Pemantle, and S. Suri,
  NIPS 2005)
-/

public section

open Finset Function Cslib.GameTheory.Market

namespace Cslib.GameTheory

/-! ### General graphical exchange economies ([Kearns2007], §7.5, p. 176) -/

/-- A **graphical exchange economy** ([Kearns2007], §7.5, p. 176): consumers `I` exchange divisible
goods `G` only within closed neighborhoods of an undirected trade graph `graph : SimpleGraph I`. -/
structure GraphicalExchangeEconomy (I G : Type*) where
  /-- Undirected trade network permitting exchange between adjacent consumers. -/
  graph : SimpleGraph I
  /-- Initial nonnegative endowment `endowment i : G → ℝ` of consumer `i`. -/
  endowment : I → G → ℝ
  /-- Utility function `utility i : (G → ℝ) → ℝ` of consumer `i`. -/
  utility : I → (G → ℝ) → ℝ
  /-- Initial endowments are nonnegative. -/
  endowment_nonneg : ∀ (i : I) (g : G), 0 ≤ endowment i g

namespace GraphicalExchangeEconomy

section BasicDefs

variable {I G : Type*}

/-- Forget the graph restriction to obtain the underlying classical `ExchangeMarket`. -/
def toExchangeMarket (E : GraphicalExchangeEconomy I G) : ExchangeMarket I G where
  endowment := E.endowment
  utility := E.utility
  endowment_nonneg := E.endowment_nonneg

@[simp] theorem toExchangeMarket_endowment (E : GraphicalExchangeEconomy I G) :
    E.toExchangeMarket.endowment = E.endowment := by rfl

@[simp] theorem toExchangeMarket_utility (E : GraphicalExchangeEconomy I G) :
    E.toExchangeMarket.utility = E.utility := by rfl

/-- Total consumption bundle `consumedBundle x i g = ∑ j, x i j g` received by consumer `i`
under bilateral trade allocation `x : I → I → G → ℝ`. -/
def consumedBundle [Fintype I] (x : I → I → G → ℝ) (i : I) (g : G) : ℝ :=
  ∑ j : I, x i j g

theorem consumedBundle_eq_sum [Fintype I] (x : I → I → G → ℝ) (i : I) (g : G) :
    consumedBundle x i g = ∑ j : I, x i j g := by rfl

private noncomputable def closedNbrFinset [Fintype I] (G : SimpleGraph I) (i : I) : Finset I :=
  open Classical in
  Finset.univ.filter fun j => j = i ∨ G.Adj i j

private theorem mem_closedNbrFinset [Fintype I] (G : SimpleGraph I) (i j : I) :
    j ∈ closedNbrFinset G i ↔ j = i ∨ G.Adj i j := by
  unfold closedNbrFinset
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem closedNbrFinset_nonempty [Fintype I] (G : SimpleGraph I) (i : I) :
    (closedNbrFinset G i).Nonempty :=
  ⟨i, (mem_closedNbrFinset G i i).mpr (Or.inl rfl)⟩

/-- Minimum local price for good `g` available to consumer `i` across its closed neighborhood
`{j | j = i ∨ E.graph.Adj i j}` ([Kearns2007], §7.5, p. 176). -/
noncomputable def minNeighborPrice [Fintype I] (E : GraphicalExchangeEconomy I G) (p : I → G → ℝ)
    (i : I) (g : G) : ℝ :=
  (closedNbrFinset E.graph i).inf' (closedNbrFinset_nonempty E.graph i) fun j => p j g

theorem minNeighborPrice_le [Fintype I] (E : GraphicalExchangeEconomy I G) (p : I → G → ℝ)
    {i j : I} (h : j = i ∨ E.graph.Adj i j) (g : G) :
    E.minNeighborPrice p i g ≤ p j g := by
  unfold minNeighborPrice
  exact Finset.inf'_le (fun k => p k g) ((mem_closedNbrFinset E.graph i j).mpr h)

theorem le_minNeighborPrice_iff [Fintype I] (E : GraphicalExchangeEconomy I G) (p : I → G → ℝ)
    (i : I) (g : G) {c : ℝ} :
    c ≤ E.minNeighborPrice p i g ↔ ∀ j, (j = i ∨ E.graph.Adj i j) → c ≤ p j g := by
  unfold minNeighborPrice
  simp only [Finset.le_inf'_iff, mem_closedNbrFinset]

theorem minNeighborPrice_uniform [Fintype I] (E : GraphicalExchangeEconomy I G) (q : G → ℝ)
    (i : I) : E.minNeighborPrice (fun _ => q) i = q := by
  funext g
  refine le_antisymm (E.minNeighborPrice_le (fun _ => q) (Or.inl rfl) g) ?_
  exact (E.le_minNeighborPrice_iff (fun _ => q) i g).mpr fun _ _ => le_rfl

end BasicDefs

section General

variable {I G : Type*} [Fintype I] [Fintype G]

/-- **Graphical competitive equilibrium** ([Kearns2007], §7.5, p. 176): bilateral trade flows
`x : I → I → G → ℝ` (where `x i j g` is the quantity of good `g` bought by `i` from `j`) and local
seller prices `p : I → G → ℝ` such that trade occurs only along closed neighborhoods, buyers buy
solely from minimum-price neighbors, every buyer's net bundle lies in their Marshallian demand set
at their neighborhood minimum prices and endowment income `expenditure (p i) (E.endowment i)`, and
every seller's supply clears with complementary slackness. -/
structure IsGraphicalEquilibrium (E : GraphicalExchangeEconomy I G)
    (x : I → I → G → ℝ) (p : I → G → ℝ) : Prop where
  /-- Local seller prices are nonnegative. -/
  price_nonneg : ∀ j g, 0 ≤ p j g
  /-- Bilateral trade flows are nonnegative. -/
  trade_nonneg : ∀ i j g, 0 ≤ x i j g
  /-- Positive trade occurs only within closed neighborhoods of `E.graph`. -/
  trade_local : ∀ i j g, 0 < x i j g → j = i ∨ E.graph.Adj i j
  /-- Minimum-price rationality: buyers purchase good `g` only from lowest-price neighbors. -/
  min_price_rational : ∀ i j g, 0 < x i j g →
    ∀ k, (k = i ∨ E.graph.Adj i k) → p j g ≤ p k g
  /-- Each buyer chooses a utility-maximizing bundle at their neighborhood minimum prices. -/
  demand : ∀ i, consumedBundle x i ∈
    demandSet (E.utility i) (E.minNeighborPrice p i) (expenditure (p i) (E.endowment i))
  /-- No seller oversells their initial endowment. -/
  market_clear : ∀ j g, ∑ i : I, x i j g ≤ E.endowment j g
  /-- Complementary slackness: positively priced seller endowments clear completely. -/
  price_slackness : ∀ j g, p j g * (E.endowment j g - ∑ i : I, x i j g) = 0

/-- Under minimum-price rationality, consumer `i`'s actual bilateral expenditure
`∑ j, ∑ g, p j g * x i j g` equals `expenditure (E.minNeighborPrice p i) (consumedBundle x i)`. -/
theorem IsGraphicalEquilibrium.localExpenditure_eq_minNeighborPrice
    {E : GraphicalExchangeEconomy I G} {x : I → I → G → ℝ} {p : I → G → ℝ}
    (heq : E.IsGraphicalEquilibrium x p) (i : I) :
    (∑ j : I, ∑ g : G, p j g * x i j g) =
      expenditure (E.minNeighborPrice p i) (consumedBundle x i) := by
  rw [Finset.sum_comm, expenditure_eq_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [consumedBundle_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases (heq.trade_nonneg i j g).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hmin : p j g = E.minNeighborPrice p i g :=
      le_antisymm
        ((E.le_minNeighborPrice_iff p i g).mpr (heq.min_price_rational i j g hpos))
        (E.minNeighborPrice_le p (heq.trade_local i j g hpos) g)
    rw [hmin]

/-- **Graphical Walras's Law**: under local nonsatiation of all consumers, aggregate bilateral
spending equals aggregate endowment value at local equilibrium prices. -/
theorem IsGraphicalEquilibrium.graphical_walras_law
    {E : GraphicalExchangeEconomy I G} {x : I → I → G → ℝ} {p : I → G → ℝ}
    (heq : E.IsGraphicalEquilibrium x p) (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) :
    (∑ i : I, ∑ j : I, ∑ g : G, p j g * x i j g) =
      ∑ j : I, ∑ g : G, p j g * E.endowment j g := by
  have hi (i : I) : (∑ j : I, ∑ g : G, p j g * x i j g) = expenditure (p i) (E.endowment i) := by
    rw [heq.localExpenditure_eq_minNeighborPrice i]
    exact (hlns i).expenditure_eq_of_mem_demandSet (heq.demand i)
  simp_rw [hi, expenditure_eq_sum]

/-- **Law of One Price on the complete graph `⊤`** ([Kearns2007], §7.5, p. 176): when every pair
of consumers can trade (`E.graph = ⊤`), any two sellers with strictly positive sales of good `g`
must post the exact same price for good `g`. -/
theorem IsGraphicalEquilibrium.complete_law_of_one_price
    {E : GraphicalExchangeEconomy I G} {x : I → I → G → ℝ} {p : I → G → ℝ}
    (htop : E.graph = ⊤) (heq : E.IsGraphicalEquilibrium x p)
    {j₁ j₂ : I} {g : G} (h₁ : 0 < ∑ i : I, x i j₁ g) (h₂ : 0 < ∑ i : I, x i j₂ g) :
    p j₁ g = p j₂ g := by
  have hall (i k : I) : k = i ∨ E.graph.Adj i k := by
    rcases eq_or_ne k i with rfl | hne
    · exact Or.inl rfl
    · right; rw [htop]; exact hne.symm
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := fun i => x i j₁ g) (by simpa using h₁)
  obtain ⟨i₂, -, hi₂⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := fun i => x i j₂ g) (by simpa using h₂)
  exact le_antisymm
    (heq.min_price_rational i₁ j₁ g hi₁ j₂ (hall i₁ j₂))
    (heq.min_price_rational i₂ j₂ g hi₂ j₁ (hall i₂ j₁))

/-- **Projection of uniform-price graphical equilibria to classical Arrow–Debreu equilibria**:
for any graph `E.graph` on a nonempty set of consumers, a uniform-price graphical equilibrium
`(x, fun _ => q)` yields a classical Arrow–Debreu competitive equilibrium `(consumedBundle x, q)`
of `E.toExchangeMarket`. -/
theorem IsGraphicalEquilibrium.toCompetitiveEquilibrium_of_uniform [Nonempty I]
    {E : GraphicalExchangeEconomy I G} {x : I → I → G → ℝ} {q : G → ℝ}
    (heq : E.IsGraphicalEquilibrium x (fun _ => q)) :
    E.toExchangeMarket.IsCompetitiveEquilibrium (consumedBundle x) q := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hclear (g : G) :
      (∑ i : I, consumedBundle x i g) ≤ ∑ j : I, E.endowment j g := by
    calc ∑ i : I, consumedBundle x i g
        = ∑ i : I, ∑ j : I, x i j g := by simp only [consumedBundle_eq_sum]
      _ = ∑ j : I, ∑ i : I, x i j g := Finset.sum_comm
      _ ≤ ∑ j : I, E.endowment j g := Finset.sum_le_sum fun j _ => heq.market_clear j g
  refine ⟨fun g => heq.price_nonneg i₀ g, fun i => ?_, fun g => ?_, fun g => ?_⟩
  · rw [ExchangeMarket.mem_demandSet, ExchangeMarket.income_eq, toExchangeMarket_utility,
      toExchangeMarket_endowment]
    have hd := heq.demand i
    rwa [E.minNeighborPrice_uniform q i] at hd
  · rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum]
    simpa only [toExchangeMarket_endowment, sub_nonpos] using hclear g
  · rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum]
    have hsum_slack : ∑ j : I, q g * (E.endowment j g - ∑ i : I, x i j g) = 0 :=
      Finset.sum_eq_zero fun j _ => heq.price_slackness j g
    have hrew : q g * ((∑ i : I, consumedBundle x i g) - ∑ j : I, E.endowment j g) =
        -(∑ j : I, q g * (E.endowment j g - ∑ i : I, x i j g)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      have hcomm : ∑ j : I, ∑ i : I, x i j g = ∑ i : I, consumedBundle x i g := by
        rw [Finset.sum_comm]; simp only [consumedBundle_eq_sum]
      rw [hcomm]
      ring
    simpa only [toExchangeMarket_endowment] using by rw [hrew, hsum_slack, neg_zero]

/-- **Graphical First Welfare Theorem under uniform prices**: if every consumer is locally
nonsatiated and `(x, fun _ => q)` is a uniform-price graphical equilibrium, then the net
consumption allocation `consumedBundle x` is Pareto optimal in `E.toExchangeMarket`. -/
theorem IsGraphicalEquilibrium.isParetoOptimal_of_uniform [Nonempty I]
    {E : GraphicalExchangeEconomy I G} {x : I → I → G → ℝ} {q : G → ℝ}
    (heq : E.IsGraphicalEquilibrium x (fun _ => q))
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) :
    E.toExchangeMarket.IsParetoOptimal (consumedBundle x) :=
  heq.toCompetitiveEquilibrium_of_uniform.isParetoOptimal hlns

/-- **Lifting classical Arrow–Debreu equilibria to the complete graph `⊤`**: every competitive
equilibrium `(alloc, q)` of `E.toExchangeMarket` lifts to a uniform-price graphical equilibrium on
`E.graph = ⊤` with identical consumption bundles `consumedBundle x = alloc`. -/
theorem exists_isGraphicalEquilibrium_of_isCompetitiveEquilibrium
    {E : GraphicalExchangeEconomy I G} (htop : E.graph = ⊤) {alloc : I → G → ℝ} {q : G → ℝ}
    (hce : E.toExchangeMarket.IsCompetitiveEquilibrium alloc q) :
    ∃ x : I → I → G → ℝ,
      consumedBundle x = alloc ∧ E.IsGraphicalEquilibrium x (fun _ => q) := by
  classical
  obtain ⟨hq_nn, hce_dem, hce_clear, hce_slack⟩ := hce
  let S (g : G) : ℝ := ∑ j : I, E.endowment j g
  let x : I → I → G → ℝ := fun i j g =>
    if S g = 0 then 0 else alloc i g * (E.endowment j g / S g)
  have hS_nn (g : G) : 0 ≤ S g := Finset.sum_nonneg fun j _ => E.endowment_nonneg j g
  have hsum_alloc_le (g : G) : ∑ i : I, alloc i g ≤ S g := by
    have h := hce_clear g
    rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum] at h
    simpa only [toExchangeMarket_endowment, S, sub_nonpos] using h
  have hdem (i : I) : alloc i ∈ demandSet (E.utility i) q (expenditure q (E.endowment i)) := by
    simpa only [ExchangeMarket.mem_demandSet, ExchangeMarket.income_eq, toExchangeMarket_utility,
      toExchangeMarket_endowment] using hce_dem i
  have halloc_nn (i : I) (g : G) : 0 ≤ alloc i g := by
    obtain ⟨⟨hnn, _⟩, _⟩ := mem_demandSet.mp (hdem i)
    exact hnn g
  have hcons : consumedBundle x = alloc := by
    funext i g
    rw [consumedBundle_eq_sum]
    dsimp only [x]
    by_cases hS0 : S g = 0
    · simp only [hS0, ↓reduceIte, Finset.sum_const_zero]
      have hle := (Finset.single_le_sum (fun k _ => halloc_nn k g) (Finset.mem_univ i)).trans
        (hsum_alloc_le g)
      linarith [halloc_nn i g]
    · simp only [hS0, ↓reduceIte, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul]
      change alloc i g * (S g * (S g)⁻¹) = alloc i g
      rw [mul_inv_cancel₀ hS0, mul_one]
  refine ⟨x, hcons, fun _ g => hq_nn g, fun i j g => ?_, fun i j g _ => ?_,
    fun _ _ _ _ _ _ => le_rfl, fun i => ?_, fun j g => ?_, fun j g => ?_⟩
  · dsimp only [x]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (halloc_nn i g) (div_nonneg (E.endowment_nonneg j g) (hS_nn g))
  · rcases eq_or_ne j i with rfl | hne
    · exact Or.inl rfl
    · right; rw [htop]; exact hne.symm
  · rw [hcons, E.minNeighborPrice_uniform q i]
    exact hdem i
  · dsimp only [x]
    by_cases hS0 : S g = 0
    · simp only [hS0, ↓reduceIte, Finset.sum_const_zero]
      exact E.endowment_nonneg j g
    · have hSpos : 0 < S g := lt_of_le_of_ne (hS_nn g) (Ne.symm hS0)
      simp only [hS0, ↓reduceIte, ← Finset.sum_mul]
      calc (∑ i : I, alloc i g) * (E.endowment j g / S g)
          ≤ S g * (E.endowment j g / S g) :=
            mul_le_mul_of_nonneg_right (hsum_alloc_le g)
              (div_nonneg (E.endowment_nonneg j g) hSpos.le)
        _ = E.endowment j g := mul_div_cancel₀ _ hS0
  · dsimp only [x]
    by_cases hS0 : S g = 0
    · have hej0 : E.endowment j g = 0 :=
        le_antisymm ((Finset.single_le_sum (fun k _ => E.endowment_nonneg k g)
          (Finset.mem_univ j)).trans hS0.le) (E.endowment_nonneg j g)
      simp [hS0, hej0]
    · have hslack := hce_slack g
      rw [ExchangeMarket.excessDemand_eq, ExchangeMarket.totalSupply_eq_sum] at hslack
      simp only [toExchangeMarket_endowment] at hslack
      have hfactor : q g * (E.endowment j g - ∑ i : I, alloc i g * (E.endowment j g / S g)) =
          -(q g * ((∑ i : I, alloc i g) - S g)) * (E.endowment j g / S g) := by
        rw [← Finset.sum_mul]
        field_simp [hS0]
        ring
      simp only [hS0, ↓reduceIte]
      rw [hfactor, hslack, neg_zero, zero_mul]

end General

end GraphicalExchangeEconomy

/-! ### Bipartite cash-and-wheat graphical economies ([Kearns2007], §7.5, p. 177) -/

/-- A **bipartite cash-and-wheat graphical economy** ([Kearns2007], §7.5, p. 177; Kakade–Kearns–
Ortiz–Pemantle–Suri 2005): buyers `B` (each endowed with `1` unit of cash, desiring wheat) trade
with sellers `S` (each endowed with `1` unit of wheat, desiring cash) along bipartite edges
`adj : B → S → Prop`. -/
structure BipartiteCashWheatEconomy (B S : Type*) where
  /-- Bipartite trade relation: `adj b s` holds iff buyer `b` can purchase wheat from seller `s`. -/
  adj : B → S → Prop

namespace BipartiteCashWheatEconomy

/-- Every bipartite cash-and-wheat graphical economy is an instance of
`Cslib.GameTheory.Market.LinearFisherMarket` with unit buyer budgets, unit seller supplies, and
`{0, 1}` adjacency marginal utilities. -/
noncomputable def toLinearFisherMarket {B S : Type*} (E : BipartiteCashWheatEconomy B S) :
    LinearFisherMarket B S :=
  open Classical in
  LinearFisherMarket.unitSupply (fun _ => 1) (fun b s => if E.adj b s then 1 else 0)
    (fun _ => zero_le_one) (fun b s => by split_ifs <;> norm_num)

/-- Non-degeneracy of `E.toLinearFisherMarket` holds iff no buyer or seller is isolated. -/
theorem isNonDegenerate_toLinearFisherMarket_iff {B S : Type*}
    (E : BipartiteCashWheatEconomy B S) :
    E.toLinearFisherMarket.IsNonDegenerate ↔
      (∀ b : B, ∃ s : S, E.adj b s) ∧ (∀ s : S, ∃ b : B, E.adj b s) := by
  classical
  constructor
  · intro hnd
    refine ⟨fun b => ?_, fun s => ?_⟩
    · obtain ⟨s, hs⟩ := hnd.buyer_nonsatiated b
      simp only [toLinearFisherMarket, LinearFisherMarket.unitSupply_utility] at hs
      by_cases hadj : E.adj b s
      · exact ⟨s, hadj⟩
      · simp [hadj] at hs
    · obtain ⟨b, hb⟩ := hnd.good_desired s
      simp only [toLinearFisherMarket, LinearFisherMarket.unitSupply_utility] at hb
      by_cases hadj : E.adj b s
      · exact ⟨b, hadj⟩
      · simp [hadj] at hb
  · rintro ⟨hB, hS⟩
    refine ⟨fun _ => by simp [toLinearFisherMarket], fun _ => by simp [toLinearFisherMarket],
      fun b => ?_, fun s => ?_⟩
    · obtain ⟨s, hs⟩ := hB b
      exact ⟨s, by simp [toLinearFisherMarket, hs]⟩
    · obtain ⟨b, hb⟩ := hS s
      exact ⟨b, by simp [toLinearFisherMarket, hb]⟩

section Core

variable {B S : Type*} [Fintype B] [Fintype S]

/-- **Price equilibrium** of a bipartite cash-and-wheat graphical economy ([Kearns2007], §7.5,
p. 177): seller wheat prices `p : S → ℝ` and bilateral wheat purchases `x : B → S → ℝ` such that
prices are positive, buyers buy only from lowest-price adjacent sellers, every buyer exhausts their
`1` unit of cash, and every seller clears their `1` unit of wheat. -/
structure IsPriceEquilibrium (E : BipartiteCashWheatEconomy B S)
    (x : B → S → ℝ) (p : S → ℝ) : Prop where
  /-- Every seller's wheat price is strictly positive. -/
  price_pos : ∀ s, 0 < p s
  /-- Bilateral wheat purchases are nonnegative. -/
  alloc_nonneg : ∀ b s, 0 ≤ x b s
  /-- Positive purchases occur only along edges of the bipartite trade graph. -/
  alloc_local : ∀ b s, 0 < x b s → E.adj b s
  /-- Minimum-price rationality: buyers purchase only from lowest-price neighboring sellers. -/
  min_price_rational : ∀ b s, 0 < x b s → ∀ s', E.adj b s' → p s ≤ p s'
  /-- Each buyer spends their `1` unit of cash completely. -/
  budget_clear : ∀ b, ∑ s : S, p s * x b s = 1
  /-- Each seller sells their `1` unit of wheat completely. -/
  supply_clear : ∀ s, ∑ b : B, x b s = 1

/-- **Exact equivalence with `LinearFisherMarket`**: when no buyer or seller is isolated,
`(x, p)` is a bipartite cash-and-wheat price equilibrium if and only if `(x, p)` is a linear Fisher
market equilibrium of `E.toLinearFisherMarket`. -/
theorem isPriceEquilibrium_iff_linearFisher {E : BipartiteCashWheatEconomy B S}
    (hB : ∀ b : B, ∃ s : S, E.adj b s) (hS : ∀ s : S, ∃ b : B, E.adj b s)
    {x : B → S → ℝ} {p : S → ℝ} :
    E.IsPriceEquilibrium x p ↔ E.toLinearFisherMarket.IsEquilibrium x p := by
  classical
  have hnd : E.toLinearFisherMarket.IsNonDegenerate :=
    (isNonDegenerate_toLinearFisherMarket_iff E).mpr ⟨hB, hS⟩
  rw [LinearFisherMarket.isEquilibrium_iff_bangPerBuck hnd.buyer_nonsatiated hnd.good_desired]
  simp only [LinearFisherMarket.bangPerBuck_eq, toLinearFisherMarket,
    LinearFisherMarket.unitSupply_budget, LinearFisherMarket.unitSupply_supply,
    LinearFisherMarket.unitSupply_utility, expenditure_eq_sum]
  constructor
  · intro heq
    refine ⟨heq.price_pos, heq.alloc_nonneg, heq.supply_clear, heq.budget_clear,
      fun b s hpos s' => ?_⟩
    have hadj : E.adj b s := heq.alloc_local b s hpos
    simp only [hadj, ↓reduceIte]
    split_ifs with hadj'
    · exact one_div_le_one_div_of_le (heq.price_pos s) (heq.min_price_rational b s hpos s' hadj')
    · rw [zero_div]
      exact div_nonneg zero_le_one (heq.price_pos s).le
  · rintro ⟨hp_pos, hx_nn, hsup, hbud, hbpb⟩
    refine ⟨hp_pos, hx_nn, fun b s hpos => ?_, fun b s hpos s' hadj' => ?_, hbud, hsup⟩
    · by_contra hnot
      obtain ⟨s₀, hs₀⟩ := hB b
      have hle := hbpb b s hpos s₀
      simp only [hnot, hs₀, ↓reduceIte, zero_div] at hle
      exact not_lt_of_ge hle (div_pos one_pos (hp_pos s₀))
    · have hadj : E.adj b s := by
        by_contra hnot
        obtain ⟨s₀, hs₀⟩ := hB b
        have hle := hbpb b s hpos s₀
        simp only [hnot, hs₀, ↓reduceIte, zero_div] at hle
        exact not_lt_of_ge hle (div_pos one_pos (hp_pos s₀))
      have hle := hbpb b s hpos s'
      simp only [hadj, hadj', ↓reduceIte] at hle
      exact (one_div_le_one_div (hp_pos s') (hp_pos s)).mp hle

/-- **Existence of equilibrium** in every bipartite cash-and-wheat graphical economy with no
isolated vertices ([Kearns2007], §7.5, p. 177; proved via Eisenberg–Gale). -/
theorem exists_isPriceEquilibrium {E : BipartiteCashWheatEconomy B S}
    (hB : ∀ b : B, ∃ s : S, E.adj b s) (hS : ∀ s : S, ∃ b : B, E.adj b s) :
    ∃ (x : B → S → ℝ) (p : S → ℝ), E.IsPriceEquilibrium x p := by
  have hnd := (isNonDegenerate_toLinearFisherMarket_iff E).mpr ⟨hB, hS⟩
  obtain ⟨x, p, heq⟩ := hnd.exists_isEquilibrium
  exact ⟨x, p, (isPriceEquilibrium_iff_linearFisher hB hS).mpr heq⟩

/-- **Uniqueness of equilibrium seller prices** in every bipartite cash-and-wheat graphical economy
with no isolated vertices. -/
theorem price_eq_of_isPriceEquilibrium {E : BipartiteCashWheatEconomy B S}
    (hB : ∀ b : B, ∃ s : S, E.adj b s) (hS : ∀ s : S, ∃ b : B, E.adj b s)
    {x₁ x₂ : B → S → ℝ} {p₁ p₂ : S → ℝ}
    (h₁ : E.IsPriceEquilibrium x₁ p₁) (h₂ : E.IsPriceEquilibrium x₂ p₂) :
    p₁ = p₂ :=
  LinearFisherMarket.price_eq_of_isEquilibrium
    ((isNonDegenerate_toLinearFisherMarket_iff E).mpr ⟨hB, hS⟩)
    ((isPriceEquilibrium_iff_linearFisher hB hS).mp h₁)
    ((isPriceEquilibrium_iff_linearFisher hB hS).mp h₂)

/-! ### Graph-expansion bounds on equilibrium price variation ([Kearns2007], §7.5, p. 177) -/

/-- Set of buyers having at least one neighboring seller in `L : Finset S`. -/
noncomputable def buyerNeighbors (E : BipartiteCashWheatEconomy B S) (L : Finset S) : Finset B :=
  open Classical in
  Finset.univ.filter fun b => ∃ s ∈ L, E.adj b s

omit [Fintype S] in
theorem mem_buyerNeighbors_iff (E : BipartiteCashWheatEconomy B S) (L : Finset S) {b : B} :
    b ∈ E.buyerNeighbors L ↔ ∃ s ∈ L, E.adj b s := by
  unfold buyerNeighbors
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Set of buyers whose entire seller neighborhood is contained in `U : Finset S`. -/
noncomputable def lockedBuyers (E : BipartiteCashWheatEconomy B S) (U : Finset S) : Finset B :=
  open Classical in
  Finset.univ.filter fun b => ∀ s : S, E.adj b s → s ∈ U

theorem mem_lockedBuyers_iff (E : BipartiteCashWheatEconomy B S) (U : Finset S) {b : B} :
    b ∈ E.lockedBuyers U ↔ ∀ s : S, E.adj b s → s ∈ U := by
  unfold lockedBuyers
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Total equilibrium seller price equals the number of buyers: `∑ s, p s = |B|`. -/
theorem IsPriceEquilibrium.sum_price_eq_card_buyers {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p) :
    ∑ s : S, p s = (Fintype.card B : ℝ) := by
  calc ∑ s : S, p s
      = ∑ s : S, p s * ∑ b : B, x b s :=
          Finset.sum_congr rfl fun s _ => by rw [heq.supply_clear, mul_one]
    _ = ∑ s : S, ∑ b : B, p s * x b s := Finset.sum_congr rfl fun s _ => Finset.mul_sum ..
    _ = ∑ b : B, ∑ s : S, p s * x b s := Finset.sum_comm
    _ = ∑ _b : B, (1 : ℝ) := Finset.sum_congr rfl fun b _ => heq.budget_clear b
    _ = (Fintype.card B : ℝ) := by simp

/-- **Sublevel expansion inequality**: for any threshold `t : ℝ`, setting
`L = {s : S | p s ≤ t}`, every buyer in `buyerNeighbors L` spends all `1` unit of cash on sellers
in `L`, so `|buyerNeighbors L| ≤ ∑ s ∈ L, p s ≤ t * |L|`. -/
theorem IsPriceEquilibrium.card_buyerNeighbors_le_sum_price {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p) (t : ℝ) :
    let L : Finset S := open Classical in Finset.univ.filter fun s => p s ≤ t
    ((E.buyerNeighbors L).card : ℝ) ≤ ∑ s ∈ L, p s ∧ ∑ s ∈ L, p s ≤ t * (L.card : ℝ) := by
  classical
  intro L
  constructor
  · have hbuyer (b : B) (hb : b ∈ E.buyerNeighbors L) : ∑ s ∈ L, p s * x b s = 1 := by
      have hnb := (Finset.mem_filter.mp hb).2
      obtain ⟨s₀, hs₀L, hadj₀⟩ := hnb
      have hs₀_le : p s₀ ≤ t := (Finset.mem_filter.mp hs₀L).2
      rw [← heq.budget_clear b]
      refine Finset.sum_subset (Finset.subset_univ L) fun s _ hsNotL => ?_
      have hgt : t < p s :=
        not_le.mp fun hle => hsNotL (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hle⟩)
      have hx0 : x b s = 0 := by
        by_contra hne
        have hpos : 0 < x b s := lt_of_le_of_ne (heq.alloc_nonneg b s) (Ne.symm hne)
        have hle := heq.min_price_rational b s hpos s₀ hadj₀
        linarith
      simp [hx0]
    calc ((E.buyerNeighbors L).card : ℝ)
        = ∑ _b ∈ E.buyerNeighbors L, (1 : ℝ) := by simp
      _ = ∑ b ∈ E.buyerNeighbors L, ∑ s ∈ L, p s * x b s :=
          Finset.sum_congr rfl fun b hb => (hbuyer b hb).symm
      _ ≤ ∑ b : B, ∑ s ∈ L, p s * x b s :=
          Finset.sum_le_univ_sum_of_nonneg fun b =>
            Finset.sum_nonneg fun s _ => mul_nonneg (heq.price_pos s).le (heq.alloc_nonneg b s)
      _ = ∑ s ∈ L, ∑ b : B, p s * x b s := Finset.sum_comm
      _ = ∑ s ∈ L, p s := Finset.sum_congr rfl fun s _ => by
            rw [← Finset.mul_sum, heq.supply_clear s, mul_one]
  · calc ∑ s ∈ L, p s
        ≤ ∑ _s ∈ L, t := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
      _ = t * (L.card : ℝ) := by simp [mul_comm]

/-- **Superlevel isolation inequality**: for any threshold `t : ℝ`, setting
`U = {s : S | t ≤ p s}`, only buyers in `lockedBuyers U` can purchase from sellers in `U`, so
`t * |U| ≤ ∑ s ∈ U, p s ≤ |lockedBuyers U|`. -/
theorem IsPriceEquilibrium.sum_price_le_card_lockedBuyers {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p) (t : ℝ) :
    let U : Finset S := open Classical in Finset.univ.filter fun s => t ≤ p s
    t * (U.card : ℝ) ≤ ∑ s ∈ U, p s ∧ ∑ s ∈ U, p s ≤ ((E.lockedBuyers U).card : ℝ) := by
  classical
  intro U
  constructor
  · calc t * (U.card : ℝ)
        = ∑ _s ∈ U, t := by simp [mul_comm]
      _ ≤ ∑ s ∈ U, p s := Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
  · have hzero (b : B) (hb : b ∉ E.lockedBuyers U) (s : S) (hs : s ∈ U) : x b s = 0 := by
      have hnot : ¬ ∀ s', E.adj b s' → s' ∈ U := fun h =>
        hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
      push Not at hnot
      obtain ⟨s₀, hadj₀, hs₀NotU⟩ := hnot
      have hlt : p s₀ < t :=
        not_le.mp fun hle => hs₀NotU (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hle⟩)
      have hge : t ≤ p s := (Finset.mem_filter.mp hs).2
      by_contra hne
      have hpos : 0 < x b s := lt_of_le_of_ne (heq.alloc_nonneg b s) (Ne.symm hne)
      have hle := heq.min_price_rational b s hpos s₀ hadj₀
      linarith
    calc ∑ s ∈ U, p s
        = ∑ s ∈ U, ∑ b : B, p s * x b s := Finset.sum_congr rfl fun s _ => by
            rw [← Finset.mul_sum, heq.supply_clear s, mul_one]
      _ = ∑ b : B, ∑ s ∈ U, p s * x b s := Finset.sum_comm
      _ = ∑ b ∈ E.lockedBuyers U, ∑ s ∈ U, p s * x b s := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
            exact Finset.sum_eq_zero fun s hs => by simp [hzero b hb s hs]
      _ ≤ ∑ b ∈ E.lockedBuyers U, ∑ s : S, p s * x b s :=
            Finset.sum_le_sum fun b _ =>
              Finset.sum_le_univ_sum_of_nonneg fun s =>
                mul_nonneg (heq.price_pos s).le (heq.alloc_nonneg b s)
      _ = ∑ _b ∈ E.lockedBuyers U, (1 : ℝ) :=
            Finset.sum_congr rfl fun b _ => heq.budget_clear b
      _ = ((E.lockedBuyers U).card : ℝ) := by simp

/-- **Zero price variation under Hall expansion**: if `|B| = |S|` and every seller subset `L` has
`|L| ≤ |buyerNeighbors L|`, then every equilibrium seller price equals `1` (hence price variation
`p s₁ / p s₂ = 1`). -/
theorem IsPriceEquilibrium.price_eq_one_of_hall_expansion {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p)
    (hcard : Fintype.card B = Fintype.card S)
    (hhall : ∀ L : Finset S, L.card ≤ (E.buyerNeighbors L).card) (s : S) :
    p s = 1 := by
  classical
  have hge_one (s₀ : S) : 1 ≤ p s₀ := by
    by_contra hlt
    push Not at hlt
    let L : Finset S := Finset.univ.filter fun u => p u ≤ p s₀
    have hs₀L : s₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, le_rfl⟩
    have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s₀, hs₀L⟩)
    have h1 := (heq.card_buyerNeighbors_le_sum_price (p s₀)).1
    have h2 := (heq.card_buyerNeighbors_le_sum_price (p s₀)).2
    have h3 : (L.card : ℝ) ≤ ((E.buyerNeighbors L).card : ℝ) := Nat.cast_le.mpr (hhall L)
    nlinarith
  have hsum : ∑ u : S, p u = ∑ _u : S, (1 : ℝ) := by
    rw [heq.sum_price_eq_card_buyers, hcard]; simp
  by_contra hne
  have hgt : 1 < p s := lt_of_le_of_ne (hge_one s) (Ne.symm hne)
  have hlt_sum : ∑ _u : S, (1 : ℝ) < ∑ u : S, p u :=
    Finset.sum_lt_sum (fun u _ => hge_one u) ⟨s, Finset.mem_univ s, hgt⟩
  linarith

/-- **Zero price variation on `d`-regular bipartite networks** (`d ≥ 1`): every `d`-regular
bipartite cash-and-wheat economy has uniform equilibrium price `p s = 1` for all sellers `s`. -/
theorem IsPriceEquilibrium.price_eq_one_of_regular {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p)
    {d : ℕ} (hd : 0 < d) [DecidableRel E.adj]
    (hB_deg : ∀ b : B, (Finset.univ.filter fun s : S => E.adj b s).card = d)
    (hS_deg : ∀ s : S, (Finset.univ.filter fun b : B => E.adj b s).card = d) (s : S) :
    p s = 1 := by
  have hdouble (L : Finset S) :
      d * L.card ≤ d * (E.buyerNeighbors L).card := by
    have hlhs : ∑ s ∈ L, (Finset.univ.filter fun b : B => E.adj b s).card = d * L.card := by
      rw [Finset.sum_congr rfl fun s _ => hS_deg s, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs :
        ∑ b ∈ E.buyerNeighbors L, (Finset.univ.filter fun s : S => E.adj b s).card =
          d * (E.buyerNeighbors L).card := by
      rw [Finset.sum_congr rfl fun b _ => hB_deg b, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hlhs, ← hrhs]
    calc ∑ s ∈ L, (Finset.univ.filter fun b : B => E.adj b s).card
        = ∑ s ∈ L, ∑ b : B, if E.adj b s then 1 else 0 :=
            Finset.sum_congr rfl fun s _ => Finset.card_filter _ _
      _ = ∑ b : B, ∑ s ∈ L, if E.adj b s then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ E.buyerNeighbors L, ∑ s ∈ L, if E.adj b s then 1 else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
            refine Finset.sum_eq_zero fun s hs => ?_
            have hnot : ¬ E.adj b s := fun hadj =>
              hb ((E.mem_buyerNeighbors_iff L).mpr ⟨s, hs, hadj⟩)
            simp [hnot]
      _ ≤ ∑ b ∈ E.buyerNeighbors L, ∑ s : S, if E.adj b s then 1 else 0 :=
            Finset.sum_le_sum fun b _ =>
              Finset.sum_le_univ_sum_of_nonneg fun s => by split_ifs <;> norm_num
      _ = ∑ b ∈ E.buyerNeighbors L, (Finset.univ.filter fun s : S => E.adj b s).card :=
            Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
  have hhall : ∀ L : Finset S, L.card ≤ (E.buyerNeighbors L).card := fun L =>
    Nat.le_of_mul_le_mul_left (hdouble L) hd
  have hcard : Fintype.card B = Fintype.card S := by
    have htotal :
        ∑ b : B, (Finset.univ.filter fun s : S => E.adj b s).card =
          ∑ s : S, (Finset.univ.filter fun b : B => E.adj b s).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    simp only [hB_deg, hS_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htotal
    exact Nat.eq_of_mul_eq_mul_right hd htotal
  exact heq.price_eq_one_of_hall_expansion hcard hhall s

/-- **Complete bipartite zero price variation**: on the complete bipartite graph `K_{m, n}`, every
seller posts the exact same equilibrium price `|B| / |S|` (zero price variation). -/
theorem IsPriceEquilibrium.price_eq_card_div_of_complete {E : BipartiteCashWheatEconomy B S}
    {x : B → S → ℝ} {p : S → ℝ} (heq : E.IsPriceEquilibrium x p)
    (hcomp : ∀ b s, E.adj b s) (s : S) :
    p s = (Fintype.card B : ℝ) / (Fintype.card S : ℝ) := by
  have hsame (s₁ s₂ : S) : p s₁ = p s₂ := by
    obtain ⟨b₁, -, hb₁⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun b => x b s₁) (by rw [Finset.sum_const_zero, heq.supply_clear s₁]; exact one_pos)
    obtain ⟨b₂, -, hb₂⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun b => x b s₂) (by rw [Finset.sum_const_zero, heq.supply_clear s₂]; exact one_pos)
    exact le_antisymm
      (heq.min_price_rational b₁ s₁ hb₁ s₂ (hcomp b₁ s₂))
      (heq.min_price_rational b₂ s₂ hb₂ s₁ (hcomp b₂ s₁))
  have hsum : ∑ u : S, p u = (Fintype.card S : ℝ) * p s := by
    rw [Finset.sum_congr rfl fun u _ => hsame u s, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨s⟩)
  rw [eq_div_iff hSpos.ne', mul_comm, ← hsum, heq.sum_price_eq_card_buyers]

/-! ### Hub-and-spoke bipartite family with unbounded price variation ([Kearns2007], §7.5) -/

/-- A connected `(k + 1) × (k + 1)` tree bipartite cash-and-wheat economy: buyers `0, …, k - 1`
connect exclusively to hub seller `0`, while bridge buyer `k` connects to all `k + 1` sellers. -/
@[expose] def hubSpokeEconomy (k : ℕ) : BipartiteCashWheatEconomy (Fin (k + 1)) (Fin (k + 1)) where
  adj b s := s = 0 ∨ b = Fin.last k

/-- Explicit equilibrium allocation for `hubSpokeEconomy k` (`k ≥ 1`). -/
noncomputable def hubSpokeAlloc (k : ℕ) (b s : Fin (k + 1)) : ℝ :=
  if b = Fin.last k then
    if s = 0 then 0 else 1
  else
    if s = 0 then 1 / (k : ℝ) else 0

/-- Explicit equilibrium seller prices for `hubSpokeEconomy k` (`k ≥ 1`): hub seller `0` commands
price `k`, while each spoke seller `s ≠ 0` commands price `1 / k`. -/
noncomputable def hubSpokePrice (k : ℕ) (s : Fin (k + 1)) : ℝ :=
  if s = 0 then (k : ℝ) else 1 / (k : ℝ)

theorem hubSpokeEconomy_isPriceEquilibrium {k : ℕ} (hk : 1 ≤ k) :
    (hubSpokeEconomy k).IsPriceEquilibrium (hubSpokeAlloc k) (hubSpokePrice k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨fun s => ?_, fun b s => ?_, fun b s hpos => ?_, fun b s hpos s' hadj' => ?_,
    fun b => ?_, fun s => ?_⟩
  · unfold hubSpokePrice; split_ifs <;> positivity
  · unfold hubSpokeAlloc; split_ifs <;> positivity
  · unfold hubSpokeAlloc at hpos
    by_cases hb : b = Fin.last k
    · exact Or.inr hb
    · simp only [hb, ↓reduceIte] at hpos
      by_cases hs : s = 0
      · exact Or.inl hs
      · simp [hs] at hpos
  · unfold hubSpokeAlloc at hpos
    by_cases hb : b = Fin.last k
    · simp only [hb, ↓reduceIte] at hpos
      have hs0 : s ≠ 0 := fun h => by simp [h] at hpos
      unfold hubSpokePrice
      simp only [hs0, ↓reduceIte]
      split_ifs
      · exact (div_le_iff₀ hk_pos).mpr (by nlinarith)
      · exact le_rfl
    · simp only [hb, ↓reduceIte] at hpos
      have hs0 : s = 0 := by by_contra h; simp [h] at hpos
      have hs'0 : s' = 0 := hadj'.resolve_right hb
      rw [hs0, hs'0]
  · by_cases hb : b = Fin.last k
    · have hsum_ne : ∑ s ∈ Finset.univ.erase (0 : Fin (k + 1)), (1 / (k : ℝ)) = 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      simp only [hubSpokeAlloc, hubSpokePrice, hb, ↓reduceIte, mul_zero, zero_add]
      calc ∑ s ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (if s = 0 then (k : ℝ) else 1 / (k : ℝ)) * (if s = 0 then (0 : ℝ) else 1)
          = ∑ _s ∈ Finset.univ.erase (0 : Fin (k + 1)), (1 / (k : ℝ)) :=
            Finset.sum_congr rfl fun s hs => by simp [Finset.ne_of_mem_erase hs]
        _ = 1 := hsum_ne
    · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp only [hubSpokeAlloc, hubSpokePrice, hb, ↓reduceIte]
        exact mul_one_div_cancel hk_pos.ne'
      · intro s _ hs; simp [hubSpokeAlloc, hb, hs]
      · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hs : s = 0
    · subst hs
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last k))]
      simp only [hubSpokeAlloc, ↓reduceIte, zero_add]
      calc ∑ b ∈ Finset.univ.erase (Fin.last k),
            (if b = Fin.last k then (0 : ℝ) else 1 / (k : ℝ))
          = ∑ _b ∈ Finset.univ.erase (Fin.last k), (1 / (k : ℝ)) :=
            Finset.sum_congr rfl fun b hb => by simp [Finset.ne_of_mem_erase hb]
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
    · rw [Finset.sum_eq_single (Fin.last k)]
      · simp [hubSpokeAlloc, hs]
      · intro b _ hb; simp [hubSpokeAlloc, hb, hs]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- **Unbounded price variation in connected bipartite networks** ([Kearns2007], §7.5, p. 177):
in every price equilibrium of the connected `(k + 1) × (k + 1)` tree economy `hubSpokeEconomy k`
(`k ≥ 1`), the ratio of the highest to lowest seller price is exactly `k ^ 2`. -/
theorem hubSpoke_price_ratio {k : ℕ} (hk : 1 ≤ k) {x : Fin (k + 1) → Fin (k + 1) → ℝ}
    {p : Fin (k + 1) → ℝ} (heq : (hubSpokeEconomy k).IsPriceEquilibrium x p) :
    p 0 / p ⟨1, by omega⟩ = (k : ℝ) ^ 2 := by
  have hp_eq : p = hubSpokePrice k :=
    price_eq_of_isPriceEquilibrium (E := hubSpokeEconomy k)
      (fun _ => ⟨0, Or.inl rfl⟩) (fun _ => ⟨Fin.last k, Or.inr rfl⟩)
      heq (hubSpokeEconomy_isPriceEquilibrium hk)
  rw [hp_eq]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h10 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [hubSpokePrice, ↓reduceIte, h10]
  field_simp [hk_ne]

end Core

end BipartiteCashWheatEconomy

end Cslib.GameTheory
