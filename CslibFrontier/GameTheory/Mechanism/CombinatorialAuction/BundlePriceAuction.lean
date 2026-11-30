/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.BiddingLanguage
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial auctions: personalized and anonymous bundle-price ascending auctions

Unlike item-price Walrasian equilibria—which need not exist when items are complements
(`not_exists_isWalrasianEquilibrium_noEquilibriumVal` in
`CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian`)—competitive equilibria with
*personalized bundle prices* `p : N → Finset M → ℝ` always exist and are reached up to an
additive `|N| * ε` welfare loss by the ascending bundle-price auction (`iBundle`) of
[BlumrosenNisan2007], §11.7.2, Figure 11.4, pp. 292–294. When all valuations are superadditive
(`IsSuperadditive`), *anonymous* bundle prices `p : Finset M → ℝ` already suffice for exact
competitive equilibrium existence and for an ascending anonymous bundle-price auction
([BlumrosenNisan2007], Exercise 11.7, p. 299).

Building directly on `CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian` and
`CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.BiddingLanguage`, this module formalizes
§11.7.2 (Definitions 11.33 and 11.35, Proposition 11.34, Figure 11.4, and Theorem 11.36,
pp. 292–294) and Exercise 11.7 (p. 299) of [BlumrosenNisan2007]:

1. **Bundle demand and competitive equilibria (`IsBundleDemand`, `IsEpsBundleDemand`,
   `IsCompetitiveEquilibrium`, `IsEpsCompetitiveEquilibrium`; Definitions 11.33 and 11.35,
   pp. 293–294):**
   at personalized bundle prices `p : N → Finset M → ℝ`, a competitive equilibrium pairs `p` with
   an allocation `a` where every bidder receives a bundle maximizing `v i S - p i S` and `a`
   maximizes seller revenue `∑ i, p i (a.bundle i)`. Every competitive equilibrium maximizes social
   welfare (**Proposition 11.34**, `IsCompetitiveEquilibrium.welfare_le`), every `ε`-competitive
   equilibrium achieves welfare within `|N| * ε` of optimal
   (`IsEpsCompetitiveEquilibrium.welfare_le`), every welfare-maximizing allocation is supported by
   `p := v` (`isCompetitiveEquilibrium_self_of_welfare_le`, `exists_isCompetitiveEquilibrium`), and
   every item-price Walrasian equilibrium embeds as an additive anonymous competitive equilibrium
   (`IsWalrasianEquilibrium.isCompetitiveEquilibrium`).
2. **Personalized ascending bundle-price auction (`iBundle`; Figure 11.4 and Theorem 11.36,
   pp. 293–294):**
   starting from zero prices, each round selects a revenue-maximizing allocation leaving zero-price
   bundles unallocated (`a.bundle i ≠ ∅ → 0 < p i (a.bundle i)`) and raises `p i (D i)` by `ε > 0`
   for every losing bidder (`a.bundle i = ∅`) demanding a nonempty bundle `D i`. The invariant
   `IBundleInvariant` maintains nonnegativity, `p i ∅ = 0`, `0 < p i S → IsEpsBundleDemand`, and
   `p i S ≤ max 0 (v i S - v i ∅) + ε` for arbitrary real-valued valuations `v` (without requiring
   monotonicity or `v i ∅ = 0`). Because total prices increase by at least `ε` per round, `iBundle`
   terminates in finite rounds at an `ε`-competitive equilibrium
   (`iBundle_isEpsCompetitiveEquilibrium`) with welfare within `|N| * ε` of optimal
   (`iBundle_welfare_le`).
3. **Anonymous bundle prices and superadditive valuations (Exercise 11.7, p. 299):**
   for valuations satisfying `∀ i, 0 ≤ v i ∅` and `∀ i, IsSuperadditive (v i)`:
   * in any welfare-maximizing allocation `a`, each bidder `i` values their bundle at least as
     highly as every other bidder `j`: `v j (a.bundle i) ≤ v i (a.bundle i)`
     (`val_le_of_isSuperadditive_of_welfare_max`, Exercise 11.7 Hint);
   * the upper envelope `p S = max_j v j S` forms an exact anonymous competitive equilibrium with
     `a` (`exists_anon_isCompetitiveEquilibrium_of_isSuperadditive`);
   * the anonymous ascending bundle-price auction (`anonIBundle`) maintains anonymous prices
     `price : Finset M → ℝ` together with the active high-bidder set `bidders S : Finset N` of
     losing bidders who most recently raised `price S`, allocating only eligible bids
     (`IsEligibleAlloc`). At termination, every bidder receives an `ε`-demand at `price`
     (`anonIBundle_terminates`), and a superadditive bundle-merging induction yields welfare within
     `(|N| + 2 * (|N| - 1)) * ε ≤ 3 * |N| * ε` of optimal
     (`anonIBundle_welfare_le_of_isSuperadditive`), hence exact social efficiency for sufficiently
     small `ε > 0` (`exists_eps_anonIBundle_optimal_of_isSuperadditive`).

## Precision notes on the printed source

1. **Price upper bound in the proof of Theorem 11.36 (p. 294):** the prose states that a bundle
   price "will clearly never exceed its value", whereas an increment of size `ε` from a strictly
   positive utility `0 < v_i(S) - p_i(S) < ε` pushes `p_i(S)` into `(v_i(S), v_i(S) + ε)`. The
   exact invariant bound proved here is `p i S ≤ max 0 (v i S - v i ∅) + ε` (witnessed tight in
   `CslibFrontierTests.GameTheory.BundlePriceAuction`).
2. **Active-bidder eligibility in Exercise 11.7 (p. 299):** with anonymous prices `p(S)` alone,
   maximizing `∑ i, p (T_i)` without tracking which bidder bid on `T_i` can assign a high-priced
   bundle to a low-value bidder who never demanded it (even for additive valuations on one item).
   Tracking the active high-bidder set `bidders S` matches the standard anonymous `iBundle(2)`
   semantics where only bidders who bid on `S` at its current price are eligible to win `S`, while
   preserving a single anonymous price vector observed by all bidders.
3. **Superadditivity quantifier in Exercise 11.7 (p. 299):** as noted in `BiddingLanguage.lean`,
   all Exercise 11.7 results hold under disjoint-bundle superadditivity (`IsSuperadditive`, §11.4.1,
   p. 280) and the weaker normalization condition `∀ i, 0 ≤ v i ∅`.

No polynomial-time or polynomial-round complexity claims are made here: as remarked on p. 294, both
the number of rounds and per-round winner determination can be exponential in the worst case.

## Main definitions

* `Cslib.GameTheory.CombinatorialAuction.IsBundleDemand`,
  `Cslib.GameTheory.CombinatorialAuction.IsEpsBundleDemand`: exact and `ε`-approximate bundle
  demand ([BlumrosenNisan2007], Definitions 11.33 and 11.35, pp. 293–294).
* `Cslib.GameTheory.CombinatorialAuction.IsCompetitiveEquilibrium`,
  `Cslib.GameTheory.CombinatorialAuction.IsEpsCompetitiveEquilibrium`: exact and `ε`-approximate
  competitive bundle-price equilibria (Definitions 11.33 and 11.35, pp. 293–294).
* `Cslib.GameTheory.CombinatorialAuction.BundleAuctionOutput`,
  `Cslib.GameTheory.CombinatorialAuction.IBundleInvariant`,
  `Cslib.GameTheory.CombinatorialAuction.iBundleUpdate`,
  `Cslib.GameTheory.CombinatorialAuction.iBundle`: state invariant, transition, and finite-fuel run
  of the Figure 11.4 personalized ascending bundle-price auction (p. 293).
* `Cslib.GameTheory.CombinatorialAuction.AnonBundleState`,
  `Cslib.GameTheory.CombinatorialAuction.AnonBundleOutput`,
  `Cslib.GameTheory.CombinatorialAuction.IsEligibleAlloc`,
  `Cslib.GameTheory.CombinatorialAuction.AnonBundleState.IsValid`,
  `Cslib.GameTheory.CombinatorialAuction.anonIBundle`: state, eligibility, invariant, and run of
  the anonymous ascending bundle-price auction (Exercise 11.7, p. 299).

## Main results

* `Cslib.GameTheory.CombinatorialAuction.IsCompetitiveEquilibrium.welfare_le`:
  **Proposition 11.34** ([BlumrosenNisan2007], p. 293): every competitive equilibrium maximizes
  social welfare.
* `Cslib.GameTheory.CombinatorialAuction.isCompetitiveEquilibrium_self_of_welfare_le`,
  `Cslib.GameTheory.CombinatorialAuction.exists_isCompetitiveEquilibrium`: Second Welfare Theorem
  and universal existence of personalized competitive equilibria (§11.7.2, p. 293).
* `Cslib.GameTheory.CombinatorialAuction.IsWalrasianEquilibrium.isCompetitiveEquilibrium`: every
  item-price Walrasian equilibrium induces an anonymous additive competitive equilibrium.
* `Cslib.GameTheory.CombinatorialAuction.IsEpsCompetitiveEquilibrium.welfare_le`,
  `Cslib.GameTheory.CombinatorialAuction.iBundle_isEpsCompetitiveEquilibrium`,
  `Cslib.GameTheory.CombinatorialAuction.iBundle_welfare_le`: **Theorem 11.36**
  ([BlumrosenNisan2007], p. 294): `iBundle` terminates at an `ε`-competitive equilibrium with
  welfare within `|N| * ε` of optimal.
* `Cslib.GameTheory.CombinatorialAuction.val_le_of_isSuperadditive_of_welfare_max`,
  `Cslib.GameTheory.CombinatorialAuction.exists_anon_isCompetitiveEquilibrium_of_isSuperadditive`,
  `Cslib.GameTheory.CombinatorialAuction.anonIBundle_terminates`,
  `Cslib.GameTheory.CombinatorialAuction.anonIBundle_welfare_le_of_isSuperadditive`,
  `Cslib.GameTheory.CombinatorialAuction.exists_eps_anonIBundle_optimal_of_isSuperadditive`:
  **Exercise 11.7** ([BlumrosenNisan2007], p. 299): superadditive hint inequality, exact anonymous
  competitive equilibrium existence, and convergence of `anonIBundle` to welfare within
  `(|N| + 2 * (|N| - 1)) * ε` of optimal (and exact social efficiency for small enough `ε > 0`).

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11,
  §11.7.2 (pp. 292–294) and Exercise 11.7 (p. 299).
-/

public section

namespace Cslib.GameTheory.CombinatorialAuction

open Finset

/-! ### Bundle demand and competitive equilibria (§11.7.2, Definitions 11.33 and 11.35) -/

/-- A bundle `S` is a *demand bundle* for valuation `v` under bundle prices `p : Finset M → ℝ` if
it maximizes quasilinear utility `v T - p T` over all bundles `T : Finset M`
([BlumrosenNisan2007], §11.7.2 and Definition 11.33, pp. 292–293). -/
@[expose] def IsBundleDemand {M : Type*} (v p : Finset M → ℝ) (S : Finset M) : Prop :=
  ∀ T : Finset M, v T - p T ≤ v S - p S

/-- A bundle `S` is an *`ε`-demand bundle* for valuation `v` under bundle prices `p : Finset M → ℝ`
if `v S - p S ≥ v T - p T - ε` for every bundle `T : Finset M` ([BlumrosenNisan2007],
Definition 11.35, pp. 293–294). -/
@[expose] def IsEpsBundleDemand {M : Type*} (v p : Finset M → ℝ) (ε : ℝ) (S : Finset M) : Prop :=
  ∀ T : Finset M, v T - p T - ε ≤ v S - p S

/-- Every valuation on a finite item set admits a demand bundle under arbitrary bundle prices `p`.
-/
theorem exists_isBundleDemand {M : Type*} [Finite M] (v p : Finset M → ℝ) :
    ∃ S : Finset M, IsBundleDemand v p S := by
  let _ := Fintype.ofFinite M
  exact Finite.exists_max fun S => v S - p S

/-- Every exact bundle demand is an `ε`-demand for any `0 ≤ ε`. -/
theorem IsBundleDemand.isEpsBundleDemand {M : Type*} {v p : Finset M → ℝ} {S : Finset M}
    (hS : IsBundleDemand v p S) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsBundleDemand v p ε S :=
  fun T => by linarith [hS T]

/-- `0`-bundle demand coincides with exact bundle demand. -/
theorem isEpsBundleDemand_zero_iff {M : Type*} {v p : Finset M → ℝ} {S : Finset M} :
    IsEpsBundleDemand v p 0 S ↔ IsBundleDemand v p S := by
  simp [IsEpsBundleDemand, IsBundleDemand]

/-- A *competitive equilibrium* with personalized bundle prices `p : N → Finset M → ℝ` and
allocation `a : Allocation N M` ([BlumrosenNisan2007], Definition 11.33, p. 293): every bidder
receives a demand bundle under their personalized prices `p i`, and `a` maximizes seller revenue
`∑ i, p i (a.bundle i)` over all feasible allocations. -/
structure IsCompetitiveEquilibrium {N M : Type*} [Fintype N] (v p : N → Finset M → ℝ)
    (a : Allocation N M) : Prop where
  /-- Every bidder `i` receives a demand bundle under `p i`. -/
  demand (i : N) : IsBundleDemand (v i) (p i) (a.bundle i)
  /-- Allocation `a` maximizes seller revenue `∑ i, p i (a.bundle i)`. -/
  revenue_max (b : Allocation N M) : ∑ i, p i (b.bundle i) ≤ ∑ i, p i (a.bundle i)

/-- An *`ε`-competitive equilibrium* with personalized bundle prices `p : N → Finset M → ℝ` and
allocation `a : Allocation N M` ([BlumrosenNisan2007], Definition 11.35, pp. 293–294): every
bidder receives an `ε`-demand bundle under `p i`, and `a` maximizes seller revenue. -/
structure IsEpsCompetitiveEquilibrium {N M : Type*} [Fintype N] (v p : N → Finset M → ℝ)
    (ε : ℝ) (a : Allocation N M) : Prop where
  /-- Every bidder `i` receives an `ε`-demand bundle under `p i`. -/
  demand (i : N) : IsEpsBundleDemand (v i) (p i) ε (a.bundle i)
  /-- Allocation `a` maximizes seller revenue `∑ i, p i (a.bundle i)`. -/
  revenue_max (b : Allocation N M) : ∑ i, p i (b.bundle i) ≤ ∑ i, p i (a.bundle i)

/-- Every competitive equilibrium is an `ε`-competitive equilibrium for any `0 ≤ ε`. -/
theorem IsCompetitiveEquilibrium.isEpsCompetitiveEquilibrium {N M : Type*} [Fintype N]
    {v p : N → Finset M → ℝ} {a : Allocation N M}
    (heq : IsCompetitiveEquilibrium v p a) {ε : ℝ} (hε : 0 ≤ ε) :
    IsEpsCompetitiveEquilibrium v p ε a where
  demand i := (heq.demand i).isEpsBundleDemand hε
  revenue_max := heq.revenue_max

/-- **Proposition 11.34** ([BlumrosenNisan2007], §11.7.2, p. 293): in any competitive equilibrium
`(p, a)`, the allocation `a` maximizes social welfare over all allocations `b`. -/
theorem IsCompetitiveEquilibrium.welfare_le {N M : Type*} [Fintype N]
    {v p : N → Finset M → ℝ} {a : Allocation N M}
    (heq : IsCompetitiveEquilibrium v p a) (b : Allocation N M) :
    welfare v b ≤ welfare v a := by
  have hdem : ∑ i : N, (v i (b.bundle i) - p i (b.bundle i)) ≤
      ∑ i : N, (v i (a.bundle i) - p i (a.bundle i)) :=
    Finset.sum_le_sum fun i _ => heq.demand i (b.bundle i)
  simp only [Finset.sum_sub_distrib] at hdem
  have hrev := heq.revenue_max b
  unfold welfare
  linarith

/-- **Approximate First Welfare Theorem for `ε`-competitive equilibria** ([BlumrosenNisan2007],
Theorem 11.36, p. 294): in any `ε`-competitive equilibrium `(p, a)`, the allocation `a` achieves
social welfare within `|N| * ε` of every allocation `b`. -/
theorem IsEpsCompetitiveEquilibrium.welfare_le {N M : Type*} [Fintype N]
    {v p : N → Finset M → ℝ} {ε : ℝ} {a : Allocation N M}
    (heq : IsEpsCompetitiveEquilibrium v p ε a) (b : Allocation N M) :
    welfare v b - (Fintype.card N : ℝ) * ε ≤ welfare v a := by
  have hdem : ∑ i : N, (v i (b.bundle i) - p i (b.bundle i) - ε) ≤
      ∑ i : N, (v i (a.bundle i) - p i (a.bundle i)) :=
    Finset.sum_le_sum fun i _ => heq.demand i (b.bundle i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdem
  have hrev := heq.revenue_max b
  unfold welfare
  linarith

/-- **Second Welfare Theorem for personalized bundle prices** ([BlumrosenNisan2007], §11.7.2,
p. 293): any welfare-maximizing allocation `a` together with personalized prices `p i S = v i S`
forms a competitive equilibrium. -/
theorem isCompetitiveEquilibrium_self_of_welfare_le {N M : Type*} [Fintype N]
    {v : N → Finset M → ℝ} {a : Allocation N M}
    (hopt : ∀ b : Allocation N M, welfare v b ≤ welfare v a) :
    IsCompetitiveEquilibrium v v a where
  demand i T := by simp
  revenue_max b := hopt b

private def emptyAlloc (N M : Type*) : Allocation N M where
  bundle _ := ∅
  disjoint _ _ _ := disjoint_empty_left _

private theorem finite_allocation (N M : Type*) [Finite N] [Finite M] :
    Finite (Allocation N M) := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite M
  exact Finite.of_injective Allocation.bundle fun _ _ h => Allocation.ext h

/-- **Universal existence of personalized competitive equilibria** ([BlumrosenNisan2007], §11.7.2,
p. 293): for any finite bidder and item sets and arbitrary real valuations `v`, there exist
personalized bundle prices `p` and an allocation `a` forming a competitive equilibrium. -/
theorem exists_isCompetitiveEquilibrium {N M : Type*} [Fintype N] [Finite M]
    (v : N → Finset M → ℝ) :
    ∃ (p : N → Finset M → ℝ) (a : Allocation N M), IsCompetitiveEquilibrium v p a := by
  have : Finite (Allocation N M) := finite_allocation N M
  have : Nonempty (Allocation N M) := ⟨emptyAlloc N M⟩
  obtain ⟨a, ha⟩ := Finite.exists_max (welfare v)
  exact ⟨v, a, isCompetitiveEquilibrium_self_of_welfare_le ha⟩

/-- Every item-price Walrasian equilibrium `(p, a)` induces an anonymous additive competitive
bundle-price equilibrium with bundle prices `S ↦ ∑ j ∈ S, p j`. -/
theorem IsWalrasianEquilibrium.isCompetitiveEquilibrium {N M : Type*} [Fintype N] [Finite M]
    {v : N → Finset M → ℝ} {p : M → ℝ} {a : Allocation N M}
    (heq : IsWalrasianEquilibrium v p a) :
    IsCompetitiveEquilibrium v (fun _ S => ∑ j ∈ S, p j) a where
  demand i := heq.demand i
  revenue_max b := by
    classical
    have := Fintype.ofFinite M
    have hdisj_b : Set.PairwiseDisjoint (univ : Finset N) b.bundle :=
      fun i₁ _ i₂ _ hne => b.disjoint hne
    have hdisj_a : Set.PairwiseDisjoint (univ : Finset N) a.bundle :=
      fun i₁ _ i₂ _ hne => a.disjoint hne
    have hb : ∑ i : N, ∑ j ∈ b.bundle i, p j ≤ ∑ j : M, p j := by
      rw [← sum_biUnion hdisj_b]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => heq.price_nonneg j
    have ha : ∑ i : N, ∑ j ∈ a.bundle i, p j = ∑ j : M, p j := by
      rw [← sum_biUnion hdisj_a]
      refine sum_subset (subset_univ _) fun j _ hj => ?_
      exact heq.unallocated_price_zero j fun i hi => hj (mem_biUnion.2 ⟨i, mem_univ i, hi⟩)
    linarith

/-! ### Personalized ascending bundle-price auction (`iBundle`, Figure 11.4 and Theorem 11.36) -/

/-- Output `(price, alloc)` of the Figure 11.4 personalized ascending bundle-price auction
([BlumrosenNisan2007], p. 293). -/
structure BundleAuctionOutput (N M : Type*) where
  /-- Final personalized bundle prices `p_i(S)`. -/
  price : N → Finset M → ℝ
  /-- Final allocation `(T_1, …, T_n)`. -/
  alloc : Allocation N M

/-- Invariant maintained across every stage of the Figure 11.4 personalized ascending bundle-price
auction ([BlumrosenNisan2007], proof of Theorem 11.36, pp. 293–294):
* prices are nonnegative and vanish on `∅`;
* every bundle with strictly positive price `0 < p i S` is an `ε`-demand of bidder `i`;
* every bundle price is bounded above by `max 0 (v i S - v i ∅) + ε`. -/
structure IBundleInvariant {N M : Type*} (v : N → Finset M → ℝ) (ε : ℝ)
    (p : N → Finset M → ℝ) : Prop where
  /-- Every bundle price is nonnegative. -/
  price_nonneg (i : N) (S : Finset M) : 0 ≤ p i S
  /-- The empty bundle always has price `0`. -/
  price_empty (i : N) : p i ∅ = 0
  /-- Every bundle with positive price is an `ε`-demand for its bidder. -/
  epsDemand_of_pos (i : N) (S : Finset M) : 0 < p i S → IsEpsBundleDemand (v i) (p i) ε S
  /-- Every bundle price is bounded above by `max 0 (v i S - v i ∅) + ε`. -/
  price_le (i : N) (S : Finset M) : p i S ≤ max 0 (v i S - v i ∅) + ε

/-- The all-zero initial personalized price profile satisfies `IBundleInvariant` for any `0 ≤ ε`. -/
theorem iBundleInvariant_zero {N M : Type*} (v : N → Finset M → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IBundleInvariant v ε (fun _ _ => 0) where
  price_nonneg _ _ := le_rfl
  price_empty _ := rfl
  epsDemand_of_pos _ _ h := absurd h (lt_irrefl 0)
  price_le i S := by
    have h0 : (0 : ℝ) ≤ max 0 (v i S - v i ∅) := le_max_left _ _
    linarith

/-- One round's price update in Figure 11.4 ([BlumrosenNisan2007], p. 293): for every losing bidder
`i` (`a.bundle i = ∅`) whose demanded bundle `D i` is nonempty, raise `p i (D i)` by `ε`. -/
@[expose] def iBundleUpdate {N M : Type*} [DecidableEq M] (p : N → Finset M → ℝ) (ε : ℝ)
    (a : Allocation N M) (D : N → Finset M) : N → Finset M → ℝ :=
  fun i S => if a.bundle i = ∅ ∧ D i ≠ ∅ ∧ S = D i then p i S + ε else p i S

/-- Step invariant and progress lemma for Figure 11.4 ([BlumrosenNisan2007], proof of
Theorem 11.36, p. 294): raising `p i (D i)` by `ε > 0` for all losing bidders with nonempty demand
`D i` preserves `IBundleInvariant` and increases total prices by at least `ε` whenever at least one
losing bidder demands a nonempty bundle. -/
theorem IBundleInvariant.update {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : N → Finset M → ℝ} {ε : ℝ} (hε : 0 < ε) {p : N → Finset M → ℝ}
    (hp : IBundleInvariant v ε p) {a : Allocation N M} {D : N → Finset M}
    (hD : ∀ i, a.bundle i = ∅ → IsBundleDemand (v i) (p i) (D i))
    (hact : ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅) :
    IBundleInvariant v ε (iBundleUpdate p ε a D) ∧
      (∑ i : N, ∑ S : Finset M, p i S) + ε ≤
        ∑ i : N, ∑ S : Finset M, iBundleUpdate p ε a D i S := by
  set p' := iBundleUpdate p ε a D
  have hp_le : ∀ i S, p i S ≤ p' i S := fun i S => by
    dsimp only [p', iBundleUpdate]
    split_ifs <;> linarith
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- `price_nonneg`
    intro i S
    exact (hp.price_nonneg i S).trans (hp_le i S)
  · -- `price_empty`
    intro i
    dsimp only [p', iBundleUpdate]
    have hnot : ¬ (a.bundle i = ∅ ∧ D i ≠ ∅ ∧ (∅ : Finset M) = D i) := by
      rintro ⟨_, hne, heq⟩
      exact hne heq.symm
    simp only [hnot, ↓reduceIte, hp.price_empty i]
  · -- `epsDemand_of_pos`
    intro i S hpos T
    by_cases hhit : a.bundle i = ∅ ∧ D i ≠ ∅ ∧ S = D i
    · have hp'S : p' i S = p i S + ε := by
        dsimp only [p', iBundleUpdate]; split_ifs; rfl
      obtain ⟨hlose, _, hSD⟩ := hhit
      have hdemS : IsBundleDemand (v i) (p i) S := hSD ▸ hD i hlose
      have hT := hdemS T
      have hleT := hp_le i T
      linarith
    · have hp'S : p' i S = p i S := by
        dsimp only [p', iBundleUpdate]; split_ifs; rfl
      rw [hp'S] at hpos ⊢
      have hT := hp.epsDemand_of_pos i S hpos T
      have hleT := hp_le i T
      linarith
  · -- `price_le`
    intro i S
    by_cases hhit : a.bundle i = ∅ ∧ D i ≠ ∅ ∧ S = D i
    · have hp'S : p' i S = p i S + ε := by
        dsimp only [p', iBundleUpdate]; split_ifs; rfl
      obtain ⟨hlose, _, hSD⟩ := hhit
      have hdemS : IsBundleDemand (v i) (p i) S := hSD ▸ hD i hlose
      have h0 := hdemS ∅
      rw [hp.price_empty i, sub_zero] at h0
      have hmax : v i S - v i ∅ ≤ max 0 (v i S - v i ∅) := le_max_right _ _
      linarith
    · have hp'S : p' i S = p i S := by
        dsimp only [p', iBundleUpdate]; split_ifs; rfl
      rw [hp'S]
      exact hp.price_le i S
  · -- Strict total-price progress
    obtain ⟨i₀, hi₀_lose, hi₀_ne⟩ := hact
    have hhit : a.bundle i₀ = ∅ ∧ D i₀ ≠ ∅ ∧ D i₀ = D i₀ := ⟨hi₀_lose, hi₀_ne, rfl⟩
    have hi₀_inc : p' i₀ (D i₀) = p i₀ (D i₀) + ε := by
      dsimp only [p', iBundleUpdate]; split_ifs; rfl
    have hinner_i₀ : (∑ S : Finset M, p i₀ S) + ε ≤ ∑ S : Finset M, p' i₀ S := by
      classical
      rw [← add_sum_erase univ (p i₀) (mem_univ (D i₀)),
        ← add_sum_erase univ (p' i₀) (mem_univ (D i₀))]
      have hrest : ∑ S ∈ univ.erase (D i₀), p i₀ S ≤ ∑ S ∈ univ.erase (D i₀), p' i₀ S :=
        sum_le_sum fun S _ => hp_le i₀ S
      linarith
    have houter : ∀ i : N, ∑ S : Finset M, p i S ≤ ∑ S : Finset M, p' i S :=
      fun i => sum_le_sum fun S _ => hp_le i S
    classical
    rw [← add_sum_erase univ (fun i => ∑ S : Finset M, p i S) (mem_univ i₀),
      ← add_sum_erase univ (fun i => ∑ S : Finset M, p' i S) (mem_univ i₀)]
    have hrest := sum_le_sum fun i (_ : i ∈ univ.erase i₀) => houter i
    linarith

/-- Zeroing out bundles with nonpositive price in an allocation yields a feasible allocation with
the same revenue when prices are nonnegative and vanish on `∅`. -/
private noncomputable def stripZeroPrice {N M : Type*} (p : N → Finset M → ℝ) (a : Allocation N M) :
    Allocation N M := by
  classical
  exact
    { bundle := fun i => if 0 < p i (a.bundle i) then a.bundle i else ∅
      disjoint := fun i₁ i₂ hne => by
        dsimp only [Function.onFun]
        split_ifs
        · exact a.disjoint hne
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _ }

/-- Existence of a revenue-maximizing allocation that leaves zero-price bundles unallocated
([BlumrosenNisan2007], Figure 11.4, p. 293). -/
private theorem exists_revMax_pos_alloc {N M : Type*} [Fintype N] [Finite M]
    {p : N → Finset M → ℝ} (hp0 : ∀ i S, 0 ≤ p i S) (hpe : ∀ i, p i ∅ = 0) :
    ∃ a : Allocation N M,
      (∀ b : Allocation N M, ∑ i, p i (b.bundle i) ≤ ∑ i, p i (a.bundle i)) ∧
      (∀ i, a.bundle i ≠ ∅ → 0 < p i (a.bundle i)) := by
  classical
  have : Finite (Allocation N M) := finite_allocation N M
  have : Nonempty (Allocation N M) := ⟨emptyAlloc N M⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a : Allocation N M => ∑ i, p i (a.bundle i)
  refine ⟨stripZeroPrice p a₀, fun b => (ha₀ b).trans_eq ?_, fun i hi => ?_⟩
  · refine sum_congr rfl fun i _ => ?_
    dsimp only [stripZeroPrice]
    split_ifs with hpos
    · rfl
    · have hzero : p i (a₀.bundle i) = 0 := le_antisymm (not_lt.1 hpos) (hp0 i _)
      rw [hzero, hpe i]
  · dsimp only [stripZeroPrice] at hi ⊢
    split_ifs at hi ⊢ with hpos
    · exact hpos
    · exact absurd rfl hi

open Classical in
private noncomputable def iBundleChooseAlloc {N M : Type*} [Fintype N]
    (p : N → Finset M → ℝ) : Allocation N M :=
  if h : ∃ a : Allocation N M,
      (∀ b : Allocation N M, ∑ i, p i (b.bundle i) ≤ ∑ i, p i (a.bundle i)) ∧
      (∀ i, a.bundle i ≠ ∅ → 0 < p i (a.bundle i)) then
    h.choose
  else
    emptyAlloc N M

open Classical in
private noncomputable def iBundleChooseDemand {N M : Type*} [Finite M]
    (v p : N → Finset M → ℝ) (i : N) : Finset M :=
  if IsBundleDemand (v i) (p i) ∅ then ∅ else (exists_isBundleDemand (v i) (p i)).choose

open Classical in
private noncomputable def iBundleLoop {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (v : N → Finset M → ℝ) (ε : ℝ) : ℕ → (N → Finset M → ℝ) → BundleAuctionOutput N M
  | 0, p => ⟨p, iBundleChooseAlloc p⟩
  | fuel + 1, p =>
    let a := iBundleChooseAlloc p
    let D := iBundleChooseDemand v p
    if ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅ then
      iBundleLoop v ε fuel (iBundleUpdate p ε a D)
    else
      ⟨p, a⟩

private noncomputable def iBundleBoundSum {N M : Type*} [Fintype N] [Fintype M]
    (v : N → Finset M → ℝ) (ε : ℝ) : ℝ :=
  ∑ i : N, ∑ S : Finset M, (max 0 (v i S - v i ∅) + ε)

private noncomputable def iBundleFuel {N M : Type*} [Fintype N] [Fintype M]
    (v : N → Finset M → ℝ) (ε : ℝ) : ℕ :=
  Nat.floor (iBundleBoundSum v ε / ε) + 1

/-- Complete finite-fuel execution of the Figure 11.4 personalized ascending bundle-price auction
starting from all-zero prices ([BlumrosenNisan2007], Figure 11.4, p. 293). -/
noncomputable def iBundle {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (v : N → Finset M → ℝ) (ε : ℝ) : BundleAuctionOutput N M :=
  iBundleLoop v ε (iBundleFuel v ε) (fun _ _ => 0)

open Classical in
private theorem iBundleLoop_terminates {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : N → Finset M → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ (fuel : ℕ) (p : N → Finset M → ℝ),
      IBundleInvariant v ε p →
      iBundleBoundSum v ε - (∑ i : N, ∑ S : Finset M, p i S) < (fuel : ℝ) * ε →
      IsEpsCompetitiveEquilibrium v (iBundleLoop v ε fuel p).price ε
        (iBundleLoop v ε fuel p).alloc ∧
      IBundleInvariant v ε (iBundleLoop v ε fuel p).price := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp hlt
    exfalso
    have hsum_le : ∑ i : N, ∑ S : Finset M, p i S ≤ iBundleBoundSum v ε :=
      sum_le_sum fun i _ => sum_le_sum fun S _ => hp.price_le i S
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ fuel ih =>
    intro p hp hlt
    have hex_alloc := exists_revMax_pos_alloc hp.price_nonneg hp.price_empty
    set a := iBundleChooseAlloc p
    have ha_spec :
        (∀ b : Allocation N M, ∑ i, p i (b.bundle i) ≤ ∑ i, p i (a.bundle i)) ∧
        (∀ i, a.bundle i ≠ ∅ → 0 < p i (a.bundle i)) := by
      simpa only [a, iBundleChooseAlloc, hex_alloc, ↓reduceDIte] using hex_alloc.choose_spec
    set D := iBundleChooseDemand v p
    have hD_dem : ∀ i, IsBundleDemand (v i) (p i) (D i) := fun i => by
      dsimp only [D, iBundleChooseDemand]
      split_ifs with h0
      · exact h0
      · exact (exists_isBundleDemand (v i) (p i)).choose_spec
    by_cases hact : ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅
    · have hstep : iBundleLoop v ε (fuel + 1) p =
          iBundleLoop v ε fuel (iBundleUpdate p ε a D) := by
        simp only [iBundleLoop, a, D, hact, ↓reduceIte]
      rw [hstep]
      obtain ⟨hp', hinc⟩ := hp.update hε (fun i _ => hD_dem i) hact
      refine ih _ hp' ?_
      push_cast at hlt
      linarith
    · have hstep : iBundleLoop v ε (fuel + 1) p = ⟨p, a⟩ := by
        simp only [iBundleLoop, a, D, hact, ↓reduceIte]
      rw [hstep]
      refine ⟨⟨fun i => ?_, ha_spec.1⟩, hp⟩
      by_cases hAi : a.bundle i = ∅
      · have hDi : D i = ∅ := by
          by_contra hne
          exact hact ⟨i, hAi, hne⟩
        rw [hAi, ← hDi]
        exact (hD_dem i).isEpsBundleDemand hε.le
      · exact hp.epsDemand_of_pos i (a.bundle i) (ha_spec.2 i hAi)

/-- **Theorem 11.36 (`ε`-competitive equilibrium)** ([BlumrosenNisan2007], §11.7.2, p. 294):
for any valuation profile `v : N → Finset M → ℝ` and bid increment `0 < ε`, the Figure 11.4
personalized ascending bundle-price auction `iBundle v ε` terminates at an `ε`-competitive
equilibrium satisfying `IBundleInvariant`. -/
theorem iBundle_isEpsCompetitiveEquilibrium {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (v : N → Finset M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsEpsCompetitiveEquilibrium v (iBundle v ε).price ε (iBundle v ε).alloc ∧
      IBundleInvariant v ε (iBundle v ε).price := by
  refine iBundleLoop_terminates hε (iBundleFuel v ε) (fun _ _ => 0)
    (iBundleInvariant_zero v hε.le) ?_
  have hzero : (∑ _i : N, ∑ _S : Finset M, (0 : ℝ)) = 0 := by simp
  rw [hzero, sub_zero]
  unfold iBundleFuel
  have hlt_div : iBundleBoundSum v ε / ε < (Nat.floor (iBundleBoundSum v ε / ε) + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  exact (div_lt_iff₀ hε).1 hlt_div

/-- **Theorem 11.36 (welfare guarantee)** ([BlumrosenNisan2007], §11.7.2, p. 294):
for any valuation profile `v` and `0 < ε`, the allocation produced by `iBundle v ε` achieves social
welfare within `|N| * ε` of every allocation `b`. -/
theorem iBundle_welfare_le {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    (v : N → Finset M → ℝ) {ε : ℝ} (hε : 0 < ε) (b : Allocation N M) :
    welfare v b - (Fintype.card N : ℝ) * ε ≤ welfare v (iBundle v ε).alloc :=
  (iBundle_isEpsCompetitiveEquilibrium v hε).1.welfare_le b

/-- If every bidder already demands `∅` at all-zero prices (`∀ i S, v i S ≤ v i ∅`), `iBundle v ε`
terminates immediately at zero prices and the empty allocation. -/
theorem iBundle_eq_empty_of_demand_empty {N M : Type*} [Fintype N] [Fintype M] [DecidableEq M]
    {v : N → Finset M → ℝ} (h0 : ∀ i, IsBundleDemand (v i) (fun _ => 0) ∅) (ε : ℝ) :
    (iBundle v ε).price = (fun _ _ => 0) ∧ ∀ i : N, (iBundle v ε).alloc.bundle i = ∅ := by
  classical
  have hfuel : iBundleFuel v ε = Nat.floor (iBundleBoundSum v ε / ε) + 1 := rfl
  have hD : ∀ i, iBundleChooseDemand v (fun _ _ => 0) i = ∅ := fun i => by
    simp [iBundleChooseDemand, h0 i]
  have hno : ¬ ∃ i : N, (iBundleChooseAlloc (N := N) (M := M) (fun _ _ => 0)).bundle i = ∅ ∧
      iBundleChooseDemand v (fun _ _ => 0) i ≠ ∅ := by
    rintro ⟨i, -, hne⟩
    exact hne (hD i)
  have halloc : ∀ i : N, (iBundleChooseAlloc (N := N) (M := M) (fun _ _ => 0)).bundle i = ∅ := by
    intro i
    have hex := exists_revMax_pos_alloc (N := N) (M := M) (p := fun _ _ => 0)
      (fun _ _ => le_rfl) (fun _ => rfl)
    have hspec := hex.choose_spec.2
    simp only [iBundleChooseAlloc, hex, ↓reduceDIte]
    by_contra hne
    exact lt_irrefl (0 : ℝ) (hspec i hne)
  have hloop : iBundle v ε = ⟨fun _ _ => 0, iBundleChooseAlloc (fun _ _ => 0)⟩ := by
    unfold iBundle
    rw [hfuel]
    simp only [iBundleLoop, hno, ↓reduceIte]
  rw [hloop]
  exact ⟨rfl, halloc⟩

/-! ### Anonymous bundle prices and superadditive valuations (Exercise 11.7, p. 299) -/

/-- **Exercise 11.7 Hint** ([BlumrosenNisan2007], p. 299): if every valuation is superadditive
(`IsSuperadditive`) and satisfies `0 ≤ v k ∅`, and allocation `a` maximizes social welfare, then
every bidder `i` values their allocated bundle `a.bundle i` at least as highly as every other
bidder `j`. -/
theorem val_le_of_isSuperadditive_of_welfare_max {N M : Type*} [Fintype N] [DecidableEq M]
    {v : N → Finset M → ℝ} (hv0 : ∀ k, 0 ≤ v k ∅) (hsup : ∀ k, IsSuperadditive (v k))
    {a : Allocation N M} (hopt : ∀ b : Allocation N M, welfare v b ≤ welfare v a)
    (i j : N) :
    v j (a.bundle i) ≤ v i (a.bundle i) := by
  classical
  by_cases hij : j = i
  · subst hij; exact le_rfl
  · let b : Allocation N M :=
      { bundle := fun k =>
          if k = i then ∅ else if k = j then a.bundle j ∪ a.bundle i else a.bundle k
        disjoint := fun k₁ k₂ hne => by
          dsimp only [Function.onFun]
          by_cases h1i : k₁ = i
          · simp [h1i]
          · by_cases h2i : k₂ = i
            · simp [h2i]
            · by_cases h1j : k₁ = j
              · subst h1j
                have h2j : k₂ ≠ k₁ := hne.symm
                simp only [h1i, h2i, h2j, ↓reduceIte]
                exact Finset.disjoint_union_left.2 ⟨a.disjoint hne, a.disjoint (Ne.symm h2i)⟩
              · by_cases h2j : k₂ = j
                · subst h2j
                  simp only [h1i, h2i, h1j, ↓reduceIte]
                  exact Finset.disjoint_union_right.2 ⟨a.disjoint hne, a.disjoint h1i⟩
                · simp only [h1i, h2i, h1j, h2j, ↓reduceIte]
                  exact a.disjoint hne }
    have hwb := hopt b
    unfold welfare at hwb
    have hsplit_a : ∑ k : N, v k (a.bundle k) =
        v i (a.bundle i) + v j (a.bundle j) +
          ∑ k ∈ (univ.erase i).erase j, v k (a.bundle k) := by
      rw [← add_sum_erase univ (fun k => v k (a.bundle k)) (mem_univ i),
        ← add_sum_erase (univ.erase i) (fun k => v k (a.bundle k)) (mem_erase.2 ⟨hij, mem_univ j⟩)]
      ring
    have hsplit_b : ∑ k : N, v k (b.bundle k) =
        v i ∅ + v j (a.bundle j ∪ a.bundle i) +
          ∑ k ∈ (univ.erase i).erase j, v k (a.bundle k) := by
      rw [← add_sum_erase univ (fun k => v k (b.bundle k)) (mem_univ i),
        ← add_sum_erase (univ.erase i) (fun k => v k (b.bundle k)) (mem_erase.2 ⟨hij, mem_univ j⟩)]
      have hbi : b.bundle i = ∅ := by simp [b]
      have hbj : b.bundle j = a.bundle j ∪ a.bundle i := by simp [b, hij]
      have hrest : ∑ k ∈ (univ.erase i).erase j, v k (b.bundle k) =
          ∑ k ∈ (univ.erase i).erase j, v k (a.bundle k) := by
        refine sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := (mem_erase.1 hk).1
        have hki : k ≠ i := (mem_erase.1 (mem_erase.1 hk).2).1
        simp [b, hki, hkj]
      rw [hbi, hbj, hrest]
      ring
    rw [hsplit_a, hsplit_b] at hwb
    have hsup_j := hsup j (a.disjoint hij)
    linarith [hv0 i]

private theorem sum_le_of_isSuperadditive_nonneg_empty {M ι : Type*} [DecidableEq M]
    {v : Finset M → ℝ} (hv0 : 0 ≤ v ∅) (hsup : IsSuperadditive v)
    (W : Finset ι) {f : ι → Finset M} (hdisj : (W : Set ι).PairwiseDisjoint f) :
    ∑ i ∈ W, v (f i) ≤ v (W.biUnion f) := by
  classical
  induction W using Finset.induction with
  | empty => simpa using hv0
  | insert i W hiW ih =>
    have hW_disj : (W : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.2 (subset_insert i W))
    have hi_disj : Disjoint (f i) (W.biUnion f) := by
      rw [Finset.disjoint_left]
      intro x hxi hxW
      obtain ⟨j, hjW, hxj⟩ := mem_biUnion.1 hxW
      exact Finset.disjoint_left.1
        (hdisj (mem_insert_self i W) (mem_insert_of_mem hjW) (fun h => hiW (h ▸ hjW))) hxi hxj
    rw [sum_insert hiW, biUnion_insert]
    exact (add_le_add le_rfl (ih hW_disj)).trans (hsup hi_disj)

/-- **Exact anonymous competitive equilibrium for superadditive valuations** ([BlumrosenNisan2007],
Exercise 11.7, p. 299): if every valuation is superadditive and satisfies `0 ≤ v k ∅`, then any
welfare-maximizing allocation `a` is supported by anonymous bundle prices `p : Finset M → ℝ`
(namely the pointwise upper envelope `p S = max_j v j S` when `N` is nonempty). -/
theorem exists_anon_isCompetitiveEquilibrium_of_isSuperadditive {N M : Type*} [Fintype N]
    [DecidableEq M] {v : N → Finset M → ℝ} (hv0 : ∀ k, 0 ≤ v k ∅)
    (hsup : ∀ k, IsSuperadditive (v k)) {a : Allocation N M}
    (hopt : ∀ b : Allocation N M, welfare v b ≤ welfare v a) :
    ∃ p : Finset M → ℝ, IsCompetitiveEquilibrium v (fun _ => p) a := by
  classical
  by_cases hN : (univ : Finset N).Nonempty
  · let p : Finset M → ℝ := fun S => univ.sup' hN fun j => v j S
    refine ⟨p, fun i T => ?_, fun b => ?_⟩
    · have hle_T : v i T ≤ p T := le_sup' (fun j => v j T) (mem_univ i)
      have hge_a : p (a.bundle i) ≤ v i (a.bundle i) :=
        sup'_le hN _ fun j _ => val_le_of_isSuperadditive_of_welfare_max hv0 hsup hopt i j
      linarith
    · -- For each `i`, pick a bidder `winner i` attaining `p (b.bundle i)`.
      have hex_max : ∀ i : N, ∃ k : N, p (b.bundle i) = v k (b.bundle i) := fun i => by
        obtain ⟨k, -, hk⟩ := exists_mem_eq_sup' hN (fun j => v j (b.bundle i))
        exact ⟨k, hk⟩
      let winner : N → N := fun i => (hex_max i).choose
      have hwinner : ∀ i : N, p (b.bundle i) = v (winner i) (b.bundle i) :=
        fun i => (hex_max i).choose_spec
      let z : Allocation N M :=
        { bundle := fun k => (univ.filter fun i => winner i = k).biUnion b.bundle
          disjoint := fun k₁ k₂ hne => by
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨i₁, hi₁, hxi₁⟩ := mem_biUnion.1 hx₁
            obtain ⟨i₂, hi₂, hxi₂⟩ := mem_biUnion.1 hx₂
            have hi_ne : i₁ ≠ i₂ := by
              intro heq
              subst heq
              exact hne ((mem_filter.1 hi₁).2.symm.trans (mem_filter.1 hi₂).2)
            exact Finset.disjoint_left.1 (b.disjoint hi_ne) hxi₁ hxi₂ }
      have hsum_b : ∑ i : N, p (b.bundle i) ≤ welfare v z := by
        calc ∑ i : N, p (b.bundle i)
            = ∑ i : N, v (winner i) (b.bundle i) := sum_congr rfl fun i _ => hwinner i
          _ = ∑ k : N, ∑ i ∈ univ.filter (fun i => winner i = k), v k (b.bundle i) := by
                rw [← sum_fiberwise_of_maps_to (s := (univ : Finset N)) (t := (univ : Finset N))
                  (g := winner) (fun _ _ => mem_univ _)]
                refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
                rw [(mem_filter.1 hi).2]
          _ ≤ ∑ k : N, v k (z.bundle k) :=
                sum_le_sum fun k _ => sum_le_of_isSuperadditive_nonneg_empty (hv0 k) (hsup k) _
                  fun i₁ _ i₂ _ hne => b.disjoint hne
          _ = welfare v z := rfl
      have hsum_a : welfare v a ≤ ∑ i : N, p (a.bundle i) :=
        sum_le_sum fun i _ => le_sup' (fun j => v j (a.bundle i)) (mem_univ i)
      exact (hsum_b.trans (hopt z)).trans hsum_a
  · rw [not_nonempty_iff_eq_empty] at hN
    refine ⟨fun _ => 0, fun i => absurd (mem_univ i) (by simp [hN]), fun b => by simp [hN]⟩

/-! #### Anonymous bundle-price ascending auction (`anonIBundle`, Exercise 11.7) -/

/-- State of the anonymous ascending bundle-price auction ([BlumrosenNisan2007], Exercise 11.7,
p. 299): a single anonymous price vector `price : Finset M → ℝ` observed by all bidders, paired
with the set `bidders S` of active high bidders who raised `price S` at its latest increment. -/
structure AnonBundleState (N M : Type*) where
  /-- Current anonymous bundle prices `p(S)`. -/
  price : Finset M → ℝ
  /-- Active high bidders who demanded `S` when `price S` was raised to its current level. -/
  bidders : Finset M → Finset N

/-- Terminal output of the anonymous ascending bundle-price auction (`anonIBundle`). -/
structure AnonBundleOutput (N M : Type*) where
  /-- Final anonymous bundle prices `p(S)`. -/
  price : Finset M → ℝ
  /-- Final active high-bidder sets. -/
  bidders : Finset M → Finset N
  /-- Final allocation `(T_1, …, T_n)`. -/
  alloc : Allocation N M

/-- An allocation `a` is *eligible* under active high-bidder sets `bidders` if every bidder
receiving a nonempty bundle belongs to `bidders (a.bundle i)` (zero-price bundles have empty
`bidders` and are not allocated). -/
@[expose] def IsEligibleAlloc {N M : Type*} (bidders : Finset M → Finset N)
    (a : Allocation N M) : Prop :=
  ∀ i : N, a.bundle i ≠ ∅ → i ∈ bidders (a.bundle i)

/-- Invariant maintained across every stage of `anonIBundle` ([BlumrosenNisan2007], Exercise 11.7,
p. 299). -/
structure AnonBundleState.IsValid {N M : Type*} [Fintype N] (v : N → Finset M → ℝ) (ε : ℝ)
    (st : AnonBundleState N M) : Prop where
  /-- Anonymous prices are nonnegative. -/
  price_nonneg (S : Finset M) : 0 ≤ st.price S
  /-- The empty bundle always has price `0`. -/
  price_empty : st.price ∅ = 0
  /-- Positive price characterizes bundles with at least one active high bidder. -/
  pos_iff_nonempty (S : Finset M) : 0 < st.price S ↔ (st.bidders S).Nonempty
  /-- Every active high bidder for `S` has `S` as an `ε`-demand at current anonymous prices. -/
  epsDemand_of_mem (S : Finset M) (i : N) :
    i ∈ st.bidders S → IsEpsBundleDemand (v i) st.price ε S
  /-- Anonymous prices are bounded above by `(∑ i, max 0 (v i S - v i ∅)) + ε`. -/
  price_le (S : Finset M) : st.price S ≤ (∑ i : N, max 0 (v i S - v i ∅)) + ε

private def anonIBundleInit (N M : Type*) : AnonBundleState N M where
  price _ := 0
  bidders _ := ∅

private theorem isValid_anonIBundleInit {N M : Type*} [Fintype N] (v : N → Finset M → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (anonIBundleInit N M).IsValid v ε where
  price_nonneg _ := le_rfl
  price_empty := rfl
  pos_iff_nonempty _ := by simp [anonIBundleInit]
  epsDemand_of_mem _ _ h := absurd h (notMem_empty _)
  price_le S := by
    have hsum : 0 ≤ ∑ i : N, max 0 (v i S - v i ∅) := sum_nonneg fun _ _ => le_max_left _ _
    dsimp only [anonIBundleInit]
    linarith

private def anonIBundleUpdate {N M : Type*} [Fintype N] [DecidableEq M]
    (st : AnonBundleState N M) (ε : ℝ) (a : Allocation N M) (D : N → Finset M) :
    AnonBundleState N M :=
  let L : Finset N := univ.filter fun i => a.bundle i = ∅
  let R : Finset (Finset M) := (L.image D).erase ∅
  { price := fun S => if S ∈ R then st.price S + ε else st.price S
    bidders := fun S => if S ∈ R then L.filter fun i => D i = S else st.bidders S }

private theorem AnonBundleState.IsValid.update {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {v : N → Finset M → ℝ} {ε : ℝ} (hε : 0 < ε)
    {st : AnonBundleState N M} (hst : st.IsValid v ε) {a : Allocation N M} {D : N → Finset M}
    (hD : ∀ i, a.bundle i = ∅ → IsBundleDemand (v i) st.price (D i))
    (hact : ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅) :
    (anonIBundleUpdate st ε a D).IsValid v ε ∧
      (∑ S : Finset M, st.price S) + ε ≤
        ∑ S : Finset M, (anonIBundleUpdate st ε a D).price S := by
  set L : Finset N := univ.filter fun i => a.bundle i = ∅
  set R : Finset (Finset M) := (L.image D).erase ∅
  set st' := anonIBundleUpdate st ε a D
  have hp_le : ∀ S, st.price S ≤ st'.price S := fun S => by
    dsimp only [st', anonIBundleUpdate]
    split_ifs <;> linarith
  have hprice_eq : ∀ S, st'.price S = if S ∈ R then st.price S + ε else st.price S := fun _ => rfl
  have hbidders_eq : ∀ S,
      st'.bidders S = if S ∈ R then L.filter (fun i => D i = S) else st.bidders S := fun _ => rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S
    exact (hst.price_nonneg S).trans (hp_le S)
  · have hnot : (∅ : Finset M) ∉ R := notMem_erase _ _
    rw [hprice_eq ∅]
    simp only [hnot, ↓reduceIte, hst.price_empty]
  · intro S
    rw [hprice_eq S, hbidders_eq S]
    split_ifs with hS
    · constructor
      · intro _
        obtain ⟨_, hmem⟩ := mem_erase.1 hS
        obtain ⟨i, hiL, hiD⟩ := mem_image.1 hmem
        exact ⟨i, mem_filter.2 ⟨hiL, hiD⟩⟩
      · intro _
        linarith [hst.price_nonneg S]
    · exact hst.pos_iff_nonempty S
  · intro S i hi T
    rw [hbidders_eq S] at hi
    rw [hprice_eq S]
    by_cases hS : S ∈ R
    · simp only [hS, ↓reduceIte] at hi ⊢
      obtain ⟨hiL, hiD⟩ := mem_filter.1 hi
      have hdem : IsBundleDemand (v i) st.price S := hiD ▸ hD i (mem_filter.1 hiL).2
      linarith [hdem T, hp_le T]
    · simp only [hS, ↓reduceIte] at hi ⊢
      linarith [hst.epsDemand_of_mem S i hi T, hp_le T]
  · intro S
    rw [hprice_eq S]
    by_cases hS : S ∈ R
    · simp only [hS, ↓reduceIte]
      obtain ⟨_, hmem⟩ := mem_erase.1 hS
      obtain ⟨i, hiL, hiD⟩ := mem_image.1 hmem
      have hdem : IsBundleDemand (v i) st.price S := hiD ▸ hD i (mem_filter.1 hiL).2
      have h0 := hdem ∅
      rw [hst.price_empty, sub_zero] at h0
      have hmax : v i S - v i ∅ ≤ max 0 (v i S - v i ∅) := le_max_right _ _
      have hterm : max 0 (v i S - v i ∅) ≤ ∑ k : N, max 0 (v k S - v k ∅) :=
        single_le_sum (fun k _ => le_max_left 0 (v k S - v k ∅)) (mem_univ i)
      linarith
    · simp only [hS, ↓reduceIte]
      exact hst.price_le S
  · obtain ⟨i₀, hi₀_lose, hi₀_ne⟩ := hact
    have hR : D i₀ ∈ R :=
      mem_erase.2 ⟨hi₀_ne, mem_image.2 ⟨i₀, mem_filter.2 ⟨mem_univ i₀, hi₀_lose⟩, rfl⟩⟩
    have hinc : st'.price (D i₀) = st.price (D i₀) + ε := by
      rw [hprice_eq (D i₀)]
      simp only [hR, ↓reduceIte]
    rw [← add_sum_erase univ st.price (mem_univ (D i₀)),
      ← add_sum_erase univ st'.price (mem_univ (D i₀))]
    have hrest : ∑ S ∈ univ.erase (D i₀), st.price S ≤ ∑ S ∈ univ.erase (D i₀), st'.price S :=
      sum_le_sum fun S _ => hp_le S
    linarith

private theorem exists_revMax_eligible_alloc {N M : Type*} [Fintype N] [Finite M]
    (st : AnonBundleState N M) :
    ∃ a : Allocation N M,
      IsEligibleAlloc st.bidders a ∧
      ∀ b : Allocation N M, IsEligibleAlloc st.bidders b →
        ∑ i, st.price (b.bundle i) ≤ ∑ i, st.price (a.bundle i) := by
  classical
  have : Finite (Allocation N M) := finite_allocation N M
  let : Fintype (Allocation N M) := Fintype.ofFinite (Allocation N M)
  let cands : Finset (Allocation N M) := univ.filter (IsEligibleAlloc st.bidders)
  have hne : cands.Nonempty :=
    ⟨emptyAlloc N M, mem_filter.2 ⟨mem_univ _, fun _ h => absurd rfl h⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ :=
    exists_max_image cands (fun b => ∑ i, st.price (b.bundle i)) hne
  exact ⟨a, (mem_filter.1 ha_mem).2, fun b hb => ha_max b (mem_filter.2 ⟨mem_univ b, hb⟩)⟩

open Classical in
private noncomputable def anonChooseAlloc {N M : Type*} [Fintype N] [Finite M]
    (st : AnonBundleState N M) : Allocation N M :=
  (exists_revMax_eligible_alloc st).choose

open Classical in
private noncomputable def anonChooseDemand {N M : Type*} [Finite M]
    (v : N → Finset M → ℝ) (p : Finset M → ℝ) (i : N) : Finset M :=
  if IsBundleDemand (v i) p ∅ then ∅ else (exists_isBundleDemand (v i) p).choose

open Classical in
private noncomputable def anonIBundleLoop {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] (v : N → Finset M → ℝ) (ε : ℝ) :
    ℕ → AnonBundleState N M → AnonBundleOutput N M
  | 0, st => ⟨st.price, st.bidders, anonChooseAlloc st⟩
  | fuel + 1, st =>
    let a := anonChooseAlloc st
    let D := anonChooseDemand v st.price
    if ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅ then
      anonIBundleLoop v ε fuel (anonIBundleUpdate st ε a D)
    else
      ⟨st.price, st.bidders, a⟩

private noncomputable def anonBoundSum {N M : Type*} [Fintype N] [Fintype M]
    (v : N → Finset M → ℝ) (ε : ℝ) : ℝ :=
  ∑ S : Finset M, ((∑ i : N, max 0 (v i S - v i ∅)) + ε)

private noncomputable def anonIBundleFuel {N M : Type*} [Fintype N] [Fintype M]
    (v : N → Finset M → ℝ) (ε : ℝ) : ℕ :=
  Nat.floor (anonBoundSum v ε / ε) + 1

/-- Complete finite-fuel execution of the anonymous ascending bundle-price auction starting from
zero prices ([BlumrosenNisan2007], Exercise 11.7, p. 299). -/
noncomputable def anonIBundle {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] (v : N → Finset M → ℝ) (ε : ℝ) :
    AnonBundleOutput N M :=
  anonIBundleLoop v ε (anonIBundleFuel v ε) (anonIBundleInit N M)

open Classical in
private theorem anonIBundleLoop_terminates {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {v : N → Finset M → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∀ (fuel : ℕ) (st : AnonBundleState N M),
      st.IsValid v ε →
      anonBoundSum v ε - (∑ S : Finset M, st.price S) < (fuel : ℝ) * ε →
      let out := anonIBundleLoop v ε fuel st
      AnonBundleState.IsValid v ε ⟨out.price, out.bidders⟩ ∧
      IsEligibleAlloc out.bidders out.alloc ∧
      (∀ b : Allocation N M, IsEligibleAlloc out.bidders b →
        ∑ i, out.price (b.bundle i) ≤ ∑ i, out.price (out.alloc.bundle i)) ∧
      (∀ i : N, IsEpsBundleDemand (v i) out.price ε (out.alloc.bundle i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hst hlt
    exfalso
    have hsum_le : ∑ S : Finset M, st.price S ≤ anonBoundSum v ε :=
      sum_le_sum fun S _ => hst.price_le S
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ fuel ih =>
    intro st hst hlt
    set a := anonChooseAlloc st
    have ha_spec : IsEligibleAlloc st.bidders a ∧
        ∀ b : Allocation N M, IsEligibleAlloc st.bidders b →
          ∑ i, st.price (b.bundle i) ≤ ∑ i, st.price (a.bundle i) :=
      (exists_revMax_eligible_alloc st).choose_spec
    set D := anonChooseDemand v st.price
    have hD_dem : ∀ i, IsBundleDemand (v i) st.price (D i) := fun i => by
      dsimp only [D, anonChooseDemand]
      split_ifs with h0
      · exact h0
      · exact (exists_isBundleDemand (v i) st.price).choose_spec
    by_cases hact : ∃ i : N, a.bundle i = ∅ ∧ D i ≠ ∅
    · have hstep : anonIBundleLoop v ε (fuel + 1) st =
          anonIBundleLoop v ε fuel (anonIBundleUpdate st ε a D) := by
        simp only [anonIBundleLoop, a, D, hact, ↓reduceIte]
      dsimp only
      rw [hstep]
      obtain ⟨hst', hinc⟩ := hst.update hε (fun i _ => hD_dem i) hact
      refine ih _ hst' ?_
      push_cast at hlt
      linarith
    · have hstep : anonIBundleLoop v ε (fuel + 1) st = ⟨st.price, st.bidders, a⟩ := by
        simp only [anonIBundleLoop, a, D, hact, ↓reduceIte]
      dsimp only
      rw [hstep]
      refine ⟨hst, ha_spec.1, ha_spec.2, fun i => ?_⟩
      by_cases hAi : a.bundle i = ∅
      · have hDi : D i = ∅ := by
          by_contra hne
          exact hact ⟨i, hAi, hne⟩
        rw [hAi, ← hDi]
        exact (hD_dem i).isEpsBundleDemand hε.le
      · exact hst.epsDemand_of_mem (a.bundle i) i (ha_spec.1 i hAi)

/-- Termination properties of `anonIBundle` for arbitrary valuations `v` and `0 < ε`: the final
state satisfies `AnonBundleState.IsValid`, the allocation is eligible and revenue-maximizing over
all eligible allocations, and every bidder receives an `ε`-demand at the final anonymous prices. -/
theorem anonIBundle_terminates {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] (v : N → Finset M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    let out := anonIBundle v ε
    AnonBundleState.IsValid v ε ⟨out.price, out.bidders⟩ ∧
    IsEligibleAlloc out.bidders out.alloc ∧
    (∀ b : Allocation N M, IsEligibleAlloc out.bidders b →
      ∑ i, out.price (b.bundle i) ≤ ∑ i, out.price (out.alloc.bundle i)) ∧
    (∀ i : N, IsEpsBundleDemand (v i) out.price ε (out.alloc.bundle i)) := by
  refine anonIBundleLoop_terminates hε (anonIBundleFuel v ε) (anonIBundleInit N M)
    (isValid_anonIBundleInit v hε.le) ?_
  have hzero : (∑ _S : Finset M, (0 : ℝ)) = 0 := by simp
  dsimp only [anonIBundleInit]
  rw [hzero, sub_zero]
  unfold anonIBundleFuel
  have hlt_div : anonBoundSum v ε / ε < (Nat.floor (anonBoundSum v ε / ε) + 1 : ℕ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  exact (div_lt_iff₀ hε).1 hlt_div

/-- **Superadditive bundle-merge lemma:** under `AnonBundleState.IsValid`, `∀ i, 0 ≤ v i ∅`, and
`∀ i, IsSuperadditive (v i)`, the sum of anonymous prices over any pairwise-disjoint family `ℬ` of
positive-price bundles is bounded by the maximum eligible revenue plus `2 * (|ℬ| - 1) * ε`. -/
private theorem sum_price_le_eligible_rev_add {N M : Type*} [Fintype N] [DecidableEq M]
    {v : N → Finset M → ℝ} (hv0 : ∀ i, 0 ≤ v i ∅) (hsup : ∀ i, IsSuperadditive (v i))
    {ε : ℝ} (hε : 0 ≤ ε) {st : AnonBundleState N M} (hst : st.IsValid v ε)
    {a : Allocation N M}
    (ha_max : ∀ b : Allocation N M, IsEligibleAlloc st.bidders b →
      ∑ i, st.price (b.bundle i) ≤ ∑ i, st.price (a.bundle i)) :
    ∀ n : ℕ, ∀ ℬ : Finset (Finset M), ℬ.card = n →
      (ℬ : Set (Finset M)).PairwiseDisjoint id →
      (∀ S ∈ ℬ, 0 < st.price S) →
      ∑ S ∈ ℬ, st.price S ≤ ∑ i : N, st.price (a.bundle i) + 2 * ((ℬ.card - 1 : ℕ) : ℝ) * ε := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ℬ hcard hdisj hpos
    by_cases h0 : ℬ = ∅
    · subst h0
      simp only [sum_empty, card_empty, Nat.zero_sub, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact sum_nonneg fun i _ => hst.price_nonneg (a.bundle i)
    · -- Pick an active high bidder `pick S ∈ st.bidders S` for each `S ∈ ℬ`.
      have hne_bid : ∀ S ∈ ℬ, (st.bidders S).Nonempty :=
        fun S hS => (hst.pos_iff_nonempty S).1 (hpos S hS)
      let pick : Finset M → Option N := fun S =>
        if h : S ∈ ℬ then some (hne_bid S h).choose else none
      by_cases hinj : Set.InjOn pick (ℬ : Set (Finset M))
      · -- No two bundles in `ℬ` share their chosen bidder: build an eligible allocation `Y`.
        let Y : Allocation N M :=
          { bundle := fun k =>
              if h : ∃ S ∈ ℬ, pick S = some k then h.choose else ∅
            disjoint := fun k₁ k₂ hne => by
              dsimp only [Function.onFun]
              split_ifs with h₁ h₂
              · obtain ⟨hS₁, hp₁⟩ := h₁.choose_spec
                obtain ⟨hS₂, hp₂⟩ := h₂.choose_spec
                have hSne : h₁.choose ≠ h₂.choose := by
                  intro heq
                  rw [heq] at hp₁
                  exact hne (Option.some.inj (hp₁.symm.trans hp₂))
                exact hdisj hS₁ hS₂ hSne
              · exact disjoint_empty_right _
              · exact disjoint_empty_left _
              · exact disjoint_empty_left _ }
        have hY_elig : IsEligibleAlloc st.bidders Y := fun k hk => by
          dsimp only [Y] at hk ⊢
          split_ifs at hk ⊢ with h
          · set S₀ := h.choose
            have hS : S₀ ∈ ℬ := h.choose_spec.1
            have hp : pick S₀ = some k := h.choose_spec.2
            have hpk : pick S₀ = some (hne_bid S₀ hS).choose := by
              simp only [pick, hS, ↓reduceDIte]
            have hk_eq : k = (hne_bid S₀ hS).choose := Option.some.inj (hp.symm.trans hpk)
            have hmem : (hne_bid S₀ hS).choose ∈ st.bidders S₀ := (hne_bid S₀ hS).choose_spec
            rwa [← hk_eq] at hmem
          · exact absurd rfl hk
        have hY_rev : ∑ S ∈ ℬ, st.price S = ∑ k : N, st.price (Y.bundle k) := by
          let f : Finset M → N := fun S =>
            if h : S ∈ ℬ then (hne_bid S h).choose
            else (hne_bid _ (ne_empty_iff_nonempty.1 h0).choose_spec).choose
          have hf_pick : ∀ S ∈ ℬ, pick S = some (f S) := fun S hS => by
            simp only [pick, f, hS, ↓reduceDIte]
          have hf_inj : Set.InjOn f (ℬ : Set (Finset M)) := fun S₁ h₁ S₂ h₂ hfeq =>
            hinj h₁ h₂ (by rw [hf_pick S₁ h₁, hf_pick S₂ h₂, hfeq])
          have hY_at : ∀ S ∈ ℬ, Y.bundle (f S) = S := fun S hS => by
            have hex : ∃ T ∈ ℬ, pick T = some (f S) := ⟨S, hS, hf_pick S hS⟩
            dsimp only [Y]
            rw [dite_eq_left hex]
            exact hinj hex.choose_spec.1 hS (hex.choose_spec.2.trans (hf_pick S hS).symm)
          have hY_outside : ∀ k : N, k ∉ ℬ.image f → Y.bundle k = ∅ := fun k hk => by
            dsimp only [Y]
            have hnot : ¬ ∃ S ∈ ℬ, pick S = some k := by
              rintro ⟨S, hS, hp⟩
              apply hk
              refine mem_image.2 ⟨S, hS, ?_⟩
              exact Option.some.inj ((hf_pick S hS).symm.trans hp)
            exact dite_eq_right hnot
          rw [← sum_subset (subset_univ (ℬ.image f))
            (fun k _ hk => by rw [hY_outside k hk, hst.price_empty])]
          rw [sum_image fun S₁ h₁ S₂ h₂ hfeq => hf_inj h₁ h₂ hfeq]
          exact sum_congr rfl fun S hS => by rw [hY_at S hS]
        have hnn : 0 ≤ 2 * ((ℬ.card - 1 : ℕ) : ℝ) * ε := by positivity
        linarith [ha_max Y hY_elig]
      · -- Two distinct bundles `S₁, S₂ ∈ ℬ` share the same active bidder `k`.
        simp only [Set.InjOn, mem_coe, not_forall] at hinj
        obtain ⟨S₁, hS₁, S₂, hS₂, hp_eq, hSne⟩ := hinj
        have hp₁ : pick S₁ = some (hne_bid S₁ hS₁).choose := by simp only [pick, hS₁, ↓reduceDIte]
        have hp₂ : pick S₂ = some (hne_bid S₂ hS₂).choose := by simp only [pick, hS₂, ↓reduceDIte]
        set k := (hne_bid S₁ hS₁).choose
        have hk₁ : k ∈ st.bidders S₁ := (hne_bid S₁ hS₁).choose_spec
        have hk₂ : k ∈ st.bidders S₂ := by
          have hk_eq : k = (hne_bid S₂ hS₂).choose :=
            Option.some.inj (hp₁.symm.trans (hp_eq.trans hp₂))
          rw [hk_eq]
          exact (hne_bid S₂ hS₂).choose_spec
        have hdisj₁₂ : Disjoint S₁ S₂ := hdisj hS₁ hS₂ hSne
        -- Combine `ε`-demand of `k` on `S₁` (vs `S₁ ∪ S₂`) and `S₂` (vs `∅`) with superadditivity.
        have hmerge : st.price S₁ + st.price S₂ ≤ st.price (S₁ ∪ S₂) + 2 * ε := by
          have hd₁ := hst.epsDemand_of_mem S₁ k hk₁ (S₁ ∪ S₂)
          have hd₂ := hst.epsDemand_of_mem S₂ k hk₂ ∅
          rw [hst.price_empty, sub_zero] at hd₂
          have hsk := hsup k hdisj₁₂
          linarith [hv0 k]
        set ℬ₀ := (ℬ.erase S₁).erase S₂
        have hS₂_mem : S₂ ∈ ℬ.erase S₁ := mem_erase.2 ⟨Ne.symm hSne, hS₂⟩
        have hℬ_sum : ∑ S ∈ ℬ, st.price S =
            st.price S₁ + st.price S₂ + ∑ R ∈ ℬ₀, st.price R := by
          rw [← add_sum_erase ℬ st.price hS₁, ← add_sum_erase (ℬ.erase S₁) st.price hS₂_mem]
          ring
        have hcard₂ : 2 ≤ ℬ.card := by
          have hpair : ({S₁, S₂} : Finset (Finset M)) ⊆ ℬ := by
            intro x hx
            rcases mem_insert.1 hx with rfl | hx
            · exact hS₁
            · rw [mem_singleton.1 hx]; exact hS₂
          simpa [card_pair hSne] using card_le_card hpair
        have hℬ₀_card : ℬ₀.card = ℬ.card - 2 := by
          rw [card_erase_of_mem hS₂_mem, card_erase_of_mem hS₁]
          omega
        have hℬ₀_sub : ℬ₀ ⊆ ℬ := (erase_subset _ _).trans (erase_subset _ _)
        have hℬ₀_disj : (ℬ₀ : Set (Finset M)).PairwiseDisjoint id :=
          hdisj.subset (Finset.coe_subset.2 hℬ₀_sub)
        have hℬ₀_pos : ∀ R ∈ ℬ₀, 0 < st.price R := fun R hR => hpos R (hℬ₀_sub hR)
        by_cases hpu : 0 < st.price (S₁ ∪ S₂)
        · -- Subcase: `p(S₁ ∪ S₂) > 0`; replace `{S₁, S₂}` by `S₁ ∪ S₂` (`card` drops by `1`).
          have hS₁_ne : S₁ ≠ ∅ := fun h => by
            have := hpos S₁ hS₁
            rw [h, hst.price_empty] at this
            exact lt_irrefl 0 this
          have hu_notMem : S₁ ∪ S₂ ∉ ℬ₀ := by
            intro hmem
            obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hS₁_ne
            have hne₁ : S₁ ∪ S₂ ≠ S₁ := (mem_erase.1 (mem_erase.1 hmem).2).1
            have hd := hdisj (hℬ₀_sub hmem) hS₁ hne₁
            exact Finset.disjoint_left.1 hd (mem_union_left S₂ hx) hx
          set ℬ' := insert (S₁ ∪ S₂) ℬ₀
          have hℬ'_card : ℬ'.card = ℬ.card - 1 := by
            rw [card_insert_of_notMem hu_notMem, hℬ₀_card]
            omega
          have hℬ'_lt : ℬ'.card < n := by omega
          have hℬ'_disj : (ℬ' : Set (Finset M)).PairwiseDisjoint id := by
            intro A hA B hB hAB
            rw [mem_coe, mem_insert] at hA hB
            rcases hA with rfl | hA <;> rcases hB with rfl | hB
            · exact (hAB rfl).elim
            · have hB₁ : B ≠ S₁ := (mem_erase.1 (mem_erase.1 hB).2).1
              have hB₂ : B ≠ S₂ := (mem_erase.1 hB).1
              exact Finset.disjoint_union_left.2
                ⟨hdisj hS₁ (hℬ₀_sub hB) hB₁.symm, hdisj hS₂ (hℬ₀_sub hB) hB₂.symm⟩
            · have hA₁ : A ≠ S₁ := (mem_erase.1 (mem_erase.1 hA).2).1
              have hA₂ : A ≠ S₂ := (mem_erase.1 hA).1
              exact Finset.disjoint_union_right.2
                ⟨hdisj (hℬ₀_sub hA) hS₁ hA₁, hdisj (hℬ₀_sub hA) hS₂ hA₂⟩
            · exact hℬ₀_disj hA hB hAB
          have hℬ'_pos : ∀ R ∈ ℬ', 0 < st.price R := fun R hR => by
            rcases mem_insert.1 hR with rfl | hR
            · exact hpu
            · exact hℬ₀_pos R hR
          have hih := ih ℬ'.card hℬ'_lt ℬ' rfl hℬ'_disj hℬ'_pos
          have hsum' : ∑ R ∈ ℬ', st.price R = st.price (S₁ ∪ S₂) + ∑ R ∈ ℬ₀, st.price R :=
            sum_insert hu_notMem
          have hcast : ((ℬ'.card - 1 : ℕ) : ℝ) + 1 = ((ℬ.card - 1 : ℕ) : ℝ) := by
            have : (ℬ'.card - 1) + 1 = ℬ.card - 1 := by omega
            exact_mod_cast this
          have herr_eq :
              2 * ((ℬ'.card - 1 : ℕ) : ℝ) * ε + 2 * ε = 2 * ((ℬ.card - 1 : ℕ) : ℝ) * ε := by
            rw [← hcast]
            ring
          linarith
        · -- Subcase: `p(S₁ ∪ S₂) = 0`; drop both `S₁` and `S₂` (`card` drops by `2`).
          have hpu0 : st.price (S₁ ∪ S₂) = 0 := le_antisymm (not_lt.1 hpu) (hst.price_nonneg _)
          have hℬ₀_lt : ℬ₀.card < n := by omega
          have hih := ih ℬ₀.card hℬ₀_lt ℬ₀ rfl hℬ₀_disj hℬ₀_pos
          have hcast : ((ℬ₀.card - 1 : ℕ) : ℝ) + 1 ≤ ((ℬ.card - 1 : ℕ) : ℝ) := by
            have : (ℬ₀.card - 1) + 1 ≤ ℬ.card - 1 := by omega
            exact_mod_cast this
          have herr : 2 * (((ℬ₀.card - 1 : ℕ) : ℝ) + 1) * ε ≤ 2 * ((ℬ.card - 1 : ℕ) : ℝ) * ε :=
            mul_le_mul_of_nonneg_right (by linarith) hε
          linarith

/-- **Exercise 11.7 (`ε`-welfare bound)** ([BlumrosenNisan2007], p. 299): for superadditive
valuations (`∀ i, IsSuperadditive (v i)`) with `∀ i, 0 ≤ v i ∅` and bid increment `0 < ε`, the
anonymous ascending bundle-price auction `anonIBundle v ε` terminates at an allocation with social
welfare within `(|N| + 2 * (|N| - 1)) * ε` (hence `3 * |N| * ε`) of every allocation `b`. -/
theorem anonIBundle_welfare_le_of_isSuperadditive {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {v : N → Finset M → ℝ}
    (hv0 : ∀ i, 0 ≤ v i ∅) (hsup : ∀ i, IsSuperadditive (v i))
    {ε : ℝ} (hε : 0 < ε) (b : Allocation N M) :
    welfare v b - ((Fintype.card N + 2 * (Fintype.card N - 1) : ℕ) : ℝ) * ε ≤
      welfare v (anonIBundle v ε).alloc := by
  classical
  obtain ⟨hval, _, ha_max, hdem⟩ := anonIBundle_terminates v hε
  set out := anonIBundle v ε
  set posIdx : Finset N := univ.filter fun i => 0 < out.price (b.bundle i)
  set ℬ : Finset (Finset M) := posIdx.image b.bundle
  have hinj_pos : Set.InjOn b.bundle (posIdx : Set N) := by
    intro i₁ h₁ i₂ h₂ heq
    by_contra hne
    have hdisj := b.disjoint hne
    have hpos : 0 < out.price (b.bundle i₁) := (mem_filter.1 h₁).2
    have hpe : out.price ∅ = 0 := hval.price_empty
    have hne_empty : b.bundle i₁ ≠ ∅ := fun h => by
      rw [h, hpe] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hne_empty
    exact Finset.disjoint_left.1 hdisj hx (heq ▸ hx)
  have hℬ_sum : ∑ i : N, out.price (b.bundle i) = ∑ S ∈ ℬ, out.price S := by
    rw [sum_image fun i₁ h₁ i₂ h₂ heq => hinj_pos h₁ h₂ heq]
    symm
    refine sum_subset (subset_univ posIdx) fun i _ hi => ?_
    have hnot : ¬ 0 < out.price (b.bundle i) := fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩)
    exact le_antisymm (not_lt.1 hnot) (hval.price_nonneg _)
  have hℬ_disj : (ℬ : Set (Finset M)).PairwiseDisjoint id := by
    intro S₁ hS₁ S₂ hS₂ hSne
    obtain ⟨i₁, _, rfl⟩ := mem_image.1 (mem_coe.1 hS₁)
    obtain ⟨i₂, _, rfl⟩ := mem_image.1 (mem_coe.1 hS₂)
    exact b.disjoint fun h => hSne (congrArg b.bundle h)
  have hℬ_pos : ∀ S ∈ ℬ, 0 < out.price S := by
    intro S hS
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hS
    exact (mem_filter.1 hi).2
  have hℬ_card : ℬ.card ≤ Fintype.card N := by
    calc ℬ.card ≤ posIdx.card := card_image_le
      _ ≤ (univ : Finset N).card := card_le_card (subset_univ _)
      _ = Fintype.card N := card_univ
  have hmerge := sum_price_le_eligible_rev_add hv0 hsup hε.le hval ha_max ℬ.card ℬ rfl hℬ_disj
    hℬ_pos
  have hsum_dem : ∑ i : N, (v i (b.bundle i) - out.price (b.bundle i) - ε) ≤
      ∑ i : N, (v i (out.alloc.bundle i) - out.price (out.alloc.bundle i)) :=
    sum_le_sum fun i _ => hdem i (b.bundle i)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at hsum_dem
  have hcard_le : ((ℬ.card - 1 : ℕ) : ℝ) ≤ ((Fintype.card N - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hℬ_card 1
  have herr_le : 2 * ((ℬ.card - 1 : ℕ) : ℝ) * ε ≤ 2 * ((Fintype.card N - 1 : ℕ) : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) hε.le
  unfold welfare
  push_cast
  linarith

/-- **Exercise 11.7 (exact social efficiency for sufficiently fine increment `ε`)**
([BlumrosenNisan2007], p. 299): for superadditive valuations (`∀ i, IsSuperadditive (v i)`) with
`∀ i, 0 ≤ v i ∅`, there exists a threshold `ε₀ > 0` such that for every `0 < ε < ε₀`, the
anonymous ascending bundle-price auction `anonIBundle v ε` terminates with a socially efficient
allocation. -/
theorem exists_eps_anonIBundle_optimal_of_isSuperadditive {N M : Type*} [Fintype N] [Fintype M]
    [DecidableEq M] {v : N → Finset M → ℝ}
    (hv0 : ∀ i, 0 ≤ v i ∅) (hsup : ∀ i, IsSuperadditive (v i)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ b : Allocation N M, welfare v b ≤ welfare v (anonIBundle v ε).alloc := by
  classical
  have : Finite (Allocation N M) := finite_allocation N M
  let : Fintype (Allocation N M) := Fintype.ofFinite (Allocation N M)
  have : Nonempty (Allocation N M) := ⟨emptyAlloc N M⟩
  obtain ⟨aOpt, haOpt⟩ := Finite.exists_max (welfare v)
  let subopt : Finset (Allocation N M) := univ.filter fun a => welfare v a < welfare v aOpt
  by_cases hsub : subopt.Nonempty
  · obtain ⟨aSec, haSec_mem, haSec_max⟩ := exists_max_image subopt (welfare v) hsub
    have hgap : 0 < welfare v aOpt - welfare v aSec := by
      linarith [(mem_filter.1 haSec_mem).2]
    set C : ℝ := ((Fintype.card N + 2 * (Fintype.card N - 1) : ℕ) : ℝ)
    have hC_pos : 0 < C + 1 := by positivity
    refine ⟨(welfare v aOpt - welfare v aSec) / (C + 1), div_pos hgap hC_pos,
      fun ε hε hlt b => ?_⟩
    have hbound := anonIBundle_welfare_le_of_isSuperadditive hv0 hsup hε aOpt
    have herr : C * ε < welfare v aOpt - welfare v aSec := by
      have h1 : (C + 1) * ε < welfare v aOpt - welfare v aSec := by
        have := (lt_div_iff₀ hC_pos).1 hlt
        linarith
      nlinarith
    have hnot_lt : ¬ welfare v (anonIBundle v ε).alloc < welfare v aOpt := by
      intro hlt_opt
      have hle_sec : welfare v (anonIBundle v ε).alloc ≤ welfare v aSec :=
        haSec_max _ (mem_filter.2 ⟨mem_univ _, hlt_opt⟩)
      linarith
    exact (haOpt b).trans (not_lt.1 hnot_lt)
  · refine ⟨1, zero_lt_one, fun ε _ _ b => ?_⟩
    have hnot_lt : ¬ welfare v (anonIBundle v ε).alloc < welfare v aOpt := fun hlt =>
      hsub ⟨_, mem_filter.2 ⟨mem_univ _, hlt⟩⟩
    exact (haOpt b).trans (not_lt.1 hnot_lt)

end Cslib.GameTheory.CombinatorialAuction
