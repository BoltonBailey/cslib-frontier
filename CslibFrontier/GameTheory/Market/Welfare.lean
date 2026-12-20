/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Analysis.Convex.Quasiconvex
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Geometry.NegativeOrthant
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith

/-!
# Second Welfare Theorem and fairness of Fisher market equilibria

While the First Welfare Theorem (`ExchangeMarket.IsCompetitiveEquilibrium.isParetoOptimal` in
`CslibFrontier.GameTheory.Market.Basic`) requires only local nonsatiation, its converse—the
**Second Fundamental Theorem of Welfare Economics** ([Arrow1951Welfare]; [ArrowDebreu1954])—uses
convexity of preferences and hyperplane separation to decentralize any Pareto-optimal allocation `x`
via a nonzero nonnegative price vector `p`:

1. **Negative-orthant separation:** `Cslib.Geometry.exists_weights_of_disjoint_negOrthant` supplies
   nonzero nonnegative prices `p` with `0 ≤ expenditure p z` for every `z` in a nonempty convex set
   disjoint from the open negative orthant. Both the Second Welfare Theorem and the Debreu–Scarf
   core equivalence theorem in `CslibFrontier.GameTheory.Market.Core` use this result.
2. **Consumer quasi-demand and cheaper-point upgrade (`IsQuasiDemand`,
   `IsQuasiDemand.mem_demandSet_of_budget_pos`):** a bundle `x` is a quasi-demand at `(p, m)` if it
   is budget-feasible and every strictly preferred nonnegative bundle costs at least `m`. When `u`
   is continuous on `ℝ_+^G` and `0 < m` (so `0 ∈ ℝ_+^G` provides a strictly cheaper bundle), ray
   scaling upgrades `IsQuasiDemand` to full Marshallian demand `x ∈ demandSet u p m`.
3. **Second Welfare Theorem
   (`ExchangeMarket.exists_priceQuasiEquilibrium_reendow_of_isParetoOptimal` and
   `ExchangeMarket.exists_isCompetitiveEquilibrium_reendow_of_isParetoOptimal`):** under local
   nonsatiation and convex strictly-preferred upper contour sets (`HasConvexPreferences`, implied by
   `QuasiconcaveOn` or `ConcaveOn`), every Pareto-optimal allocation `x` admits a price vector `p`
   supporting `(x, p)` as a price quasi-equilibrium after lump-sum redistribution `E.reendow x`
   (with complementary slackness `p g * E.excessDemand x g = 0` against original supply). When
   utilities are continuous on `ℝ_+^G` and `x` is strictly positive (`∀ i g, 0 < x i g`, or more
   generally every trader receives positive value at `p`), `(x, p)` is a full competitive
   equilibrium of `E.reendow x`.
4. **Budget-weighted envy-freeness and proportionality of Fisher equilibria ([Varian1974]):**
   in any `FisherMarket` with ray-concave utilities (and unconditionally in any
   `LinearFisherMarket`), market equilibria are budget-weighted envy-free
   (`budget i * u_i(x_j) ≤ budget j * u_i(x_i)` in the linear model, specializing to exact
   envy-freeness when budgets are equal) and guarantee every buyer at least their budget-share
   fraction of total supply utility (`proportional_share`).

## Main definitions

* `Cslib.GameTheory.Market.HasConvexPreferences`: convexity of strictly preferred upper contour sets
  `{b | (∀ g, 0 ≤ b g) ∧ u x < u b}` on `ℝ_+^G`.
* `Cslib.GameTheory.Market.IsQuasiDemand`: budget feasibility paired with expenditure lower bound
  `u x < u b → m ≤ expenditure p b` on `ℝ_+^G`.
* `Cslib.GameTheory.Market.ExchangeMarket.reendow`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsPriceQuasiEquilibrium`: lump-sum endowment
  redistribution and price quasi-equilibrium of an exchange market.

## Main results

* `Cslib.GameTheory.Market.IsQuasiDemand.mem_demandSet_of_budget_pos`,
  `ExchangeMarket.IsPriceQuasiEquilibrium.isCompetitiveEquilibrium_of_income_pos`:
  cheaper-point upgrade from quasi-demand and price quasi-equilibrium to Marshallian demand and
  competitive equilibrium.
* `ExchangeMarket.exists_priceQuasiEquilibrium_reendow_of_isParetoOptimal`,
  `ExchangeMarket.exists_isCompetitiveEquilibrium_reendow_of_isParetoOptimal`:
  **Second Fundamental Theorem of Welfare Economics** (quasi-equilibrium and full competitive
  equilibrium with lump-sum transfers).
* `Cslib.GameTheory.Market.LinearFisherMarket.IsEquilibrium.budget_mul_utility_le`,
  `Cslib.GameTheory.Market.LinearFisherMarket.IsEquilibrium.envyFree_of_budget_eq`,
  `Cslib.GameTheory.Market.LinearFisherMarket.IsEquilibrium.proportional_share`:
  budget-weighted envy-freeness, equal-budget envy-freeness, and proportional-share guarantees for
  linear Fisher equilibria.

## References

* [Arrow1951Welfare] (primary PDF unverified)
* [ArrowDebreu1954]
* [Varian1974] (primary PDF unverified)
* [Vazirani2007], Section 5.1–5.2, pp. 103–107
-/

public section

namespace Cslib.GameTheory.Market

open Finset
open Cslib.Geometry (negOrthant mem_negOrthant)
open scoped BigOperators

/-! ### Convex preferences, strict finite Jensen, and consumer quasi-demand -/

section ConsumerWelfare

variable {G : Type*}

/-- A utility function `u : (G → ℝ) → ℝ` has **convex preferences** on `ℝ_+^G` if for every
nonnegative bundle `x`, the strictly preferred upper contour set
`{b : G → ℝ | (∀ g, 0 ≤ b g) ∧ u x < u b}` is convex. -/
@[expose] def HasConvexPreferences (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃x : G → ℝ⦄, (∀ g, 0 ≤ x g) → Convex ℝ {b : G → ℝ | (∀ g, 0 ≤ b g) ∧ u x < u b}

theorem HasConvexPreferences.of_quasiconcaveOn {u : (G → ℝ) → ℝ}
    (hq : QuasiconcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u) :
    HasConvexPreferences u := by
  intro x _ b₁ hb₁ b₂ hb₂ a c ha hc hac
  exact ⟨fun g => add_nonneg (mul_nonneg ha (hb₁.1 g)) (mul_nonneg hc (hb₂.1 g)),
    (lt_min hb₁.2 hb₂.2).trans_le
      (hq _ ⟨hb₁.1, min_le_left _ _⟩ ⟨hb₂.1, min_le_right _ _⟩ ha hc hac).2⟩

/-- Convex strictly-preferred upper contour sets imply quasiconcavity on `ℝ_+^G`. -/
theorem HasConvexPreferences.quasiconcaveOn {u : (G → ℝ) → ℝ}
    (hconv : HasConvexPreferences u) :
    QuasiconcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u := by
  intro c x hx y hy a b ha hb hab
  have hz_nn : ∀ g, 0 ≤ (a • x + b • y) g := fun g =>
    add_nonneg (mul_nonneg ha (hx.1 g)) (mul_nonneg hb (hy.1 g))
  refine ⟨hz_nn, le_of_not_gt fun hlt => lt_irrefl (u (a • x + b • y)) ?_⟩
  exact (hconv hz_nn ⟨hx.1, hlt.trans_le hx.2⟩ ⟨hy.1, hlt.trans_le hy.2⟩ ha hb hab).2

theorem HasConvexPreferences.of_concaveOn {u : (G → ℝ) → ℝ}
    (hc : ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u) :
    HasConvexPreferences u :=
  .of_quasiconcaveOn hc.quasiconcaveOn

theorem hasConvexPreferences_linearUtility [Fintype G] (v : G → ℝ) :
    HasConvexPreferences (linearUtility v) := by
  refine HasConvexPreferences.of_concaveOn ⟨?_, fun x _ y _ a b _ _ _ => ?_⟩
  · intro x hx y hy a b ha hb _ g
    exact add_nonneg (mul_nonneg ha (hx g)) (mul_nonneg hb (hy g))
  · simp only [linearUtility_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      sum_add_distrib, mul_sum, mul_left_comm, le_refl]

/-- **Strict finite Jensen inequality** on `ℝ_+^G` for `StrictConcaveOn`: if `u` is strictly
concave on `ℝ_+^G`, `w` assigns strictly positive weights on `S` summing to `1`, and `f` takes at
least two distinct values on `S`, then `∑ c ∈ S, w c * u (f c) < u (∑ c ∈ S, w c • f c)`. -/
theorem StrictConcaveOn.sum_mul_lt_of_ne {ι : Type*} {u : (G → ℝ) → ℝ}
    (hsc : StrictConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u)
    {S : Finset ι} {w : ι → ℝ} {f : ι → G → ℝ}
    (hw_pos : ∀ c ∈ S, 0 < w c) (hw_sum : ∑ c ∈ S, w c = 1)
    (hf_nn : ∀ c ∈ S, ∀ g, 0 ≤ f c g)
    (hne : ∃ c₁ ∈ S, ∃ c₂ ∈ S, f c₁ ≠ f c₂) :
    ∑ c ∈ S, w c * u (f c) < u (∑ c ∈ S, w c • f c) := by
  simpa only [smul_eq_mul] using hsc.lt_map_sum hw_pos hw_sum hf_nn hne

variable [Fintype G]

/-- Bundle `x` is a **quasi-demand** of a consumer with utility `u` and budget `m` at prices `p` if
`x` is budget-feasible and every strictly preferred nonnegative bundle costs at least `m`. -/
@[expose] def IsQuasiDemand (u : (G → ℝ) → ℝ) (p : G → ℝ) (m : ℝ) (x : G → ℝ) : Prop :=
  IsBudgetFeasible p m x ∧ ∀ b : G → ℝ, (∀ g, 0 ≤ b g) → u x < u b → m ≤ expenditure p b

theorem IsQuasiDemand.of_mem_demandSet {u : (G → ℝ) → ℝ} {p : G → ℝ} {m : ℝ} {x : G → ℝ}
    (hx : x ∈ demandSet u p m) : IsQuasiDemand u p m x :=
  ⟨(mem_demandSet.1 hx).1, fun _ hb hub => (lt_expenditure_of_mem_demandSet hx hb hub).le⟩

/-- Under local nonsatiation and nonnegative prices `p`, every nonnegative bundle `x` admits a
strictly preferred nonnegative bundle whose expenditure is strictly less than `expenditure p x + δ`
for any `δ > 0`. -/
theorem IsLocallyNonsatiated.exists_lt_expenditure_lt {u : (G → ℝ) → ℝ}
    (hlns : IsLocallyNonsatiated u) {p x : G → ℝ} (hp : ∀ g, 0 ≤ p g) (hx : ∀ g, 0 ≤ x g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ u x < u b ∧ expenditure p b < expenditure p x + δ := by
  set S : ℝ := ∑ g : G, p g
  have hS_nn : 0 ≤ S := sum_nonneg fun g _ => hp g
  have hden : 0 < 1 + S := by linarith
  obtain ⟨b, hb_nn, hb_dist, hub⟩ := hlns x hx (δ / (1 + S)) (div_pos hδ hden)
  refine ⟨b, hb_nn, hub, ?_⟩
  have hdiff : expenditure p b - expenditure p x ≤ S * (δ / (1 + S)) := by
    rw [← expenditure_sub, expenditure_eq_sum, sum_mul]
    exact sum_le_sum fun g _ =>
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb_dist g).le) (hp g)
  have hlt : S * (δ / (1 + S)) < δ :=
    (mul_div_assoc' S δ (1 + S)).trans_lt <| (div_lt_iff₀ hden).2 (by nlinarith)
  linarith

/-- Under local nonsatiation, a quasi-demand bundle exhausts the consumer's budget
(`expenditure p x = m`). -/
theorem IsLocallyNonsatiated.expenditure_eq_of_isQuasiDemand {u : (G → ℝ) → ℝ}
    (hlns : IsLocallyNonsatiated u) {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) {m : ℝ} {x : G → ℝ}
    (hq : IsQuasiDemand u p m x) : expenditure p x = m := by
  refine le_antisymm hq.1.2 (le_of_not_gt fun hlt => ?_)
  obtain ⟨b, hb_nn, hub, hb_exp⟩ := hlns.exists_lt_expenditure_lt hp hq.1.1 (sub_pos.2 hlt)
  linarith [hq.2 b hb_nn hub]

/-- **Cheaper-point upgrade (`IsQuasiDemand` → `demandSet`):** if `u` is continuous on `ℝ_+^G`,
prices are nonnegative, and budget `m` is strictly positive (`0 < m`, so `0 ∈ ℝ_+^G` is strictly
cheaper than `m`), then any quasi-demand bundle `x` is an exact Marshallian demand bundle
`x ∈ demandSet u p m`. -/
theorem IsQuasiDemand.mem_demandSet_of_budget_pos {u : (G → ℝ) → ℝ} {p : G → ℝ} {m : ℝ}
    {x : G → ℝ} (hq : IsQuasiDemand u p m x) (hp : ∀ g, 0 ≤ p g) (hm : 0 < m)
    (hcont : ContinuousOn u {b : G → ℝ | ∀ g, 0 ≤ b g}) :
    x ∈ demandSet u p m := by
  rw [mem_demandSet]
  refine ⟨hq.1, fun b hb => le_of_not_gt fun hlt => ?_⟩
  have hcw : ContinuousWithinAt (fun c : ℝ => u (c • b)) (Set.Ici 0) 1 :=
    (hcont.comp (continuous_id.smul continuous_const).continuousOn
      fun c hc g => mul_nonneg hc (hb.1 g)).continuousWithinAt zero_le_one
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 hcw (u b - u x) (sub_pos.2 hlt)
  set c : ℝ := max (1 / 2) (1 - δ / 2)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_lt : c < 1 := max_lt (by norm_num) (by linarith)
  have hclose := hδ hc_pos.le <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hc_lt)]
    linarith [le_max_right (1 / 2) (1 - δ / 2)]
  rw [one_smul, Real.dist_eq] at hclose
  have hm_le : m ≤ c * expenditure p b := expenditure_smul_right c p b ▸
    hq.2 (c • b) (fun g => mul_nonneg hc_pos.le (hb.1 g)) (by linarith [(abs_lt.1 hclose).1])
  rcases (expenditure_nonneg hp hb.1).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at hm_le
    exact hm.not_ge hm_le
  · exact (hm_le.trans_lt ((mul_lt_of_lt_one_left hpos hc_lt).trans_le hb.2)).false

end ConsumerWelfare

/-! ### Price quasi-equilibria and the Second Fundamental Theorem of Welfare Economics -/

namespace ExchangeMarket

section SecondWelfare

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Lump-sum endowment redistribution supporting allocation `x`: replaces initial endowments with
`x` while preserving traders' utility functions. -/
def reendow (E : ExchangeMarket I G) (x : I → G → ℝ)
    (hx : ∀ (i : I) (g : G), 0 ≤ x i g) : ExchangeMarket I G where
  endowment := x
  utility := E.utility
  endowment_nonneg := hx

omit [Fintype G] in
theorem IsParetoOptimal.nonneg {E : ExchangeMarket I G} {x : I → G → ℝ}
    (hpo : E.IsParetoOptimal x) (i : I) (g : G) : 0 ≤ x i g :=
  hpo.1.1 i g

/-- At any nonnegative price vector `p`, aggregate expenditure under a feasible allocation `x` is
at most the market value of total supply. -/
theorem IsFeasibleAllocation.sum_expenditure_le_totalSupply
    {E : ExchangeMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (hx : E.IsFeasibleAllocation x) (hp : ∀ g, 0 ≤ p g) :
    ∑ i : I, expenditure p (x i) ≤ expenditure p E.totalSupply :=
  sum_expenditure_le hp hx.2

/-- For any feasible allocation `x` and nonnegative price vector `p`, zero aggregate excess-demand
value `expenditure p (E.excessDemand x) = 0` forces pointwise complementary slackness
`p g * E.excessDemand x g = 0` for every good `g`. -/
theorem IsFeasibleAllocation.price_mul_excessDemand_eq_zero
    {E : ExchangeMarket I G} {x : I → G → ℝ} {p : G → ℝ}
    (hx : E.IsFeasibleAllocation x) (hp : ∀ g, 0 ≤ p g)
    (hex0 : expenditure p (E.excessDemand x) = 0) (g : G) :
    p g * E.excessDemand x g = 0 := by
  rw [expenditure_eq_sum] at hex0
  have hnonpos : ∀ k ∈ (univ : Finset G), p k * E.excessDemand x k ≤ 0 := fun k _ =>
    E.excessDemand_eq x k ▸ mul_nonpos_of_nonneg_of_nonpos (hp k) (sub_nonpos.2 (hx.2 k))
  exact (sum_eq_zero_iff_of_nonpos hnonpos).1 hex0 g (mem_univ g)

omit [Fintype I] [Fintype G] in
@[simp] theorem reendow_endowment (E : ExchangeMarket I G) (x : I → G → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) : (E.reendow x hx).endowment = x := by rfl

omit [Fintype I] [Fintype G] in
@[simp] theorem reendow_utility (E : ExchangeMarket I G) (x : I → G → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) : (E.reendow x hx).utility = E.utility := by rfl

omit [Fintype I] in
@[simp] theorem reendow_income (E : ExchangeMarket I G) (x : I → G → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) (p : G → ℝ) (i : I) :
    (E.reendow x hx).income p i = expenditure p (x i) := by
  rw [income_eq, reendow_endowment]

omit [Fintype G] in
@[simp] theorem reendow_excessDemand (E : ExchangeMarket I G) (x : I → G → ℝ)
    (hx : ∀ i g, 0 ≤ x i g) : (E.reendow x hx).excessDemand x = 0 := by
  funext g
  simp [excessDemand_eq, totalSupply_eq_sum]

/-- A **price quasi-equilibrium** `(x, p)` of exchange market `E` ([Arrow1951Welfare];
[ArrowDebreu1954]): a nonzero nonnegative price vector `p` and allocation `x` such that every
trader `i`'s bundle is a quasi-demand within `E.income p i`, no good is over-demanded, and any good
in strict excess supply has price zero. -/
@[expose] def IsPriceQuasiEquilibrium (E : ExchangeMarket I G) (x : I → G → ℝ) (p : G → ℝ) :
    Prop :=
  (∀ g, 0 ≤ p g) ∧ (∃ g, 0 < p g) ∧
    (∀ i, IsQuasiDemand (E.utility i) p (E.income p i) (x i)) ∧
    (∀ g, E.excessDemand x g ≤ 0) ∧ ∀ g, p g * E.excessDemand x g = 0

theorem IsPriceQuasiEquilibrium.of_isCompetitiveEquilibrium {E : ExchangeMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : E.IsCompetitiveEquilibrium x p)
    (hp_nz : ∃ g, 0 < p g) : E.IsPriceQuasiEquilibrium x p :=
  ⟨heq.1, hp_nz, fun i => IsQuasiDemand.of_mem_demandSet ((E.mem_demandSet).1 (heq.2.1 i)),
    heq.2.2.1, heq.2.2.2⟩

/-- When utilities are continuous on `ℝ_+^G` and every trader has strictly positive income
`0 < E.income p i`, any price quasi-equilibrium `(x, p)` is a full competitive equilibrium. -/
theorem IsPriceQuasiEquilibrium.isCompetitiveEquilibrium_of_income_pos {E : ExchangeMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (hq : E.IsPriceQuasiEquilibrium x p)
    (hcont : ∀ i, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    (hinc : ∀ i, 0 < E.income p i) :
    E.IsCompetitiveEquilibrium x p := by
  refine ⟨hq.1, fun i => ?_, hq.2.2.2.1, hq.2.2.2.2⟩
  rw [E.mem_demandSet]
  exact (hq.2.2.1 i).mem_demandSet_of_budget_pos hq.1 (hinc i) (hcont i)

omit [Fintype I] in
private theorem exists_forall_lt_sum_expenditure_sub_le [Finite I] [Nonempty I]
    {u : I → (G → ℝ) → ℝ} (hlns : ∀ i, IsLocallyNonsatiated (u i))
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) {x : I → G → ℝ} (hx : ∀ i g, 0 ≤ x i g)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) ∧ (∀ i, u i (x i) < u i (y i)) ∧
      ∀ S : Finset I, ∑ i ∈ S, (expenditure p (y i) - expenditure p (x i)) ≤ δ := by
  have := Fintype.ofFinite I
  have hm_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  choose y hy_nn hy_gt hy_exp using fun i =>
    (hlns i).exists_lt_expenditure_lt hp (hx i) (div_pos hδ hm_pos)
  refine ⟨y, hy_nn, hy_gt, fun S => ?_⟩
  calc ∑ i ∈ S, (expenditure p (y i) - expenditure p (x i))
      ≤ ∑ _i ∈ S, (δ / Fintype.card I) := sum_le_sum fun i _ => by linarith [hy_exp i]
    _ ≤ ∑ _i : I, (δ / Fintype.card I) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => (div_pos hδ hm_pos).le
    _ = δ := by simp [mul_div_cancel₀ δ hm_pos.ne']

/-- **Second Fundamental Theorem of Welfare Economics (price quasi-equilibrium form)**
([Arrow1951Welfare]; [ArrowDebreu1954]): in a locally nonsatiated exchange economy with a nonempty
finite trader set and convex preferences (`HasConvexPreferences`), every Pareto-optimal
allocation `x` admits a nonzero nonnegative price vector `p` supporting `(x, p)` as a price
quasi-equilibrium of `E.reendow x` and satisfying complementary slackness `p g * E.excessDemand x g
= 0` against `E.totalSupply`. -/
theorem exists_priceQuasiEquilibrium_reendow_of_isParetoOptimal [Nonempty I]
    (E : ExchangeMarket I G)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i))
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    {x : I → G → ℝ} (hpo : E.IsParetoOptimal x) :
    ∃ p : G → ℝ,
      (E.reendow x hpo.nonneg).IsPriceQuasiEquilibrium x p ∧
        ∀ g : G, p g * E.excessDemand x g = 0 := by
  classical
  let K : Set (G → ℝ) :=
    {z | ∃ y : I → G → ℝ, (∀ i g, 0 ≤ y i g) ∧ (∀ i, E.utility i (x i) < E.utility i (y i)) ∧
      ∀ g, (∑ i : I, y i g) - E.totalSupply g ≤ z g}
  have hK_conv : Convex ℝ K := by
    rintro z₁ ⟨y₁, hy₁_nn, hy₁_gt, hz₁⟩ z₂ ⟨y₂, hy₂_nn, hy₂_gt, hz₂⟩ a b ha hb hab
    refine ⟨fun i => a • y₁ i + b • y₂ i,
      fun i g => add_nonneg (mul_nonneg ha (hy₁_nn i g)) (mul_nonneg hb (hy₂_nn i g)),
      fun i => (hconv i (hpo.1.1 i) ⟨hy₁_nn i, hy₁_gt i⟩ ⟨hy₂_nn i, hy₂_gt i⟩ ha hb hab).2,
      fun g => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    have hW : E.totalSupply g = (a + b) * E.totalSupply g := by rw [hab, one_mul]
    nlinarith [hz₁ g, hz₂ g]
  have hdisj : Disjoint (negOrthant G) K := Set.disjoint_left.2 fun z hz ⟨y, hy_nn, hy_gt, hz_le⟩ =>
    let ⟨i₀⟩ := ‹Nonempty I›
    hpo.2 ⟨y, ⟨hy_nn, fun g => by linarith [hz_le g, mem_negOrthant.1 hz g]⟩,
      fun i => (hy_gt i).le, ⟨i₀, hy_gt i₀⟩⟩
  have hK : K.Nonempty := by
    choose y hy_nn _ hy_gt using fun i => hlns i (x i) (hpo.1.1 i) 1 one_pos
    exact ⟨fun g => (∑ i : I, y i g) - E.totalSupply g, y, hy_nn, hy_gt, fun _ => le_rfl⟩
  obtain ⟨p, hp_nn, hp_pos, hsep⟩ :=
    Geometry.exists_weights_of_disjoint_negOrthant hK_conv hdisj hK
  have hexp_excess (y : I → G → ℝ) :
      expenditure p (fun g => (∑ i : I, y i g) - E.totalSupply g) =
        (∑ i : I, expenditure p (y i)) - expenditure p E.totalSupply :=
    (expenditure_sub p (fun g => ∑ i : I, y i g) E.totalSupply).trans <|
      congrArg (· - _) (expenditure_sum p univ y)
  have hsep_y (y : I → G → ℝ) (hy_nn : ∀ j g, 0 ≤ y j g)
      (hy_gt : ∀ j, E.utility j (x j) < E.utility j (y j)) :
      expenditure p E.totalSupply ≤ ∑ j : I, expenditure p (y j) := by
    simpa only [← expenditure_eq_sum, hexp_excess, sub_nonneg] using
      hsep _ ⟨y, hy_nn, hy_gt, fun _ => le_rfl⟩
  have hsum_eq : ∑ i : I, expenditure p (x i) = expenditure p E.totalSupply :=
    le_antisymm (hpo.1.sum_expenditure_le_totalSupply hp_nn) <|
      le_of_forall_pos_le_add fun δ hδ => by
        obtain ⟨y, hy_nn, hy_gt, hy_sum⟩ :=
          exists_forall_lt_sum_expenditure_sub_le hlns hp_nn hpo.1.1 hδ
        linarith [hsep_y y hy_nn hy_gt, sum_sub_distrib (s := univ)
          (f := fun i => expenditure p (y i)) (g := fun i => expenditure p (x i)) ▸ hy_sum univ]
  have hquasi (i : I) : IsQuasiDemand (E.utility i) p (expenditure p (x i)) (x i) :=
    ⟨⟨hpo.1.1 i, le_rfl⟩, fun b hb_nn hub => le_of_forall_pos_le_add fun δ hδ => by
      obtain ⟨yNear, hyNear_nn, hyNear_gt, hyNear_sum⟩ :=
        exists_forall_lt_sum_expenditure_sub_le hlns hp_nn hpo.1.1 hδ
      have hge := hsep_y (Function.update yNear i b)
        (fun j g => by rcases eq_or_ne j i with rfl | hj <;> simp [*, hb_nn g, hyNear_nn _ g])
        (fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*, hyNear_gt j])
      have htot := sum_apply_update_of_mem (mem_univ i)
        (fun j z => expenditure p z - expenditure p (x j)) yNear b
      rw [sum_sub_distrib] at htot
      linarith [hyNear_sum (univ.erase i)]⟩
  exact ⟨p, ⟨hp_nn, hp_pos,
    fun i => by simpa only [reendow_utility, reendow_income] using hquasi i, by simp⟩,
    hpo.1.price_mul_excessDemand_eq_zero hp_nn <| by
      rw [funext (E.excessDemand_eq x), hexp_excess, hsum_eq, sub_self]⟩

/-- **Second Fundamental Theorem of Welfare Economics (full competitive equilibrium with lump-sum
transfers)** ([Arrow1951Welfare]; [ArrowDebreu1954]): if utilities are locally nonsatiated,
continuous on `ℝ_+^G`, and have convex preferences, then every strictly positive Pareto-optimal
allocation `x` (`∀ i g, 0 < x i g`) is supported by a nonzero nonnegative price vector `p` as a
full competitive equilibrium of `E.reendow x`. -/
theorem exists_isCompetitiveEquilibrium_reendow_of_isParetoOptimal [Nonempty I]
    (E : ExchangeMarket I G)
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i))
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    (hcont : ∀ i, ContinuousOn (E.utility i) {b : G → ℝ | ∀ g, 0 ≤ b g})
    {x : I → G → ℝ} (hpo : E.IsParetoOptimal x)
    (hx_pos : ∀ (i : I) (g : G), 0 < x i g) :
    ∃ p : G → ℝ, (∃ g, 0 < p g) ∧
      (E.reendow x hpo.nonneg).IsCompetitiveEquilibrium x p ∧
      ∀ g : G, p g * E.excessDemand x g = 0 := by
  obtain ⟨p, hquasi, hcs⟩ :=
    E.exists_priceQuasiEquilibrium_reendow_of_isParetoOptimal hlns hconv hpo
  obtain ⟨g₀, hpg₀⟩ := hquasi.2.1
  refine ⟨p, ⟨g₀, hpg₀⟩, hquasi.isCompetitiveEquilibrium_of_income_pos
    (fun i => by simpa only [reendow_utility] using hcont i) fun i => ?_, hcs⟩
  rw [reendow_income, expenditure_eq_sum]
  exact lt_of_lt_of_le (mul_pos hpg₀ (hx_pos i g₀))
    (single_le_sum (fun g _ => mul_nonneg (hquasi.1 g) (hpo.1.1 i g)) (mem_univ g₀))

end SecondWelfare

end ExchangeMarket

/-! ### Budget-weighted envy-freeness and proportionality of Fisher market equilibria -/

section FisherFairness

variable {I G : Type*} [Fintype I] [Fintype G]

namespace FisherMarket

/-- **Proportional-share guarantee for general Fisher markets** ([Varian1974]): in any Fisher
market equilibrium `(x, p)` under local nonsatiation with `0 < M.totalBudget`, every buyer `i`
can afford their budget-share fraction `(M.budget i / M.totalBudget) • M.supply` of total market
supply, so `M.utility i ((M.budget i / M.totalBudget) • M.supply) ≤ M.utility i (x i)`. -/
theorem IsEquilibrium.utility_budgetShare_supply_le {M : FisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x p)
    (hlns : ∀ i, IsLocallyNonsatiated (M.utility i)) (hB : 0 < M.totalBudget) (i : I) :
    M.utility i ((M.budget i / M.totalBudget) • M.supply) ≤ M.utility i (x i) := by
  have hdem := (Market.mem_demandSet).1 ((M.mem_demandSet).1 (heq.2.1 i))
  refine hdem.2 _ ⟨fun g => mul_nonneg (div_nonneg (M.budget_nonneg i) hB.le) (M.supply_nonneg g),
    ?_⟩
  rw [expenditure_smul_right, heq.expenditure_supply_eq_totalBudget hlns,
    div_mul_cancel₀ _ hB.ne']

/-- **Equal-budget envy-freeness for general Fisher markets** ([Varian1974]): if buyers `i` and
`j` have `M.budget j ≤ M.budget i` and every buyer is locally nonsatiated, then at any Fisher
equilibrium `(x, p)`, buyer `i` weakly prefers their own bundle `x i` to `x j`
(`M.utility i (x j) ≤ M.utility i (x i)`). -/
theorem IsEquilibrium.utility_le_of_budget_le {M : FisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x p) {i j : I}
    (hbud : M.budget j ≤ M.budget i) :
    M.utility i (x j) ≤ M.utility i (x i) := by
  have hdem_i := (Market.mem_demandSet).1 ((M.mem_demandSet).1 (heq.2.1 i))
  have hdem_j := (Market.mem_demandSet).1 ((M.mem_demandSet).1 (heq.2.1 j))
  exact hdem_i.2 (x j) ⟨hdem_j.1.1, hdem_j.1.2.trans hbud⟩

end FisherMarket

namespace LinearFisherMarket

private theorem linearUtility_smul (v : G → ℝ) (c : ℝ) (z : G → ℝ) :
    linearUtility v (c • z) = c * linearUtility v z := by
  simp only [linearUtility_eq_sum, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

/-- **Budget-weighted envy-freeness of linear Fisher equilibria** ([Varian1974]; [Vazirani2007],
Section 5.2): at any equilibrium `(x, p)` of a linear Fisher market `M` where buyer `j` has
positive budget (or unconditionally via cross-multiplication `M.budget i * u_i(x_j) ≤ M.budget j *
u_i(x_i)`), no buyer envies another buyer on a per-dollar-of-budget basis. -/
theorem IsEquilibrium.budget_mul_utility_le {M : LinearFisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x p) (i j : I) :
    M.budget i * linearUtility (M.utility i) (x j) ≤ M.budget j * M.buyerUtility x i := by
  have hdem_i := (Market.mem_demandSet).1 ((M.toFisherMarket.mem_demandSet).1 (heq.2.1 i))
  have hdem_j := (Market.mem_demandSet).1 ((M.toFisherMarket.mem_demandSet).1 (heq.2.1 j))
  rw [M.toFisherMarket_utility, M.toFisherMarket_budget] at hdem_i hdem_j
  rw [M.buyerUtility_eq]
  rcases eq_or_lt_of_le (M.budget_nonneg j) with hbj0 | hbj_pos
  · rw [← hbj0, zero_mul]
    have hexp0 : expenditure p (x j) = 0 :=
      le_antisymm (by simpa only [← hbj0] using hdem_j.1.2) (expenditure_nonneg heq.1 hdem_j.1.1)
    have hle := hdem_i.2 (x i + x j) ⟨fun g => add_nonneg (hdem_i.1.1 g) (hdem_j.1.1 g), by
      simpa only [expenditure_add, hexp0, add_zero] using hdem_i.1.2⟩
    simp only [linearUtility_eq_sum, Pi.add_apply, mul_add, sum_add_distrib] at hle ⊢
    nlinarith [M.budget_nonneg i,
      sum_nonneg (s := univ) fun g _ => mul_nonneg (M.utility_nonneg i g) (hdem_j.1.1 g)]
  · have hfeas : Market.IsBudgetFeasible p (M.budget i) ((M.budget i / M.budget j) • x j) :=
      ⟨fun g => mul_nonneg (div_nonneg (M.budget_nonneg i) hbj_pos.le) (hdem_j.1.1 g), by
        rw [expenditure_smul_right]
        exact (mul_le_mul_of_nonneg_left hdem_j.1.2
          (div_nonneg (M.budget_nonneg i) hbj_pos.le)).trans_eq (div_mul_cancel₀ _ hbj_pos.ne')⟩
    have hmul := mul_le_mul_of_nonneg_left
      (linearUtility_smul (M.utility i) _ (x j) ▸ hdem_i.2 _ hfeas) hbj_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hbj_pos.ne'] at hmul

/-- **Equal-budget envy-freeness of linear Fisher equilibria:** when `M.budget i = M.budget j`,
every linear Fisher equilibrium allocation is envy-free between `i` and `j`. -/
theorem IsEquilibrium.envyFree_of_budget_eq {M : LinearFisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x p) {i j : I}
    (hbud : M.budget i = M.budget j) :
    linearUtility (M.utility i) (x j) ≤ M.buyerUtility x i := by
  rw [← M.toFisherMarket_budget] at hbud
  simpa only [M.toFisherMarket_utility, M.buyerUtility_eq] using
    FisherMarket.IsEquilibrium.utility_le_of_budget_le heq hbud.symm.le

/-- **Proportional-share guarantee for linear Fisher equilibria:** when every buyer desires at least
one good (`buyer_nonsatiated`) and `0 < ∑ k, M.budget k`, every buyer `i` achieves at least fraction
`M.budget i / ∑ k, M.budget k` of their utility for the entire market supply `M.supply`. -/
theorem IsEquilibrium.proportional_share {M : LinearFisherMarket I G}
    {x : I → G → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium x p)
    (hns : ∀ i, ∃ g, 0 < M.utility i g)
    (hB : 0 < ∑ k : I, M.budget k) (i : I) :
    (M.budget i / ∑ k : I, M.budget k) * linearUtility (M.utility i) M.supply ≤
      M.buyerUtility x i := by
  have hB_eq : M.toFisherMarket.totalBudget = ∑ k : I, M.budget k := by
    simp [FisherMarket.totalBudget_eq_sum]
  have hlns : ∀ k, IsLocallyNonsatiated (M.toFisherMarket.utility k) := fun k =>
    M.toFisherMarket_utility k ▸ (isLocallyNonsatiated_linearUtility_iff _).2 (hns k)
  simpa only [M.toFisherMarket_utility, M.toFisherMarket_budget, M.toFisherMarket_supply, hB_eq,
    ← M.buyerUtility_eq, linearUtility_smul] using
    FisherMarket.IsEquilibrium.utility_budgetShare_supply_le heq hlns (hB_eq.symm ▸ hB) i

end LinearFisherMarket

end FisherFairness

end Cslib.GameTheory.Market
