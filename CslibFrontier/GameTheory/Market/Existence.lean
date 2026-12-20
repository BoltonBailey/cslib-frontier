/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Berge
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.Welfare
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Existence of competitive equilibria in exchange economies

This module proves an **intermediate pure-exchange variant of Arrow–Debreu competitive equilibrium
existence** for finite exchange economies `ExchangeMarket I G`, a step toward #8636
([ArrowDebreu1954], §§1.3–1.5; full Theorem I with production is tracked in #8636, and
`manual/sources.md` currently marks internal locators for [ArrowDebreu1954] as `unverified`
pending PDF verification in #8636):

1. **Consumption domain (`ℝ_+^G`):** fixed to `{b : G → ℝ | ∀ g, 0 ≤ b g}` (closed, convex, and
   bounded below by `0`), with no production sector.
2. **Endowments:** strictly positive (`∀ i g, 0 < E.endowment i g`), placing endowments in the
   interior of `ℝ_+^G` and guaranteeing positive income on `priceSimplex G`.
3. **Preference convexity vs. Assumption III.c (§1.3.1, p. 269):** `HasConvexPreferences` requires
   convex strictly-preferred upper contour sets (yielding weak quasiconcavity `QuasiconcaveOn`),
   which [ArrowDebreu1954], §1.3.1 (p. 269) notes is strictly weaker than Assumption III.c's strict
   improvement when endpoint utilities differ.
4. **Nonsatiation vs. Assumption III.b:** Lean states local nonsatiation (`IsLocallyNonsatiated`)
   directly, whereas Arrow–Debreu Assumption III.b states global nonsaturation.
5. **Prices and clearing (§1.4, Conditions 3–4):** prices lie in `priceSimplex G` (`p ≥ 0`,
   `∑ g, p g = 1`) and market clearing allows free disposal (`∀ g, E.excessDemand x g ≤ 0`) with
   complementary slackness (`∀ g, p g * E.excessDemand x g = 0`), matching Conditions 3 and 4 in
   [ArrowDebreu1954], §1.4.

The proof routes through McKenzie's bounded-box truncation `Set.Icc (0 : G → ℝ) (fun _ => B)`,
Berge's maximum theorem (`Cslib.Berge`), `IsQuasiDemand.mem_demandSet_of_budget_pos`, and the
set-valued Lean Gale–Nikaido–Debreu variant in `CslibFrontier.GameTheory.Market.GaleNikaidoDebreu`.

## Main definitions

* `Cslib.GameTheory.Market.truncatedBudget`, `Cslib.GameTheory.Market.truncatedDemand`:
  general cube-truncated consumer budget and Marshallian demand correspondences on compact convex
  subsets `K ⊆ X` with continuous wealth `m`.

## Main results

* `Cslib.GameTheory.Market.truncatedBudget_upperHemicontinuousOn`,
  `Cslib.GameTheory.Market.truncatedBudget_lowerHemicontinuousOn`,
  `Cslib.GameTheory.Market.truncatedDemand_nonempty`,
  `Cslib.GameTheory.Market.truncatedDemand_isCompact`,
  `Cslib.GameTheory.Market.truncatedDemand_convex`,
  `Cslib.GameTheory.Market.truncatedDemand_upperHemicontinuousOn`: topological and convexity
  properties of general truncated budget and demand correspondences via Berge's maximum theorem.
* `Cslib.GameTheory.Market.ExchangeMarket.exists_isCompetitiveEquilibrium`: pure-exchange
  Arrow–Debreu variant (`∀ i g, 0 < E.endowment i g`, continuous utility on `ℝ_+^G`,
  `HasConvexPreferences`, `IsLocallyNonsatiated`) yielding `p ∈ priceSimplex G` and
  `E.IsCompetitiveEquilibrium x p` (intermediate step for #8636).

## References

* [K. J. Arrow and G. Debreu,
  *Existence of an Equilibrium for a Competitive Economy*][ArrowDebreu1954], §§1.3–1.5
  (`manual/sources.md` marks internal locators unverified; tracked in #8636)
* [D. Gale, *The Law of Supply and Demand*][Gale1955] (primary source mapping open in #8636)
* [H. Nikaido, *On the Classical Multilateral Exchange Problem*][Nikaido1956]
  (primary source mapping open in #8636)
* [G. Debreu, *Market Equilibrium*][Debreu1956] (primary source mapping open in #8636)
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set Filter Topology

section TruncatedDemand

variable {I G : Type*} [Fintype G]

/-- Convex combinations of bundles affordable at wealth `m` remain affordable at wealth `m`. -/
theorem expenditure_convex_comb_le {p x y : G → ℝ} {m a b : ℝ}
    (hx : expenditure p x ≤ m) (hy : expenditure p y ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : expenditure p (a • x + b • y) ≤ m := by
  rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
  nlinarith [congrArg (· * m) hab]

/-- Truncated budget set `{x ∈ K | expenditure p x ≤ m p}` inside a compact convex subset `K` of a
consumer's consumption set with wealth function `m`. -/
@[expose] def truncatedBudget (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (p : G → ℝ) : Set (G → ℝ) :=
  {x ∈ K | expenditure p x ≤ m p}

@[simp] theorem mem_truncatedBudget {K : Set (G → ℝ)} {m : (G → ℝ) → ℝ} {p x : G → ℝ} :
    x ∈ truncatedBudget K m p ↔ x ∈ K ∧ expenditure p x ≤ m p :=
  Iff.rfl

/-- A truncated budget set on a compact set `K` is compact. -/
theorem truncatedBudget_isCompact {K : Set (G → ℝ)} (hK_comp : IsCompact K)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : IsCompact (truncatedBudget K m p) :=
  hK_comp.inter_right (isClosed_Iic.preimage (continuous_expenditure_right p))

/-- A truncated budget set on a convex set `K` is convex. -/
theorem truncatedBudget_convex {K : Set (G → ℝ)} (hK_conv : Convex ℝ K)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : Convex ℝ (truncatedBudget K m p) :=
  fun _ hx _ hy _ _ ha hb hab =>
    ⟨hK_conv hx.1 hy.1 ha hb hab, expenditure_convex_comb_le hx.2 hy.2 ha hb hab⟩

/-- Upper hemicontinuity of `truncatedBudget K m` on `priceSimplex G` for compact `K` and wealth
`m` continuous on `priceSimplex G`. -/
theorem truncatedBudget_upperHemicontinuousOn {K : Set (G → ℝ)} (hK_comp : IsCompact K)
    {m : (G → ℝ) → ℝ} (hm : ContinuousOn m (priceSimplex G)) :
    UpperHemicontinuousOn (truncatedBudget K m) (priceSimplex G) := by
  refine Cslib.Berge.upperHemicontinuousOn_of_isClosed_graph hK_comp.isSeqCompact
    (fun _ _ _ hx => hx.1) ?_
  convert (continuous_expenditure.continuousOn.prodMk
      (hm.comp continuous_fst.continuousOn
        fun (_ : (G → ℝ) × (G → ℝ)) (hpq : _ ∈ priceSimplex G ×ˢ K) =>
          hpq.1)).preimage_isClosed_of_isClosed
    ((isCompact_priceSimplex G).isClosed.prod hK_comp.isClosed)
    (isClosed_le continuous_fst continuous_snd) using 1
  ext ⟨p, x⟩
  exact and_assoc.symm

/-- Lower hemicontinuity of `truncatedBudget K m` on `priceSimplex G` under convex `K`, continuous
wealth `m`, and a Slater point `x₀ ∈ K` (`expenditure p x₀ < m p` on `priceSimplex G`). -/
theorem truncatedBudget_lowerHemicontinuousOn {K : Set (G → ℝ)} (hK_conv : Convex ℝ K)
    {m : (G → ℝ) → ℝ} (hm : ContinuousOn m (priceSimplex G)) {x₀ : G → ℝ} (hx₀_K : x₀ ∈ K)
    (hx₀_strict : ∀ p ∈ priceSimplex G, expenditure p x₀ < m p) :
    LowerHemicontinuousOn (truncatedBudget K m) (priceSimplex G) := by
  simp only [lowerHemicontinuousOn_iff, lowerHemicontinuousWithinAt_iff]
  rintro p₀ hp₀ U hU ⟨x, ⟨hx_K, hx_exp⟩, hxU⟩
  have hseg : Continuous fun t : ℝ => (1 - t) • x + t • x₀ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨t, ⟨ht0, ht1⟩, hzU⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) <|
    nhdsWithin_le_nhds (hseg.tendsto' 0 x (by simp) (hU.mem_nhds hxU))).exists
  set z : G → ℝ := (1 - t) • x + t • x₀
  have hz_strict : expenditure p₀ z < m p₀ := by
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    nlinarith [hx₀_strict p₀ hp₀]
  filter_upwards [(continuous_expenditure_left z).continuousWithinAt.eventually_lt
    (hm p₀ hp₀) hz_strict] with p hp_lt
  exact ⟨z, ⟨hK_conv hx_K hx₀_K (by linarith) ht0.le (by ring), hp_lt.le⟩, hzU⟩

/-- Truncated demand correspondence maximizing `u` over `truncatedBudget K m p`. -/
@[expose] def truncatedDemand (K : Set (G → ℝ)) (m : (G → ℝ) → ℝ)
    (u : (G → ℝ) → ℝ) (p : G → ℝ) : Set (G → ℝ) :=
  Cslib.Berge.argmaxSet (truncatedBudget K m) (fun _ => u) p

/-- Nonemptiness of `truncatedDemand` when `truncatedBudget K m p` is nonempty, `K` is compact,
and `u` is continuous on a superset `X ⊇ K`. -/
theorem truncatedDemand_nonempty {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_comp : IsCompact K) (hu_cont : ContinuousOn u X)
    {m : (G → ℝ) → ℝ} {p : G → ℝ} (hB_ne : (truncatedBudget K m p).Nonempty) :
    (truncatedDemand K m u p).Nonempty :=
  Cslib.Berge.argmaxSet_nonempty hB_ne (truncatedBudget_isCompact hK_comp m p)
    (hu_cont.mono fun _ hx => hKX hx.1)

/-- Compactness of `truncatedDemand` for compact `K ⊆ X` and `u` continuous on `X`. -/
theorem truncatedDemand_isCompact {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_comp : IsCompact K) (hu_cont : ContinuousOn u X)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : IsCompact (truncatedDemand K m u p) :=
  Cslib.Berge.argmaxSet_isCompact (truncatedBudget_isCompact hK_comp m p)
    (hu_cont.mono fun _ hx => hKX hx.1)

/-- Convexity of `truncatedDemand` for convex `K ⊆ X` and quasiconcave `u` on `X`, using
`Convex.quasiconcaveOn_restrict`. -/
theorem truncatedDemand_convex {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    (hKX : K ⊆ X) (hK_conv : Convex ℝ K) (hqc : QuasiconcaveOn ℝ X u)
    (m : (G → ℝ) → ℝ) (p : G → ℝ) : Convex ℝ (truncatedDemand K m u p) :=
  Cslib.Berge.convex_argmaxSet (truncatedBudget_convex hK_conv m p)
    (Convex.quasiconcaveOn_restrict hqc (fun _ hx => hKX hx.1)
      (truncatedBudget_convex hK_conv m p))

/-- Upper hemicontinuity of `truncatedDemand` on `priceSimplex G` via Berge's maximum theorem. -/
theorem truncatedDemand_upperHemicontinuousOn {X K : Set (G → ℝ)} {u : (G → ℝ) → ℝ}
    {m : (G → ℝ) → ℝ} {x₀ : G → ℝ} (hKX : K ⊆ X) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (hu_cont : ContinuousOn u X)
    (hm : ContinuousOn m (priceSimplex G)) (hx₀_K : x₀ ∈ K)
    (hx₀_strict : ∀ p ∈ priceSimplex G, expenditure p x₀ < m p) :
    UpperHemicontinuousOn (truncatedDemand K m u) (priceSimplex G) :=
  Cslib.Berge.upperHemicontinuousOn_argmaxSet
    (fun p hp => ⟨x₀, hx₀_K, (hx₀_strict p hp).le⟩)
    (fun p _ => truncatedBudget_isCompact hK_comp m p)
    (truncatedBudget_upperHemicontinuousOn hK_comp hm)
    (truncatedBudget_lowerHemicontinuousOn hK_conv hm hx₀_K hx₀_strict)
    (hu_cont.comp continuousOn_snd fun _ hx => hKX hx.2.1)

private lemma income_pos_of_endowment_pos (E : ExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) {p : G → ℝ} (hp : p ∈ priceSimplex G) (i : I) :
    0 < E.income p i := by
  obtain ⟨g₀, hpg₀⟩ := exists_pos_of_mem_priceSimplex hp
  rw [E.income_eq, expenditure_eq_sum]
  exact Finset.sum_pos' (fun g _ => mul_nonneg (hp.1 g) (E.endowment_nonneg i g))
    ⟨g₀, Finset.mem_univ g₀, mul_pos hpg₀ (hend i g₀)⟩

end TruncatedDemand

section TruncationRemoval

variable {I G : Type*} [Fintype I] [Fintype G]

omit [Fintype G] in
private lemma continuous_excessDemand (E : ExchangeMarket I G) :
    Continuous (E.excessDemand) :=
  continuous_pi fun g => by
    simp_rw [E.excessDemand_eq]
    exact (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply g).comp (continuous_apply i)).sub continuous_const

/-- Truncation removal: if an allocation `x` is coordinatewise in `truncatedDemand E B j p` where
every good clears (`E.excessDemand x g ≤ 0`) and `E.totalSupply g < B`, then under positive
income, continuous utility, convex preferences, and local nonsatiation for trader `i`, `x i` is a
quasi-demand and hence maximizes on the full budget set via
`IsQuasiDemand.mem_demandSet_of_budget_pos`. -/
private lemma mem_demandSet_of_mem_truncatedDemand (E : ExchangeMarket I G)
    {B : ℝ} (hB : ∀ g, E.totalSupply g < B)
    {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) {i : I} (hinc : 0 < E.income p i)
    (hcont : ContinuousOn (E.utility i) {y | ∀ g, 0 ≤ y g})
    (hconv : HasConvexPreferences (E.utility i))
    (hlns : IsLocallyNonsatiated (E.utility i))
    {x : I → G → ℝ}
    (hdem : ∀ j, x j ∈ truncatedDemand (Icc (0 : G → ℝ) (fun _ => B))
      (fun q => E.income q j) (E.utility j) p)
    (hclear : ∀ g, E.excessDemand x g ≤ 0) :
    x i ∈ E.demandSet p i := by
  refine E.mem_demandSet.mpr (IsQuasiDemand.mem_demandSet_of_budget_pos
    ⟨⟨(hdem i).1.1.1, (hdem i).1.2⟩, fun y hy_nn hlt => ?_⟩ hp hinc hcont)
  by_contra! hy_exp
  have hxi_ltB : ∀ g, x i g < B := fun g =>
    ((single_le_sum (fun j _ => (hdem j).1.1.1 g) (mem_univ i)).trans
      (sub_nonpos.mp (E.excessDemand_eq x g ▸ hclear g))).trans_lt (hB g)
  have hseg : Continuous fun t : ℝ => (1 - t) • x i + t • y :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  obtain ⟨t, ⟨ht_pos, ht_lt⟩, hz_ltB⟩ := (Eventually.and (Ioo_mem_nhdsGT zero_lt_one) <|
    eventually_all.mpr fun g => nhdsWithin_le_nhds <|
      ((continuous_apply g).comp hseg).tendsto' 0 (x i g) (by simp)
        (isOpen_Iio.mem_nhds (hxi_ltB g))).exists
  set z : G → ℝ := (1 - t) • x i + t • y
  have hz_nn : ∀ g, 0 ≤ z g := fun g =>
    add_nonneg (mul_nonneg (by linarith) ((hdem i).1.1.1 g)) (mul_nonneg ht_pos.le (hy_nn g))
  have hz_exp : expenditure p z < E.income p i := by
    rw [expenditure_add, expenditure_smul_right, expenditure_smul_right]
    nlinarith [(hdem i).1.2]
  have hz_util : E.utility i (x i) ≤ E.utility i z :=
    (le_min le_rfl hlt.le).trans
      (hconv.quasiconcaveOn _ ⟨(hdem i).1.1.1, min_le_left _ _⟩ ⟨hy_nn, min_le_right _ _⟩
        (by linarith) ht_pos.le (by ring)).2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_iInter_of_finite fun g => isOpen_lt (continuous_apply g) continuous_const).inter
      (isOpen_lt (continuous_expenditure_right p) continuous_const)) z
    ⟨mem_iInter.mpr hz_ltB, hz_exp⟩
  obtain ⟨w, hw_nn, hw_dist, hw_lt⟩ := hlns z hz_nn r hr_pos
  have hwV := hr_sub (Metric.mem_ball.mpr ((dist_pi_lt_iff hr_pos).mpr hw_dist))
  linarith [(hdem i).2 w ⟨⟨hw_nn, fun g => (mem_iInter.mp hwV.1 g).le⟩, hwV.2.le⟩]

end TruncationRemoval

section EquilibriumExistence

variable {I G : Type*} [Fintype I] [Fintype G] [Nonempty G]

/-- **Pure-exchange variant of Arrow–Debreu equilibrium existence** (intermediate step for #8636;
[ArrowDebreu1954], §§1.3–1.5): specializes the Arrow–Debreu model to the nonnegative consumption
domain `ℝ_+^G` with no production and strictly positive endowments (`∀ i g, 0 < E.endowment i g`).
Under continuous utilities on `ℝ_+^G`, `HasConvexPreferences` (which is weaker than Assumption III.c
in §1.3.1, p. 269, since it does not require strict improvement when endpoint utilities differ), and
`IsLocallyNonsatiated` (local nonsatiation, where Assumption III.b states global nonsaturation),
there exist `p ∈ priceSimplex G` and `x` forming a free-disposal complementary-slack competitive
equilibrium `E.IsCompetitiveEquilibrium x p` (matching Conditions 3 and 4 in §1.4). -/
theorem ExchangeMarket.exists_isCompetitiveEquilibrium (E : ExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g)
    (hcont : ∀ i, ContinuousOn (E.utility i) {x | ∀ g, 0 ≤ x g})
    (hconv : ∀ i, HasConvexPreferences (E.utility i))
    (hlns : ∀ i, IsLocallyNonsatiated (E.utility i)) :
    ∃ x : I → G → ℝ, ∃ p ∈ priceSimplex G, E.IsCompetitiveEquilibrium x p := by
  let B : ℝ := 1 + ∑ g : G, E.totalSupply g
  have hB_nn : 0 ≤ B := add_nonneg zero_le_one (sum_nonneg fun g _ => E.totalSupply_nonneg g)
  let K : Set (G → ℝ) := Icc (0 : G → ℝ) (fun _ => B)
  have hK_sub : K ⊆ {x : G → ℝ | ∀ g, 0 ≤ x g} := fun _ hx => hx.1
  let D (i : I) := truncatedDemand K (fun p => E.income p i) (E.utility i)
  let Z (p : G → ℝ) := E.excessDemand '' (univ.pi fun i => D i p)
  have hD_comp (i : I) (p : G → ℝ) : IsCompact (D i p) :=
    truncatedDemand_isCompact hK_sub isCompact_Icc (hcont i) (fun q => E.income q i) p
  have hZ_ne : ∀ p ∈ priceSimplex G, (Z p).Nonempty := fun p hp =>
    Set.Nonempty.image _ <| Set.univ_pi_nonempty_iff.2 fun i =>
      truncatedDemand_nonempty hK_sub isCompact_Icc (hcont i) (m := fun q => E.income q i)
        ⟨0, ⟨le_rfl, fun _ => hB_nn⟩, (expenditure_zero_right p).trans_le (E.income_nonneg hp.1 i)⟩
  have hZ_conv : ∀ p ∈ priceSimplex G, Convex ℝ (Z p) := by
    rintro p _ _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, fun i _ =>
      truncatedDemand_convex hK_sub (convex_Icc _ _) (hconv i).quasiconcaveOn
        (fun q => E.income q i) p (hx₁ i (mem_univ i)) (hx₂ i (mem_univ i)) ha hb hab,
      funext fun g => ?_⟩
    simp only [E.excessDemand_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
      ← mul_sum]; nlinarith [congrArg (· * E.totalSupply g) hab]
  have hZ_uhc : UpperHemicontinuousOn Z (priceSimplex G) :=
    Cslib.Berge.upperHemicontinuousOn_image
      (Cslib.Berge.upperHemicontinuousOn_pi (F := D) (fun i p _ => hD_comp i p) fun i =>
        truncatedDemand_upperHemicontinuousOn hK_sub isCompact_Icc (convex_Icc _ _) (hcont i)
          ((continuous_expenditure_left (E.endowment i)).continuousOn.congr
            fun p _ => E.income_eq p i)
          ⟨le_rfl, fun _ => hB_nn⟩ fun p hp =>
            (expenditure_zero_right p).trans_lt (income_pos_of_endowment_pos E hend hp i))
      (continuous_excessDemand E)
  obtain ⟨p, hp, z, ⟨x, hx_dem, rfl⟩, hclear⟩ :=
    exists_excessDemand_le_zero_of_upperHemicontinuousOn hZ_ne
      (fun p _ => (isCompact_univ_pi fun i => hD_comp i p).image (continuous_excessDemand E))
      hZ_conv hZ_uhc fun p _ _ ⟨x, hx, hxz⟩ => hxz ▸ E.expenditure_excessDemand_le_zero fun i =>
        ⟨(hx i (mem_univ i)).1.1.1, (hx i (mem_univ i)).1.2⟩
  exact ⟨x, p, hp, ExchangeMarket.IsCompetitiveEquilibrium.of_locallyNonsatiated hlns hp.1
    (fun i => mem_demandSet_of_mem_truncatedDemand E
      (fun g => by linarith [single_le_sum (fun k _ => E.totalSupply_nonneg k) (mem_univ g)]) hp.1
      (income_pos_of_endowment_pos E hend hp i) (hcont i) (hconv i) (hlns i)
      (fun j => hx_dem j (mem_univ j)) hclear)
    hclear⟩

end EquilibriumExistence

end Cslib.GameTheory.Market
