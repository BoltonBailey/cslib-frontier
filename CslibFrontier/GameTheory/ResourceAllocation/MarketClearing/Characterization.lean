/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing.FunctionalForm
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Johari–Tsitsiklis characterization of regular smooth market-clearing mechanisms

This module completes the proof of the Johari–Tsitsiklis characterization theorem
([Johari2007], §21.3, Theorem 21.10; [JohariTsitsiklis2009]) for the class `𝒟`
(`IsRegularMarketClearing`):

1. **Competitive equilibria (Theorem 21.10(i))**: every competitive equilibrium of a surjective
   smooth market-clearing mechanism solves `SYSTEM`
   (`IsMarketCompetitiveEquilibrium.isSocialOptimum`), and every `D ∈ 𝒟` admits a competitive
   equilibrium (`IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`).
2. **Separable form and proportional allocation (Theorem 21.10(ii))**: every `D ∈ 𝒟` has the form
   `D(p, θ) = θ / B(p)` with `B : (0, ∞) → (0, ∞)` concave, strictly increasing, differentiable,
   and bijective (`IsRegularMarketClearing.exists_priceScale`), and allocates proportionally to
   bids (`IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`).
3. **Price-anticipating Nash equilibrium and optimality of proportional sharing
   (Theorem 21.10(iii), Steps 6–8)**: every `D ∈ 𝒟` has a unique Nash equilibrium
   (`IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`), its worst-case efficiency
   ratio satisfies `efficiencyRatio D ≤ 3 / 4`
   (`IsRegularMarketClearing.efficiencyRatio_le_three_fourths`), and equality holds if and only if
   `D(p, θ) = Δ * θ / p` for some `Δ > 0`
   (`IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`).

## Main definitions

* `Cslib.GameTheory.efficiencyRatio`: worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)`
  ([Johari2007], §21.3, p. 554).

## Main results

* `Cslib.GameTheory.IsMarketCompetitiveEquilibrium.isSocialOptimum`
* `Cslib.GameTheory.IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium`
* `Cslib.GameTheory.IsRegularMarketClearing.exists_priceScale`
* `Cslib.GameTheory.IsRegularMarketClearing.marketAllocation_eq_kellyAllocation`
* `Cslib.GameTheory.IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium`
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_le_three_fourths`
* `Cslib.GameTheory.IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff`

## References

* [Johari2007]
* [JohariTsitsiklis2009]
-/

public section

open Filter Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Competitive equilibrium optimality and functional-form consequences -/

/-- **First Welfare Theorem for smooth market-clearing mechanisms** ([Johari2007], §21.3,
Theorem 21.10(i)): for any smooth market-clearing mechanism `D` whose demand covers `[0, ∞)` at
every positive price, every competitive equilibrium `θ` induces an optimal solution to `SYSTEM`. -/
theorem IsMarketCompetitiveEquilibrium.isSocialOptimum {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ}
    (hce : IsMarketCompetitiveEquilibrium D G θ) (hD : IsSmoothMarketClearing D)
    (hsurj : ∀ p, 0 < p → ∀ d, 0 ≤ d → ∃ t, 0 ≤ t ∧ D p t = d)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity) :
    G.IsSocialOptimum (marketAllocation D G.capacity θ) := by
  set μ := clearingPrice D G.capacity θ
  have hμ : 0 < μ := hD.clearingPrice_pos hcard hC hce.nonneg hce.exists_ne_zero
  have hsum_d : ∑ i, marketAllocation D G.capacity θ i = G.capacity :=
    hD.sum_marketAllocation_eq hcard hC hce.nonneg hce.exists_ne_zero
  refine ⟨hD.isFeasibleAllocation_marketAllocation hcard hC hce.nonneg hce.exists_ne_zero,
    fun x hx => ?_⟩
  have hterm : ∀ i, G.utility i (x i) - μ * x i ≤
      G.utility i (marketAllocation D G.capacity θ i) -
        μ * marketAllocation D G.capacity θ i := fun i => by
    obtain ⟨t, ht0, hdt⟩ := hsurj μ hμ (x i) (hx.1 i)
    simpa only [marketAllocation_apply, hdt, μ] using hce.best_response i t ht0
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_d] at hsum
  have hcap : μ * ∑ i, x i ≤ μ * G.capacity := mul_le_mul_of_nonneg_left hx.2 hμ.le
  change ∑ i, G.utility i (x i) ≤ ∑ i, G.utility i (marketAllocation D G.capacity θ i)
  linarith

/-- **Proportional market-clearing allocation** ([Johari2007], §21.3, Eq. (21.29)): every
mechanism `D ∈ 𝒟` allocates the resource in exact proportion to the bids `θ` at market clearing,
matching `KellyGame.allocation`. -/
theorem IsRegularMarketClearing.marketAllocation_eq_kellyAllocation {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {G : KellyGame ι} (hC : 0 < G.capacity) {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hne : ∃ i, θ i ≠ 0) :
    marketAllocation D G.capacity θ = G.allocation θ := by
  have hp_pos := hD.smooth.clearingPrice_pos hcard hC hθ hne
  have hBp_eq := ((hD.clearingPrice_eq_iff_priceScale hcard hC hθ hne).1 rfl).2
  have hW_pos : 0 < ∑ i, θ i :=
    let ⟨i, hi⟩ := hne
    Finset.sum_pos' (fun j _ => hθ j) ⟨i, Finset.mem_univ _, (hθ i).lt_of_ne' hi⟩
  funext i
  rw [marketAllocation_apply, hD.demand_eq_div_priceScale hp_pos (hθ i), hBp_eq,
    KellyGame.allocation]
  field_simp [hC.ne', hW_pos.ne']

/-- **Functional form of mechanisms in `𝒟`** ([Johari2007], §21.3, Theorem 21.10(ii);
[JohariTsitsiklis2009]): for every mechanism `D ∈ 𝒟`, there exists a concave, strictly
increasing, differentiable bijection `B : (0, ∞) → (0, ∞)` such that `D(p, θ) = θ / B(p)` for all
`p > 0` and `θ ≥ 0`. -/
theorem IsRegularMarketClearing.exists_priceScale {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    ∃ B : ℝ → ℝ,
      BijOn B (Ioi 0) (Ioi 0) ∧
      ConcaveOn ℝ (Ioi 0) B ∧
      StrictMonoOn B (Ioi 0) ∧
      DifferentiableOn ℝ B (Ioi 0) ∧
      ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = θ / B p :=
  ⟨priceScale D,
    ⟨fun _ hp => hD.priceScale_pos hp,
      fun _ hp₁ _ hp₂ heq => by
        rw [← hD.invPriceScale_priceScale hp₁, ← hD.invPriceScale_priceScale hp₂, heq],
      fun μ hμ => ⟨invPriceScale D μ, (hD.invPriceScale_spec hμ).1,
        (hD.invPriceScale_spec hμ).2⟩⟩,
    hD.priceScale_concaveOn, hD.priceScale_strictMonoOn, hD.priceScale_differentiableOn,
    fun _ hp _ hθ => hD.demand_eq_div_priceScale hp hθ⟩

/-- **Existence and `SYSTEM` optimality of competitive equilibrium in `𝒟`** ([Johari2007], §21.3,
Theorem 21.10(i)): for every `D ∈ 𝒟`, `2 ≤ Fintype.card ι`, positive capacity, and admissible
utilities, there exists a competitive equilibrium `θ`, and its allocation solves `SYSTEM`. -/
theorem IsRegularMarketClearing.exists_isMarketCompetitiveEquilibrium {ι : Type*} [Fintype ι]
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι)
    {G : KellyGame ι} (hC : 0 < G.capacity) (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃ θ, IsMarketCompetitiveEquilibrium D G θ ∧
      G.IsSocialOptimum (marketAllocation D G.capacity θ) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, μ, ⟨hw, hμ_pos, hμ_price, hbr_kelly⟩, _⟩ :=
    KellyGame.exists_isCompetitiveEquilibrium (G := G) hC hU
  have hBμ_pos : 0 < priceScale D μ := hD.priceScale_pos hμ_pos
  set θ : ι → ℝ := fun i => priceScale D μ * (w i / μ)
  have hθ_nonneg : ∀ i, 0 ≤ θ i := fun i => mul_nonneg hBμ_pos.le (div_nonneg (hw i) hμ_pos.le)
  have hsum_θ : ∑ i, θ i = priceScale D μ * G.capacity := by
    have hsum_w : ∑ i, w i = μ * G.capacity := by
      rw [hμ_price, KellyGame.price, div_mul_cancel₀ _ hC.ne']
    simp only [θ, ← Finset.mul_sum, ← Finset.sum_div, hsum_w, mul_div_cancel_left₀ _ hμ_pos.ne']
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hsum_θ.symm ▸ (mul_pos hBμ_pos hC).ne')
  have hp_eq : clearingPrice D G.capacity θ = μ :=
    (hD.clearingPrice_eq_iff_priceScale hcard hC hθ_nonneg ⟨i₀, hi₀⟩).2
      ⟨hμ_pos, by rw [hsum_θ, mul_div_cancel_right₀ _ hC.ne']⟩
  have hce : IsMarketCompetitiveEquilibrium D G θ := ⟨hθ_nonneg, ⟨i₀, hi₀⟩, fun i t ht0 => by
    rw [hp_eq, hD.demand_eq_div_priceScale hμ_pos (hθ_nonneg i)]
    dsimp only [θ]
    rw [mul_div_cancel_left₀ _ hBμ_pos.ne']
    simpa only [mul_div_cancel_left₀ _ hμ_pos.ne', mul_div_cancel₀ (w i) hμ_pos.ne'] using
      hbr_kelly i (μ * D μ t) (mul_nonneg hμ_pos.le (hD.smooth.nonneg μ hμ_pos t ht0))⟩
  exact ⟨θ, hce, hce.isSocialOptimum hD.smooth hD.surjective_demand hcard hC⟩

/-! ### Step 6 of Theorem 21.10: Nash KKT conditions, existence, and uniqueness -/

section NashEquilibrium

/-- Transport of `concaveOn_payoff_nonneg` from `Fin R` to any `[Fintype ι] [DecidableEq ι]`. -/
private theorem IsRegularMarketClearing.concaveOn_payoff_nonneg_fintype
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    {i : ι} (hu : IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ}
    (hθ : ∀ j, 0 ≤ θ j) (hnz : ∃ j, j ≠ i ∧ θ j ≠ 0) :
    ConcaveOn ℝ (Ici 0) (fun t => marketPayoff D G (Function.update θ i t) i) := by
  set e := Fintype.equivFin ι
  obtain ⟨j₀, hj₀_ne, hj₀_nz⟩ := hnz
  refine (hD.concaveOn_payoff_nonneg (Fintype.card ι) hcard G.capacity hC
    (G.utility i) hu (e i) (θ ∘ e.symm) (fun r => hθ (e.symm r))
    ⟨e j₀, fun heq => hj₀_ne (e.injective heq), by simp [hj₀_nz]⟩).congr fun t (ht0 : 0 ≤ t) => ?_
  have hupd_eq : Function.update (θ ∘ e.symm) (e i) t = Function.update θ i t ∘ e.symm := by
    funext r
    by_cases hr : r = e i
    · subst hr
      simp
    · have hne : e.symm r ≠ i := fun h => hr (h ▸ (e.apply_symm_apply r).symm)
      simp [Function.update_of_ne hr, Function.update_of_ne hne]
  have h1 : ∀ j, 0 ≤ Function.update θ i t j := le_update_iff.2 ⟨ht0, fun j _ => hθ j⟩
  have h2 : ∃ j, Function.update θ i t j ≠ 0 :=
    ⟨j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩
  have hp_eq : clearingPrice D G.capacity (Function.update (θ ∘ e.symm) (e i) t) =
      clearingPrice D G.capacity (Function.update θ i t) := by
    rw [hupd_eq, hD.clearingPrice_eq_invPriceScale (θ := Function.update θ i t ∘ e.symm)
      (by simpa using hcard) hC (fun r => h1 (e.symm r))
      ⟨e j₀, by simp [Function.update_of_ne hj₀_ne, hj₀_nz]⟩,
      hD.clearingPrice_eq_invPriceScale hcard hC h1 h2]
    simp only [Function.comp_apply, e.symm.sum_comp]
  simp only [marketPayoff_apply, marketAllocation_apply, hp_eq, Function.update_self]

/-- At any Nash equilibrium of `D ∈ 𝒟`, every user faces a strictly positive sum of competing bids
(so at least two users bid strictly positively). -/
private theorem IsMarketNashEquilibrium.sum_erase_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℝ → ℝ → ℝ} {G : KellyGame ι} {θ : ι → ℝ} (hne : IsMarketNashEquilibrium D G θ)
    (hD : IsRegularMarketClearing D) (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (i : ι) : 0 < ∑ j ∈ Finset.univ.erase i, θ j := by
  refine (Finset.sum_nonneg fun j _ => hne.nonneg j).lt_of_ne (Ne.symm fun hzero => ?_)
  have hsum_eq : ∑ j, θ j = θ i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero, add_zero]
  have hθi_pos : 0 < θ i := hsum_eq ▸
    let ⟨j, hj⟩ := hne.exists_ne_zero
    Finset.sum_pos' (fun k _ => hne.nonneg k) ⟨j, Finset.mem_univ _, (hne.nonneg j).lt_of_ne' hj⟩
  set θ' := Function.update θ i (θ i / 2)
  have hθ'_nonneg : ∀ j, 0 ≤ θ' j :=
    le_update_iff.2 ⟨(half_pos hθi_pos).le, fun j _ => hne.nonneg j⟩
  have hsum_θ' : ∑ j, θ' j = θ i / 2 := by
    rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun _ z => z), hzero, add_zero]
  have hθ'_ne : ∃ j, θ' j ≠ 0 := ⟨i, by simp [θ', (half_pos hθi_pos).ne']⟩
  have halloc_θ : marketAllocation D G.capacity θ i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hne.nonneg hne.exists_ne_zero]
    simp only [KellyGame.allocation, hsum_eq, mul_div_cancel_right₀ _ hθi_pos.ne']
  have halloc_θ' : marketAllocation D G.capacity θ' i = G.capacity := by
    rw [hD.marketAllocation_eq_kellyAllocation hcard hC hθ'_nonneg hθ'_ne]
    simp only [KellyGame.allocation, hsum_θ', θ', Function.update_self,
      mul_div_cancel_right₀ _ (half_pos hθi_pos).ne']
  have hp_lt : clearingPrice D G.capacity θ' < clearingPrice D G.capacity θ := by
    rw [hD.clearingPrice_eq_invPriceScale hcard hC hθ'_nonneg hθ'_ne,
      hD.clearingPrice_eq_invPriceScale hcard hC hne.nonneg hne.exists_ne_zero, hsum_θ', hsum_eq]
    exact hD.invPriceScale_strictMonoOn (div_pos (half_pos hθi_pos) hC) (div_pos hθi_pos hC)
      (div_lt_div_of_pos_right (half_lt_self hθi_pos) hC)
  have hbr := hne.best_response i (θ i / 2) (half_pos hθi_pos).le hθ'_ne
  change marketPayoff D G θ' i ≤ marketPayoff D G θ i at hbr
  simp only [marketPayoff_apply, halloc_θ, halloc_θ'] at hbr
  nlinarith

/-- Step 6 KKT characterization of Nash equilibria for `D ∈ 𝒟` ([Johari2007], Eqs. (21.31)–(21.32),
p. 556). -/
theorem IsRegularMarketClearing.isMarketNashEquilibrium_iff_kkt
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {θ : ι → ℝ} :
    IsMarketNashEquilibrium D G θ ↔
      (∀ i, 0 ≤ θ i) ∧
      (∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j) ∧
      (∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) ≤
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) ∧
      (∀ i, 0 < G.allocation θ i →
        derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
          (1 - G.allocation θ i / G.capacity) =
        invPriceScale D ((∑ j, θ j) / G.capacity) * (1 - G.allocation θ i / G.capacity) +
          ((∑ j, θ j) / G.capacity) * deriv (invPriceScale D) ((∑ j, θ j) / G.capacity) *
            (G.allocation θ i / G.capacity)) := by
  have hΛ_diff := hD.invPriceScale_differentiableOn
  set Λ := invPriceScale D
  set C := G.capacity
  let μ := (∑ j, θ j) / C
  let lhs (i : ι) := derivWithin (G.utility i) (Ici 0) (G.allocation θ i) *
    (1 - G.allocation θ i / C)
  let rhs (i : ι) := Λ μ * (1 - G.allocation θ i / C) +
    μ * deriv Λ μ * (G.allocation θ i / C)
  have hbr_iff (i : ι) (hθ0 : ∀ j, 0 ≤ θ j) (hs : 0 < ∑ j ∈ Finset.univ.erase i, θ j) :
      (∀ t, 0 ≤ t → (∃ j, Function.update θ i t j ≠ 0) →
          marketPayoff D G (Function.update θ i t) i ≤ marketPayoff D G θ i) ↔
        lhs i ≤ rhs i ∧ (0 < G.allocation θ i → lhs i = rhs i) := by
    set s := ∑ j ∈ Finset.univ.erase i, θ j
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs.ne'
    have hW_eq : θ i + s = ∑ j, θ j := Finset.add_sum_erase Finset.univ θ (Finset.mem_univ i)
    have hW_pos : 0 < ∑ j, θ j := by linarith [hθ0 i]
    have hμ_pos : 0 < μ := div_pos hW_pos hC
    have hpay_upd (t : ℝ) (ht0 : 0 ≤ t) :
        marketPayoff D G (Function.update θ i t) i =
          G.utility i (C * t / (t + s)) - (C * t / (t + s)) * Λ ((t + s) / C) := by
      have hupd_nonneg : ∀ j, 0 ≤ Function.update θ i t j :=
        le_update_iff.2 ⟨ht0, fun j _ => hθ0 j⟩
      have hsum_upd : ∑ j, Function.update θ i t j = t + s :=
        Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun _ z => z) θ t
      have hupd_ne : ∃ j, Function.update θ i t j ≠ 0 :=
        ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
      rw [marketPayoff_apply, congrFun
        (hD.marketAllocation_eq_kellyAllocation hcard hC hupd_nonneg hupd_ne) i,
        hD.clearingPrice_eq_invPriceScale hcard hC hupd_nonneg hupd_ne]
      simp only [KellyGame.allocation, Function.update_self, hsum_upd, C, Λ]
      ring
    have hconc : ConcaveOn ℝ (Ici 0)
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C)) :=
      (hD.concaveOn_payoff_nonneg_fintype hcard hC (hU i) hθ0
        ⟨k₀, Finset.ne_of_mem_erase hk₀_mem, hk₀_nz⟩).congr fun x hx => hpay_upd x hx
    have hfrac : HasDerivAt (fun x : ℝ => C * x / (x + s)) (C * s / (θ i + s) ^ 2) (θ i) :=
      KellyGame.hasDerivAt_propAlloc (hW_eq ▸ hW_pos.ne')
    have hmaps : MapsTo (fun x : ℝ => C * x / (x + s)) (Ici 0) (Ici 0) := fun x hx =>
      div_nonneg (mul_nonneg hC.le hx) (by linarith [mem_Ici.mp hx])
    have hdΛ : HasDerivAt Λ (deriv Λ ((θ i + s) / C)) ((θ i + s) / C) :=
      ((hΛ_diff _ (hW_eq.symm ▸ hμ_pos)).differentiableAt
        (Ioi_mem_nhds (hW_eq.symm ▸ hμ_pos))).hasDerivAt
    have hd : HasDerivWithinAt
        (fun x => G.utility i (C * x / (x + s)) - (C * x / (x + s)) * Λ ((x + s) / C))
        ((lhs i - rhs i) / μ) (Ici 0) (θ i) := by
      refine (((hU i).hasDerivWithinAt (hmaps (hθ0 i))).comp (θ i) hfrac.hasDerivWithinAt hmaps
        |>.sub (hfrac.mul (hdΛ.comp (θ i)
          (((hasDerivAt_id' (θ i)).add_const s).div_const C))).hasDerivWithinAt).congr_deriv ?_
      dsimp only [Function.comp_apply, lhs, rhs, μ, KellyGame.allocation, C]
      rw [hW_eq, show s = ∑ j, θ j - θ i by linarith]
      have hC_ne : G.capacity ≠ 0 := hC.ne'
      have hW_ne : ∑ j, θ j ≠ 0 := hW_pos.ne'
      field_simp
      ring
    have hiff := hconc.isMaxOn_Ici_iff (hθ0 i) hd
    have hpos : 0 < θ i ↔ 0 < G.allocation θ i := by
      rw [KellyGame.allocation, div_pos_iff_of_pos_right hW_pos, mul_pos_iff_of_pos_left hC]
    rw [div_le_iff₀ hμ_pos, zero_mul, sub_nonpos, hpos] at hiff
    simp only [div_eq_zero_iff, hμ_pos.ne', or_false, sub_eq_zero] at hiff
    have h0 := hpay_upd (θ i) (hθ0 i)
    rw [Function.update_eq_self] at h0
    rw [← hiff, isMaxOn_iff]
    refine forall₂_congr fun t (ht : 0 ≤ t) => ?_
    rw [hpay_upd t ht, h0, imp_iff_right
      ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩]
  constructor
  · intro hne
    have herase : ∀ i, 0 < ∑ j ∈ Finset.univ.erase i, θ j :=
      fun i => hne.sum_erase_pos hD hcard hC i
    have h := fun i => (hbr_iff i hne.nonneg (herase i)).1 (hne.best_response i)
    exact ⟨hne.nonneg, herase, fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨hθ0, herase, hle, heq⟩
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      ((herase (Classical.arbitrary ι)).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ0 j)).ne'
    exact ⟨hθ0, ⟨j₀, hj₀⟩, fun i => (hbr_iff i hθ0 (herase i)).2 ⟨hle i, heq i⟩⟩

/-- `x` solves the one-dimensional complementarity problem of `g` on `[0, C]`: `x ∈ [0, C]`,
`g x ≤ 0`, and `g x = 0` whenever `x > 0` (the per-user KKT system (21.31)–(21.32)). -/
private def IsKKTPoint (g : ℝ → ℝ) (C x : ℝ) : Prop :=
  x ∈ Icc 0 C ∧ g x ≤ 0 ∧ (0 < x → g x = 0)

namespace IsKKTPoint

variable {g : ℝ → ℝ} {C x y : ℝ}

/-- For strictly decreasing `g`, the KKT point lies below every `y` with `g y < 0`. -/
private theorem le_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : g y < 0) : x ≤ y :=
  not_lt.1 fun h => by linarith [hg hy hx.1 h, hx.2.2 (hy.1.trans_lt h)]

/-- For strictly decreasing `g`, the KKT point lies strictly below every `y > 0` with `g y < 0`. -/
private theorem lt_of_neg (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hy0 : 0 < y) (hgy : g y < 0) : x < y :=
  not_le.1 fun h => by linarith [hg.antitoneOn hy hx.1 h, hx.2.2 (hy0.trans_le h)]

/-- For strictly decreasing `g`, the KKT point lies strictly above every `y` with `g y > 0`. -/
private theorem lt_of_pos (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : y ∈ Icc 0 C) (hgy : 0 < g y) : y < x :=
  not_le.1 fun h => by linarith [hg.antitoneOn hx.1 hy h, hx.2.1]

private theorem unique (hg : StrictAntiOn g (Icc 0 C)) (hx : IsKKTPoint g C x)
    (hy : IsKKTPoint g C y) : x = y := by
  have key : ∀ {a b}, IsKKTPoint g C a → IsKKTPoint g C b → a ≤ b := fun ha hb =>
    not_lt.1 fun h => by linarith [hg hb.1 ha.1 h, hb.2.1, ha.2.2 (hb.1.1.trans_lt h)]
  exact le_antisymm (key hx hy) (key hy hx)

/-- A continuous `g` on `[0, C]` with `g C < 0` has a KKT point (intermediate value theorem). -/
private theorem exists_of_continuousOn (hC : 0 ≤ C) (hcont : ContinuousOn g (Icc 0 C))
    (hgC : g C < 0) : ∃ x, IsKKTPoint g C x := by
  by_cases h0 : g 0 ≤ 0
  · exact ⟨0, ⟨le_rfl, hC⟩, h0, fun h => absurd h (lt_irrefl 0)⟩
  · obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hC hcont ⟨hgC.le, (not_le.1 h0).le⟩
    exact ⟨x, hx, hgx.le, fun _ => hgx⟩

/-- If `gap μ x` is strictly decreasing in `x ∈ [0, C]` and continuous in `μ > 0`, then the
parametric KKT solution `sol` is continuous on `(0, ∞)`. -/
private theorem continuousOn_param {gap : ℝ → ℝ → ℝ} {sol : ℝ → ℝ}
    (hsol : ∀ μ, 0 < μ → IsKKTPoint (gap μ) C (sol μ))
    (hanti : ∀ μ, 0 < μ → StrictAntiOn (gap μ) (Icc 0 C))
    (hcont : ∀ x, ContinuousOn (fun μ => gap μ x) (Ioi 0)) :
    ContinuousOn sol (Ioi 0) := fun μ₀ (hμ₀ : 0 < μ₀) => by
  have h₀ := hsol μ₀ hμ₀
  have hev (y : ℝ) {U : Set ℝ} (hU : U ∈ 𝓝 (gap μ₀ y)) : ∀ᶠ μ in 𝓝 μ₀, 0 < μ ∧ gap μ y ∈ U :=
    (eventually_gt_nhds hμ₀).and (((hcont y).continuousAt (Ioi_mem_nhds hμ₀)).eventually hU)
  refine ContinuousAt.continuousWithinAt (tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩)
  · rcases lt_or_ge b 0 with hb0 | hb0
    · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using hb0.trans_le (hsol μ hμ).1.1
    have hg₀ : 0 < gap μ₀ b := by
      linarith [hanti μ₀ hμ₀ ⟨hb0, hb.le.trans h₀.1.2⟩ h₀.1 hb, h₀.2.2 (hb0.trans_lt hb)]
    filter_upwards [hev b (Ioi_mem_nhds hg₀)] with μ ⟨hμ, hgμ⟩
    exact (hsol μ hμ).lt_of_pos (hanti μ hμ) ⟨hb0, hb.le.trans h₀.1.2⟩ hgμ
  · rcases lt_or_ge C b with hCb | hbC
    · filter_upwards [Ioi_mem_nhds hμ₀] with μ hμ using (hsol μ hμ).1.2.trans_lt hCb
    filter_upwards [hev b (Iio_mem_nhds
      ((hanti μ₀ hμ₀ h₀.1 ⟨h₀.1.1.trans hb.le, hbC⟩ hb).trans_le h₀.2.1))] with μ ⟨hμ, hgμ⟩
    exact (hsol μ hμ).lt_of_neg (hanti μ hμ) ⟨h₀.1.1.trans hb.le, hbC⟩ (h₀.1.1.trans_lt hb) hgμ

/-- Unique market-clearing scaled price `μ > 0` solving `∑ i, sol i μ = C` for a family of
strictly decreasing, continuous parametric KKT problems bracketed by `μ_lo` and `μ_hi`. -/
private theorem existsUnique_sum_eq {ι : Type*} [Fintype ι] {gap : ι → ℝ → ℝ → ℝ}
    {sol : ι → ℝ → ℝ} (hC : 0 < C)
    (hsol : ∀ i μ, 0 < μ → IsKKTPoint (gap i μ) C (sol i μ))
    (hanti : ∀ i μ, 0 < μ → StrictAntiOn (gap i μ) (Icc 0 C))
    (hμ : ∀ i {x}, x ∈ Icc 0 C → ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ → gap i μ₂ x < gap i μ₁ x)
    (hcont : ∀ i x, ContinuousOn (fun μ => gap i μ x) (Ioi 0))
    {μ_lo μ_hi : ℝ} (hμ_lo : 0 < μ_lo) (hμ_hi : 0 < μ_hi)
    (hsum_lo : C < ∑ i, sol i μ_lo) (hsum_hi : ∑ i, sol i μ_hi < C) :
    ∃! μ, 0 < μ ∧ ∑ i, sol i μ = C := by
  have hsub : uIcc μ_lo μ_hi ⊆ Ioi 0 := fun μ hμ => (lt_min hμ_lo hμ_hi).trans_le hμ.1
  obtain ⟨μs, hμs_mem, hμs : ∑ i, sol i μs = C⟩ := intermediate_value_uIcc
    (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_param (hsol i) (hanti i) (hcont i)).mono hsub)
    (Set.mem_uIcc.2 (Or.inr ⟨hsum_hi.le, hsum_lo.le⟩) : C ∈ uIcc _ _)
  have hdec : ∀ {μ₁ μ₂}, 0 < μ₁ → μ₁ < μ₂ → ∑ i, sol i μ₁ = C → ∑ i, sol i μ₂ < C :=
    fun {μ₁ μ₂} hμ₁ hlt hs => by
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ)
        (f := fun i => sol i μ₁) (by rwa [hs])
      exact hs ▸ Finset.sum_lt_sum
        (fun i _ => (hsol i μ₂ (hμ₁.trans hlt)).le_of_neg (hanti i μ₂ (hμ₁.trans hlt))
          (hsol i μ₁ hμ₁).1 ((hμ i (hsol i μ₁ hμ₁).1 hμ₁ hlt).trans_le (hsol i μ₁ hμ₁).2.1))
        ⟨i₀, Finset.mem_univ _, (hsol i₀ μ₂ (hμ₁.trans hlt)).lt_of_neg
          (hanti i₀ μ₂ (hμ₁.trans hlt)) (hsol i₀ μ₁ hμ₁).1 hi₀
          (by linarith [hμ i₀ (hsol i₀ μ₁ hμ₁).1 hμ₁ hlt, (hsol i₀ μ₁ hμ₁).2.2 hi₀])⟩
  refine ⟨μs, ⟨hsub hμs_mem, hμs⟩, fun μ ⟨hμ_pos, hsum⟩ => le_antisymm
    (not_lt.1 fun h => (hdec (hsub hμs_mem) h hμs).ne hsum)
    (not_lt.1 fun h => (hdec hμ_pos h hsum).ne hμs)⟩

end IsKKTPoint

/-- **Existence and uniqueness of the price-anticipating Nash equilibrium in `𝒟`** ([Johari2007],
§21.3, Theorem 21.10, Step 6, p. 556): for every mechanism `D ∈ 𝒟`, user type with
`2 ≤ Fintype.card ι`, positive capacity `G.capacity > 0`, and admissible utilities, there exists a
unique price-anticipating Nash equilibrium `θ`. -/
theorem IsRegularMarketClearing.existsUnique_isMarketNashEquilibrium
    {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D)
    (hcard : 2 ≤ Fintype.card ι) {G : KellyGame ι} (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    ∃! θ, IsMarketNashEquilibrium D G θ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hΛ_conv := hD.invPriceScale_convexOn
  have hΛ_diff := hD.invPriceScale_differentiableOn
  set B := priceScale D
  set Λ := invPriceScale D
  set C := G.capacity
  set gap : ι → ℝ → ℝ → ℝ := fun i μ x => derivWithin (G.utility i) (Ici 0) x * (1 - x / C) -
    (Λ μ * (1 - x / C) + μ * deriv Λ μ * (x / C))
  have hgap_anti (i : ι) {μ : ℝ} (hμ : 0 < μ) : StrictAntiOn (gap i μ) (Icc 0 C) :=
    fun x hx y hy hxy => by
      have hw : x / C < y / C := div_lt_div_of_pos_right hxy hC
      simp only [gap]
      nlinarith [mul_le_mul_of_nonneg_right ((hU i).derivWithin_antitoneOn hx.1 hy.1 hxy.le)
          (sub_nonneg.2 ((div_le_one hC).2 hy.2)),
        mul_lt_mul_of_pos_left (sub_lt_sub_left hw 1) ((hU i).derivWithin_pos hx.1),
        mul_le_mul_of_nonneg_right (hD.invPriceScale_le_mul_deriv hμ) (sub_nonneg.2 hw.le)]
  have hgap_C (i : ι) {μ : ℝ} (hμ : 0 < μ) : gap i μ C < 0 := by
    simp only [gap, div_self hC.ne', sub_self, mul_zero, mul_one, zero_add, zero_sub, neg_lt_zero]
    exact (hD.invPriceScale_spec hμ).1.trans_le (hD.invPriceScale_le_mul_deriv hμ)
  have hgap_μ (i : ι) {x : ℝ} (hx : x ∈ Icc 0 C) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hlt : μ₁ < μ₂) :
      gap i μ₂ x < gap i μ₁ x := by
    have hμ₂ := hμ₁.trans hlt
    have hPlt : μ₁ * deriv Λ μ₁ < μ₂ * deriv Λ μ₂ :=
      (mul_lt_mul_of_pos_right hlt <| pos_of_mul_pos_right
        ((hD.invPriceScale_spec hμ₁).1.trans_le
          (hD.invPriceScale_le_mul_deriv hμ₁)) hμ₁.le).trans_le <|
        mul_le_mul_of_nonneg_left
          (hΛ_conv.monotoneOn_deriv (fun z hz => hΛ_diff.differentiableAt (Ioi_mem_nhds hz))
            hμ₁ hμ₂ hlt.le) hμ₂.le
    have hδ : 0 < min (Λ μ₂ - Λ μ₁) (μ₂ * deriv Λ μ₂ - μ₁ * deriv Λ μ₁) :=
      lt_min (sub_pos.2 (hD.invPriceScale_strictMonoOn hμ₁ hμ₂ hlt)) (sub_pos.2 hPlt)
    simp only [gap]
    nlinarith [min_le_left (Λ μ₂ - Λ μ₁) (μ₂ * deriv Λ μ₂ - μ₁ * deriv Λ μ₁),
      min_le_right (Λ μ₂ - Λ μ₁) (μ₂ * deriv Λ μ₂ - μ₁ * deriv Λ μ₁),
      div_nonneg hx.1 hC.le, (div_le_one hC).2 hx.2]
  choose! sol hsol using fun i μ (hμ : 0 < μ) =>
    IsKKTPoint.exists_of_continuousOn (g := gap i μ) hC.le
      ((((hU i).continuousOn_derivWithin.mono Icc_subset_Ici_self).mul (by fun_prop)).sub
        (by fun_prop)) (hgap_C i hμ)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => derivWithin (G.utility i) (Ici 0) 0
  have hM_pos : 0 < derivWithin (G.utility i₀) (Ici 0) 0 + 1 := by
    linarith [(hU i₀).derivWithin_pos le_rfl]
  have hμ_hi := hD.priceScale_pos hM_pos
  have hsum_hi : ∑ i, sol i (B (derivWithin (G.utility i₀) (Ici 0) 0 + 1)) < C :=
    (Finset.sum_nonpos fun i _ => (hsol i _ hμ_hi).le_of_neg (hgap_anti i hμ_hi)
      ⟨le_rfl, hC.le⟩ <| by
      simp only [gap, zero_div, sub_zero, mul_one, mul_zero, add_zero, Λ,
        hD.invPriceScale_priceScale hM_pos]
      linarith [hi₀ i]).trans_lt hC
  obtain ⟨i₁, hi₁⟩ := Finite.exists_min fun i => derivWithin (G.utility i) (Ici 0) (C / 2)
  set m := derivWithin (G.utility i₁) (Ici 0) (C / 2)
  have hm : 0 < m := (hU i₁).derivWithin_pos (by positivity)
  set μ_lo := B (m / 2) / 2
  have hμ_lo : 0 < μ_lo := half_pos (hD.priceScale_pos (half_pos hm))
  have htan : -(m / 2) ≤ -Λ μ_lo + -deriv Λ μ_lo * μ_lo := by
    simpa only [Pi.neg_apply, Λ, show priceScale D (m / 2) - μ_lo = μ_lo from sub_half _,
      hD.invPriceScale_priceScale (half_pos hm)] using
      hΛ_conv.neg.le_add_mul_of_hasDerivWithinAt hμ_lo (hD.priceScale_pos (half_pos hm))
        ((hΛ_diff _ hμ_lo).differentiableAt (Ioi_mem_nhds hμ_lo)).hasDerivAt.neg.hasDerivWithinAt
  have hsum_lo : C < ∑ i, sol i μ_lo :=
    (show C ≤ Fintype.card ι * (C / 2) by
        nlinarith [show (2 : ℝ) ≤ Fintype.card ι by exact_mod_cast hcard]).trans_lt <| by
      simpa using Finset.card_mul_lt_sum Finset.univ_nonempty fun i _ =>
        (hsol i _ hμ_lo).lt_of_pos (hgap_anti i hμ_lo) ⟨by positivity, by linarith⟩ <| by
          simp only [gap, show C / 2 / C = 1 / 2 by field_simp]
          linarith [hi₁ i, (hD.invPriceScale_spec hμ_lo).1]
  obtain ⟨μs, ⟨hμs0, hμs⟩, hμs_uniq⟩ := IsKKTPoint.existsUnique_sum_eq hC hsol
    (fun i _ hμ => hgap_anti i hμ) hgap_μ
    (fun i x => continuousOn_const.sub
      (((hΛ_conv.continuousOn isOpen_Ioi).mul continuousOn_const).add
        ((continuousOn_id.mul (hΛ_conv.continuousOn_deriv_Ioi hΛ_diff)).mul continuousOn_const)))
    hμ_lo hμ_hi hsum_lo hsum_hi
  set θs : ι → ℝ := fun i => μs * sol i μs
  have hμ_θs : (∑ i, θs i) / G.capacity = μs := by
    simp only [θs, ← Finset.mul_sum, hμs, C, mul_div_cancel_right₀ _ hC.ne']
  have halloc (i : ι) : G.allocation θs i = sol i μs := by
    rw [G.allocation_eq_div_price hC.ne', KellyGame.price, hμ_θs, mul_div_cancel_left₀ _ hμs0.ne']
  refine ⟨θs, (hD.isMarketNashEquilibrium_iff_kkt hcard hC hU).2
    ⟨fun i => mul_nonneg hμs0.le (hsol i μs hμs0).1.1, fun i => by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ i), hμs]
      exact mul_pos hμs0 (sub_pos.2 ((hsol i μs hμs0).lt_of_neg (hgap_anti i hμs0)
        ⟨hC.le, le_rfl⟩ hC (hgap_C i hμs0))),
      fun i => by simpa only [halloc, hμ_θs, C, Λ] using sub_nonpos.1 (hsol i μs hμs0).2.1,
      fun i h => by
        simpa only [halloc, hμ_θs, C, Λ] using sub_eq_zero.1 ((hsol i μs hμs0).2.2 (halloc i ▸ h))⟩,
    fun θ hθ => ?_⟩
  obtain ⟨hθ0, herase, hle, heq⟩ := (hD.isMarketNashEquilibrium_iff_kkt hcard hC hU).1 hθ
  have hW : 0 < ∑ j, θ j := (herase (Classical.arbitrary ι)).trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => hθ0 j)
  have hd (i : ι) : G.allocation θ i = sol i (G.price θ) :=
    IsKKTPoint.unique (hgap_anti i (div_pos hW hC)) ⟨⟨G.allocation_nonneg hC.le hθ0 i,
      G.allocation_le_capacity hC.le hθ0 i⟩, sub_nonpos.2 (hle i), fun h => sub_eq_zero.2 (heq i h)⟩
      (hsol i _ (div_pos hW hC))
  have hμ_eq : G.price θ = μs :=
    hμs_uniq _ ⟨div_pos hW hC, by simpa only [← hd] using G.sum_allocation_eq_capacity hW.ne'⟩
  exact funext fun i => (div_eq_iff hμs0.ne').mp
    ((hμ_eq ▸ G.allocation_eq_div_price hC.ne' i).symm.trans (hμ_eq ▸ hd i)) |>.trans (mul_comm _ _)

end NashEquilibrium

/-! ### Steps 7–8 of Theorem 21.10: worst-case efficiency and optimality of proportional sharing -/

section EfficiencyOptimality

/-- Worst-case Nash-to-optimum aggregate welfare ratio `ρ(D)` of a market-clearing mechanism `D`
over all finite instances with `R ≥ 2` users, positive capacity `C > 0`, and nonnegative
admissible utilities (`IsAdmissibleUtility` with `U_r(0) ≥ 0`, [Johari2007], §21.3, p. 554). On
`IsRegularMarketClearing`, every such instance admits a unique Nash equilibrium, so the source's
`-∞` convention when an instance lacks a Nash equilibrium never triggers. -/
noncomputable def efficiencyRatio (D : ℝ → ℝ → ℝ) : ℝ :=
  sInf { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

private def efficiencyRatioSet (D : ℝ → ℝ → ℝ) : Set ℝ :=
  { ρ : ℝ | ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
    0 < G.capacity ∧
    (∀ r, IsAdmissibleUtility (G.utility r)) ∧
    (∀ r, 0 ≤ G.utility r 0) ∧
    G.IsSocialOptimum d ∧
    IsMarketNashEquilibrium D G θ ∧
    ρ = G.welfare (marketAllocation D G.capacity θ) / G.welfare d }

private theorem welfare_pos_of_isSocialOptimum {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : KellyGame ι} {d : ι → ℝ} (hd : G.IsSocialOptimum d) (hC : 0 < G.capacity)
    (hU : ∀ r, IsAdmissibleUtility (G.utility r)) (hU0 : ∀ r, 0 ≤ G.utility r 0) :
    0 < G.welfare d := by
  classical
  have hsum_d : ∑ r, d r = G.capacity :=
    hd.sum_eq_capacity fun r => (hU r).strictMonoOn.mono fun _ hz => hz.1
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_pos_of_sum_pos (s := Finset.univ) (f := d) (by rwa [hsum_d])
  unfold KellyGame.welfare
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have h0 : 0 < G.utility r₀ (d r₀) :=
    lt_of_le_of_lt (hU0 r₀) ((hU r₀).strictMonoOn le_rfl (hd.1.1 r₀) hr₀)
  have hrest : 0 ≤ ∑ r ∈ Finset.univ.erase r₀, G.utility r (d r) :=
    Finset.sum_nonneg fun r _ =>
      le_trans (hU0 r) ((hU r).strictMonoOn.monotoneOn le_rfl (hd.1.1 r) (hd.1.1 r))
  linarith

private theorem bddBelow_efficiencyRatioSet (D : ℝ → ℝ → ℝ) (hD : IsSmoothMarketClearing D) :
    BddBelow (efficiencyRatioSet D) := by
  refine ⟨0, ?_⟩
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have hfeas_ne := hD.isFeasibleAllocation_marketAllocation (by simpa using hR) hC
    hne.nonneg hne.exists_ne_zero
  have hw_ne_nonneg : 0 ≤ G.welfare (marketAllocation D G.capacity θ) :=
    Finset.sum_nonneg fun r _ => by
      have hmono := (hU r).strictMonoOn.monotoneOn le_rfl (hfeas_ne.1 r) (hfeas_ne.1 r)
      linarith [hU0 r]
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  exact div_nonneg hw_ne_nonneg (welfare_pos_of_isSocialOptimum hd hC hU hU0).le

private theorem nonempty_efficiencyRatioSet {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) :
    (efficiencyRatioSet D).Nonempty := by
  set G : KellyGame (Fin 2) := ⟨1, fun _ x => 1 * x⟩
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (G.utility r) :=
    fun _ => KellyGame.isAdmissibleUtility_linear zero_lt_one
  obtain ⟨d, hd⟩ := KellyGame.exists_isSocialOptimum (G := G) zero_le_one
    (fun r => (hU r).continuousOn.mono fun _ hz => hz.1)
  obtain ⟨θ, hne, _⟩ := hD.existsUnique_isMarketNashEquilibrium (G := G) (by decide) zero_lt_one hU
  exact ⟨_, 2, le_rfl, G, d, θ, zero_lt_one, hU, fun _ => by simp [G], hd, hne, rfl⟩

/-- Lower bound on `efficiencyRatio D`: if every admissible nonnegative instance with `R ≥ 2` and
`C > 0` satisfies `b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)` at Nash
equilibrium `θ`, then `b ≤ efficiencyRatio D`. -/
theorem IsRegularMarketClearing.le_efficiencyRatio {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {b : ℝ}
    (hb : ∀ (R : ℕ), 2 ≤ R → ∀ (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity → (∀ r, IsAdmissibleUtility (G.utility r)) → (∀ r, 0 ≤ G.utility r 0) →
      G.IsSocialOptimum d → IsMarketNashEquilibrium D G θ →
      b * G.welfare d ≤ G.welfare (marketAllocation D G.capacity θ)) :
    b ≤ efficiencyRatio D := by
  refine le_csInf (nonempty_efficiencyRatioSet hD) ?_
  rintro ρ ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  rw [le_div_iff₀ (welfare_pos_of_isSocialOptimum hd hC hU hU0)]
  exact hb R hR G d θ hC hU hU0 hd hne

/-- Upper-witness extraction from `efficiencyRatio D`: for any `t > efficiencyRatio D`, there
exists a finite admissible nonnegative instance whose Nash-to-optimum welfare ratio is strictly
below `t`. -/
theorem IsRegularMarketClearing.exists_nash_welfare_ratio_lt {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) {t : ℝ} (ht : efficiencyRatio D < t) :
    ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity ∧
      (∀ r, IsAdmissibleUtility (G.utility r)) ∧
      (∀ r, 0 ≤ G.utility r 0) ∧
      G.IsSocialOptimum d ∧
      IsMarketNashEquilibrium D G θ ∧
      G.welfare (marketAllocation D G.capacity θ) / G.welfare d < t := by
  obtain ⟨ρ, ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, rfl⟩, hlt⟩ :=
    (csInf_lt_iff (bddBelow_efficiencyRatioSet D hD.smooth) (nonempty_efficiencyRatioSet hD)).mp ht
  exact ⟨R, hR, G, d, θ, hC, hU, hU0, hd, hne, hlt⟩

/-- Step 7 of Theorem 21.10 ([Johari2007], p. 557): for every `D ∈ 𝒟` and `μ > 0`,
`efficiencyRatio D ≤ elasticityEfficiencyBound (μ * deriv Λ μ / Λ μ)`. -/
theorem IsRegularMarketClearing.efficiencyRatio_le_elasticityEfficiencyBound
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {μ : ℝ} (hμ : 0 < μ) :
    efficiencyRatio D ≤
      elasticityEfficiencyBound (μ * deriv (invPriceScale D) μ / invPriceScale D μ) := by
  set Λ := invPriceScale D
  have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
  set c := μ * deriv Λ μ / Λ μ
  have hc_ge : 1 ≤ c := (one_le_div hΛμ_pos).mpr (hD.invPriceScale_le_mul_deriv hμ)
  set s := Real.sqrt c
  have hs_ge : 1 ≤ s := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc_ge
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hμd_eq : μ * deriv Λ μ = s ^ 2 * Λ μ := by
    rw [Real.sq_sqrt (by linarith), div_mul_cancel₀ _ hΛμ_pos.ne']
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  set A := (s + 1) * Λ μ
  have hA_pos : 0 < A := by positivity
  set d₁ := 1 / (s + 1)
  obtain ⟨n, hn_gt_s, hn_gt_err⟩ : ∃ n : ℕ, s < n ∧ s ^ 4 / ε < n :=
    (exists_nat_gt (max s (s ^ 4 / ε))).imp fun _ h => max_lt_iff.mp h
  have hn1 : 1 < n := by exact_mod_cast hs_ge.trans_lt hn_gt_s
  have hn_pos : (0 : ℝ) < n := hs_pos.trans hn_gt_s
  set d := s / ((n : ℝ) * (s + 1))
  set Den := (n : ℝ) * (s + 1) - s
  have hsq_le_den : s ^ 2 ≤ Den := by
    linarith [mul_le_mul_of_nonneg_right hn_gt_s.le (by positivity : (0 : ℝ) ≤ s + 1)]
  have hden_pos : 0 < Den := (sq_pos_of_pos hs_pos).trans_le hsq_le_den
  set α := Λ μ * (1 + s ^ 3 / Den)
  have hα_pos : 0 < α := by positivity
  have hα_le_A : α ≤ A := by
    have hdiv : s ^ 3 / Den ≤ s := (div_le_iff₀ hden_pos).2 <|
      (show s ^ 3 = s * s ^ 2 by ring) ▸ mul_le_mul_of_nonneg_left hsq_le_den hs_pos.le
    exact (mul_le_mul_of_nonneg_left (by linarith) hΛμ_pos.le).trans_eq (mul_comm _ _)
  set G_inst : KellyGame (Fin (n + 1)) := KellyGame.twoTierLinearGame (0 : Fin (n + 1)) A α
  set alloc : Fin (n + 1) → ℝ := fun r => if r = 0 then d₁ else d
  set θ_inst : Fin (n + 1) → ℝ := fun r => if r = 0 then μ * d₁ else μ * d
  have hU_inst := KellyGame.twoTierLinearGame_admissible (0 : Fin (n + 1)) hA_pos hα_pos
  have hθ0_inst : ∀ r, 0 ≤ θ_inst r := fun r => by
    by_cases h : r = 0 <;> simp only [θ_inst, h, ↓reduceIte] <;> positivity
  have hnd : (n : ℝ) * d = s / (s + 1) := by rw [← mul_div_assoc, mul_div_mul_left _ _ hn_pos.ne']
  have hsum_d : d₁ + (n : ℝ) * d = 1 := by
    rw [hnd, ← add_div, add_comm, div_self (by positivity)]
  have hsum_θ_arg : μ * d₁ + ((Fintype.card (Fin (n + 1)) - 1 : ℕ) : ℝ) * (μ * d) = μ := by
    rw [Fintype.card_fin, Nat.add_sub_cancel,
      show μ * d₁ + (n : ℝ) * (μ * d) = μ * (d₁ + (n : ℝ) * d) by ring, hsum_d, mul_one]
  have hsum_θ_inst : ∑ r, θ_inst r = μ := by
    simpa [θ_inst, Fintype.card_fin] using
      (Fintype.sum_ite_mem_const ({0} : Finset (Fin (n + 1))) (μ * d₁) (μ * d)).trans (by
        simpa [Fintype.card_fin] using hsum_θ_arg)
  have halloc_eq : G_inst.allocation θ_inst = alloc := funext fun r => by
    rw [KellyGame.twoTierLinearGame_allocation_twoTier (0 : Fin (n + 1)) A α hsum_θ_arg r]
    by_cases h : r = 0 <;> simp [alloc, h, mul_div_cancel_left₀ _ hμ.ne']
  have hne_inst : IsMarketNashEquilibrium D G_inst θ_inst := by
    rw [hD.isMarketNashEquilibrium_iff_kkt (by simp; omega) zero_lt_one hU_inst]
    have hμ_eq : (∑ j, θ_inst j) / G_inst.capacity = μ := by
      simp [G_inst, KellyGame.twoTierLinearGame, hsum_θ_inst]
    have hfoc : ∀ r, derivWithin (G_inst.utility r) (Ici 0) (G_inst.allocation θ_inst r) *
          (1 - G_inst.allocation θ_inst r / G_inst.capacity) =
        Λ μ * (1 - G_inst.allocation θ_inst r / G_inst.capacity) +
          μ * deriv Λ μ * (G_inst.allocation θ_inst r / G_inst.capacity) := fun r => by
      rw [halloc_eq]
      dsimp only [G_inst, KellyGame.twoTierLinearGame, alloc]
      rw [KellyGame.derivWithin_linear (by split_ifs <;> positivity), div_one, hμd_eq]
      split_ifs
      · dsimp only [A, d₁]
        field_simp [(by positivity : s + 1 ≠ 0)]
        ring
      · dsimp only [α, d]
        field_simp [hden_pos.ne', (by positivity : s + 1 ≠ 0), hn_pos.ne']
        dsimp only [Den]
        ring
    refine ⟨hθ0_inst, fun r => ?_, fun r => by simpa only [hμ_eq, G_inst, Λ] using (hfoc r).le,
      fun r _ => by simpa only [hμ_eq, G_inst, Λ] using hfoc r⟩
    have hθ_lt : θ_inst r < μ := by
      by_cases h : r = 0 <;> simp only [θ_inst, h, ↓reduceIte, d₁, d] <;>
        exact mul_lt_of_lt_one_right hμ ((div_lt_one (by positivity)).2 (by linarith))
    linarith [Finset.add_sum_erase Finset.univ θ_inst (Finset.mem_univ r)]
  obtain ⟨hopt_inst, hopt_w⟩ :=
    KellyGame.twoTierLinearGame_isSocialOptimum (0 : Fin (n + 1)) hA_pos.le hα_le_A
  refine (csInf_le (bddBelow_efficiencyRatioSet D hD.smooth)
    ⟨n + 1, by omega, G_inst, Pi.single 0 1, θ_inst, zero_lt_one, hU_inst,
      fun _ => by simp [G_inst, KellyGame.twoTierLinearGame], hopt_inst, hne_inst, rfl⟩).trans_lt ?_
  rw [hD.marketAllocation_eq_kellyAllocation (by simp; omega) zero_lt_one hθ0_inst
    hne_inst.exists_ne_zero, halloc_eq, KellyGame.twoTierLinearGame_welfare_twoTier, hopt_w,
    elasticityEfficiencyBound_def]
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  rw [show (A * d₁ + (n : ℝ) * (α * d)) / A =
      (2 * s + 1) / (s + 1) ^ 2 + s ^ 4 / ((s + 1) ^ 2 * Den) by
    rw [show (n : ℝ) * (α * d) = α * ((n : ℝ) * d) by ring, hnd]
    dsimp only [A, d₁, α]
    field_simp
    ring]
  have h2 : (n : ℝ) ≤ (s + 1) ^ 2 * Den :=
    (le_mul_of_one_le_right hn_pos.le hs_ge).trans <| (by linarith : (n : ℝ) * s ≤ Den).trans <|
      le_mul_of_one_le_left hden_pos.le (by linarith [sq_nonneg s])
  have herr_lt : s ^ 4 / ((s + 1) ^ 2 * Den) < ε :=
    (div_lt_iff₀ (mul_pos (by positivity) hden_pos)).2 <| by
      linarith [mul_le_mul_of_nonneg_left h2 hε.le, (div_lt_iff₀ hε).1 hn_gt_err]
  linarith

/-- **Upper bound on the efficiency of mechanisms in `𝒟`** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): every regular smooth market-clearing
mechanism `D ∈ 𝒟` has worst-case price-anticipating Nash efficiency ratio at most `3 / 4`. -/
theorem IsRegularMarketClearing.efficiencyRatio_le_three_fourths {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D ≤ 3 / 4 :=
  (hD.efficiencyRatio_le_elasticityEfficiencyBound zero_lt_one).trans <|
    elasticityEfficiencyBound_le_three_fourths <|
      (one_le_div (hD.invPriceScale_spec zero_lt_one).1).2
        (hD.invPriceScale_le_mul_deriv zero_lt_one)

/-- Any mechanism `D ∈ 𝒟` of the rescaled Kelly form `D(p, θ) = Δ * θ / p` (`Δ > 0`) achieves
exact worst-case efficiency ratio `3 / 4`. -/
private theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_of_scaledKelly
    {D : ℝ → ℝ → ℝ} (hD : IsRegularMarketClearing D) {Δ : ℝ} (hΔ : 0 < Δ)
    (hD_eq : ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p) :
    efficiencyRatio D = 3 / 4 := by
  have hB_eq : ∀ p, 0 < p → priceScale D p = p / Δ := fun p hp => by
    rw [priceScale, hD_eq p hp 1 zero_le_one, mul_one, inv_div]
  have hclear_eq : ∀ {R : ℕ}, 2 ≤ R → ∀ {C : ℝ}, 0 < C →
      ∀ {θ : Fin R → ℝ}, (∀ i, 0 ≤ θ i) → (∃ i, θ i ≠ 0) →
        clearingPrice D C θ = Δ * (∑ i, θ i) / C := fun {R} hR {C} hC {θ} hθ hne => by
    have hW_pos : 0 < ∑ i, θ i :=
      let ⟨i, hi⟩ := hne
      Finset.sum_pos' (fun j _ => hθ j) ⟨i, Finset.mem_univ _, (hθ i).lt_of_ne' hi⟩
    rw [hD.clearingPrice_eq_iff_priceScale (by simpa using hR) hC hθ hne]
    refine ⟨by positivity, ?_⟩
    rw [hB_eq _ (by positivity)]
    field_simp [hΔ.ne', hC.ne']
  refine le_antisymm hD.efficiencyRatio_le_three_fourths <|
    hD.le_efficiencyRatio fun R hR G d θ hC hU hU0 hd hne => ?_
  set w : Fin R → ℝ := fun r => Δ * θ r
  have halloc_scale : ∀ (θb : Fin R → ℝ), G.allocation (fun j => Δ * θb j) = G.allocation θb := by
    intro θb
    funext r
    simp only [KellyGame.allocation, ← Finset.mul_sum]
    by_cases hW : ∑ j, θb j = 0
    · simp [hW]
    · field_simp [hΔ.ne', hW]
  have hpay_eq : ∀ (r : Fin R) (θb : Fin R → ℝ), (∀ j, 0 ≤ θb j) → (∃ j, θb j ≠ 0) →
      marketPayoff D G θb r = G.payoff (fun j => Δ * θb j) r := fun r θb hθb0 hθbne => by
    have hW_pos : 0 < ∑ i, θb i :=
      let ⟨i, hi⟩ := hθbne
      Finset.sum_pos' (fun j _ => hθb0 j) ⟨i, Finset.mem_univ _, (hθb0 i).lt_of_ne' hi⟩
    rw [marketPayoff_apply, KellyGame.payoff, halloc_scale,
      hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hθb0 hθbne,
      hclear_eq hR hC hθb0 hθbne]
    simp only [KellyGame.allocation]
    congr 1
    field_simp [hC.ne', hW_pos.ne']
  have hkelly_ne : G.IsNashEquilibrium w := by
    refine ⟨hC, fun r => mul_nonneg hΔ.le (hne.nonneg r), fun r t ht0 => ?_⟩
    obtain ⟨k₀, hk₀_mem, hk₀_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hne.sum_erase_pos hD (by simpa using hR) hC r).ne'
    have hnz_upd : ∃ j, Function.update θ r (t / Δ) j ≠ 0 :=
      ⟨k₀, by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk₀_mem), hk₀_nz]⟩
    have hbr := hne.best_response r (t / Δ) (div_nonneg ht0 hΔ.le) hnz_upd
    rw [hpay_eq r _ (le_update_iff.2 ⟨div_nonneg ht0 hΔ.le, fun j _ => hne.nonneg j⟩) hnz_upd,
      hpay_eq r θ hne.nonneg hne.exists_ne_zero] at hbr
    have hupd_w : (fun j => Δ * Function.update θ r (t / Δ) j) = Function.update w r t := by
      funext j
      by_cases hj : j = r
      · subst hj
        simp [w, mul_div_cancel₀ _ hΔ.ne']
      · simp [w, hj]
    rwa [hupd_w] at hbr
  rw [hD.marketAllocation_eq_kellyAllocation (by simpa using hR) hC hne.nonneg hne.exists_ne_zero,
    ← halloc_scale θ]
  exact hkelly_ne.three_fourths_welfare_le hU hU0 hd.1

/-- **Johari–Tsitsiklis optimality of proportional sharing** ([Johari2007], §21.3,
Theorem 21.10(iii); [JohariTsitsiklis2009]): for any regular smooth market-clearing
mechanism `D ∈ 𝒟`, its worst-case Nash efficiency ratio equals `3 / 4` if and only if `D` is
Kelly's proportional sharing mechanism up to a positive scalar factor `Δ > 0`, i.e.,
`D(p, θ) = Δ * θ / p` for all `p > 0` and `θ ≥ 0`. -/
theorem IsRegularMarketClearing.efficiencyRatio_eq_three_fourths_iff {D : ℝ → ℝ → ℝ}
    (hD : IsRegularMarketClearing D) :
    efficiencyRatio D = 3 / 4 ↔
      ∃ Δ > 0, ∀ p, 0 < p → ∀ θ, 0 ≤ θ → D p θ = Δ * θ / p := by
  refine ⟨fun heq34 => ?_, fun ⟨Δ, hΔ, hD_eq⟩ =>
    hD.efficiencyRatio_eq_three_fourths_of_scaledKelly hΔ hD_eq⟩
  have hΛ_diff := hD.invPriceScale_differentiableOn
  set Λ := invPriceScale D
  have hΨ_eq_one : ∀ μ, 0 < μ → μ * deriv Λ μ = Λ μ := fun μ hμ => by
    have hΛμ_pos : 0 < Λ μ := (hD.invPriceScale_spec hμ).1
    have hge1 : 1 ≤ μ * deriv Λ μ / Λ μ :=
      (one_le_div hΛμ_pos).2 (hD.invPriceScale_le_mul_deriv hμ)
    refine (div_eq_one_iff_eq hΛμ_pos.ne').1 <| le_antisymm (not_lt.1 fun hgt1 => ?_) hge1
    have hlt := elasticityEfficiencyBound_strictAntiOn le_rfl hge1 hgt1
    rw [elasticityEfficiencyBound_one] at hlt
    linarith [hD.efficiencyRatio_le_elasticityEfficiencyBound hμ]
  set q : ℝ → ℝ := fun μ => Λ μ / μ
  have hq_deriv_zero : EqOn (deriv q) 0 (Ioi 0) := fun μ (hμ : 0 < μ) => by
    have hdΛ := ((hΛ_diff μ hμ).differentiableAt (Ioi_mem_nhds hμ)).hasDerivAt
    have hdq : HasDerivAt q ((deriv Λ μ * μ - Λ μ * 1) / μ ^ 2) μ :=
      hdΛ.div (hasDerivAt_id' μ) hμ.ne'
    rw [hdq.deriv, Pi.zero_apply, show deriv Λ μ * μ - Λ μ * 1 = 0 by linarith [hΨ_eq_one μ hμ],
      zero_div]
  have hq_diff : DifferentiableOn ℝ q (Ioi 0) :=
    hΛ_diff.div differentiableOn_id fun μ hμ => (mem_Ioi.1 hμ).ne'
  set Δ := Λ 1
  have hΔ_pos : 0 < Δ := (hD.invPriceScale_spec zero_lt_one).1
  have hΛ_lin : ∀ μ, 0 < μ → Λ μ = Δ * μ := fun μ hμ => by
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hq_diff
      hq_deriv_zero hμ (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
    exact (div_eq_iff hμ.ne').1 (by simpa only [q, div_one] using hconst)
  refine ⟨Δ, hΔ_pos, fun p hp θ hθ => ?_⟩
  have hBp : priceScale D p = p / Δ := by
    have h1 := hΛ_lin (priceScale D p) (hD.priceScale_pos hp)
    dsimp only [Λ] at h1
    rw [hD.invPriceScale_priceScale hp] at h1
    field_simp [hΔ_pos.ne']
    linarith
  rw [hD.demand_eq_div_priceScale hp hθ, hBp]
  field_simp [hp.ne', hΔ_pos.ne']

end EfficiencyOptimality

end Cslib.GameTheory
