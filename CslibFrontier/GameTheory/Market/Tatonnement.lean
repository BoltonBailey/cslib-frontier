/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Market regularization and projected discrete tâtonnement for WGS economies

In general WGS exchange markets exact equilibrium prices can be irrational, so polynomial-time
algorithms target multiplicative approximate equilibria ([CodenottiVaradarajan2007], Section 6.1.3,
Definition 6.1, p. 138). Following Codenotti, McCune, and Varadarajan
[CodenottiMcCuneVaradarajan2005] as presented in [CodenottiVaradarajan2007], Section 6.3.1,
pp. 143–148 and Exercises 6.4–6.5, p. 158, this module formalizes the complete regularization and
discrete-tâtonnement pipeline:

1. **Approximate demand and approximate equilibria (`Definition 6.1`, p. 138; `Exercise 6.5`,
   p. 158):** `IsApproxDemand`, `ExchangeMarket.IsStrongApproxEquilibrium`,
   `ExchangeMarket.IsWeakApproxEquilibrium`, and the relative price-spread guarantee
   `ExchangeMarket.isWeakApproxEquilibrium_of_priceRatio_le` (**Exercise 6.5**).
2. **Unit-supply rescaling `M → M'` (`Lemma 6.5`, p. 143):** `ExchangeMarket.unitRescale` normalizes
   every good's aggregate supply to `1` while preserving `μ`-approximate demands, weak
   `μ`-approximate equilibria, and weak gross substitutability.
3. **Phantom Cobb–Douglas regularization `M' → M̂` (`Lemma 6.6`, pp. 143–144; `Exercise 6.4`,
   p. 158):** adjoining an extra trader `none` with uniform endowment `(η, …, η)` (`0 < η ≤ 1`) and
   uniform Cobb–Douglas utility guarantees:
   * `(1)` existence of a positive Walrasian equilibrium in `Δ = [η/(2n), 1]^G` via the
     Gale–Nikaido–Debreu lemma on a trimmed price simplex
     (`exists_mem_tatonnementBox_isWalrasianEquilibrium`),
   * `(2)` equilibrium price-ratio bound `p j / p k ≤ 2n / η`
     (`priceRatio_le_of_isWalrasianEquilibrium_phantomExcessDemand`),
   * `(3)` transfer of weak `μ`-approximate equilibria on `M̂` to weak `μ(1 + η)`-approximate
     equilibria on `M'` (`isWeakApproxEquilibrium_of_withPhantomTrader`), and
   * `(4)` preservation of WGS (`isWeakGrossSubstitutes_phantomExcessDemand`).
   (Note the printed typo in Exercise 6.4 on p. 158 referring to "Lemma 6.5" instead of Lemma 6.6;
   p. 144 explicitly defers parts `(2)`–`(4)` of Lemma 6.6 to Exercise 6.4.)
4. **Quantitative separating hyperplane and `ℓ_2` bound (`Lemma 6.7` & `Lemma 6.8`, pp. 145–147):**
   for `0 < ε ≤ 1` and `p ∈ Δ⁺ = [η/(4n), 1 + η/(4n)]^G` not a weak `(1 + ε)`-approximate
   equilibrium of `M̂`, every equilibrium `p̂ ∈ Δ` satisfies
   `expenditure p̂ (Z p) ≥ δ = ε^2 η^2 / (144 n^4)` (`expenditure_phantomExcessDemand_ge_delta`),
   and `∑ g, (Z p g)^2 ≤ (12 n^2 / η)^2` (`sum_sq_phantomExcessDemand_le`).
5. **Projected discrete tâtonnement convergence (`Theorem 6.9` & `Theorem 6.10`, pp. 147–148):**
   iterating `tatonnementStep` from any `p₀ ∈ Δ` decreases `∑ g, (p*_g - p_g)^2` by at least
   `μ = min((δ / (12 n^2 / η))^2, (η / (4n))^2)` at every non-equilibrium step, visiting `Δ⁺` at a
   weak `(1 + ε)`-approximate equilibrium of `M̂` within `⌊n / μ⌋` iterations
   (`exists_le_tatonnementIter_isWeakApproxEquilibrium`), and transferring back via `η = ε / 3` to
   the original WGS market `M` (`exists_weakApproxEquilibrium_of_wgs_oracle`).

`ExchangeMarket.utility` is an arbitrary function, so assumptions on utilities are hypotheses of the
theorems. Exercise 6.5, Lemma 6.7 and Theorems 6.9 and 6.10 assume that every utility is nonnegative
on nonnegative bundles and ray-concave (`IsRayConcave`); Cobb–Douglas utilities satisfy both.

## Main definitions

* `Cslib.GameTheory.Market.IsApproxDemand`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsStrongApproxEquilibrium`,
  `Cslib.GameTheory.Market.ExchangeMarket.IsWeakApproxEquilibrium`: multiplicative `μ ≥ 1`
  approximate demand and market equilibria ([CodenottiVaradarajan2007], Definition 6.1, p. 138).
* `Cslib.GameTheory.Market.ExchangeMarket.unitRescale`,
  `Cslib.GameTheory.Market.ExchangeMarket.withPhantomTrader`,
  `Cslib.GameTheory.Market.phantomDemand`, `Cslib.GameTheory.Market.phantomExcessDemand`:
  market normalizations `M → M' → M̂` ([CodenottiVaradarajan2007], Section 6.3.1, pp. 143–144).
* `Cslib.GameTheory.Market.tatonnementBox`, `Cslib.GameTheory.Market.tatonnementOuterBox`,
  `Cslib.GameTheory.Market.projectTatonnementBox`, `Cslib.GameTheory.Market.tatonnementStep`,
  `Cslib.GameTheory.Market.tatonnementIter`: price boxes `Δ`, `Δ⁺` and projected discrete
  tâtonnement dynamics ([CodenottiVaradarajan2007], p. 144).

## Main results

* `Cslib.GameTheory.Market.ExchangeMarket.isWeakApproxEquilibrium_of_priceRatio_le`:
  **Exercise 6.5** (for nonnegative ray-concave utilities, bounded relative price spread implies
  weak `(1 + ε)`-approximate equilibrium).
* `Cslib.GameTheory.Market.ExchangeMarket.isApproxDemand_unitRescale_iff`,
  `Cslib.GameTheory.Market.ExchangeMarket.isWeakApproxEquilibrium_unitRescale_iff`,
  `Cslib.GameTheory.Market.isWeakGrossSubstitutes_unitRescale`: **Lemma 6.5** `(i)`–`(iii)`.
* `Cslib.GameTheory.Market.exists_mem_tatonnementBox_isWalrasianEquilibrium`,
  `Cslib.GameTheory.Market.priceRatio_le_of_isWalrasianEquilibrium_phantomExcessDemand`,
  `Cslib.GameTheory.Market.ExchangeMarket.isWeakApproxEquilibrium_of_withPhantomTrader`,
  `Cslib.GameTheory.Market.isWeakGrossSubstitutes_phantomExcessDemand`: **Lemma 6.6** `(1)`–`(4)`
  and **Exercise 6.4**.
* `Cslib.GameTheory.Market.expenditure_phantomExcessDemand_ge_delta`: **Lemma 6.7**.
* `Cslib.GameTheory.Market.sum_sq_phantomExcessDemand_le`: **Lemma 6.8**.
* `Cslib.GameTheory.Market.exists_le_tatonnementIter_sep_lt`,
  `Cslib.GameTheory.Market.exists_le_tatonnementIter_isWeakApproxEquilibrium`,
  `Cslib.GameTheory.Market.exists_weakApproxEquilibrium_of_wgs_oracle`,
  `Cslib.GameTheory.Market.CobbDouglasExchangeMarket.exists_weakApproxEquilibrium_tatonnement`:
  **Theorem 6.9**, the excess-demand oracle iteration guarantee of **Theorem 6.10**, and its
  direct specialization to Cobb–Douglas exchange markets.

## References

* [CodenottiMcCuneVaradarajan2005] (primary PDF unverified; cited via [CodenottiVaradarajan2007])
* [CodenottiVaradarajan2007], Sections 6.1.3, 6.3.1, 6.7, and Exercises 6.4–6.5, pp. 138,
  143–148, 156, 158
-/

public section

namespace Cslib.GameTheory.Market

open Finset
open scoped BigOperators

/-! ### Multiplicative `μ`-approximate demand and approximate equilibria (`Definition 6.1`) -/

section ApproxEquilibrium

variable {I G : Type*} [Fintype G]

/-- Bundle `x` is a **`μ`-approximate demand** (`μ ≥ 1`) of a trader with utility `u` and endowment
`w` at prices `p` ([CodenottiVaradarajan2007], Definition 6.1, p. 138) if `x ≥ 0`,
`expenditure p x ≤ μ * expenditure p w`, and `u y ≤ μ * u x` for every bundle `y ≥ 0` affordable
within `expenditure p w` (equivalent to `u x ≥ (1 / μ) u*` whenever the maximum utility `u*` is
attained). -/
@[expose] def IsApproxDemand (u : (G → ℝ) → ℝ) (μ : ℝ) (p w x : G → ℝ) : Prop :=
  1 ≤ μ ∧ (∀ g, 0 ≤ x g) ∧ expenditure p x ≤ μ * expenditure p w ∧
    ∀ y : G → ℝ, IsBudgetFeasible p (expenditure p w) y → u y ≤ μ * u x

private theorem expenditure_le_mul_of_le {G : Type*} [Fintype G] {p q x : G → ℝ} {c : ℝ}
    (hpq : ∀ g, p g ≤ c * q g) (hx : ∀ g, 0 ≤ x g) :
    expenditure p x ≤ c * expenditure q x := by
  simp only [expenditure_eq_sum, mul_sum, ← mul_assoc]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hpq g) (hx g)

private theorem mul_expenditure_le_of_le {G : Type*} [Fintype G] {p q x : G → ℝ} {c : ℝ}
    (hpq : ∀ g, c * q g ≤ p g) (hx : ∀ g, 0 ≤ x g) :
    c * expenditure q x ≤ expenditure p x := by
  simp only [expenditure_eq_sum, mul_sum, ← mul_assoc]
  exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hpq g) (hx g)

private theorem expenditure_div_left {G : Type*} [Fintype G] (p W z : G → ℝ) :
    expenditure (fun g => p g / W g) z = expenditure p (fun g => z g / W g) := by
  simp only [expenditure_eq_sum]
  exact sum_congr rfl fun g _ => by ring

private theorem expenditure_div_mul_self {G : Type*} [Fintype G] {W p z : G → ℝ}
    (hW : ∀ g, 0 < W g) :
    expenditure (fun g => p g / W g) (fun g => W g * z g) = expenditure p z := by
  simp only [expenditure_eq_sum]
  exact sum_congr rfl fun g _ => by field_simp [(hW g).ne']

/-- When an exact Marshallian demand bundle `xStar ∈ demandSet u p (expenditure p w)` exists,
`IsApproxDemand` matches the `u x ≥ (1 / μ) u(xStar)` formulation of [CodenottiVaradarajan2007],
Definition 6.1, p. 138. -/
theorem isApproxDemand_iff_of_mem_demandSet {u : (G → ℝ) → ℝ} {μ : ℝ} {p w x xStar : G → ℝ}
    (hxStar : xStar ∈ demandSet u p (expenditure p w)) :
    IsApproxDemand u μ p w x ↔
      1 ≤ μ ∧ (∀ g, 0 ≤ x g) ∧ expenditure p x ≤ μ * expenditure p w ∧
        (1 / μ) * u xStar ≤ u x := by
  rw [mem_demandSet] at hxStar
  simp only [one_div]
  exact ⟨fun ⟨hμ, hx_nn, hexp, hopt⟩ =>
      ⟨hμ, hx_nn, hexp, (inv_mul_le_iff₀ (by linarith)).2 (hopt xStar hxStar.1)⟩,
    fun ⟨hμ, hx_nn, hexp, hge⟩ =>
      ⟨hμ, hx_nn, hexp, fun y hy => (hxStar.2 y hy).trans ((inv_mul_le_iff₀ (by linarith)).1 hge)⟩⟩

theorem IsApproxDemand.of_mem_demandSet {u : (G → ℝ) → ℝ} {p w x : G → ℝ}
    (hx : x ∈ demandSet u p (expenditure p w)) :
    IsApproxDemand u 1 p w x := by
  rw [mem_demandSet] at hx
  exact ⟨le_rfl, hx.1.1, by simpa only [one_mul] using hx.1.2,
    fun y hy => by simpa only [one_mul] using hx.2 y hy⟩

theorem IsApproxDemand.mono {u : (G → ℝ) → ℝ} {μ μ' : ℝ} {p w x : G → ℝ}
    (h : IsApproxDemand u μ p w x) (hμμ' : μ ≤ μ')
    (hp : ∀ g, 0 ≤ p g) (hw : ∀ g, 0 ≤ w g) (hux : 0 ≤ u x) :
    IsApproxDemand u μ' p w x :=
  ⟨h.1.trans hμμ', h.2.1,
    h.2.2.1.trans (mul_le_mul_of_nonneg_right hμμ' (expenditure_nonneg hp hw)),
    fun y hy => (h.2.2.2 y hy).trans (mul_le_mul_of_nonneg_right hμμ' hux)⟩

/-- Utility function `u` is **subhomogeneous from `0`** on `ℝ_+^G` if scaling down any nonnegative
bundle by `c ∈ (0, 1]` scales utility by at least `c` (`c * u b ≤ u (c • b)`). Every concave
function on `ℝ_+^G` with `0 ≤ u 0` (the standing assumption of [CodenottiVaradarajan2007],
Section 6.1.1, p. 136) and every homogeneous-of-degree-`1` function (such as `cobbDouglasUtility`)
satisfies this property. -/
@[expose] def IsRayConcave (u : (G → ℝ) → ℝ) : Prop :=
  ∀ ⦃b : G → ℝ⦄, (∀ g, 0 ≤ b g) → ∀ ⦃c : ℝ⦄, 0 < c → c ≤ 1 → c * u b ≤ u (c • b)

omit [Fintype G] in
theorem IsRayConcave.of_concaveOn {u : (G → ℝ) → ℝ}
    (hconc : ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} u) (hu0 : 0 ≤ u 0) :
    IsRayConcave u := by
  intro b hb c hc0 hc1
  have hcomb := hconc.2 hb (show (0 : G → ℝ) ∈ _ from fun _ => le_rfl)
    hc0.le (sub_nonneg.2 hc1) (by ring)
  simp only [smul_zero, add_zero, smul_eq_mul] at hcomb
  nlinarith

theorem isRayConcave_cobbDouglasUtility {α : G → ℝ} (hα_sum : ∑ g : G, α g = 1) :
    IsRayConcave (cobbDouglasUtility α) :=
  fun _ hb _ hc0 _ => (cobbDouglasUtility_smul hα_sum hb hc0).ge

namespace ExchangeMarket

variable [Fintype I] (E : ExchangeMarket I G)

/-- A strictly positive price vector `p` (`∀ g, 0 < p g`) is a **strong `μ`-approximate
equilibrium** (`μ ≥ 1`) of `E` ([CodenottiVaradarajan2007], Definition 6.1, p. 138) if every trader
receives an exact Marshallian demand bundle at `p` and aggregate demand of each good is at most
`μ * E.totalSupply g`. -/
@[expose] def IsStrongApproxEquilibrium (μ : ℝ) (p : G → ℝ) : Prop :=
  1 ≤ μ ∧ (∀ g, 0 < p g) ∧ ∃ x : I → G → ℝ,
    (∀ i, x i ∈ E.demandSet p i) ∧ ∀ g : G, ∑ i : I, x i g ≤ μ * E.totalSupply g

/-- A strictly positive price vector `p` (`∀ g, 0 < p g`) is a **weak `μ`-approximate
equilibrium** (`μ ≥ 1`) of `E` ([CodenottiVaradarajan2007], Definition 6.1, p. 138) if every trader
receives a `μ`-approximate demand bundle at `p` and aggregate demand of each good is at most
`μ * E.totalSupply g`. -/
@[expose] def IsWeakApproxEquilibrium (μ : ℝ) (p : G → ℝ) : Prop :=
  1 ≤ μ ∧ (∀ g, 0 < p g) ∧ ∃ x : I → G → ℝ,
    (∀ i, IsApproxDemand (E.utility i) μ p (E.endowment i) (x i)) ∧
      ∀ g : G, ∑ i : I, x i g ≤ μ * E.totalSupply g

theorem IsStrongApproxEquilibrium.isWeakApproxEquilibrium {E : ExchangeMarket I G}
    {μ : ℝ} {p : G → ℝ} (h : E.IsStrongApproxEquilibrium μ p)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b) :
    E.IsWeakApproxEquilibrium μ p := by
  obtain ⟨hμ, hp, x, hdem, hsup⟩ := h
  refine ⟨hμ, hp, x, fun i => ?_, hsup⟩
  have h1 := IsApproxDemand.of_mem_demandSet (E.income_eq _ _ ▸ (E.mem_demandSet).1 (hdem i))
  exact h1.mono hμ (fun g => (hp g).le) (E.endowment_nonneg i) (hu_nn i (x i) h1.2.1)

theorem IsWeakApproxEquilibrium.mono {E : ExchangeMarket I G} {μ μ' : ℝ} {p : G → ℝ}
    (h : E.IsWeakApproxEquilibrium μ p) (hμμ' : μ ≤ μ')
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b) :
    E.IsWeakApproxEquilibrium μ' p := by
  obtain ⟨hμ, hp, x, hdem, hsup⟩ := h
  exact ⟨hμ.trans hμμ', hp, x, fun i => (hdem i).mono hμμ' (fun g => (hp g).le)
      (E.endowment_nonneg i) (hu_nn i (x i) (hdem i).2.1),
    fun g => (hsup g).trans (mul_le_mul_of_nonneg_right hμμ' (E.totalSupply_nonneg g))⟩

/-- **NRTV Exercise 6.5** ([CodenottiVaradarajan2007], p. 158; used in Lemma 6.7, p. 146): if
the utilities of `E` are nonnegative and ray-concave (`IsRayConcave`), `(xHat, pHat)` is a positive
competitive equilibrium of `E` (`pHat > 0`), `p > 0`, `0 ≤ ε`, and all pairwise relative price
ratios satisfy `p j / pHat j ≤ (1 + ε / 3) * (p k / pHat k)`, then `p` is a weak
`(1 + ε)`-approximate equilibrium of `E` (in fact weak `(1 + ε / 3)`-approximate). Ray-concavity
cannot be dropped: a utility may jump just outside the budget set at `pHat`. -/
theorem isWeakApproxEquilibrium_of_priceRatio_le {xHat : I → G → ℝ} {pHat p : G → ℝ} {ε : ℝ}
    (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    (heq : E.IsCompetitiveEquilibrium xHat pHat)
    (hpHat : ∀ g, 0 < pHat g) (hp : ∀ g, 0 < p g) (hε : 0 ≤ ε)
    (hratio : ∀ j k : G, p j / pHat j ≤ (1 + ε / 3) * (p k / pHat k)) :
    E.IsWeakApproxEquilibrium (1 + ε) p := by
  suffices h3 : E.IsWeakApproxEquilibrium (1 + ε / 3) p from
    h3.mono (by linarith) hu_nn
  have hμ : 1 ≤ 1 + ε / 3 := by linarith
  have hp_nn : ∀ g, 0 ≤ p g := fun g => (hp g).le
  rcases isEmpty_or_nonempty G with hEmpty | hNonempty
  · refine ⟨hμ, hp, xHat, fun i => ⟨hμ, fun g => isEmptyElim g, by simp [expenditure_eq_sum],
      fun y _ => ?_⟩, fun g => isEmptyElim g⟩
    obtain rfl : y = xHat i := funext isEmptyElim
    exact le_mul_of_one_le_left (hu_nn i (xHat i) isEmptyElim) hμ
  · obtain ⟨gMin, hgMin⟩ := Finite.exists_min (fun g => p g / pHat g)
    obtain ⟨gMax, hgMax⟩ := Finite.exists_max (fun g => p g / pHat g)
    set αMin := p gMin / pHat gMin
    set αMax := p gMax / pHat gMax
    have hαMin_pos : 0 < αMin := div_pos (hp gMin) (hpHat gMin)
    set r := αMax / αMin
    have hr_ge_1 : 1 ≤ r := (one_le_div hαMin_pos).2 (hgMin gMax)
    have hr_pos : 0 < r := by linarith
    have hr_le : r ≤ 1 + ε / 3 := (div_le_iff₀ hαMin_pos).2 (hratio gMax gMin)
    have hp_le_max : ∀ g, p g ≤ αMax * pHat g :=
      fun g => (div_le_iff₀ (hpHat g)).1 (hgMax g)
    have hp_ge_min : ∀ g, αMin * pHat g ≤ p g :=
      fun g => (le_div_iff₀ (hpHat g)).1 (hgMin g)
    refine ⟨hμ, hp, xHat, fun i => ?_, fun g =>
      (heq.isFeasibleAllocation.2 g).trans (le_mul_of_one_le_left (E.totalSupply_nonneg g) hμ)⟩
    have hdem_i := (E.mem_demandSet).1 (heq.2.1 i)
    rw [E.income_eq, Market.mem_demandSet] at hdem_i
    have hx_nn : ∀ g, 0 ≤ xHat i g := hdem_i.1.1
    have hexp_p : expenditure p (xHat i) ≤ (1 + ε / 3) * expenditure p (E.endowment i) := by
      have h1 := expenditure_le_mul_of_le hp_le_max hx_nn
      have h2 := mul_expenditure_le_of_le hp_ge_min (E.endowment_nonneg i)
      have hr_eq : αMax = r * αMin := (div_mul_cancel₀ αMax hαMin_pos.ne').symm
      calc expenditure p (xHat i)
          ≤ r * (αMin * expenditure pHat (xHat i)) := h1.trans_eq (by rw [hr_eq, mul_assoc])
        _ ≤ r * (αMin * expenditure pHat (E.endowment i)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdem_i.1.2 hαMin_pos.le) hr_pos.le
        _ ≤ r * expenditure p (E.endowment i) := mul_le_mul_of_nonneg_left h2 hr_pos.le
        _ ≤ (1 + ε / 3) * expenditure p (E.endowment i) :=
            mul_le_mul_of_nonneg_right hr_le (expenditure_nonneg hp_nn (E.endowment_nonneg i))
    refine ⟨hμ, hx_nn, hexp_p, fun y hy => ?_⟩
    -- Scale `y` by `r⁻¹ ∈ (0, 1]` so it becomes affordable under `pHat`.
    have hy_scaled_feas :
        Market.IsBudgetFeasible pHat (expenditure pHat (E.endowment i)) (r⁻¹ • y) := by
      refine ⟨fun g => mul_nonneg (inv_pos.2 hr_pos).le (hy.1 g), ?_⟩
      rw [expenditure_smul_right, inv_mul_le_iff₀ hr_pos, div_mul_eq_mul_div,
        le_div_iff₀' hαMin_pos]
      exact (mul_expenditure_le_of_le hp_ge_min hy.1).trans
        (hy.2.trans (expenditure_le_mul_of_le hp_le_max (E.endowment_nonneg i)))
    exact ((inv_mul_le_iff₀ hr_pos).1
      ((hray i hy.1 (inv_pos.2 hr_pos) (inv_le_one_of_one_le₀ hr_ge_1)).trans
        (hdem_i.2 _ hy_scaled_feas))).trans
      (mul_le_mul_of_nonneg_right hr_le (hu_nn i (xHat i) hx_nn))

end ExchangeMarket

end ApproxEquilibrium

/-! ### Unit-supply market rescaling `M → M'` (`Lemma 6.5`) -/

section UnitRescale

variable {I G : Type*} [Fintype I] [Fintype G]

namespace ExchangeMarket

/-- **Unit-supply rescaling `M → M'`** ([CodenottiVaradarajan2007], Section 6.3.1, p. 143):
normalizes trader endowments by `W_g = E.totalSupply g` and rescales bundle coordinates in each
trader's utility function by `W_g` so that `totalSupply g = 1` for positively supplied goods. -/
noncomputable def unitRescale (E : ExchangeMarket I G) : ExchangeMarket I G where
  endowment i g := E.endowment i g / E.totalSupply g
  utility i b := E.utility i (fun g => E.totalSupply g * b g)
  endowment_nonneg i g := div_nonneg (E.endowment_nonneg i g) (E.totalSupply_nonneg g)

omit [Fintype G] in
@[simp] theorem unitRescale_endowment (E : ExchangeMarket I G) (i : I) (g : G) :
    E.unitRescale.endowment i g = E.endowment i g / E.totalSupply g := by rfl

omit [Fintype G] in
@[simp] theorem unitRescale_utility (E : ExchangeMarket I G) (i : I) (b : G → ℝ) :
    E.unitRescale.utility i b = E.utility i (fun g => E.totalSupply g * b g) := by rfl

omit [Fintype G] in
theorem unitRescale_totalSupply (E : ExchangeMarket I G) {g : G} (hW : 0 < E.totalSupply g) :
    E.unitRescale.totalSupply g = 1 := by
  rw [totalSupply_eq_sum, sum_congr rfl fun i _ => E.unitRescale_endowment i g, ← sum_div,
    ← totalSupply_eq_sum, div_self hW.ne']

private theorem isBudgetFeasible_unitRescale_iff (E : ExchangeMarket I G)
    (hW : ∀ g, 0 < E.totalSupply g) (p : G → ℝ) (i : I) (b : G → ℝ) :
    Market.IsBudgetFeasible p (E.unitRescale.income p i) b ↔
      Market.IsBudgetFeasible (fun g => p g / E.totalSupply g)
        (E.income (fun g => p g / E.totalSupply g) i) (fun g => E.totalSupply g * b g) := by
  have hendow : expenditure (fun g => p g / E.totalSupply g) (E.endowment i) =
      expenditure p (E.unitRescale.endowment i) :=
    expenditure_div_left p E.totalSupply (E.endowment i)
  simp only [Market.IsBudgetFeasible, ExchangeMarket.income_eq,
    expenditure_div_mul_self hW, hendow]
  exact and_congr
    ⟨fun hb g => mul_nonneg (hW g).le (hb g),
      fun hb g => nonneg_of_mul_nonneg_right (hb g) (hW g)⟩
    Iff.rfl

private theorem forall_isBudgetFeasible_unitRescale_iff (E : ExchangeMarket I G)
    (hW : ∀ g, 0 < E.totalSupply g) (p : G → ℝ) (i : I) (P : (G → ℝ) → Prop) :
    (∀ y, Market.IsBudgetFeasible p (E.unitRescale.income p i) y →
        P (fun g => E.totalSupply g * y g)) ↔
      ∀ y, Market.IsBudgetFeasible (fun g => p g / E.totalSupply g)
        (E.income (fun g => p g / E.totalSupply g) i) y → P y := by
  refine ⟨fun h y hy => ?_, fun h y hy => h _ ((E.isBudgetFeasible_unitRescale_iff hW p i y).1 hy)⟩
  have hrec : (fun g => E.totalSupply g * (y g / E.totalSupply g)) = y :=
    funext fun g => mul_div_cancel₀ _ (hW g).ne'
  exact hrec ▸ h (fun g => y g / E.totalSupply g)
    ((E.isBudgetFeasible_unitRescale_iff hW p i _).2 (hrec.symm ▸ hy))

/-- **Lemma 6.5 (i)** ([CodenottiVaradarajan2007], p. 143): `b` is a `μ`-approximate demand at
prices `p` for trader `i` in `E.unitRescale` if and only if `(fun g => E.totalSupply g * b g)` is a
`μ`-approximate demand at prices `(fun g => p g / E.totalSupply g)` in `E`. -/
theorem isApproxDemand_unitRescale_iff (E : ExchangeMarket I G)
    (hW : ∀ g, 0 < E.totalSupply g) (μ : ℝ) (p : G → ℝ) (i : I) (b : G → ℝ) :
    IsApproxDemand (E.unitRescale.utility i) μ p (E.unitRescale.endowment i) b ↔
      IsApproxDemand (E.utility i) μ (fun g => p g / E.totalSupply g) (E.endowment i)
        (fun g => E.totalSupply g * b g) := by
  have hendow : expenditure (fun g => p g / E.totalSupply g) (E.endowment i) =
      expenditure p (E.unitRescale.endowment i) :=
    expenditure_div_left p E.totalSupply (E.endowment i)
  simp only [IsApproxDemand, unitRescale_utility, ← E.income_eq, ← E.unitRescale.income_eq]
  rw [E.forall_isBudgetFeasible_unitRescale_iff hW p i (P := fun y => E.utility i y ≤ _)]
  simp only [ExchangeMarket.income_eq, expenditure_div_mul_self hW, hendow]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun hb g => mul_nonneg (hW g).le (hb g),
      fun hb g => nonneg_of_mul_nonneg_right (hb g) (hW g)⟩

/-- **Lemma 6.5 (ii)** ([CodenottiVaradarajan2007], p. 143): `p` is a weak `μ`-approximate
equilibrium for `E.unitRescale` if and only if `(fun g => p g / E.totalSupply g)` is a weak
`μ`-approximate equilibrium for `E`. -/
theorem isWeakApproxEquilibrium_unitRescale_iff (E : ExchangeMarket I G)
    (hW : ∀ g, 0 < E.totalSupply g) (μ : ℝ) (p : G → ℝ) :
    E.unitRescale.IsWeakApproxEquilibrium μ p ↔
      E.IsWeakApproxEquilibrium μ (fun g => p g / E.totalSupply g) := by
  have hp_iff : (∀ g, 0 < p g) ↔ ∀ g, 0 < p g / E.totalSupply g :=
    ⟨fun hp g => div_pos (hp g) (hW g),
      fun hp g => by simpa only [div_mul_cancel₀ _ (hW g).ne'] using mul_pos (hp g) (hW g)⟩
  constructor
  · rintro ⟨hμ, hp, x, hdem, hsup⟩
    refine ⟨hμ, hp_iff.1 hp, fun i g => E.totalSupply g * x i g,
      fun i => (E.isApproxDemand_unitRescale_iff hW μ p i (x i)).1 (hdem i), fun g => ?_⟩
    rw [← mul_sum]
    nlinarith [hW g, E.unitRescale_totalSupply (hW g) ▸ hsup g]
  · rintro ⟨hμ, hp, y, hdem, hsup⟩
    refine ⟨hμ, hp_iff.2 hp, fun i g => y i g / E.totalSupply g, fun i => ?_, fun g => ?_⟩
    · refine (E.isApproxDemand_unitRescale_iff hW μ p i _).2 ?_
      exact (funext fun g => mul_div_cancel₀ (y i g) (hW g).ne').symm ▸ hdem i
    · rw [E.unitRescale_totalSupply (hW g), mul_one, ← sum_div]
      exact (div_le_iff₀ (hW g)).2 (by linarith [hsup g])

end ExchangeMarket

omit [Fintype G] in
/-- **Lemma 6.5 (iii)** ([CodenottiVaradarajan2007], p. 143): rescaling prices and excess demands by
strictly positive total supplies `W > 0` preserves weak gross substitutability. -/
theorem isWeakGrossSubstitutes_unitRescale {Z : (G → ℝ) → G → ℝ} {W : G → ℝ}
    (hW : ∀ g, 0 < W g) (hWGS : IsWeakGrossSubstitutes Z) :
    IsWeakGrossSubstitutes (fun p g => Z (fun k => p k / W k) g / W g) := by
  intro p p' hp hle g hfg
  exact div_le_div_of_nonneg_right
    (hWGS (fun k => div_pos (hp k) (hW k)) (fun k => div_le_div_of_nonneg_right (hle k) (hW k).le)
      g (congrArg (· / W g) hfg)) (hW g).le

end UnitRescale

/-! ### Phantom Cobb–Douglas regularization `M' → M̂` (`Lemma 6.6` and `Exercise 6.4`) -/

section PhantomRegularization

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Price box `Δ = {p | ∀ g, η / (2 |G|) ≤ p g ≤ 1}` containing normalized equilibria of the
regularized market `M̂` ([CodenottiVaradarajan2007], Section 6.3.1, p. 144). -/
def tatonnementBox (G : Type*) [Fintype G] (η : ℝ) : Set (G → ℝ) :=
  {p | ∀ g : G, η / (2 * (Fintype.card G : ℝ)) ≤ p g ∧ p g ≤ 1}

@[simp] theorem mem_tatonnementBox {η : ℝ} {p : G → ℝ} :
    p ∈ tatonnementBox G η ↔ ∀ g : G, η / (2 * (Fintype.card G : ℝ)) ≤ p g ∧ p g ≤ 1 := by rfl

/-- Expanded price box `Δ⁺ = {p | ∀ g, η / (4 |G|) ≤ p g ≤ 1 + η / (4 |G|)}` on which excess-demand
steps are taken during discrete tâtonnement ([CodenottiVaradarajan2007], Section 6.3.1, p. 144). -/
def tatonnementOuterBox (G : Type*) [Fintype G] (η : ℝ) : Set (G → ℝ) :=
  {p | ∀ g : G,
    η / (4 * (Fintype.card G : ℝ)) ≤ p g ∧ p g ≤ 1 + η / (4 * (Fintype.card G : ℝ))}

@[simp] theorem mem_tatonnementOuterBox {η : ℝ} {p : G → ℝ} :
    p ∈ tatonnementOuterBox G η ↔
      ∀ g : G,
        η / (4 * (Fintype.card G : ℝ)) ≤ p g ∧ p g ≤ 1 + η / (4 * (Fintype.card G : ℝ)) := by rfl

theorem tatonnementBox_subset_outerBox {η : ℝ} (hη : 0 ≤ η) :
    tatonnementBox G η ⊆ tatonnementOuterBox G η := by
  intro p hp g
  have hquarter_le_half :
      η / (4 * (Fintype.card G : ℝ)) ≤ η / (2 * (Fintype.card G : ℝ)) := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) with h0 | hpos
    · simp [← h0]
    · exact div_le_div_of_nonneg_left hη (by positivity) (by linarith)
  have : 0 ≤ η / (4 * (Fintype.card G : ℝ)) := by positivity
  exact ⟨hquarter_le_half.trans (hp g).1, (hp g).2.trans (by linarith)⟩

/-- Every coordinate of a price vector in `tatonnementOuterBox G η` is strictly positive when
`0 < η`. -/
theorem pos_of_mem_tatonnementOuterBox [Nonempty G] {η : ℝ} (hη0 : 0 < η)
    {p : G → ℝ} (hp : p ∈ tatonnementOuterBox G η) (g : G) : 0 < p g := by
  have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  exact (by positivity : 0 < η / (4 * (Fintype.card G : ℝ))).trans_le (hp g).1

theorem priceRatio_le_of_mem_tatonnementOuterBox [Nonempty G] {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {p : G → ℝ} (hp : p ∈ tatonnementOuterBox G η) (j k : G) :
    p j / p k ≤ 5 * (Fintype.card G : ℝ) / η := by
  set n : ℝ := (Fintype.card G : ℝ)
  have hn_ge_1 : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn_pos : 0 < n := by linarith
  calc p j / p k
      ≤ (1 + η / (4 * n)) / (η / (4 * n)) :=
        div_le_div₀ (by positivity) (hp j).2 (by positivity) (hp k).1
    _ = (4 * n + η) / η := by field_simp [hη0.ne', hn_pos.ne']
    _ ≤ 5 * n / η := div_le_div_of_nonneg_right (by linarith) hη0.le

/-- Uniform Cobb–Douglas demand `cobbDouglasDemand (1 / |G|) p (expenditure p (const η))` of the
extra `(m + 1)`-st phantom trader in `M̂` ([CodenottiVaradarajan2007], Section 6.3.1, p. 143). -/
noncomputable def phantomDemand (η : ℝ) (p : G → ℝ) (g : G) : ℝ :=
  cobbDouglasDemand (fun _ => 1 / (Fintype.card G : ℝ)) p (expenditure p (fun _ => η)) g

@[simp] theorem phantomDemand_apply (η : ℝ) (p : G → ℝ) (g : G) :
    phantomDemand η p g =
      (1 / (Fintype.card G : ℝ)) * expenditure p (fun _ => η) / p g := by
  rw [phantomDemand, cobbDouglasDemand_apply]

/-- Aggregate excess-demand function `Z_{M̂}(p) = Z'(p) + (phantomDemand η p - η)` of the
regularized market `M̂` ([CodenottiVaradarajan2007], p. 144). -/
noncomputable def phantomExcessDemand (Z' : (G → ℝ) → G → ℝ) (η : ℝ) (p : G → ℝ) (g : G) : ℝ :=
  Z' p g + (phantomDemand η p g - η)

@[simp] theorem phantomExcessDemand_apply (Z' : (G → ℝ) → G → ℝ) (η : ℝ) (p : G → ℝ) (g : G) :
    phantomExcessDemand Z' η p g = Z' p g + (phantomDemand η p g - η) := by rfl

private theorem sum_uniformWeight [Nonempty G] :
    ∑ _g : G, (1 / (Fintype.card G : ℝ)) = 1 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [hn]

private theorem neg_one_add_le_phantomExcessDemand {Z' : (G → ℝ) → G → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hX_nn : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, -1 ≤ Z' q g)
    {p : G → ℝ} (hp : ∀ g, 0 < p g) (k : G) :
    -(1 + η) ≤ phantomExcessDemand Z' η p k := by
  rw [phantomExcessDemand_apply, phantomDemand_apply]
  have hph_nn : 0 ≤ (1 / (Fintype.card G : ℝ)) * expenditure p (fun _ => η) / p k :=
    div_nonneg (mul_nonneg (by positivity)
      (expenditure_nonneg (fun l => (hp l).le) fun _ => hη)) (hp k).le
  linarith [hX_nn hp k]

theorem isHomogeneousDegZero_phantomExcessDemand {Z' : (G → ℝ) → G → ℝ}
    (hH : IsHomogeneousDegZero Z') (η : ℝ) :
    IsHomogeneousDegZero (phantomExcessDemand Z' η) := by
  intro c hc p hp
  funext g
  simp only [phantomExcessDemand_apply, hH hc hp, phantomDemand_apply, expenditure_smul_left,
    Pi.smul_apply, smul_eq_mul]
  congr 2
  field_simp [hc.ne', (hp g).ne']

theorem satisfiesWalrasLaw_phantomExcessDemand [Nonempty G] {Z' : (G → ℝ) → G → ℝ}
    (hW : SatisfiesWalrasLaw Z') (η : ℝ) :
    SatisfiesWalrasLaw (phantomExcessDemand Z' η) := by
  intro p hp
  have hexp_ph : expenditure p (phantomDemand η p) = expenditure p (fun _ => η) :=
    expenditure_cobbDouglasDemand sum_uniformWeight hp (expenditure p (fun _ => η))
  simp only [expenditure_eq_sum, phantomExcessDemand_apply, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib]
  simp only [← expenditure_eq_sum, hW hp, hexp_ph, sub_self, add_zero]

/-- **Lemma 6.6 (4) / Exercise 6.4** ([CodenottiVaradarajan2007], pp. 144, 158): adding the phantom
Cobb–Douglas trader preserves weak gross substitutability. -/
theorem isWeakGrossSubstitutes_phantomExcessDemand {Z' : (G → ℝ) → G → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hWGS : IsWeakGrossSubstitutes Z') :
    IsWeakGrossSubstitutes (phantomExcessDemand Z' η) := by
  intro p p' hp hle g hfg
  simp only [phantomExcessDemand_apply]
  have h2 := isWeakGrossSubstitutes_cobbDouglasExcessDemand
    (α := fun _ => 1 / (Fintype.card G : ℝ)) (w := fun _ => η)
    (fun _ => by positivity) (fun _ => hη) hp hle g hfg
  simp only [phantomDemand_apply, cobbDouglasDemand_apply] at h2 ⊢
  linarith [hWGS hp hle g hfg]

/-- **Lemma 6.6 (2) / Exercise 6.4** ([CodenottiVaradarajan2007], pp. 144, 158): when original
aggregate demand is nonnegative (`∀ g, -1 ≤ Z' p g`), every positive Walrasian equilibrium `p` of
`phantomExcessDemand Z' η` (`0 < η ≤ 1`) satisfies `p j / p k ≤ 2 |G| / η`. -/
theorem priceRatio_le_of_isWalrasianEquilibrium_phantomExcessDemand [Nonempty G]
    {Z' : (G → ℝ) → G → ℝ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hX_nn : ∀ ⦃p : G → ℝ⦄, (∀ g, 0 < p g) → ∀ g, -1 ≤ Z' p g)
    {p : G → ℝ} (heq : IsWalrasianEquilibrium (phantomExcessDemand Z' η) p) (j k : G) :
    p j / p k ≤ 2 * (Fintype.card G : ℝ) / η := by
  set n : ℝ := (Fintype.card G : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hph_le : phantomDemand η p k ≤ 1 + η := by
    linarith [phantomExcessDemand_apply Z' η p k ▸ heq.2 k, hX_nn heq.1 k]
  have hexp_ge : η * p j ≤ expenditure p (fun _ => η) := by
    rw [expenditure_eq_sum, mul_comm]
    exact single_le_sum (fun l _ => mul_nonneg (heq.1 l).le hη0.le) (mem_univ j)
  have hph_ge : η * (p j / p k) / n ≤ phantomDemand η p k := by
    rw [phantomDemand_apply]
    calc η * (p j / p k) / n = (1 / n) * (η * p j) / p k := by ring
      _ ≤ (1 / n) * expenditure p (fun _ => η) / p k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (heq.1 k).le
  have hmul : η * (p j / p k) ≤ (1 + η) * n := (div_le_iff₀ hn_pos).1 (hph_ge.trans hph_le)
  exact (le_div_iff₀' hη0).2 (hmul.trans (by nlinarith))

/-- Normalizing any positive Walrasian equilibrium of `phantomExcessDemand Z' η` by its maximum
coordinate produces a Walrasian equilibrium inside `tatonnementBox G η` (`Δ`). -/
theorem mem_tatonnementBox_smul_of_isWalrasianEquilibrium [Nonempty G]
    {Z' : (G → ℝ) → G → ℝ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hH : IsHomogeneousDegZero Z')
    (hX_nn : ∀ ⦃p : G → ℝ⦄, (∀ g, 0 < p g) → ∀ g, -1 ≤ Z' p g)
    {p : G → ℝ} (heq : IsWalrasianEquilibrium (phantomExcessDemand Z' η) p) :
    ∃ pStar ∈ tatonnementBox G η,
      IsWalrasianEquilibrium (phantomExcessDemand Z' η) pStar := by
  obtain ⟨gMax, hgMax⟩ := Finite.exists_max p
  have hpMax : 0 < p gMax := heq.1 gMax
  refine ⟨(p gMax)⁻¹ • p, fun g => ?_,
    (isHomogeneousDegZero_phantomExcessDemand hH η).isWalrasianEquilibrium_smul
      heq (inv_pos.2 hpMax)⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, by simpa only [inv_mul_eq_div] using (div_le_one hpMax).2 (hgMax g)⟩
  have hrat := priceRatio_le_of_isWalrasianEquilibrium_phantomExcessDemand
    hη0 hη1 hX_nn heq gMax g
  have hn_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h2n_pos : (0 : ℝ) < 2 * Fintype.card G := by positivity
  have h1 := (div_le_div_iff₀ (heq.1 g) hη0).1 hrat
  simpa only [div_eq_inv_mul] using (div_le_div_iff₀ h2n_pos hpMax).2 (by linarith)

/-- **Lemma 6.6 (1)** ([CodenottiVaradarajan2007], p. 144): if `Z'` is homogeneous of degree `0`,
satisfies Walras's law, has nonnegative underlying demand (`∀ g, -1 ≤ Z' p g`), and is continuous on
strictly positive price vectors, then `phantomExcessDemand Z' η` (`0 < η ≤ 1`) admits a Walrasian
equilibrium `pStar ∈ tatonnementBox G η`. Proved via
`Cslib.GameTheory.Market.exists_excessDemand_le_zero_of_continuousOn` applied to the mean-shifted
excess demand on the affine trimmed simplex `y ↦ δ + (1 - |G| * δ) * y` with `δ = η / (3 |G|)`. -/
theorem exists_mem_tatonnementBox_isWalrasianEquilibrium [Nonempty G]
    {Z' : (G → ℝ) → G → ℝ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hH : IsHomogeneousDegZero Z') (hW : SatisfiesWalrasLaw Z')
    (hX_nn : ∀ ⦃p : G → ℝ⦄, (∀ g, 0 < p g) → ∀ g, -1 ≤ Z' p g)
    (hcont : ContinuousOn Z' {p : G → ℝ | ∀ g, 0 < p g}) :
    ∃ pStar ∈ tatonnementBox G η,
      IsWalrasianEquilibrium (phantomExcessDemand Z' η) pStar := by
  set n : ℝ := (Fintype.card G : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set Z := phantomExcessDemand Z' η
  have hWZ : SatisfiesWalrasLaw Z := satisfiesWalrasLaw_phantomExcessDemand hW η
  set δ : ℝ := η / (3 * n)
  have hδ_pos : 0 < δ := by positivity
  have hnδ : n * δ = η / 3 := by dsimp only [δ]; field_simp [hn_pos.ne']
  have h1_sub_pos : 0 < 1 - n * δ := by linarith
  let toTrimmed : (G → ℝ) → G → ℝ := fun y g => δ + (1 - n * δ) * y g
  let z : (G → ℝ) → G → ℝ := fun y g => Z (toTrimmed y) g - expenditure y (Z (toTrimmed y))
  have hto_pos : ∀ y ∈ priceSimplex G, ∀ g, 0 < toTrimmed y g := fun y hy g =>
    add_pos_of_pos_of_nonneg hδ_pos (mul_nonneg h1_sub_pos.le (hy.1 g))
  have hZ_cont : ContinuousOn Z {p : G → ℝ | ∀ g, 0 < p g} := continuousOn_pi.2 fun g => by
    simp_rw [Z, phantomExcessDemand_apply, phantomDemand_apply]
    exact ((continuous_apply g).comp_continuousOn hcont).add
      (((continuous_const.mul (continuous_expenditure_left _)).continuousOn.div₀
        (continuous_apply g).continuousOn fun p hp => (hp g).ne').sub continuousOn_const)
  have hZt_cont : ContinuousOn (fun y => Z (toTrimmed y)) (priceSimplex G) :=
    hZ_cont.comp (continuous_pi fun g =>
      continuous_const.add (continuous_const.mul (continuous_apply g))).continuousOn hto_pos
  have hz_cont : ContinuousOn z (priceSimplex G) := continuousOn_pi.2 fun g =>
    ((continuous_apply g).comp_continuousOn hZt_cont).sub
      (continuous_expenditure.comp_continuousOn (continuousOn_id.prodMk hZt_cont))
  have hz_walras : ∀ y ∈ priceSimplex G, expenditure y (z y) ≤ 0 := fun y hy => le_of_eq <| by
    simp only [z, expenditure_eq_sum, mul_sub, sum_sub_distrib, ← sum_mul, hy.2, one_mul, sub_self]
  obtain ⟨y, hy, hz_le⟩ := exists_excessDemand_le_zero_of_continuousOn hz_cont hz_walras
  set p := toTrimmed y
  have hp_pos : ∀ g, 0 < p g := hto_pos y hy
  have hp_sum : ∑ g : G, p g = 1 := by
    simp only [p, toTrimmed, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hy.2,
      mul_one, n]
    ring
  set M := expenditure y (Z p)
  have hZ_le : ∀ g, Z p g ≤ M := fun g => sub_nonpos.1 (hz_le g)
  have hM_le : M ≤ 0 := by
    by_contra hM_pos
    push Not at hM_pos
    have hcomp0 : ∑ g : G, y g * (M - Z p g) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hy.2, one_mul, ← expenditure_eq_sum, M,
        sub_self]
    have hZ_pos : ∀ g, 0 < Z p g := fun g => by
      have hterm := (sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (hy.1 k) (sub_nonneg.2 (hZ_le k))).1 hcomp0 g (mem_univ g)
      rcases mul_eq_zero.1 hterm with hy0 | hZM
      · have hpg : p g = δ := by simp only [p, toTrimmed, hy0, mul_zero, add_zero]
        have hph : phantomDemand η p g = 3 := by
          rw [phantomDemand_apply, expenditure_eq_sum, ← sum_mul, hp_sum, one_mul, hpg]
          change (1 / n) * η / δ = 3
          dsimp only [δ]
          field_simp [hn_pos.ne', hη0.ne']
        simp only [Z, phantomExcessDemand_apply, hph]
        linarith [hX_nn hp_pos g]
      · linarith
    have hpos : 0 < ∑ g : G, p g * Z p g :=
      sum_pos (fun g _ => mul_pos (hp_pos g) (hZ_pos g)) univ_nonempty
    linarith [expenditure_eq_sum p (Z p) ▸ hWZ hp_pos]
  exact mem_tatonnementBox_smul_of_isWalrasianEquilibrium hη0 hη1 hH hX_nn
    ⟨hp_pos, fun g => (hZ_le g).trans hM_le⟩

namespace ExchangeMarket

/-- Adjoin the `(m + 1)`-st phantom Cobb–Douglas trader `none` with uniform endowment `(η, …, η)`
(`M' → M̂`, [CodenottiVaradarajan2007], Section 6.3.1, p. 143). -/
noncomputable def withPhantomTrader (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η) :
    ExchangeMarket (Option I) G where
  endowment
    | some i, g => E.endowment i g
    | none, _ => η
  utility
    | some i => E.utility i
    | none => cobbDouglasUtility (fun _ => 1 / (Fintype.card G : ℝ))
  endowment_nonneg
    | some i, g => E.endowment_nonneg i g
    | none, _ => hη

omit [Fintype I] in
@[simp] theorem withPhantomTrader_endowment_some (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η)
    (i : I) : (E.withPhantomTrader η hη).endowment (some i) = E.endowment i := by rfl

omit [Fintype I] in
@[simp] theorem withPhantomTrader_endowment_none (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η) :
    (E.withPhantomTrader η hη).endowment none = fun _ => η := by rfl

omit [Fintype I] in
@[simp] theorem withPhantomTrader_utility_some (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η)
    (i : I) : (E.withPhantomTrader η hη).utility (some i) = E.utility i := by rfl

omit [Fintype I] in
@[simp] theorem withPhantomTrader_utility_none (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η) :
    (E.withPhantomTrader η hη).utility none =
      cobbDouglasUtility (fun _ => 1 / (Fintype.card G : ℝ)) := by rfl

theorem withPhantomTrader_totalSupply (E : ExchangeMarket I G) (η : ℝ) (hη : 0 ≤ η) (g : G) :
    (E.withPhantomTrader η hη).totalSupply g = E.totalSupply g + η := by
  rw [totalSupply_eq_sum, Fintype.sum_option]
  simp only [withPhantomTrader_endowment_none, withPhantomTrader_endowment_some,
    ← totalSupply_eq_sum]
  ring

/-- **Lemma 6.6 (3) / Exercise 6.4** ([CodenottiVaradarajan2007], pp. 144, 158): in a unit-supply
market `E` (`∀ g, E.totalSupply g = 1`), any weak `μ`-approximate equilibrium `p` of
`E.withPhantomTrader η hη` is a weak `μ * (1 + η)`-approximate equilibrium of `E`. -/
theorem isWeakApproxEquilibrium_of_withPhantomTrader (E : ExchangeMarket I G)
    (hsup : ∀ g, E.totalSupply g = 1)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {η μ : ℝ} (hη : 0 ≤ η)
    {p : G → ℝ} (h : (E.withPhantomTrader η hη).IsWeakApproxEquilibrium μ p) :
    E.IsWeakApproxEquilibrium (μ * (1 + η)) p := by
  obtain ⟨hμ, hp, x, hdem, hclear⟩ := h
  have hμμ' : μ ≤ μ * (1 + η) := by nlinarith
  refine ⟨by nlinarith, hp, fun i => x (some i),
    fun i => (hdem (some i)).mono hμμ' (fun g => (hp g).le) (E.endowment_nonneg i)
      (hu_nn i (x (some i)) (hdem (some i)).2.1),
    fun g => ?_⟩
  have htot := hclear g
  rw [Fintype.sum_option, E.withPhantomTrader_totalSupply η hη g, hsup g] at htot
  rw [hsup g, mul_one]
  linarith [(hdem none).2.1 g]

end ExchangeMarket

end PhantomRegularization

/-! ### Quantitative separation (`Lemma 6.7`), `ℓ_2` bound (`Lemma 6.8`), and `Theorem 6.9` -/

section DiscreteTatonnement

variable {I G : Type*} [Fintype I] [Fintype G]

/-- Explicit polynomial separation constant `δ(n, ε, η) = ε^2 η^2 / (144 n^4)` of
[CodenottiVaradarajan2007], Lemma 6.7, p. 146. -/
noncomputable def tatonnementDelta (n : ℕ) (ε η : ℝ) : ℝ :=
  ε ^ 2 * η ^ 2 / (144 * (n : ℝ) ^ 4)

@[simp] theorem tatonnementDelta_eq (n : ℕ) (ε η : ℝ) :
    tatonnementDelta n ε η = ε ^ 2 * η ^ 2 / (144 * (n : ℝ) ^ 4) := by rfl

/-- Explicit `ℓ_2` excess-demand upper bound `L(n, η) = 12 n^2 / η` of
[CodenottiVaradarajan2007], Lemma 6.8, p. 146. -/
noncomputable def tatonnementBoundL (n : ℕ) (η : ℝ) : ℝ :=
  12 * (n : ℝ) ^ 2 / η

@[simp] theorem tatonnementBoundL_eq (n : ℕ) (η : ℝ) :
    tatonnementBoundL n η = 12 * (n : ℝ) ^ 2 / η := by rfl

/-- Per-iteration squared-distance decrease `μ = min((δ / (12 n^2 / η))^2, (η / (4n))^2)` of
[CodenottiVaradarajan2007], Theorem 6.9, p. 147. -/
noncomputable def tatonnementMu (n : ℕ) (η δ : ℝ) : ℝ :=
  min ((δ / tatonnementBoundL n η) ^ 2) ((η / (4 * (n : ℝ))) ^ 2)

@[simp] theorem tatonnementMu_eq (n : ℕ) (η δ : ℝ) :
    tatonnementMu n η δ = min ((δ / tatonnementBoundL n η) ^ 2) ((η / (4 * (n : ℝ))) ^ 2) := by
  rfl

private theorem pow_one_add_div_six_lt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + ε / (6 * (n : ℝ))) ^ (n - 1) < 1 + ε / 3 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set x := ε / (6 * (n : ℝ))
  have hx_le : x ≤ 1 / 6 := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by cast_linarith)
  have hnx : ((n - 1 : ℕ) : ℝ) * x < ε / 6 :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 (Nat.sub_lt hn one_pos)) (by positivity)).trans_eq
      (by dsimp only [x]; field_simp [hn_pos.ne'])
  have hbern : 1 - ε / 6 < (1 - x) ^ (n - 1) := by
    have h := one_add_mul_le_pow (a := -x) (by linarith) (n - 1)
    rw [← sub_eq_add_neg, mul_neg] at h
    linarith
  have hlt1 : (1 - ε / 6) * (1 + x) ^ (n - 1) < 1 :=
    (mul_lt_mul_of_pos_right hbern (by positivity)).trans_le <| by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity))
        (by linarith [sq_nonneg x, show (1 - x) * (1 + x) = 1 - x ^ 2 by ring])
  have hgt1 : 1 < (1 - ε / 6) * (1 + ε / 3) := by
    have : 0 < ε * (3 - ε) / 18 := div_pos (mul_pos hε0 (by linarith)) (by positivity)
    linarith [show (1 - ε / 6) * (1 + ε / 3) = 1 + ε * (3 - ε) / 18 by ring]
  exact lt_of_mul_lt_mul_left (hlt1.trans hgt1) (by linarith)

/-- In a unit-supply market with demand-minus-supply excess demand `Z'`, nonnegative Marshallian
demands imply `-1 ≤ Z' q g` on positive prices. -/
theorem neg_one_le_of_totalSupply_eq_one {E : ExchangeMarket I G}
    {d : I → (G → ℝ) → G → ℝ} {Z' : (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    (hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z' q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hsup : ∀ g, E.totalSupply g = 1)
    ⦃q : G → ℝ⦄ (hq : ∀ g, 0 < q g) (g : G) : -1 ≤ Z' q g := by
  rw [hZ'_eq hq g, hsup g]
  have : 0 ≤ ∑ i : I, d i q g := sum_nonneg fun i _ =>
    (Market.mem_demandSet.1 ((E.mem_demandSet).1 (hd hq i))).1.1 g
  linarith

/-- **Lemma 6.7** ([CodenottiVaradarajan2007], Section 6.3.1, pp. 145–146): suppose `E` is a
unit-supply market (`∀ g, E.totalSupply g = 1`) with ray-concave nonnegative utilities whose
excess-demand map `Z'` comes from trader Marshallian demands `d i p ∈ E.demandSet p i` and satisfies
degree-`0` homogeneity, Walras's law, and WGS. For `0 < η`, `0 < ε ≤ 1`, any equilibrium `pHat ∈
tatonnementBox G η` of `phantomExcessDemand Z' η`, and any `p ∈ tatonnementOuterBox G η` that is
**not** a weak `(1 + ε)`-approximate equilibrium of `E.withPhantomTrader η hη0.le`,
`tatonnementDelta (Fintype.card G) ε η ≤ expenditure pHat (phantomExcessDemand Z' η p)`.
(Note the minor typo on p. 146 line 3 of [CodenottiVaradarajan2007] writing "weak `ε`-approximate
equilibrium" in the proof body for the statement's "weak `(1 + ε)`-approximate equilibrium".) -/
theorem expenditure_phantomExcessDemand_ge_delta [Nonempty G]
    {E : ExchangeMarket I G} (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z' : (G → ℝ) → G → ℝ}
    (hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z' q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hH' : IsHomogeneousDegZero Z') (hW' : SatisfiesWalrasLaw Z')
    (hWGS' : IsWeakGrossSubstitutes Z')
    {η ε : ℝ} (hη0 : 0 < η) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {pHat p : G → ℝ} (hpHat_box : pHat ∈ tatonnementBox G η)
    (heqHat : IsWalrasianEquilibrium (phantomExcessDemand Z' η) pHat)
    (hp_box : p ∈ tatonnementOuterBox G η)
    (hnot : ¬ (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε) p) :
    tatonnementDelta (Fintype.card G) ε η ≤
      expenditure pHat (phantomExcessDemand Z' η p) := by
  set n := Fintype.card G
  have hn_pos : 0 < n := Fintype.card_pos
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  have hn_ge_1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn_pos
  set Z := phantomExcessDemand Z' η
  have hHZ := isHomogeneousDegZero_phantomExcessDemand hH' η
  have hWZ := satisfiesWalrasLaw_phantomExcessDemand hW' η
  have hWGSZ := isWeakGrossSubstitutes_phantomExcessDemand hη0.le hWGS'
  have hpHat_pos : ∀ g, 0 < pHat g := heqHat.1
  have hp_pos : ∀ g, 0 < p g := pos_of_mem_tatonnementOuterBox hη0 hp_box
  let xHat : Option I → G → ℝ
    | some i => d i pHat
    | none => phantomDemand η pHat
  have hMhat_eq : (E.withPhantomTrader η hη0.le).IsCompetitiveEquilibrium xHat pHat := by
    have hex0 (g : G) : (E.withPhantomTrader η hη0.le).excessDemand xHat g = 0 := by
      have hz0 := congrFun (hWZ.eq_zero_of_isWalrasianEquilibrium heqHat) g
      rw [ExchangeMarket.excessDemand_eq, Fintype.sum_option,
        E.withPhantomTrader_totalSupply η hη0.le g]
      simp only [xHat, phantomExcessDemand_apply, hZ'_eq hpHat_pos g, Pi.zero_apply] at hz0 ⊢
      linarith
    refine ⟨fun g => (hpHat_pos g).le, ?_, fun g => (hex0 g).le, fun g => by simp [hex0 g]⟩
    rintro (rfl | i)
    · simp only [ExchangeMarket.mem_demandSet, ExchangeMarket.withPhantomTrader_utility_none,
        ExchangeMarket.income_eq, ExchangeMarket.withPhantomTrader_endowment_none]
      exact cobbDouglasDemand_mem_demandSet (fun _ => by positivity) sum_uniformWeight
        hpHat_pos (expenditure_nonneg (fun g => (hpHat_pos g).le) fun _ => hη0.le)
    · rw [ExchangeMarket.mem_demandSet, ExchangeMarket.withPhantomTrader_utility_some,
        ExchangeMarket.income_eq, ExchangeMarket.withPhantomTrader_endowment_some, ← E.income_eq]
      exact (E.mem_demandSet).1 (hd hpHat_pos i)
  set σ := sortedPriceRatioEquiv pHat p
  set α := fun t : Fin n => p (σ t) / pHat (σ t)
  set q := fun t : Fin n => hybridPrice pHat p (α t)
  set sFirst : Fin n := ⟨0, hn_pos⟩
  set sLast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos one_pos⟩
  have hα_pos (t : Fin n) : 0 < α t := div_pos (hp_pos _) (hpHat_pos _)
  have hα_spread : (1 + ε / 3) * α sFirst < α sLast := by
    by_contra! hle
    refine hnot ((E.withPhantomTrader η hη0.le).isWeakApproxEquilibrium_of_priceRatio_le
      (fun | some i => hray i | none => isRayConcave_cobbDouglasUtility sum_uniformWeight)
      (fun | some i, b, hb => hu_nn i b hb | none, b, hb => cobbDouglasUtility_nonneg hb)
      hMhat_eq hpHat_pos hp_pos hε0.le fun j l => ?_)
    obtain ⟨tj, rfl⟩ := σ.surjective j
    obtain ⟨tl, rfl⟩ := σ.surjective l
    have h1 := mul_le_mul_of_nonneg_left
      (monotone_sortedPriceRatio pHat p (show sFirst ≤ tl from Nat.zero_le tl.val))
      (by positivity : 0 ≤ 1 + ε / 3)
    have h2 : α tj ≤ α sLast :=
      monotone_sortedPriceRatio pHat p (show tj ≤ sLast from Nat.le_sub_one_of_lt tj.isLt)
    linarith
  obtain ⟨kGap, hkGap⟩ : ∃ k : Fin (n - 1),
      (1 + ε / (6 * (n : ℝ))) * α ⟨k.val, by omega⟩ ≤ α ⟨k.val + 1, by omega⟩ := by
    by_contra! hall
    have hind (m : ℕ) (hm : m < n) : α ⟨m, hm⟩ ≤ (1 + ε / (6 * (n : ℝ))) ^ m * α sFirst := by
      induction m with
      | zero => simp [sFirst]
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact (hall ⟨k, by omega⟩).le.trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    linarith [hind (n - 1) (Nat.sub_lt hn_pos one_pos),
      mul_lt_mul_of_pos_right (pow_one_add_div_six_lt hn_pos hε0 hε1) (hα_pos sFirst)]
  set s : Fin n := ⟨kGap.val, by omega⟩
  set s' : Fin n := ⟨kGap.val + 1, by omega⟩
  have hss' : s ≤ s' := Nat.le_succ kGap.val
  have h1_sub_ge : ε / (12 * (n : ℝ)) ≤ 1 - α s / α s' := by
    have hmul_pos : 0 ≤ (ε / (6 * (n : ℝ))) * (1 - ε / (6 * (n : ℝ))) / 2 :=
      div_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith)))) zero_le_two
    have hmul : 1 ≤ (1 - ε / (12 * (n : ℝ))) * (1 + ε / (6 * (n : ℝ))) := by
      linarith [show (1 - ε / (12 * (n : ℝ))) * (1 + ε / (6 * (n : ℝ))) =
        1 + (ε / (6 * (n : ℝ))) * (1 - ε / (6 * (n : ℝ))) / 2 by ring]
    have hle : α s ≤ (1 - ε / (12 * (n : ℝ))) * α s' := by
      nlinarith [hmul, hkGap, hα_pos s, show 0 ≤ 1 - ε / (12 * (n : ℝ)) from
        sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))]
    linarith [(div_le_iff₀ (hα_pos s')).2 hle]
  have hinc : (ε * η ^ 2 / (12 * (n : ℝ) ^ 2)) * α sFirst ≤
      expenditure (q s') (fun _ => η) - expenditure (q s) (fun _ => η) := by
    have hs'_last : s' ≤ sLast := Nat.succ_le_of_lt kGap.isLt
    have hsingle : (α s' - α s) * (pHat (σ sLast) * η) ≤
        expenditure (q s') (fun _ => η) - expenditure (q s) (fun _ => η) := by
      simp_rw [expenditure_eq_sum, ← sum_sub_distrib, ← sub_mul]
      have h := single_le_sum (fun g _ => mul_nonneg (sub_nonneg.2
        (hybridPrice_mono pHat p (monotone_sortedPriceRatio pHat p hss')
          (fun g => (hpHat_pos g).le) g)) hη0.le) (mem_univ (σ sLast))
      rwa [hybridPrice_sorted_of_ge hpHat_pos hs'_last,
        hybridPrice_sorted_of_ge hpHat_pos (hss'.trans hs'_last), ← sub_mul, mul_assoc] at h
    have hα_diff : ε / (6 * (n : ℝ)) * α sFirst ≤ α s' - α s := by
      have := mul_le_mul_of_nonneg_left
        (monotone_sortedPriceRatio pHat p (show sFirst ≤ s from Nat.zero_le s.val))
        (by positivity : 0 ≤ ε / (6 * (n : ℝ)))
      linarith
    calc (ε * η ^ 2 / (12 * (n : ℝ) ^ 2)) * α sFirst
        = (ε / (6 * (n : ℝ)) * α sFirst) * ((η / (2 * (n : ℝ))) * η) := by
          field_simp [hn_rpos.ne']
          ring
      _ ≤ (α s' - α s) * (pHat (σ sLast) * η) :=
          mul_le_mul hα_diff (mul_le_mul_of_nonneg_right (hpHat_box (σ sLast)).1 hη0.le)
            (by positivity) (sub_nonneg.2 (monotone_sortedPriceRatio pHat p hss'))
      _ ≤ _ := hsingle
  have hZ_jump : ε * η ^ 2 / (12 * (n : ℝ) ^ 3) ≤
      pHat (σ sFirst) * (Z (q s') (σ sFirst) - Z (q s) (σ sFirst)) := by
    have hZ'_le := excessDemand_hybridPrice_le_succ_of_le hWGS' hpHat_pos hp_pos hss'
      (show sFirst ≤ s from Nat.zero_le _)
    have hph : ε * η ^ 2 / (12 * (n : ℝ) ^ 3) ≤
        pHat (σ sFirst) *
          (phantomDemand η (q s') (σ sFirst) - phantomDemand η (q s) (σ sFirst)) := by
      simp only [phantomDemand_apply, q, α, σ,
        hybridPrice_sorted_of_le hpHat_pos (show sFirst ≤ s' from Nat.zero_le _),
        hybridPrice_sorted_of_le hpHat_pos (show sFirst ≤ s from Nat.zero_le _)]
      rw [← sub_div, ← mul_sub, mul_div_assoc']
      refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc (by positivity))
          (hpHat_pos _).le) (hp_pos _).le)
      dsimp only [sFirst, α, σ, n]
      field_simp [hn_rpos.ne', (hpHat_pos _).ne', (hp_pos _).ne']
    exact hph.trans (mul_le_mul_of_nonneg_left
      (by simp only [Z, phantomExcessDemand_apply]; linarith) (hpHat_pos _).le)
  rw [expenditure_eq_sum_hybridPrice_steps hHZ hWZ heqHat hp_pos hn_pos]
  refine le_trans ?_ (single_le_sum (fun k _ =>
    expenditure_hybridPrice_step_nonneg hHZ hWZ hWGSZ heqHat hp_pos
      (s := ⟨k.val, by omega⟩) (s' := ⟨k.val + 1, by omega⟩) rfl) (mem_univ kGap))
  have hsum_ge : pHat (σ sFirst) * (Z (q s') (σ sFirst) - Z (q s) (σ sFirst)) ≤
      ∑ t ∈ univ.filter (· ≤ s), pHat (σ t) * (Z (q s') (σ t) - Z (q s) (σ t)) :=
    single_le_sum (f := fun t => pHat (σ t) * (Z (q s') (σ t) - Z (q s) (σ t)))
      (fun t ht => mul_nonneg (hpHat_pos (σ t)).le
        (sub_nonneg.2 (excessDemand_hybridPrice_le_succ_of_le hWGSZ hpHat_pos hp_pos hss'
          (mem_filter.1 ht).2)))
      (mem_filter.2 ⟨mem_univ sFirst, Nat.zero_le _⟩)
  have hδ_eq : tatonnementDelta n ε η =
      (ε / (12 * (n : ℝ))) * (ε * η ^ 2 / (12 * (n : ℝ) ^ 3)) := by
    rw [tatonnementDelta_eq]
    field_simp [hn_rpos.ne']
    ring
  exact (hδ_eq ▸ mul_le_mul h1_sub_ge (hZ_jump.trans hsum_ge) (by positivity)
    (by linarith [div_nonneg hε0.le (by positivity : (0 : ℝ) ≤ 12 * n)])).trans
    (expenditure_hybridPrice_step_ge hHZ hWZ hWGSZ heqHat hp_pos (s := s) (s' := s') rfl)

/-- **Lemma 6.8** ([CodenottiVaradarajan2007], Section 6.3.1, pp. 146–147): for any
`p ∈ tatonnementOuterBox G η` (`0 < η ≤ 1`), when `Z'` satisfies Walras's law and `∀ g, -1 ≤ Z' p g`
(nonnegative original demand against unit supplies), the `ℓ_1` and squared `ℓ_2` norms of
`phantomExcessDemand Z' η p` satisfy `∑ g, |Z p g| ≤ 12 |G|^2 / η` and
`∑ g, (Z p g)^2 ≤ (12 |G|^2 / η)^2`. -/
theorem sum_sq_phantomExcessDemand_le [Nonempty G] {Z' : (G → ℝ) → G → ℝ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hW' : SatisfiesWalrasLaw Z')
    (hX_nn : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, -1 ≤ Z' q g)
    {p : G → ℝ} (hp : p ∈ tatonnementOuterBox G η) :
    ∑ g : G, (phantomExcessDemand Z' η p g) ^ 2 ≤
      (tatonnementBoundL (Fintype.card G) η) ^ 2 := by
  set n : ℝ := (Fintype.card G : ℝ)
  have hn_ge_1 : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hn_pos : 0 < n := by linarith
  set Z := phantomExcessDemand Z' η
  have hp_pos : ∀ g, 0 < p g := pos_of_mem_tatonnementOuterBox hη0 hp
  have hsum_p : ∑ g : G, p g ≤ 5 * n / 4 :=
    calc ∑ g : G, p g ≤ ∑ _g : G, (1 + η / (4 * n)) := sum_le_sum fun g _ => (hp g).2
      _ = n + η / 4 := by
          simp only [sum_const, card_univ, nsmul_eq_mul, n]
          field_simp [hn_pos.ne']
      _ ≤ 5 * n / 4 := by linarith
  have hwal : ∑ g : G, p g * (Z p g + (1 + η)) = (∑ g : G, p g) * (1 + η) := by
    simp only [mul_add, sum_add_distrib, ← sum_mul,
      expenditure_eq_sum p (Z p) ▸ satisfiesWalrasLaw_phantomExcessDemand hW' η hp_pos, zero_add]
  have hX_sum : ∑ g : G, (Z p g + (1 + η)) ≤ 10 * n ^ 2 / η :=
    calc ∑ g : G, (Z p g + (1 + η))
        ≤ (∑ g : G, p g) * (1 + η) / (η / (4 * n)) := by
          rw [le_div_iff₀' (by positivity : 0 < η / (4 * n)), mul_sum, ← hwal]
          exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hp g).1
            (by linarith [neg_one_add_le_phantomExcessDemand hη0.le hX_nn hp_pos g])
      _ ≤ (5 * n / 4) * 2 / (η / (4 * n)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hsum_p (by linarith) (by positivity) (by positivity)) (by positivity)
      _ = 10 * n ^ 2 / η := by field_simp [hη0.ne', hn_pos.ne']; ring
  have hl1_le : ∑ g : G, |Z p g| ≤ tatonnementBoundL (Fintype.card G) η := by
    have hsum_abs : ∑ g : G, |Z p g| ≤ (∑ g : G, (Z p g + (1 + η))) + n * (1 + η) :=
      calc ∑ g : G, |Z p g|
          ≤ ∑ g : G, (Z p g + (1 + η) + (1 + η)) := sum_le_sum fun g _ =>
            abs_le.2 ⟨by linarith [neg_one_add_le_phantomExcessDemand hη0.le hX_nn hp_pos g],
              by linarith⟩
        _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have hn_sq : n * (1 + η) ≤ 2 * n ^ 2 / η :=
      (le_div_iff₀ hη0).2 <|
        calc n * (1 + η) * η ≤ n * 2 * 1 := by gcongr; linarith
          _ = 2 * n := by ring
          _ ≤ 2 * n ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ hn_ge_1 (by decide)) zero_le_two
    rw [tatonnementBoundL_eq]
    change _ ≤ 12 * n ^ 2 / η
    linarith [show 10 * n ^ 2 / η + 2 * n ^ 2 / η = 12 * n ^ 2 / η by ring]
  refine (le_trans ?_ (sum_sq_le_sq_sum_of_nonneg fun g _ => abs_nonneg (Z p g))).trans
    (pow_le_pow_left₀ (sum_nonneg fun g _ => abs_nonneg _) hl1_le 2)
  exact le_of_eq (sum_congr rfl fun g _ => (sq_abs (Z p g)).symm)

/-- Componentwise projection `max (η / (2 |G|)) (min 1 (p g))` onto `tatonnementBox G η` (`Δ`)
([CodenottiVaradarajan2007], Section 6.3.1, p. 144). -/
noncomputable def projectTatonnementBox (η : ℝ) (p : G → ℝ) (g : G) : ℝ :=
  max (η / (2 * (Fintype.card G : ℝ))) (min 1 (p g))

@[simp] theorem projectTatonnementBox_apply (η : ℝ) (p : G → ℝ) (g : G) :
    projectTatonnementBox η p g = max (η / (2 * (Fintype.card G : ℝ))) (min 1 (p g)) := by rfl

/-- One step of the **projected discrete tâtonnement process** ([CodenottiVaradarajan2007],
Section 6.3.1, p. 144): if `p ∈ Δ⁺`, move in direction `Z p` with step size
`δ / (12 |G|^2 / η)^2`; otherwise project componentwise back onto `Δ`. -/
noncomputable def tatonnementStep (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) (p : G → ℝ) : G → ℝ :=
  open Classical in
  if p ∈ tatonnementOuterBox G η then
    p + (δ / (tatonnementBoundL (Fintype.card G) η) ^ 2) • Z p
  else
    projectTatonnementBox η p

theorem tatonnementStep_of_mem (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) {p : G → ℝ}
    (hp : p ∈ tatonnementOuterBox G η) :
    tatonnementStep Z η δ p = p + (δ / (tatonnementBoundL (Fintype.card G) η) ^ 2) • Z p := by
  rw [tatonnementStep, ite_eq_left hp]

theorem tatonnementStep_of_not_mem (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) {p : G → ℝ}
    (hp : p ∉ tatonnementOuterBox G η) :
    tatonnementStep Z η δ p = projectTatonnementBox η p := by
  rw [tatonnementStep, ite_eq_right hp]

/-- `k`-th iterate of `tatonnementStep Z η δ` starting from `p₀`. -/
noncomputable def tatonnementIter (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) (p₀ : G → ℝ) (k : ℕ) : G → ℝ :=
  (tatonnementStep Z η δ)^[k] p₀

@[simp] theorem tatonnementIter_zero (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) (p₀ : G → ℝ) :
    tatonnementIter Z η δ p₀ 0 = p₀ := by rfl

theorem tatonnementIter_succ (Z : (G → ℝ) → G → ℝ) (η δ : ℝ) (p₀ : G → ℝ) (k : ℕ) :
    tatonnementIter Z η δ p₀ (k + 1) = tatonnementStep Z η δ (tatonnementIter Z η δ p₀ k) := by
  simp only [tatonnementIter, Function.iterate_succ_apply']

/-- Clamping an out-of-box vector `p ∉ tatonnementOuterBox G η` onto `tatonnementBox G η` drops
squared Euclidean distance to any reference point `pStar ∈ tatonnementBox G η` by at least
`(η / (4 |G|))^2`. -/
private theorem projectTatonnementBox_sq_dist_le [Nonempty G] {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {pStar p : G → ℝ} (hpStar : pStar ∈ tatonnementBox G η) (hp_not : p ∉ tatonnementOuterBox G η) :
    (η / (4 * (Fintype.card G : ℝ))) ^ 2 ≤
      ∑ g : G, (pStar g - p g) ^ 2 - ∑ g : G, (pStar g - projectTatonnementBox η p g) ^ 2 := by
  set n := Fintype.card G
  set low := η / (2 * (n : ℝ))
  have hlow_le_1 : low ≤ 1 :=
    (div_le_one (by positivity)).2
      (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.2 Fintype.card_pos])
  have hcoord (g : G) : (projectTatonnementBox η p g - p g) ^ 2 ≤
      (pStar g - p g) ^ 2 - (pStar g - projectTatonnementBox η p g) ^ 2 := by
    set q := projectTatonnementBox η p g
    have hprod : 0 ≤ (pStar g - q) * (q - p g) := by
      have ⟨hps_low, hps_1⟩ := hpStar g
      simp only [q, projectTatonnementBox_apply]
      rcases lt_or_ge (p g) low with hlt | hge
      · rw [max_eq_left ((min_le_right 1 _).trans hlt.le)]
        exact mul_nonneg (by linarith) (by linarith)
      · rcases le_or_gt (p g) 1 with hle1 | hgt1
        · rw [min_eq_right hle1, max_eq_right hge, sub_self, mul_zero]
        · rw [min_eq_left hgt1.le, max_eq_right hlow_le_1]
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith [show (pStar g - p g) ^ 2 - (pStar g - q) ^ 2 =
      (q - p g) ^ 2 + 2 * ((pStar g - q) * (q - p g)) by ring]
  obtain ⟨g₀, hviol⟩ : ∃ g₀ : G, p g₀ < η / (4 * (n : ℝ)) ∨ 1 + η / (4 * (n : ℝ)) < p g₀ := by
    by_contra! hall
    exact hp_not hall
  have hg₀_drop : (η / (4 * (n : ℝ))) ^ 2 ≤ (projectTatonnementBox η p g₀ - p g₀) ^ 2 := by
    have hq_lo : low ≤ projectTatonnementBox η p g₀ := le_max_left _ _
    have hq_hi : projectTatonnementBox η p g₀ ≤ 1 := max_le hlow_le_1 (min_le_left _ _)
    have h0 : 0 ≤ η / (4 * (n : ℝ)) := by positivity
    rcases hviol with h | h <;>
      nlinarith [show low = 2 * (η / (4 * (n : ℝ))) by dsimp only [low]; ring]
  rw [← sum_sub_distrib]
  exact (hg₀_drop.trans (hcoord g₀)).trans (single_le_sum
    (fun g _ => (sq_nonneg _).trans (hcoord g)) (mem_univ g₀))

/-- **Theorem 6.9 (Lyapunov separating-hyperplane core)** ([CodenottiVaradarajan2007],
Section 6.3.1, pp. 147–148): let `Z` satisfy Walras's law on `ℝ_{++}^G` and `∑ g, (Z p g)^2 ≤ L^2`
on `Δ⁺`, and let `pStar ∈ Δ` be a reference vector (`0 < η ≤ 1`, `0 < δ`). Starting from any
`p₀ ∈ Δ`, within `k ≤ ⌊|G| / μ⌋` iterations (`μ = tatonnementMu |G| η δ`), `tatonnementIter`
visits a price vector `p_k ∈ Δ⁺` satisfying `expenditure pStar (Z p_k) < δ`.
(Note the minor intermediate exponent slip on p. 147 line 19 of [CodenottiVaradarajan2007] writing
`δ / L^2` before `‖Z‖_2^2` where `(δ / L^2)^2` is meant; the exact `2 (a · q) - ‖q‖_2^2` expansion
gives the exact printed decrease `δ^2 / L^2` on p. 148.) -/
theorem exists_le_tatonnementIter_sep_lt [Nonempty G] {Z : (G → ℝ) → G → ℝ}
    (hWZ : SatisfiesWalrasLaw Z)
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hnorm : ∀ p ∈ tatonnementOuterBox G η,
      ∑ g : G, (Z p g) ^ 2 ≤ (tatonnementBoundL (Fintype.card G) η) ^ 2)
    {pStar p₀ : G → ℝ} (hpStar : pStar ∈ tatonnementBox G η) (hp₀ : p₀ ∈ tatonnementBox G η) :
    ∃ k ≤ Nat.floor ((Fintype.card G : ℝ) / tatonnementMu (Fintype.card G) η δ),
      tatonnementIter Z η δ p₀ k ∈ tatonnementOuterBox G η ∧
        expenditure pStar (Z (tatonnementIter Z η δ p₀ k)) < δ := by
  set n := Fintype.card G
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 Fintype.card_pos
  set L := tatonnementBoundL n η
  have hL_pos : 0 < L := by
    simp only [L, tatonnementBoundL_eq]
    positivity
  set μ := tatonnementMu n η δ
  have hμ_pos : 0 < μ := by
    simp only [μ, tatonnementMu_eq]
    exact lt_min (by positivity) (by positivity)
  let pot : (G → ℝ) → ℝ := fun p => ∑ g : G, (pStar g - p g) ^ 2
  -- Step decrease lemma: if `p ∉ Δ⁺` or `δ ≤ expenditure pStar (Z p)`, `pot` drops by `≥ μ`.
  have hdrop : ∀ p : G → ℝ,
      ¬ (p ∈ tatonnementOuterBox G η ∧ expenditure pStar (Z p) < δ) →
      μ ≤ pot p - pot (tatonnementStep Z η δ p) := by
    intro p hfail
    by_cases hp_in : p ∈ tatonnementOuterBox G η
    · have hsep_ge : δ ≤ expenditure pStar (Z p) := not_lt.1 fun hlt => hfail ⟨hp_in, hlt⟩
      rw [tatonnementStep_of_mem Z η δ hp_in]
      set s := δ / L ^ 2
      have hquad : pot p - pot (p + s • Z p) =
          2 * s * (expenditure pStar (Z p) - expenditure p (Z p)) -
            s ^ 2 * ∑ g : G, (Z p g) ^ 2 := by
        simp only [pot, expenditure_eq_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_sub, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun g _ => by ring
      rw [hquad, hWZ (pos_of_mem_tatonnementOuterBox hη0 hp_in), sub_zero]
      have h3 : 2 * s * δ - s ^ 2 * L ^ 2 = (δ / L) ^ 2 := by
        rw [show s = δ / L ^ 2 from rfl]
        field_simp [hL_pos.ne']
        ring
      exact (min_le_left _ _).trans (by
        linarith [mul_le_mul_of_nonneg_left hsep_ge (by positivity : 0 ≤ 2 * s),
          mul_le_mul_of_nonneg_left (hnorm p hp_in) (sq_nonneg s)])
    · rw [tatonnementStep_of_not_mem Z η δ hp_in]
      exact (min_le_right _ _).trans (projectTatonnementBox_sq_dist_le hη0 hη1 hpStar hp_in)
  -- Now telescope over `K + 1` steps where `K = ⌊n / μ⌋` if all `k ≤ K` failed.
  set K := Nat.floor ((n : ℝ) / μ)
  by_contra! hnone
  have htelescope : ∀ m ≤ K + 1,
      (m : ℝ) * μ ≤ pot p₀ - pot (tatonnementIter Z η δ p₀ m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm_succ
      have := hdrop (tatonnementIter Z η δ p₀ m) fun h => not_lt_of_ge (hnone m (by omega) h.1) h.2
      rw [tatonnementIter_succ]
      cast_linarith [ih (by omega)]
  have hpot0_le : pot p₀ ≤ n := by
    refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => ?_).trans_eq (by simp [n])
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2
      ⟨by linarith [(hpStar g).1, (hp₀ g).2, show 0 ≤ η / (2 * (n : ℝ)) by positivity],
        by linarith [(hpStar g).2, (hp₀ g).1, show 0 ≤ η / (2 * (n : ℝ)) by positivity]⟩)
  have hpot_nn : 0 ≤ pot (tatonnementIter Z η δ p₀ (K + 1)) := sum_nonneg fun _ _ => sq_nonneg _
  have hle_n : ((K + 1 : ℕ) : ℝ) * μ ≤ n := by linarith [htelescope (K + 1) le_rfl]
  exact not_lt_of_ge ((le_div_iff₀ hμ_pos).2 (by exact_mod_cast hle_n))
    (Nat.lt_floor_add_one ((n : ℝ) / μ))

/-- **Theorem 6.9** ([CodenottiVaradarajan2007], Section 6.3.1, p. 147): for a unit-supply WGS
exchange economy `E` with nonnegative ray-concave utilities (`IsRayConcave`), whose excess demand
`Z'`, induced by Marshallian demands `d i`, is continuous, homogeneous of degree `0` and satisfies
Walras's law, parameters `0 < η ≤ 1` and `0 < ε ≤ 1`, separation constant
`δ = tatonnementDelta |G| ε η`, and any starting price vector `p₀ ∈ tatonnementBox G η`, projected
discrete tâtonnement finds a weak `(1 + ε)`-approximate equilibrium of
`E.withPhantomTrader η hη0.le` inside `tatonnementOuterBox G η` within `⌊|G| / μ⌋` iterations. -/
theorem exists_le_tatonnementIter_isWeakApproxEquilibrium [Nonempty G]
    {E : ExchangeMarket I G} (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z' : (G → ℝ) → G → ℝ}
    (hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g,
      Z' q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hsup : ∀ g, E.totalSupply g = 1)
    (hH' : IsHomogeneousDegZero Z') (hW' : SatisfiesWalrasLaw Z')
    (hWGS' : IsWeakGrossSubstitutes Z')
    (hcont' : ContinuousOn Z' {q : G → ℝ | ∀ g, 0 < q g})
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ tatonnementBox G η) :
    let δ := tatonnementDelta (Fintype.card G) ε η
    let μ := tatonnementMu (Fintype.card G) η δ
    ∃ k ≤ Nat.floor ((Fintype.card G : ℝ) / μ),
      tatonnementIter (phantomExcessDemand Z' η) η δ p₀ k ∈ tatonnementOuterBox G η ∧
        (E.withPhantomTrader η hη0.le).IsWeakApproxEquilibrium (1 + ε)
          (tatonnementIter (phantomExcessDemand Z' η) η δ p₀ k) := by
  intro δ μ
  have hX_nn : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, -1 ≤ Z' q g :=
    neg_one_le_of_totalSupply_eq_one hd hZ'_eq hsup
  obtain ⟨pStar, hpStar_box, hpStar_eq⟩ :=
    exists_mem_tatonnementBox_isWalrasianEquilibrium hη0 hη1 hH' hW' hX_nn hcont'
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
    dsimp only [δ, tatonnementDelta]
    positivity
  obtain ⟨k, hk_le, hk_in, hk_lt⟩ := exists_le_tatonnementIter_sep_lt
    (satisfiesWalrasLaw_phantomExcessDemand hW' η) hη0 hη1 hδ_pos
    (fun p hp => sum_sq_phantomExcessDemand_le hη0 hη1 hW' hX_nn hp) hpStar_box hp₀
  refine ⟨k, hk_le, hk_in, ?_⟩
  by_contra hnot
  linarith [expenditure_phantomExcessDemand_ge_delta hray hu_nn hd hZ'_eq hH' hW' hWGS'
    hη0 hε0 hε1 hpStar_box hpStar_eq hk_in hnot]

/-- Transfer a weak `(1 + ε / 3)`-approximate equilibrium of `E.unitRescale.withPhantomTrader`
back to a weak `(1 + ε)`-approximate equilibrium of `E`. -/
theorem ExchangeMarket.isWeakApproxEquilibrium_of_unitRescale_withPhantomTrader
    {E : ExchangeMarket I G} (hW : ∀ g, 0 < E.totalSupply g)
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 3) {p : G → ℝ}
    (hp : (E.unitRescale.withPhantomTrader (ε / 3) (by positivity)).IsWeakApproxEquilibrium
      (1 + ε / 3) p) :
    E.IsWeakApproxEquilibrium (1 + ε) (fun g => p g / E.totalSupply g) := by
  have hu_nn' : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.unitRescale.utility i b := fun i b hb =>
    hu_nn i _ fun g => mul_nonneg (hW g).le (hb g)
  have hM' := E.unitRescale.isWeakApproxEquilibrium_of_withPhantomTrader
    (fun g => E.unitRescale_totalSupply (hW g)) hu_nn' (by positivity) hp
  exact ((E.isWeakApproxEquilibrium_unitRescale_iff hW ((1 + ε / 3) * (1 + ε / 3)) _).1
    hM').mono (by nlinarith) hu_nn

/-- Shared unit-supply rescaling transfer for WGS excess-demand solvers: given a positively
supplied exchange market `E` with ray-concave nonnegative utilities, Marshallian demands `d`, and
continuous degree-`0` homogeneous Walrasian WGS excess demand `Z`, transfers all nine demand,
unit-supply, homogeneity, Walras's law, WGS, and continuity hypotheses to `E.unitRescale`. -/
theorem ExchangeMarket.unitRescale_wgs_transfer
    {E : ExchangeMarket I G} (hW : ∀ g, 0 < E.totalSupply g)
    (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z : (G → ℝ) → G → ℝ}
    (hZ_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hH : IsHomogeneousDegZero Z) (hWalras : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z)
    (hcont : ContinuousOn Z {q : G → ℝ | ∀ g, 0 < q g}) :
    let d' : I → (G → ℝ) → G → ℝ :=
      fun i q g => d i (fun l => q l / E.totalSupply l) g / E.totalSupply g
    let Z' : (G → ℝ) → G → ℝ := fun p g => Z (fun l => p l / E.totalSupply l) g / E.totalSupply g
    (∀ i, IsRayConcave (E.unitRescale.utility i)) ∧
    (∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.unitRescale.utility i b) ∧
    (∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d' i q ∈ E.unitRescale.demandSet q i) ∧
    (∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g,
      Z' q g = (∑ i : I, d' i q g) - E.unitRescale.totalSupply g) ∧
    (∀ g, E.unitRescale.totalSupply g = 1) ∧
    IsHomogeneousDegZero Z' ∧ SatisfiesWalrasLaw Z' ∧ IsWeakGrossSubstitutes Z' ∧
    ContinuousOn Z' {q : G → ℝ | ∀ g, 0 < q g} := by
  intro d' Z'
  have hray' : ∀ i, IsRayConcave (E.unitRescale.utility i) := fun i b hb c hc0 hc1 => by
    have hmul : (fun g => E.totalSupply g * (c • b) g) = c • (fun g => E.totalSupply g * b g) :=
      funext fun g => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [E.unitRescale_utility, E.unitRescale_utility, hmul]
    exact hray i (fun g => mul_nonneg (hW g).le (hb g)) hc0 hc1
  have hu_nn' : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.unitRescale.utility i b := fun i b hb =>
    hu_nn i _ fun g => mul_nonneg (hW g).le (hb g)
  have hd' : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d' i q ∈ E.unitRescale.demandSet q i := by
    intro q hq i
    have hmem := (Market.mem_demandSet).1 <|
      (E.mem_demandSet).1 (hd (fun l => div_pos (hq l) (hW l)) i)
    have hrec : (fun l => E.totalSupply l * d' i q l) = d i (fun l => q l / E.totalSupply l) :=
      funext fun l => mul_div_cancel₀ _ (hW l).ne'
    rw [ExchangeMarket.mem_demandSet, Market.mem_demandSet,
      E.isBudgetFeasible_unitRescale_iff hW q i (d' i q), E.unitRescale_utility, hrec]
    simp only [E.unitRescale_utility]
    rwa [E.forall_isBudgetFeasible_unitRescale_iff hW q i (P := fun y => E.utility i y ≤ _)]
  have hsup' : ∀ g, E.unitRescale.totalSupply g = 1 := fun g => E.unitRescale_totalSupply (hW g)
  have hZ'_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g,
      Z' q g = (∑ i : I, d' i q g) - E.unitRescale.totalSupply g := fun q hq g => by
    dsimp only [Z', d']
    rw [hZ_eq (fun l => div_pos (hq l) (hW l)) g, sub_div, ← sum_div, div_self (hW g).ne', hsup' g]
  have hH' : IsHomogeneousDegZero Z' := fun c hc q hq => funext fun g => by
    dsimp only [Z']
    have hsmul : (fun l => (c • q) l / E.totalSupply l) = c • (fun l => q l / E.totalSupply l) :=
      funext fun l => by simp [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [hsmul, hH hc fun l => div_pos (hq l) (hW l)]
  have hW' : SatisfiesWalrasLaw Z' := fun q hq => by
    rw [← expenditure_div_left]
    exact hWalras fun l => div_pos (hq l) (hW l)
  have hcont' : ContinuousOn Z' {q : G → ℝ | ∀ g, 0 < q g} := by
    have hcomp := hcont.comp (s := {q : G → ℝ | ∀ g, 0 < q g})
      (continuous_pi fun l => (continuous_apply l).div_const (E.totalSupply l)).continuousOn
      fun q hq l => div_pos (hq l) (hW l)
    exact continuousOn_pi.2 fun g => ((continuous_apply g).comp_continuousOn hcomp).div_const _
  exact ⟨hray', hu_nn', hd', hZ'_eq, hsup', hH', hW', isWeakGrossSubstitutes_unitRescale hW hWGS,
    hcont'⟩

/-- **End-to-end excess-demand oracle guarantee (Theorem 6.10 iteration bound)**
([CodenottiVaradarajan2007], Section 6.3.1, Theorem 6.10, p. 148): for any positively supplied
WGS exchange economy `E` (`∀ g, 0 < E.totalSupply g`) with nonnegative ray-concave utilities
(`IsRayConcave`), whose excess demand `Z`, induced by Marshallian demands `d i`, is continuous,
homogeneous of degree `0` and satisfies Walras's law, and accuracy `0 < ε ≤ 1`, running projected
discrete tâtonnement on the rescaled, regularized excess-demand oracle with `η = ε / 3` from uniform
prices `(fun _ => 1) ∈ Δ` visits within `⌊|G| / μ⌋` oracle calls a price vector
`p_k ∈ tatonnementOuterBox G η` whose strictly positive un-rescaled image
`(fun g => p_k g / E.totalSupply g)` is a weak `(1 + ε)`-approximate equilibrium of the
original market `E`. -/
theorem exists_weakApproxEquilibrium_of_wgs_oracle [Nonempty G]
    {E : ExchangeMarket I G} (hW : ∀ g, 0 < E.totalSupply g)
    (hray : ∀ i, IsRayConcave (E.utility i))
    (hu_nn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ E.utility i b)
    {d : I → (G → ℝ) → G → ℝ}
    (hd : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ i, d i q ∈ E.demandSet q i)
    {Z : (G → ℝ) → G → ℝ}
    (hZ_eq : ∀ ⦃q : G → ℝ⦄, (∀ g, 0 < q g) → ∀ g, Z q g = (∑ i : I, d i q g) - E.totalSupply g)
    (hH : IsHomogeneousDegZero Z) (hWalras : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z)
    (hcont : ContinuousOn Z {q : G → ℝ | ∀ g, 0 < q g})
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let Z' : (G → ℝ) → G → ℝ := fun p g => Z (fun l => p l / E.totalSupply l) g / E.totalSupply g
    let η : ℝ := ε / 3
    let δ : ℝ := tatonnementDelta (Fintype.card G) η η
    let μ : ℝ := tatonnementMu (Fintype.card G) η δ
    ∃ k ≤ Nat.floor ((Fintype.card G : ℝ) / μ),
      tatonnementIter (phantomExcessDemand Z' η) η δ (fun _ => 1) k ∈
          tatonnementOuterBox G η ∧
        E.IsWeakApproxEquilibrium (1 + ε)
          (fun g =>
            tatonnementIter (phantomExcessDemand Z' η) η δ (fun _ => 1) k g / E.totalSupply g) := by
  intro Z' η δ μ
  have hη0 : 0 < η := by
    dsimp only [η]
    positivity
  have hη1 : η ≤ 1 := by
    dsimp only [η]
    linarith
  obtain ⟨hray', hu_nn', hd', hZ'_eq, hsup', hH', hW', hWGS', hcont'⟩ :=
    E.unitRescale_wgs_transfer hW hray hu_nn hd hZ_eq hH hWalras hWGS hcont
  have hp0_box : (fun _ : G => (1 : ℝ)) ∈ tatonnementBox G η := fun g =>
    ⟨(div_le_one (by positivity)).2 (by cast_linarith [Fintype.card_pos (α := G), hη1]), le_rfl⟩
  obtain ⟨k, hk_le, hk_in, hk_approx⟩ :=
    exists_le_tatonnementIter_isWeakApproxEquilibrium hray' hu_nn' hd' hZ'_eq hsup'
      hH' hW' hWGS' hcont' hη0 hη1 hη0 hη1 hp0_box
  exact ⟨k, hk_le, hk_in,
    E.isWeakApproxEquilibrium_of_unitRescale_withPhantomTrader hW hu_nn hε0.le (by linarith)
      hk_approx⟩

namespace CobbDouglasExchangeMarket

variable (E : CobbDouglasExchangeMarket I G)

omit [Fintype I] in
theorem isRayConcave_toExchangeMarket_utility (i : I) :
    IsRayConcave (E.toExchangeMarket.utility i) :=
  E.toExchangeMarket_utility i ▸ isRayConcave_cobbDouglasUtility (E.sum_weight i)

omit [Fintype I] in
theorem toExchangeMarket_utility_nonneg (i : I) {b : G → ℝ} (hb : ∀ g, 0 ≤ b g) :
    0 ≤ E.toExchangeMarket.utility i b :=
  E.toExchangeMarket_utility i ▸ cobbDouglasUtility_nonneg hb

theorem continuousOn_excessDemandFn :
    ContinuousOn E.excessDemandFn {q : G → ℝ | ∀ g, 0 < q g} := by
  refine continuousOn_pi.2 fun g => ?_
  simp_rw [E.excessDemandFn_eq]
  exact (continuousOn_finsetSum univ fun i _ =>
    (continuous_const.mul (continuous_expenditure_left _)).continuousOn.div₀
      (continuous_apply g).continuousOn fun q hq => (hq g).ne').sub continuousOn_const

omit [Fintype I] in
theorem cobbDouglasDemand_mem_toExchangeMarket_demandSet {q : G → ℝ} (hq : ∀ g, 0 < q g) (i : I) :
    cobbDouglasDemand (E.weight i) q (expenditure q (E.endowment i)) ∈
      E.toExchangeMarket.demandSet q i := by
  rw [ExchangeMarket.mem_demandSet, E.toExchangeMarket_utility,
    ExchangeMarket.income_eq, E.toExchangeMarket_endowment]
  exact cobbDouglasDemand_mem_demandSet (E.weight_nonneg i) (E.sum_weight i) hq
    (expenditure_nonneg (fun g => (hq g).le) (E.endowment_nonneg i))

/-- Direct instantiation of **Theorem 6.10** (`exists_weakApproxEquilibrium_of_wgs_oracle`) for any
positively supplied `CobbDouglasExchangeMarket`: discharges ray concavity, nonnegativity,
Marshallian demand optimality, Walras's law, WGS, and continuity automatically. -/
theorem exists_weakApproxEquilibrium_tatonnement [Nonempty G]
    (hW : ∀ g, 0 < E.toExchangeMarket.totalSupply g) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let W := E.toExchangeMarket.totalSupply
    let Z' : (G → ℝ) → G → ℝ := fun p g => E.excessDemandFn (fun l => p l / W l) g / W g
    let η : ℝ := ε / 3
    let δ : ℝ := tatonnementDelta (Fintype.card G) η η
    let μ : ℝ := tatonnementMu (Fintype.card G) η δ
    ∃ k ≤ Nat.floor ((Fintype.card G : ℝ) / μ),
      tatonnementIter (phantomExcessDemand Z' η) η δ (fun _ => 1) k ∈
          tatonnementOuterBox G η ∧
        E.toExchangeMarket.IsWeakApproxEquilibrium (1 + ε)
          (fun g => tatonnementIter (phantomExcessDemand Z' η) η δ (fun _ => 1) k g / W g) :=
  exists_weakApproxEquilibrium_of_wgs_oracle hW
    E.isRayConcave_toExchangeMarket_utility
    (fun i _ hb => E.toExchangeMarket_utility_nonneg i hb)
    (fun _ hq i => E.cobbDouglasDemand_mem_toExchangeMarket_demandSet hq i)
    (fun _ _ g => by simp only [E.excessDemandFn_eq, cobbDouglasDemand_apply])
    E.isHomogeneousDegZero_excessDemandFn E.satisfiesWalrasLaw_excessDemandFn
    E.isWeakGrossSubstitutes_excessDemandFn E.continuousOn_excessDemandFn hε0 hε1

end CobbDouglasExchangeMarket

end DiscreteTatonnement

end Cslib.GameTheory.Market
