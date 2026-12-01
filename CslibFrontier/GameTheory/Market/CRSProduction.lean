/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.HomogeneousFisher
public import CslibFrontier.GameTheory.Market.Production
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-returns-to-scale production economies and log-price convex programs

Following Jain and Varadarajan (2006) as presented in [CodenottiVaradarajan2007], Section 6.6,
pp. 152–155, this module formalizes constant-returns-to-scale (CRS) production economies, their
bridge to `ProductionEconomy`, the consumer-elimination reduction `M → M'`, the exact equilibrium
characterization via inequality system `G` `(6.10)`–`(6.14)`, and the `π_j = e^{ψ_j}` convex
feasibility program for linear, Cobb–Douglas, and substitutes CES (`0 < ρ < 1`) technologies:

1. **Unit cost functions (`unitCost`, p. 153):**
   for a positively homogeneous degree-`1` technology `f : (G → ℝ) → ℝ`,
   `unitCost f π = sInf {expenditure π z | z ≥ 0 ∧ 1 ≤ f z}` characterizes bounded (zero) maximum
   profit: `p₀ ≤ unitCost f π ↔ ∀ z ≥ 0, p₀ * f z ≤ expenditure π z`
   (`le_unitCost_iff_forall_mul_le`). Exact closed-form formulas are derived for linear,
   Cobb–Douglas, and CES (`0 < ρ < 1`) functions (`le_unitCost_linearUtility_iff`,
   `unitCost_cobbDouglasUtility`, `unitCost_cesUtility`), together with convexity of the log-price
   zero-profit constraints `exp (ψ o) ≤ unitCost f (exp ∘ ψ)` (`§6.6.2`, p. 155).
2. **CRS production economies and `ProductionEconomy` bridge (`CRSProductionEconomy`,
   pp. 152–153):**
   each consumer `i : I` has a nonnegative endowment `endowment i` and homogeneous-of-degree-`1`
   utility `utility i`; each producer `k : K` outputs good `outputGood k` using a homogeneous
   degree-`1` technology `prodFn k`. Under CRS, every profit-maximizing plan earns zero profit, so
   equilibria of `CRSProductionEconomy` coincide with `ProductionEconomy.IsCompetitiveEquilibrium`
   for any valid ownership-share matrix
   (`CRSProductionEconomy.isEquilibrium_iff_toProductionEconomy`).
3. **Consumer-utility elimination `M → M'` (`elimConsumerUtilities`, pp. 153–154):**
   adjoining a dedicated good `inr i` and utility-producing firm `inr i` for each consumer `i`
   reduces `M` to an economy `M'` where each consumer desires only their own good, with exact
   equilibrium correspondence (`isEquilibrium_elimConsumerUtilities_of_isEquilibrium`,
   `isEquilibrium_of_elimConsumerUtilities`).
4. **System `G` `(6.10)`–`(6.14)` and log-price convex feasibility (`§6.6.1`–`§6.6.2`,
   pp. 154–155):**
   any feasible solution `(π, x, z, q)` of System `G` with `∀ i, 0 < π (inr i)` satisfies exact
   zero-profit production and consumer optimality, hence is an equilibrium of `M`
   (`isEquilibrium_of_isSystemGFeasible`), and conversely every equilibrium with positive consumer
   unit costs solves System `G` (`exists_isSystemGFeasible_of_isEquilibrium`). Substituting
   `π = exp ∘ ψ` yields `IsLogPriceFeasible`, equivalent to positive-price equilibria
   (`isLogPriceFeasible_iff_isSystemGFeasible_exp`) and **convex** whenever all utilities and
   technologies are concave with convex log-price unit-cost constraints — in particular, for any
   combination of linear, Cobb–Douglas, and `0 < ρ < 1` CES functions
   (`convex_setOf_isLogPriceFeasible`).

## Main definitions

* `Cslib.GameTheory.Market.unitCost`: minimum unit production cost `c_k(π)`
  ([CodenottiVaradarajan2007], Section 6.6, p. 153).
* `Cslib.GameTheory.Market.CRSProductionEconomy`: constant-returns-to-scale production economy,
  with `IsProfitMaxPlan`, `IsEquilibrium`, `toProductionEconomy`, `elimConsumerUtilities`,
  `IsSystemGFeasible` (`(6.10)`–`(6.14)`), and `IsLogPriceFeasible`.

## Main results

* `Cslib.GameTheory.Market.le_unitCost_iff_forall_mul_le`: unit-cost zero-profit characterization
  ([CodenottiVaradarajan2007], Section 6.6, p. 153).
* `Cslib.GameTheory.Market.le_unitCost_linearUtility_iff`,
  `Cslib.GameTheory.Market.unitCost_cobbDouglasUtility`,
  `Cslib.GameTheory.Market.unitCost_cesUtility`: closed-form unit costs for linear, Cobb–Douglas,
  and `0 < ρ < 1` CES technologies (`§6.6.2`, p. 155).
* `Cslib.GameTheory.Market.convex_logPriceUnitCost_linear`,
  `Cslib.GameTheory.Market.convex_logPriceUnitCost_cobbDouglas`,
  `Cslib.GameTheory.Market.convex_logPriceUnitCost_ces`: convexity of log-price constraint `(6.12)`.
* `Cslib.GameTheory.Market.CRSProductionEconomy.isEquilibrium_iff_toProductionEconomy`: exact
  bridge between CRS production equilibria and `ProductionEconomy.IsCompetitiveEquilibrium`.
* `CRSProductionEconomy.isEquilibrium_elimConsumerUtilities_of_isEquilibrium`,
  `CRSProductionEconomy.isEquilibrium_of_elimConsumerUtilities`: exact equilibrium correspondence
  for `M → M'` ([CodenottiVaradarajan2007], pp. 153–154).
* `CRSProductionEconomy.isEquilibrium_of_isSystemGFeasible`,
  `CRSProductionEconomy.exists_isSystemGFeasible_of_isEquilibrium`: exact equilibrium
  characterization via System `G` `(6.10)`–`(6.14)` ([CodenottiVaradarajan2007], Section 6.6.1,
  pp. 154–155).
* `CRSProductionEconomy.isLogPriceFeasible_iff_isSystemGFeasible_exp`,
  `CRSProductionEconomy.convex_setOf_isLogPriceFeasible`: log-price convex feasibility formulation
  ([CodenottiVaradarajan2007], Section 6.6.2, p. 155).

## References

* [CodenottiVaradarajan2007], Section 6.6, Equations `(6.10)`–`(6.14)`, pp. 152–155
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set
open scoped BigOperators

/-! ### Unit cost functions for constant-returns-to-scale technologies (`§6.6`, p. 153) -/

section UnitCost

variable {G : Type*} [Fintype G]

/-- **Unit cost function** `c_f(π) = inf {expenditure π z | z ≥ 0 ∧ 1 ≤ f z}` for a CRS technology
`f : (G → ℝ) → ℝ` at price vector `π` ([CodenottiVaradarajan2007], Section 6.6, p. 153). -/
noncomputable def unitCost (f : (G → ℝ) → ℝ) (π : G → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 1 ≤ f z ∧ c = expenditure π z}

private theorem unitCost_set_nonempty {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    (hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < f z) (π : G → ℝ) :
    {c : ℝ | ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 1 ≤ f z ∧ c = expenditure π z}.Nonempty := by
  obtain ⟨z₀, hz₀_nn, hz₀_pos⟩ := hprod
  refine ⟨expenditure π ((f z₀)⁻¹ • z₀), (f z₀)⁻¹ • z₀,
    fun g => mul_nonneg (inv_pos.2 hz₀_pos).le (hz₀_nn g), ?_, rfl⟩
  rw [hhom hz₀_nn (inv_pos.2 hz₀_pos), inv_mul_cancel₀ hz₀_pos.ne']

private theorem unitCost_set_bddBelow (f : (G → ℝ) → ℝ) {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g) :
    BddBelow {c : ℝ | ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 1 ≤ f z ∧ c = expenditure π z} :=
  ⟨0, by rintro _ ⟨z, hz_nn, -, rfl⟩; exact expenditure_nonneg hπ hz_nn⟩

theorem unitCost_nonneg {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    (hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < f z) {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g) :
    0 ≤ unitCost f π :=
  le_csInf (unitCost_set_nonempty hhom hprod π) fun _ ⟨_, hz_nn, _, hEq⟩ =>
    hEq ▸ expenditure_nonneg hπ hz_nn

/-- **Zero-profit characterization via `unitCost`** ([CodenottiVaradarajan2007], Section 6.6,
p. 153): for a productive positively homogeneous degree-`1` technology `f`, nonnegative input prices
`π ≥ 0`, and output price `p₀ ≥ 0`, `p₀ ≤ unitCost f π` holds if and only if no nonnegative input
plan makes strictly positive profit (`∀ z ≥ 0, p₀ * f z ≤ expenditure π z`). -/
theorem le_unitCost_iff_forall_mul_le {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    (hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < f z) {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g)
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    p₀ ≤ unitCost f π ↔ ∀ z : G → ℝ, (∀ g, 0 ≤ z g) → p₀ * f z ≤ expenditure π z := by
  constructor
  · intro hle z hz
    rcases le_or_gt (f z) 0 with hf0 | hf_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos hp₀ hf0).trans (expenditure_nonneg hπ hz)
    · have hmem : expenditure π ((f z)⁻¹ • z) ∈
          {c : ℝ | ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ 1 ≤ f y ∧ c = expenditure π y} :=
        ⟨(f z)⁻¹ • z, fun g => mul_nonneg (inv_pos.2 hf_pos).le (hz g),
          by rw [hhom hz (inv_pos.2 hf_pos), inv_mul_cancel₀ hf_pos.ne'], rfl⟩
      have hinf := hle.trans (csInf_le (unitCost_set_bddBelow f hπ) hmem)
      rw [expenditure_smul_right, le_inv_mul_iff₀ hf_pos] at hinf
      linarith
  · intro hall
    refine le_csInf (unitCost_set_nonempty hhom hprod π) ?_
    rintro _ ⟨z, hz, hf1, rfl⟩
    calc p₀ = p₀ * 1 := (mul_one p₀).symm
      _ ≤ p₀ * f z := mul_le_mul_of_nonneg_left hf1 hp₀
      _ ≤ expenditure π z := hall z hz

theorem unitCost_le_expenditure {f : (G → ℝ) → ℝ} {π z : G → ℝ}
    (hπ : ∀ g, 0 ≤ π g) (hz : ∀ g, 0 ≤ z g) (hf : 1 ≤ f z) :
    unitCost f π ≤ expenditure π z :=
  csInf_le (unitCost_set_bddBelow f hπ) ⟨z, hz, hf, rfl⟩

/-- **Linear technology unit-cost characterization** ([CodenottiVaradarajan2007], Section 6.6.2,
p. 155): for `a` with `∃ g, 0 < a g` and `π ≥ 0`, `p₀ ≤ unitCost (linearUtility a) π`
(`p₀ ≥ 0`) holds iff `a g * p₀ ≤ π g` for every good `g`. -/
theorem le_unitCost_linearUtility_iff {a π : G → ℝ}
    (hpos : ∃ g, 0 < a g) (hπ : ∀ g, 0 ≤ π g) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    p₀ ≤ unitCost (linearUtility a) π ↔ ∀ g : G, a g * p₀ ≤ π g := by
  classical
  have hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < linearUtility a z := by
    obtain ⟨g₀, hg₀⟩ := hpos
    refine ⟨Pi.single g₀ 1, fun g => by by_cases h : g = g₀ <;> simp [h], ?_⟩
    rw [linearUtility_eq_sum, Finset.sum_eq_single g₀ (fun g _ h => by simp [h])
      (fun h => (h (mem_univ g₀)).elim)]
    simpa using hg₀
  rw [le_unitCost_iff_forall_mul_le (isHomogeneousDegOne_linearUtility a) hprod hπ hp₀]
  constructor
  · intro hall g
    have h1 := hall (Pi.single g 1) fun k => by by_cases h : k = g <;> simp [h]
    rw [linearUtility_eq_sum, expenditure_eq_sum,
      Finset.sum_eq_single g (fun k _ hk => by simp [hk]) (fun h => (h (mem_univ g)).elim),
      Finset.sum_eq_single g (fun k _ hk => by simp [hk]) (fun h => (h (mem_univ g)).elim)] at h1
    simp only [Pi.single_eq_same, mul_one] at h1
    linarith
  · intro hle z hz
    rw [linearUtility_eq_sum, expenditure_eq_sum, mul_sum]
    exact sum_le_sum fun g _ => by
      have := mul_le_mul_of_nonneg_right (hle g) (hz g)
      linarith

/-- **Closed-form Cobb–Douglas unit cost** ([CodenottiVaradarajan2007], Section 6.6.2, p. 155):
for positive exponents `a > 0` summing to `1` and positive prices `π > 0`,
`unitCost (cobbDouglasUtility a) π = ∏ g, (π g / a g) ^ (a g)`. -/
theorem unitCost_cobbDouglasUtility {a π : G → ℝ} (ha : ∀ g, 0 < a g) (ha_sum : ∑ g : G, a g = 1)
    (hπ : ∀ g, 0 < π g) :
    unitCost (cobbDouglasUtility a) π = ∏ g : G, (π g / a g) ^ (a g) := by
  have hhom : IsHomogeneousDegOne (cobbDouglasUtility a) :=
    fun _ hb _ hc => cobbDouglasUtility_smul ha_sum hb hc
  have hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < cobbDouglasUtility a z :=
    ⟨fun _ => 1, fun _ => zero_le_one, by simp [cobbDouglasUtility_eq_prod]⟩
  set C : ℝ := ∏ g : G, (π g / a g) ^ (a g)
  have hC_pos : 0 < C := prod_pos fun g _ => Real.rpow_pos_of_pos (div_pos (hπ g) (ha g)) _
  refine le_antisymm ?_ ?_
  · let z : G → ℝ := fun g => (a g / π g) * C
    have hz_nn : ∀ g, 0 ≤ z g := fun g => mul_nonneg (div_nonneg (ha g).le (hπ g).le) hC_pos.le
    have hfz : cobbDouglasUtility a z = 1 := by
      simp only [cobbDouglasUtility_eq_prod, z]
      have h1 : ∏ g : G, ((a g / π g) * C) ^ (a g) =
          (∏ g : G, (a g / π g) ^ (a g)) * C := by
        simp_rw [fun g => Real.mul_rpow (div_nonneg (ha g).le (hπ g).le) hC_pos.le,
          prod_mul_distrib, ← Real.rpow_sum_of_pos hC_pos, ha_sum, Real.rpow_one]
      rw [h1, ← prod_mul_distrib]
      exact prod_eq_one fun g _ => by
        rw [← Real.mul_rpow (div_nonneg (ha g).le (hπ g).le) (div_nonneg (hπ g).le (ha g).le)]
        have hinv : a g / π g * (π g / a g) = 1 := by field_simp [(ha g).ne', (hπ g).ne']
        rw [hinv, Real.one_rpow]
    have hexp : expenditure π z = C := by
      rw [expenditure_eq_sum]
      have hterm : ∀ g : G, π g * z g = a g * C := fun g => by
        dsimp only [z]; field_simp [(hπ g).ne']
      rw [sum_congr rfl fun g _ => hterm g, ← sum_mul, ha_sum, one_mul]
    exact hexp ▸ unitCost_le_expenditure (fun g => (hπ g).le) hz_nn hfz.ge
  · rw [le_unitCost_iff_forall_mul_le hhom hprod (fun g => (hπ g).le) hC_pos.le]
    intro z hz
    have hgm := Real.geom_mean_le_arith_mean_weighted univ a
      (fun g => π g * z g / a g) (fun g _ => (ha g).le) ha_sum
      (fun g _ => div_nonneg (mul_nonneg (hπ g).le (hz g)) (ha g).le)
    have ham : ∑ g : G, a g * (π g * z g / a g) = expenditure π z := by
      rw [expenditure_eq_sum]
      exact sum_congr rfl fun g _ => mul_div_cancel₀ _ (ha g).ne'
    have hprod_eq : ∏ g : G, (π g * z g / a g) ^ (a g) = C * cobbDouglasUtility a z := by
      rw [cobbDouglasUtility_eq_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun g _ => ?_
      have hmul : π g * z g / a g = (π g / a g) * z g := by ring
      rw [hmul, Real.mul_rpow (div_nonneg (hπ g).le (ha g).le) (hz g)]
    linarith

/-- **Closed-form CES unit cost** ([CodenottiVaradarajan2007], Section 6.6.2, p. 155): for
`a > 0`, `0 < ρ < 1`, `σ = 1 / (1 - ρ)`, and positive prices `π > 0`,
`unitCost (cesUtility a ρ) π = (∑ g, (a g) ^ σ * (π g) ^ (1 - σ)) ^ (1 / (1 - σ))`. -/
theorem unitCost_cesUtility [Nonempty G] {a π : G → ℝ} {ρ : ℝ}
    (ha : ∀ g, 0 < a g) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hπ : ∀ g, 0 < π g) :
    let σ : ℝ := 1 / (1 - ρ)
    unitCost (cesUtility a ρ) π = (∑ g : G, (a g) ^ σ * (π g) ^ (1 - σ)) ^ (1 / (1 - σ)) := by
  intro σ
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1σ_eq : 1 - σ = -ρ / (1 - ρ) := by dsimp only [σ]; field_simp [h1ρ_pos.ne']; ring
  have h1σ_neg : 1 - σ < 0 := by rw [h1σ_eq]; exact div_neg_of_neg_of_pos (by linarith) h1ρ_pos
  set D : ℝ := ∑ g : G, (a g) ^ σ * (π g) ^ (1 - σ)
  have hD_pos : 0 < D := sum_pos
    (fun g _ => mul_pos (Real.rpow_pos_of_pos (ha g) _) (Real.rpow_pos_of_pos (hπ g) _))
    univ_nonempty
  set C : ℝ := D ^ (1 / (1 - σ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hD_pos _
  have hhom : IsHomogeneousDegOne (cesUtility a ρ) :=
    isHomogeneousDegOne_cesUtility (fun g => (ha g).le) hρ0.ne'
  have hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < cesUtility a ρ z := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
    rw [cesUtility_of_pos_exp hρ0]
    exact Real.rpow_pos_of_pos (sum_pos (fun g _ => by simpa using ha g) univ_nonempty) _
  have hD_eq_ces : D = ∑ g : G, (a g) ^ (1 / (1 - ρ)) * (π g) ^ (-ρ / (1 - ρ)) :=
    sum_congr rfl fun g _ => by rw [h1σ_eq]
  have hces_at_dem : ∀ m : ℝ, 0 < m →
      cesUtility a ρ (cesDemand a ρ π m) = m * D ^ ((1 - ρ) / ρ) := fun m hm => by
    have hdem_pos : ∀ g : G, 0 < cesDemand a ρ π m g := fun g => by
      rw [cesDemand_apply, ← hD_eq_ces]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos (ha g) _) (Real.rpow_pos_of_pos (hπ g) _))
        (div_pos hm hD_pos)
    rw [cesUtility_of_bundle_pos a ρ hdem_pos]
    have hterm : ∀ g : G, a g * (cesDemand a ρ π m g) ^ ρ =
        ((a g) ^ σ * (π g) ^ (1 - σ)) * (m / D) ^ ρ := fun g => by
      rw [cesDemand_apply, ← hD_eq_ces,
        Real.mul_rpow (div_nonneg (Real.rpow_nonneg (ha g).le _) (Real.rpow_nonneg (hπ g).le _))
          (div_pos hm hD_pos).le,
        Real.div_rpow (Real.rpow_nonneg (ha g).le _) (Real.rpow_nonneg (hπ g).le _),
        ← Real.rpow_mul (ha g).le, ← Real.rpow_mul (hπ g).le]
      have ha_pow : a g * (a g) ^ (1 / (1 - ρ) * ρ) = (a g) ^ σ := by
        calc a g * (a g) ^ (1 / (1 - ρ) * ρ) = (a g) ^ (1 + 1 / (1 - ρ) * ρ) := by
                rw [Real.rpow_add (ha g), Real.rpow_one]
          _ = (a g) ^ σ := by dsimp only [σ]; congr 1; field_simp [h1ρ_pos.ne']; ring
      have hπ_pow : ((π g) ^ (1 / (1 - ρ) * ρ))⁻¹ = (π g) ^ (1 - σ) := by
        rw [← Real.rpow_neg (hπ g).le, h1σ_eq]; congr 1; field_simp [h1ρ_pos.ne']
      calc a g * (((a g) ^ (1 / (1 - ρ) * ρ) / (π g) ^ (1 / (1 - ρ) * ρ)) * (m / D) ^ ρ)
          = (a g * (a g) ^ (1 / (1 - ρ) * ρ)) * ((π g) ^ (1 / (1 - ρ) * ρ))⁻¹ * (m / D) ^ ρ := by
              rw [div_eq_mul_inv]; ring
        _ = ((a g) ^ σ * (π g) ^ (1 - σ)) * (m / D) ^ ρ := by rw [ha_pow, hπ_pow]
    simp_rw [hterm, ← sum_mul]
    rw [Real.mul_rpow hD_pos.le (Real.rpow_nonneg (div_pos hm hD_pos).le _),
      ← Real.rpow_mul (div_pos hm hD_pos).le, mul_one_div_cancel hρ0.ne', Real.rpow_one]
    have hD_exp : D ^ (1 / ρ) * D⁻¹ = D ^ ((1 - ρ) / ρ) := by
      rw [← Real.rpow_neg_one D, ← Real.rpow_add hD_pos]; congr 1; field_simp [hρ0.ne']; ring
    calc D ^ (1 / ρ) * (m / D) = m * (D ^ (1 / ρ) * D⁻¹) := by ring
      _ = m * D ^ ((1 - ρ) / ρ) := by rw [hD_exp]
  have hC_mul_inv : C * D ^ ((1 - ρ) / ρ) = 1 := by
    dsimp only [C]
    rw [← Real.rpow_add hD_pos]
    have hexp0 : 1 / (1 - σ) + (1 - ρ) / ρ = 0 := by
      rw [h1σ_eq]; field_simp [h1ρ_pos.ne', hρ0.ne']; ring
    rw [hexp0, Real.rpow_zero]
  refine le_antisymm ?_ ?_
  · let z : G → ℝ := cesDemand a ρ π C
    have hz_nn : ∀ g, 0 ≤ z g := fun g => by
      dsimp only [z]; rw [cesDemand_apply, ← hD_eq_ces]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (ha g).le _) (Real.rpow_nonneg (hπ g).le _))
        (div_pos hC_pos hD_pos).le
    have hfz : cesUtility a ρ z = 1 := (hces_at_dem C hC_pos).trans hC_mul_inv
    have hexp : expenditure π z = C := expenditure_cesDemand ha hρ1 hπ C
    exact hexp ▸ unitCost_le_expenditure (fun g => (hπ g).le) hz_nn hfz.ge
  · rw [le_unitCost_iff_forall_mul_le hhom hprod (fun g => (hπ g).le) hC_pos.le]
    intro z hz
    rcases (expenditure_nonneg (fun g => (hπ g).le) hz).eq_or_lt with h0 | hm_pos
    · have hz0 : z = 0 := IsBudgetFeasible.eq_zero_of_zero hπ ⟨hz, h0.symm.le⟩
      have hfu0 : cesUtility a ρ 0 = 0 := by
        rw [cesUtility_of_pos_exp hρ0]
        have hsum0 : ∑ g : G, a g * ((0 : G → ℝ) g) ^ ρ = 0 :=
          sum_eq_zero fun g _ => by simp [Real.zero_rpow hρ0.ne']
        rw [hsum0, Real.zero_rpow (one_div_ne_zero hρ0.ne')]
      rw [hz0, hfu0, mul_zero, expenditure_zero_right]
    · have hopt := (Market.mem_demandSet.1
        (cesDemand_mem_demandSet ha hρ1 hρ0.ne' hπ hm_pos.le)).2 z ⟨hz, le_rfl⟩
      rw [hces_at_dem (expenditure π z) hm_pos] at hopt
      have hmul := mul_le_mul_of_nonneg_left hopt hC_pos.le
      calc C * cesUtility a ρ z
          ≤ C * (expenditure π z * D ^ ((1 - ρ) / ρ)) := hmul
        _ = expenditure π z * (C * D ^ ((1 - ρ) / ρ)) := by ring
        _ = expenditure π z := by rw [hC_mul_inv, mul_one]

/-- Convexity of the log-price zero-profit constraint `exp (ψ o) ≤ unitCost (linearUtility a)
(exp ∘ ψ ∘ inl)` ([CodenottiVaradarajan2007], Section 6.6.2, p. 155). -/
theorem convex_logPriceUnitCost_linear {I : Type*} {a : G → ℝ} (ha : ∀ g, 0 ≤ a g)
    (hpos : ∃ g, 0 < a g) (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      Real.exp (ψ o) ≤ unitCost (linearUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  have heq : {ψ : G ⊕ I → ℝ |
        Real.exp (ψ o) ≤ unitCost (linearUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ | ∀ g : G, a g * Real.exp (ψ o - ψ (Sum.inl g)) ≤ 1} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      le_unitCost_linearUtility_iff hpos (fun g => (Real.exp_pos _).le) (Real.exp_pos _).le]
    refine forall_congr' fun g => ?_
    rw [Real.exp_sub, ← mul_div_assoc, div_le_one (Real.exp_pos _)]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst g
  simp only [mem_ofPred_eq] at h₁ h₂
  have harg : (s • ψ₁ + t • ψ₂) o - (s • ψ₁ + t • ψ₂) (Sum.inl g) =
      s • (ψ₁ o - ψ₁ (Sum.inl g)) + t • (ψ₂ o - ψ₂ (Sum.inl g)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [harg]
  have hexp := convexOn_exp.2 (mem_univ (ψ₁ o - ψ₁ (Sum.inl g)))
    (mem_univ (ψ₂ o - ψ₂ (Sum.inl g))) hs ht hst
  simp only [smul_eq_mul] at hexp ⊢
  have hmul := mul_le_mul_of_nonneg_left hexp (ha g)
  have h1' := mul_le_mul_of_nonneg_left (h₁ g) hs
  have h2' := mul_le_mul_of_nonneg_left (h₂ g) ht
  linarith

/-- Convexity of the log-price zero-profit constraint `exp (ψ o) ≤ unitCost (cobbDouglasUtility a)
(exp ∘ ψ ∘ inl)` ([CodenottiVaradarajan2007], Section 6.6.2, p. 155). -/
theorem convex_logPriceUnitCost_cobbDouglas {I : Type*} {a : G → ℝ}
    (ha : ∀ g, 0 < a g) (ha_sum : ∑ g : G, a g = 1) (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      Real.exp (ψ o) ≤ unitCost (cobbDouglasUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  have heq : {ψ : G ⊕ I → ℝ |
        Real.exp (ψ o) ≤ unitCost (cobbDouglasUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ | ψ o ≤ ∑ g : G, a g * (ψ (Sum.inl g) - Real.log (a g))} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      unitCost_cobbDouglasUtility ha ha_sum (fun g => Real.exp_pos _)]
    have hprod_pos : 0 < ∏ g : G, (Real.exp (ψ (Sum.inl g)) / a g) ^ (a g) :=
      prod_pos fun g _ => Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (ha g)) _
    rw [← Real.log_le_log_iff (Real.exp_pos _) hprod_pos, Real.log_exp,
      Real.log_prod fun g _ => (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (ha g)) _).ne']
    have hsum_eq : ∑ g : G, Real.log ((Real.exp (ψ (Sum.inl g)) / a g) ^ (a g)) =
        ∑ g : G, a g * (ψ (Sum.inl g) - Real.log (a g)) :=
      sum_congr rfl fun g _ => by
        rw [Real.log_rpow (div_pos (Real.exp_pos _) (ha g)),
          Real.log_div (Real.exp_pos _).ne' (ha g).ne', Real.log_exp]
    rw [hsum_eq]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  have hrhs : ∑ g : G, a g * (s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g) - Real.log (a g)) =
      s * (∑ g : G, a g * (ψ₁ (Sum.inl g) - Real.log (a g))) +
        t * (∑ g : G, a g * (ψ₂ (Sum.inl g) - Real.log (a g))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have h1 : Real.log (a g) = (s + t) * Real.log (a g) := by rw [hst, one_mul]
    calc a g * (s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g) - Real.log (a g))
        = a g * (s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g) - (s + t) * Real.log (a g)) := by rw [← h1]
      _ = s * (a g * (ψ₁ (Sum.inl g) - Real.log (a g))) +
            t * (a g * (ψ₂ (Sum.inl g) - Real.log (a g))) := by ring
  rw [hrhs]
  nlinarith

/-- Convexity of the log-price zero-profit constraint `exp (ψ o) ≤ unitCost (cesUtility a ρ)
(exp ∘ ψ ∘ inl)` for `0 < ρ < 1` ([CodenottiVaradarajan2007], Section 6.6.2, p. 155). -/
theorem convex_logPriceUnitCost_ces [Nonempty G] {I : Type*} {a : G → ℝ} {ρ : ℝ}
    (ha : ∀ g, 0 < a g) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      Real.exp (ψ o) ≤ unitCost (cesUtility a ρ) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  set σ : ℝ := 1 / (1 - ρ)
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1σ_neg : 1 - σ < 0 := by
    have : 1 - σ = -ρ / (1 - ρ) := by dsimp only [σ]; field_simp [h1ρ_pos.ne']; ring
    rw [this]; exact div_neg_of_neg_of_pos (by linarith) h1ρ_pos
  have heq : {ψ : G ⊕ I → ℝ |
        Real.exp (ψ o) ≤ unitCost (cesUtility a ρ) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ |
        ∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ (Sum.inl g) - ψ o)) ≤ 1} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      unitCost_cesUtility ha hρ0 hρ1 (fun g => Real.exp_pos _)]
    set D : ℝ := ∑ g : G, (a g) ^ σ * (Real.exp (ψ (Sum.inl g))) ^ (1 - σ)
    have hD_pos : 0 < D := sum_pos
      (fun g _ => mul_pos (Real.rpow_pos_of_pos (ha g) _)
        (Real.rpow_pos_of_pos (Real.exp_pos _) _)) univ_nonempty
    have hpow_iff : Real.exp (ψ o) ≤ D ^ (1 / (1 - σ)) ↔
        D ≤ (Real.exp (ψ o)) ^ (1 - σ) := by
      have h1 := (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hD_pos (1 / (1 - σ)))
        (Real.exp_pos (ψ o)) h1σ_neg).symm
      rw [← Real.rpow_mul hD_pos.le, one_div_mul_cancel h1σ_neg.ne, Real.rpow_one] at h1
      exact h1
    rw [hpow_iff, ← div_le_one (Real.rpow_pos_of_pos (Real.exp_pos _) (1 - σ))]
    have hdiv_eq : D / (Real.exp (ψ o)) ^ (1 - σ) =
        ∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ (Sum.inl g) - ψ o)) := by
      dsimp only [D]
      rw [sum_div]
      refine sum_congr rfl fun g _ => ?_
      rw [← Real.exp_mul, ← Real.exp_mul, mul_div_assoc, ← Real.exp_sub]
      congr 2; ring
    rw [hdiv_eq]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  have hsum_le : ∑ g : G, (a g) ^ σ *
        Real.exp ((1 - σ) * ((s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g)) -
          (s * ψ₁ o + t * ψ₂ o))) ≤
      s * (∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ₁ (Sum.inl g) - ψ₁ o))) +
        t * (∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ₂ (Sum.inl g) - ψ₂ o))) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun g _ => ?_
    have harg : (1 - σ) * ((s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g)) -
          (s * ψ₁ o + t * ψ₂ o)) =
        s • ((1 - σ) * (ψ₁ (Sum.inl g) - ψ₁ o)) +
          t • ((1 - σ) * (ψ₂ (Sum.inl g) - ψ₂ o)) := by
      simp only [smul_eq_mul]; ring
    rw [harg]
    have hexp := convexOn_exp.2 (mem_univ ((1 - σ) * (ψ₁ (Sum.inl g) - ψ₁ o)))
      (mem_univ ((1 - σ) * (ψ₂ (Sum.inl g) - ψ₂ o))) hs ht hst
    simp only [smul_eq_mul] at hexp ⊢
    have hmul := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (ha g).le σ)
    linarith
  nlinarith

end UnitCost

/-! ### Constant-returns-to-scale production economies and `ProductionEconomy` bridge -/

/-- A **constant-returns-to-scale (CRS) production economy** ([CodenottiVaradarajan2007],
Section 6.6, pp. 152–153): finite consumers `I` with nonnegative endowments `endowment i` and
homogeneous-of-degree-`1` utilities `utility i`, and finite producers `K` where producer `k`
outputs good `outputGood k` using CRS production function `prodFn k : (G → ℝ) → ℝ`. -/
structure CRSProductionEconomy (I K G : Type*) where
  /-- Initial endowment bundle `endowment i : G → ℝ` of consumer `i`. -/
  endowment : I → G → ℝ
  /-- Utility function `utility i : (G → ℝ) → ℝ` of consumer `i`. -/
  utility : I → (G → ℝ) → ℝ
  /-- Initial endowments are nonnegative. -/
  endowment_nonneg : ∀ (i : I) (g : G), 0 ≤ endowment i g
  /-- Output good `o_k : G` produced by producer `k`. -/
  outputGood : K → G
  /-- Production function `f_k : (G → ℝ) → ℝ` of producer `k`. -/
  prodFn : K → (G → ℝ) → ℝ

namespace CRSProductionEconomy

section Basic

variable {I K G : Type*} [Fintype I] [Fintype K] [Fintype G] [DecidableEq G]
variable (M : CRSProductionEconomy I K G)

/-- Aggregate initial endowment `∑ i, M.endowment i g` of good `g`. -/
def totalEndowment (g : G) : ℝ :=
  ∑ i : I, M.endowment i g

omit [Fintype K] [Fintype G] [DecidableEq G] in
theorem totalEndowment_eq_sum (g : G) : M.totalEndowment g = ∑ i : I, M.endowment i g := by rfl

/-- Aggregate produced output `∑_{k : o_k = g} q k` of good `g`. -/
def totalOutput (q : K → ℝ) (g : G) : ℝ :=
  ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k

omit [Fintype I] [Fintype G] in
theorem totalOutput_eq_sum (q : K → ℝ) (g : G) :
    M.totalOutput q g = ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k := by rfl

/-- Aggregate excess demand `(∑ i, x i g + ∑ k, z k g) - (totalEndowment g + totalOutput q g)`
of good `g` ([CodenottiVaradarajan2007], Section 6.6, p. 153). -/
def excessDemand (x : I → G → ℝ) (z : K → G → ℝ) (q : K → ℝ) (g : G) : ℝ :=
  ((∑ i : I, x i g) + ∑ k : K, z k g) - (M.totalEndowment g + M.totalOutput q g)

/-- Input-output pair `(z_k, q_k)` is a **profit-maximizing CRS production plan** for producer `k`
at prices `π`: nonnegative inputs, technologically feasible output `0 ≤ q_k ≤ f_k(z_k)`, no
nonnegative input bundle yields strictly positive profit, and `(z_k, q_k)` achieves zero profit
([CodenottiVaradarajan2007], Section 6.6, p. 153). -/
@[expose] def IsProfitMaxPlan (π : G → ℝ) (k : K) (z_k : G → ℝ) (q_k : ℝ) : Prop :=
  (∀ g, 0 ≤ z_k g) ∧ 0 ≤ q_k ∧ q_k ≤ M.prodFn k z_k ∧
    (∀ z' : G → ℝ, (∀ g, 0 ≤ z' g) → π (M.outputGood k) * M.prodFn k z' ≤ expenditure π z') ∧
    π (M.outputGood k) * q_k = expenditure π z_k

/-- A **competitive equilibrium** `(x, z, q, π)` of a `CRSProductionEconomy`
([CodenottiVaradarajan2007], Section 6.6, p. 153): nonnegative prices `π`, profit-maximizing plans
for every producer `k`, Marshallian demand optimality for every consumer `i`, free-disposal market
clearing (`excessDemand x z q g ≤ 0`), and complementary slackness (`π g * excessDemand x z q g =
0`). -/
@[expose] def IsEquilibrium (x : I → G → ℝ) (z : K → G → ℝ) (q : K → ℝ) (π : G → ℝ) : Prop :=
  (∀ g, 0 ≤ π g) ∧
    (∀ k : K, M.IsProfitMaxPlan π k (z k) (q k)) ∧
    (∀ i : I, x i ∈ demandSet (M.utility i) π (expenditure π (M.endowment i))) ∧
    (∀ g : G, M.excessDemand x z q g ≤ 0) ∧
    ∀ g : G, π g * M.excessDemand x z q g = 0

/-- Embed `M : CRSProductionEconomy I K G` into `ProductionEconomy I K G` with any valid
private-ownership profit-share matrix `θ` (`θ ≥ 0`, `∑_i θ_{ik} = 1`), using net-output production
sets `Y_k = {q • e_{o_k} - z | z ≥ 0 ∧ 0 ≤ q ≤ f_k(z)}`. -/
def toProductionEconomy (θ : I → K → ℝ) (hθ_nn : ∀ i k, 0 ≤ θ i k)
    (hθ_sum : ∀ k, ∑ i : I, θ i k = 1) : ProductionEconomy I K G where
  consumptionSet _ := {b : G → ℝ | ∀ g, 0 ≤ b g}
  utility := M.utility
  endowment := M.endowment
  productionSet k :=
    {y : G → ℝ | ∃ (z_k : G → ℝ) (q_k : ℝ),
      (∀ g, 0 ≤ z_k g) ∧ 0 ≤ q_k ∧ q_k ≤ M.prodFn k z_k ∧
        y = q_k • Pi.single (M.outputGood k) (1 : ℝ) - z_k}
  share := θ
  share_nonneg := hθ_nn
  share_sum := hθ_sum

private theorem expenditure_netOutput (π : G → ℝ) (o : G) (z_k : G → ℝ) (q_k : ℝ) :
    expenditure π (q_k • Pi.single o (1 : ℝ) - z_k) = π o * q_k - expenditure π z_k := by
  rw [expenditure_sub, expenditure_smul_right, expenditure_eq_sum,
    Finset.sum_eq_single o (fun g _ hg => by simp [Pi.single_eq_of_ne hg])
      (fun h => (h (mem_univ o)).elim)]
  simp only [Pi.single_eq_same, mul_one]; ring

/-- **Exact equivalence with `ProductionEconomy.IsCompetitiveEquilibrium`**: under CRS
(`IsHomogeneousDegOne (M.prodFn k)`), every profit-maximizing plan earns zero profit, so
`M.IsEquilibrium x z q π` is equivalent to `ProductionEconomy.IsCompetitiveEquilibrium` for ANY
valid ownership-share matrix `θ`. -/
theorem isEquilibrium_iff_toProductionEconomy
    (θ : I → K → ℝ) (hθ_nn : ∀ i k, 0 ≤ θ i k) (hθ_sum : ∀ k, ∑ i : I, θ i k = 1)
    (hhom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hf_nn : ∀ k z, (∀ g, 0 ≤ z g) → 0 ≤ M.prodFn k z)
    {x : I → G → ℝ} {z : K → G → ℝ} {q : K → ℝ} {π : G → ℝ}
    (hz_nn : ∀ k g, 0 ≤ z k g) (hq_nn : ∀ k, 0 ≤ q k) (hq_le : ∀ k, q k ≤ M.prodFn k (z k)) :
    M.IsEquilibrium x z q π ↔
      (M.toProductionEconomy θ hθ_nn hθ_sum).IsCompetitiveEquilibrium
        x (fun k => q k • Pi.single (M.outputGood k) (1 : ℝ) - z k) π := by
  set E := M.toProductionEconomy θ hθ_nn hθ_sum
  let y : K → G → ℝ := fun k => q k • Pi.single (M.outputGood k) (1 : ℝ) - z k
  have hf0 : ∀ k : K, M.prodFn k 0 = 0 := fun k => by
    have h2 := hhom k (b := 0) (fun _ => le_rfl) two_pos
    rw [smul_zero] at h2; linarith
  have h0_mem : ∀ k : K, (0 : G → ℝ) ∈ E.productionSet k := fun k =>
    ⟨0, 0, fun _ => le_rfl, le_rfl, (hf0 k).ge, by simp⟩
  have hy_mem : ∀ k : K, y k ∈ E.productionSet k := fun k =>
    ⟨z k, q k, hz_nn k, hq_nn k, hq_le k, rfl⟩
  have hex_eq : ∀ g : G, E.excessDemand x y g = M.excessDemand x z q g := fun g => by
    rw [ProductionEconomy.excessDemand_eq, ProductionEconomy.totalSupply_eq,
      ProductionEconomy.totalEndowment_eq_sum, ProductionEconomy.totalProduction_eq_sum,
      CRSProductionEconomy.excessDemand, CRSProductionEconomy.totalEndowment,
      CRSProductionEconomy.totalOutput]
    have hprod_split : ∑ k : K, y k g =
        (∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k) - ∑ k : K, z k g := by
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib]
      congr 1
      rw [← sum_filter_add_sum_filter_not univ (fun k : K => M.outputGood k = g)]
      have h1 : ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g),
          q k * (Pi.single (M := fun _ => ℝ) (M.outputGood k) (1 : ℝ)) g =
          ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k :=
        sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2, Pi.single_eq_same, mul_one]
      have h2 : ∑ k ∈ univ.filter (fun k : K => ¬ M.outputGood k = g),
          q k * (Pi.single (M := fun _ => ℝ) (M.outputGood k) (1 : ℝ)) g = 0 :=
        sum_eq_zero fun k hk => by
          rw [Pi.single_eq_of_ne (Ne.symm (mem_filter.1 hk).2), mul_zero]
      rw [h1, h2, add_zero]
    change (∑ i : I, x i g) - ((∑ i : I, M.endowment i g) + ∑ k : K, y k g) = _
    rw [hprod_split]; ring
  have hsup_iff : ∀ k : K, (∀ g, 0 ≤ π g) →
      (M.IsProfitMaxPlan π k (z k) (q k) ↔ y k ∈ E.supplySet π k) := fun k hπ => by
    rw [ProductionEconomy.mem_supplySet]
    constructor
    · rintro ⟨-, -, -, hno_pos, hzero⟩
      refine ⟨hy_mem k, ?_⟩
      rintro y' ⟨z', q', hz', -, hq', rfl⟩
      rw [expenditure_netOutput, expenditure_netOutput, hzero, sub_self]
      have hle1 : π (M.outputGood k) * q' ≤ π (M.outputGood k) * M.prodFn k z' :=
        mul_le_mul_of_nonneg_left hq' (hπ (M.outputGood k))
      linarith [hno_pos z' hz']
    · rintro ⟨-, hmax⟩
      have hno_pos : ∀ z' : G → ℝ, (∀ g, 0 ≤ z' g) →
          π (M.outputGood k) * M.prodFn k z' ≤ expenditure π z' := fun z' hz' => by
        by_contra hpos
        push Not at hpos
        set P : ℝ := π (M.outputGood k) * M.prodFn k z' - expenditure π z'
        have hP_pos : 0 < P := sub_pos.2 hpos
        set c : ℝ := (max 0 (expenditure π (y k)) + 1) / P
        have hc_pos : 0 < c := div_pos (by positivity) hP_pos
        have hmem_c : (M.prodFn k (c • z')) • Pi.single (M.outputGood k) (1 : ℝ) - (c • z') ∈
            E.productionSet k :=
          ⟨c • z', M.prodFn k (c • z'), fun g => mul_nonneg hc_pos.le (hz' g),
            hf_nn k _ (fun g => mul_nonneg hc_pos.le (hz' g)), le_rfl, rfl⟩
        have hle := hmax _ hmem_c
        rw [expenditure_netOutput, hhom k hz' hc_pos, expenditure_smul_right] at hle
        have hval : π (M.outputGood k) * (c * M.prodFn k z') - c * expenditure π z' =
            max 0 (expenditure π (y k)) + 1 := by
          have : π (M.outputGood k) * (c * M.prodFn k z') - c * expenditure π z' = c * P := by
            dsimp only [P]; ring
          rw [this]; dsimp only [c]; exact div_mul_cancel₀ _ hP_pos.ne'
        linarith [le_max_right (0 : ℝ) (expenditure π (y k))]
      have hge0 : 0 ≤ expenditure π (y k) := by
        simpa only [expenditure_zero_right] using hmax 0 (h0_mem k)
      have hle0 : expenditure π (y k) ≤ 0 := by
        rw [expenditure_netOutput]
        have h1 : π (M.outputGood k) * q k ≤ π (M.outputGood k) * M.prodFn k (z k) :=
          mul_le_mul_of_nonneg_left (hq_le k) (hπ (M.outputGood k))
        linarith [hno_pos (z k) (hz_nn k)]
      have h0 : expenditure π (y k) = 0 := le_antisymm hle0 hge0
      rw [expenditure_netOutput, sub_eq_zero] at h0
      exact ⟨hz_nn k, hq_nn k, hq_le k, hno_pos, h0⟩
  constructor
  · rintro ⟨hπ, hpm, hdem, hclr, hcs⟩
    have hsup : ∀ k, y k ∈ E.supplySet π k := fun k => (hsup_iff k hπ).1 (hpm k)
    have hprof0 : ∀ k, expenditure π (y k) = 0 := fun k => by
      rw [expenditure_netOutput, (hpm k).2.2.2.2, sub_self]
    have hinc : ∀ i, E.income π y i = expenditure π (M.endowment i) := fun i => by
      rw [ProductionEconomy.income_eq]; simp [E, toProductionEconomy, hprof0]
    refine ⟨hπ, hsup, fun i => ?_, fun g => (hex_eq g).symm ▸ hclr g,
      fun g => (hex_eq g).symm ▸ hcs g⟩
    rw [ProductionEconomy.mem_demandSet, Market.mem_demandSetOn, hinc i]
    exact Market.mem_demandSet.1 (hdem i)
  · rintro ⟨hπ, hsup, hdem, hclr, hcs⟩
    have hpm : ∀ k, M.IsProfitMaxPlan π k (z k) (q k) := fun k => (hsup_iff k hπ).2 (hsup k)
    have hprof0 : ∀ k, expenditure π (y k) = 0 := fun k => by
      rw [expenditure_netOutput, (hpm k).2.2.2.2, sub_self]
    have hinc : ∀ i, E.income π y i = expenditure π (M.endowment i) := fun i => by
      rw [ProductionEconomy.income_eq]; simp [E, toProductionEconomy, hprof0]
    refine ⟨hπ, hpm, fun i => ?_, fun g => (hex_eq g) ▸ hclr g, fun g => (hex_eq g) ▸ hcs g⟩
    have hi := hdem i
    rw [ProductionEconomy.mem_demandSet, Market.mem_demandSetOn, hinc i] at hi
    exact Market.mem_demandSet.2 hi

end Basic

/-! ### Consumer-utility elimination `M → M'` and Inequality System `G` (`§6.6.1`, pp. 153–155) -/

section SystemG

variable {I K G : Type*} [Fintype I] [Fintype K] [Fintype G]
variable (M : CRSProductionEconomy I K G)

/-- **Transformed CRS production economy `M'`** ([CodenottiVaradarajan2007], Section 6.6,
pp. 153–154): adjoins a dedicated good `Sum.inr i` and utility-producing firm `Sum.inr i`
(with technology `M.utility i`) for each consumer `i`, so consumer `i` wants only good
`Sum.inr i`. -/
def elimConsumerUtilities : CRSProductionEconomy I (K ⊕ I) (G ⊕ I) where
  endowment i
    | Sum.inl g => M.endowment i g
    | Sum.inr _ => 0
  utility i b := b (Sum.inr i)
  endowment_nonneg i
    | Sum.inl g => M.endowment_nonneg i g
    | Sum.inr _ => le_rfl
  outputGood
    | Sum.inl k => Sum.inl (M.outputGood k)
    | Sum.inr i => Sum.inr i
  prodFn
    | Sum.inl k => fun z => M.prodFn k (z ∘ Sum.inl)
    | Sum.inr i => fun z => M.utility i (z ∘ Sum.inl)

/-- **Inequality System `G` `(6.10)`–`(6.14)`** ([CodenottiVaradarajan2007], Section 6.6.1,
p. 154) characterizing equilibria of the CRS production economy `M` (equivalently `M'`). -/
@[expose] def IsSystemGFeasible [DecidableEq G]
    (π : G ⊕ I → ℝ) (x : I → ℝ) (z : K ⊕ I → G → ℝ) (q : K ⊕ I → ℝ) : Prop :=
  (∀ g : G, 0 ≤ π (Sum.inl g)) ∧
  (∀ i : I, 0 < π (Sum.inr i)) ∧
  (∀ i : I, 0 ≤ x i) ∧
  (∀ k g, 0 ≤ z k g) ∧
  (∀ k, 0 ≤ q k) ∧
  -- `(6.10)`: consumer budget inequality `π_{n+i} x_{i,n+i} ≥ ∑_j π_j w_{ij}`.
  (∀ i : I, expenditure (π ∘ Sum.inl) (M.endowment i) ≤ π (Sum.inr i) * x i) ∧
  -- `(6.11)`: technological feasibility `q_{k, o_k} ≤ f_k(z_k)` for original & utility firms.
  (∀ k : K, q (Sum.inl k) ≤ M.prodFn k (z (Sum.inl k))) ∧
  (∀ i : I, q (Sum.inr i) ≤ M.utility i (z (Sum.inr i))) ∧
  -- `(6.12)`: zero-profit unit-cost inequality `π_{o_k} ≤ c_k(π_1, …, π_n)`.
  (∀ k : K, π (Sum.inl (M.outputGood k)) ≤ unitCost (M.prodFn k) (π ∘ Sum.inl)) ∧
  (∀ i : I, π (Sum.inr i) ≤ unitCost (M.utility i) (π ∘ Sum.inl)) ∧
  -- `(6.13)`: market clearing for original goods `1, …, n`.
  (∀ g : G, (∑ k : K, z (Sum.inl k) g) + (∑ i : I, z (Sum.inr i) g) ≤
    M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g) ∧
  -- `(6.14)`: market clearing for consumer goods `n + 1, …, n + m`.
  (∀ i : I, x i ≤ q (Sum.inr i))

/-- **Every feasible solution of System `G` yields a competitive equilibrium of `M`**
([CodenottiVaradarajan2007], Section 6.6.1, pp. 154–155): the dual sum-of-inequalities argument
forces exact zero-profit production, exact budget exhaustion, Marshallian demand optimality for
every consumer, and complementary slackness. -/
theorem isEquilibrium_of_isSystemGFeasible [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hprod_pos : ∀ k : K, ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < M.prodFn k z)
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    (hutil_pos : ∀ i : I, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {π : G ⊕ I → ℝ} {x : I → ℝ} {z : K ⊕ I → G → ℝ} {q : K ⊕ I → ℝ}
    (hG : M.IsSystemGFeasible π x z q) :
    M.IsEquilibrium (fun i => z (Sum.inr i)) (fun k => z (Sum.inl k))
      (fun k => q (Sum.inl k)) (π ∘ Sum.inl) := by
  obtain ⟨hπG, hπI, hx_nn, hz_nn, hq_nn, h610, h611K, h611I, h612K, h612I, h613, h614⟩ := hG
  set p : G → ℝ := π ∘ Sum.inl
  have hp_nn : ∀ g, 0 ≤ p g := hπG
  have hno_posK : ∀ (k : K) (z' : G → ℝ), (∀ g, 0 ≤ z' g) →
      p (M.outputGood k) * M.prodFn k z' ≤ expenditure p z' := fun k =>
    (le_unitCost_iff_forall_mul_le (hprod_hom k) (hprod_pos k) hp_nn (hp_nn _)).1 (h612K k)
  have hno_posI : ∀ (i : I) (b : G → ℝ), (∀ g, 0 ≤ b g) →
      π (Sum.inr i) * M.utility i b ≤ expenditure p b := fun i =>
    (le_unitCost_iff_forall_mul_le (hutil_hom i) (hutil_pos i) hp_nn (hπI i).le).1 (h612I i)
  have hprod_leK : ∀ k : K, p (M.outputGood k) * q (Sum.inl k) ≤ expenditure p (z (Sum.inl k)) :=
    fun k => (mul_le_mul_of_nonneg_left (h611K k) (hp_nn _)).trans (hno_posK k _ (hz_nn _))
  have hprod_leI : ∀ i : I, π (Sum.inr i) * q (Sum.inr i) ≤ expenditure p (z (Sum.inr i)) :=
    fun i => (mul_le_mul_of_nonneg_left (h611I i) (hπI i).le).trans (hno_posI i _ (hz_nn _))
  -- Total supply-cost identity matching `(6.13)` and `(6.14)`.
  have hsum_out : ∑ g : G, p g * M.totalOutput (fun k => q (Sum.inl k)) g =
      ∑ k : K, p (M.outputGood k) * q (Sum.inl k) := by
    simp only [totalOutput, mul_sum]
    have hsplit : ∀ k : K, p (M.outputGood k) * q (Sum.inl k) =
        ∑ g : G, if M.outputGood k = g then p g * q (Sum.inl k) else 0 := fun k => by
      rw [Finset.sum_eq_single (M.outputGood k) (fun g _ hg => by simp [Ne.symm hg])
        (fun h => (h (mem_univ _)).elim)]
      simp
    simp_rw [hsplit]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_filter]
  have hsum_end : ∑ g : G, p g * M.totalEndowment g = ∑ i : I, expenditure p (M.endowment i) := by
    simp only [totalEndowment, expenditure_eq_sum, mul_sum]
    exact sum_comm
  have hsum_dem : ∑ g : G, p g * ((∑ k : K, z (Sum.inl k) g) + ∑ i : I, z (Sum.inr i) g) =
      (∑ k : K, expenditure p (z (Sum.inl k))) + ∑ i : I, expenditure p (z (Sum.inr i)) := by
    simp only [mul_add, sum_add_distrib, expenditure_eq_sum, mul_sum]
    congr 1 <;> exact sum_comm
  -- Sum of nonnegative slacks from `(6.10)`, `(6.11)+(6.12)`, `(6.13)`, and `(6.14)` vanishes.
  have hslack_sum :
      (∑ i : I, (π (Sum.inr i) * x i - expenditure p (M.endowment i))) +
      (∑ k : K, (expenditure p (z (Sum.inl k)) - p (M.outputGood k) * q (Sum.inl k))) +
      (∑ i : I, (expenditure p (z (Sum.inr i)) - π (Sum.inr i) * q (Sum.inr i))) +
      (∑ g : G, p g * (M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g -
        ((∑ k : K, z (Sum.inl k) g) + ∑ i : I, z (Sum.inr i) g))) +
      (∑ i : I, π (Sum.inr i) * (q (Sum.inr i) - x i)) = 0 := by
    have h4 : ∑ g : G, p g * (M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g -
          ((∑ k : K, z (Sum.inl k) g) + ∑ i : I, z (Sum.inr i) g)) =
        (∑ i : I, expenditure p (M.endowment i)) +
          (∑ k : K, p (M.outputGood k) * q (Sum.inl k)) -
          ((∑ k : K, expenditure p (z (Sum.inl k))) + ∑ i : I, expenditure p (z (Sum.inr i))) := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
      rw [hsum_end, hsum_out, ← sum_add_distrib]
      have : ∑ g : G, (p g * ∑ k : K, z (Sum.inl k) g + p g * ∑ i : I, z (Sum.inr i) g) =
          (∑ k : K, expenditure p (z (Sum.inl k))) + ∑ i : I, expenditure p (z (Sum.inr i)) := by
        simpa only [mul_add] using hsum_dem
      linarith
    simp only [sum_sub_distrib, mul_sub] at h4 ⊢
    linarith
  have h1_nn : 0 ≤ ∑ i : I, (π (Sum.inr i) * x i - expenditure p (M.endowment i)) :=
    sum_nonneg fun i _ => sub_nonneg.2 (h610 i)
  have h2_nn : 0 ≤ ∑ k : K, (expenditure p (z (Sum.inl k)) - p (M.outputGood k) * q (Sum.inl k)) :=
    sum_nonneg fun k _ => sub_nonneg.2 (hprod_leK k)
  have h3_nn : 0 ≤ ∑ i : I, (expenditure p (z (Sum.inr i)) - π (Sum.inr i) * q (Sum.inr i)) :=
    sum_nonneg fun i _ => sub_nonneg.2 (hprod_leI i)
  have h4_nn : 0 ≤ ∑ g : G, p g * (M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g -
      ((∑ k : K, z (Sum.inl k) g) + ∑ i : I, z (Sum.inr i) g)) :=
    sum_nonneg fun g _ => mul_nonneg (hp_nn g) (sub_nonneg.2 (h613 g))
  have h5_nn : 0 ≤ ∑ i : I, π (Sum.inr i) * (q (Sum.inr i) - x i) :=
    sum_nonneg fun i _ => mul_nonneg (hπI i).le (sub_nonneg.2 (h614 i))
  have h1_0 : ∀ i : I, π (Sum.inr i) * x i = expenditure p (M.endowment i) := fun i =>
    sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ => sub_nonneg.2 (h610 k)).1
      (by linarith) i (mem_univ i))
  have h2_0 : ∀ k : K, p (M.outputGood k) * q (Sum.inl k) = expenditure p (z (Sum.inl k)) :=
    fun k => (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hprod_leK j)).1
      (by linarith) k (mem_univ k))).symm
  have h3_0 : ∀ i : I, π (Sum.inr i) * q (Sum.inr i) = expenditure p (z (Sum.inr i)) :=
    fun i => (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hprod_leI j)).1
      (by linarith) i (mem_univ i))).symm
  have h4_0 : ∀ g : G, p g * (M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g -
      ((∑ k : K, z (Sum.inl k) g) + ∑ i : I, z (Sum.inr i) g)) = 0 := fun g =>
    (sum_eq_zero_iff_of_nonneg fun g' _ => mul_nonneg (hp_nn g') (sub_nonneg.2 (h613 g'))).1
      (by linarith) g (mem_univ g)
  have h5_0 : ∀ i : I, q (Sum.inr i) = x i := fun i => by
    have h0 := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hπI j).le (sub_nonneg.2 (h614 j))).1 (by linarith) i (mem_univ i)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (hπI i).ne')
  refine ⟨hp_nn, fun k => ⟨hz_nn _, hq_nn _, h611K k, hno_posK k, h2_0 k⟩, fun i => ?_,
    fun g => ?_, fun g => ?_⟩
  · rw [Market.mem_demandSet]
    have hexp_eq : expenditure p (z (Sum.inr i)) = expenditure p (M.endowment i) := by
      rw [← h3_0 i, h5_0 i, h1_0 i]
    refine ⟨⟨hz_nn (Sum.inr i), hexp_eq.le⟩, fun b hb => ?_⟩
    have hb_le : π (Sum.inr i) * M.utility i b ≤ π (Sum.inr i) * M.utility i (z (Sum.inr i)) :=
      calc π (Sum.inr i) * M.utility i b ≤ expenditure p b := hno_posI i b hb.1
        _ ≤ expenditure p (M.endowment i) := hb.2
        _ = π (Sum.inr i) * q (Sum.inr i) := by rw [← h1_0 i, ← h5_0 i]
        _ ≤ π (Sum.inr i) * M.utility i (z (Sum.inr i)) :=
            mul_le_mul_of_nonneg_left (h611I i) (hπI i).le
    exact le_of_mul_le_mul_left hb_le (hπI i)
  · rw [excessDemand, add_comm (∑ i : I, z (Sum.inr i) g)]
    exact sub_nonpos.2 (h613 g)
  · rw [excessDemand, add_comm (∑ i : I, z (Sum.inr i) g)]
    linarith [h4_0 g]

/-- Shared helper: for any homogeneous-of-degree-`1` productive utility `u` with positive unit cost
`0 < unitCost u π`, every optimal demand bundle `b ∈ demandSet u π m` attains utility at least
`m / unitCost u π`. -/
private theorem div_unitCost_le_utility_of_mem_demandSet {u : (G → ℝ) → ℝ} {π b : G → ℝ} {m : ℝ}
    (hhom : IsHomogeneousDegOne u) (hprod : ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ 0 < u y)
    (hπ : ∀ g, 0 ≤ π g) (hm : 0 ≤ m) (hc_pos : 0 < unitCost u π)
    (hb : b ∈ demandSet u π m) :
    m / unitCost u π ≤ u b := by
  have hdem := Market.mem_demandSet.1 hb
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  rcases hm.eq_or_lt with rfl | hm_pos
  · have hu0 : u 0 = 0 := by
      have h2 := hhom (b := 0) (fun _ => le_rfl) two_pos
      rw [smul_zero] at h2; linarith
    have hub_nn : 0 ≤ u b :=
      hu0 ▸ hdem.2 0 ⟨fun _ => le_rfl, by rw [expenditure_zero_right]⟩
    rw [zero_div]; linarith
  · have hset_ne := unitCost_set_nonempty hhom hprod π
    set δ : ℝ := ε * (unitCost u π) ^ 2 / (2 * (m + ε * unitCost u π))
    have hδ_pos : 0 < δ := div_pos (by positivity) (by positivity)
    obtain ⟨c, ⟨y, hy_nn, hy_u1, rfl⟩, hcy_lt⟩ := exists_lt_of_csInf_lt hset_ne
      (by linarith : unitCost u π < unitCost u π + δ)
    have hpy_pos : 0 < expenditure π y := hc_pos.trans_le (unitCost_le_expenditure hπ hy_nn hy_u1)
    have hscale := hdem.2 ((m / expenditure π y) • y)
      ⟨fun g => mul_nonneg (div_pos hm_pos hpy_pos).le (hy_nn g),
        by rw [expenditure_smul_right, div_mul_cancel₀ m hpy_pos.ne']⟩
    rw [hhom hy_nn (div_pos hm_pos hpy_pos)] at hscale
    have hm_div_le : m / expenditure π y ≤ u b := by
      have h1 := mul_le_mul_of_nonneg_left hy_u1 (div_pos hm_pos hpy_pos).le
      rw [mul_one] at h1
      exact h1.trans hscale
    have hlt_frac : m / unitCost u π < m / expenditure π y + ε := by
      have h1 : m / (unitCost u π + δ) < m / expenditure π y :=
        div_lt_div_of_pos_left hm_pos hpy_pos hcy_lt
      have h2 : m / unitCost u π - m / (unitCost u π + δ) < ε := by
        have hsub : m / unitCost u π - m / (unitCost u π + δ) =
            m * δ / (unitCost u π * (unitCost u π + δ)) := by
          field_simp [hc_pos.ne', (by linarith : unitCost u π + δ ≠ 0)]
          ring
        rw [hsub, div_lt_iff₀ (by positivity)]
        have hδ_le : m * δ ≤ ε * (unitCost u π) ^ 2 / 2 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          have hcube : 0 < ε * (unitCost u π) ^ 2 * (ε * unitCost u π) := by positivity
          nlinarith
        have hpos_prod : 0 < ε * (unitCost u π) ^ 2 := by positivity
        have hpos_d : 0 < ε * (unitCost u π * δ) := by positivity
        nlinarith
      linarith
    linarith

/-- Splitting a filtered finite sum over a sum type `α ⊕ β`. -/
private theorem sum_filter_sum_type {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] (f : α ⊕ β → ℝ) :
    ∑ x ∈ univ.filter p, f x =
      (∑ a ∈ univ.filter (fun a => p (Sum.inl a)), f (Sum.inl a)) +
        ∑ b ∈ univ.filter (fun b => p (Sum.inr b)), f (Sum.inr b) := by
  simp only [sum_filter, Fintype.sum_sum_type]

/-- **Converse of System `G` characterization** ([CodenottiVaradarajan2007], Section 6.6.1,
p. 154): any equilibrium `(x, z, q, π)` of `M` for which each consumer's utility unit cost
`c_i(π) = unitCost (M.utility i) π` is strictly positive yields a feasible solution of System `G`
with `π'_{inl g} = π g` and `π'_{inr i} = unitCost (M.utility i) π`. -/
theorem exists_isSystemGFeasible_of_isEquilibrium [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hprod_pos : ∀ k : K, ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < M.prodFn k z)
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    (hutil_pos : ∀ i : I, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {x : I → G → ℝ} {z : K → G → ℝ} {q : K → ℝ} {π : G → ℝ}
    (heq : M.IsEquilibrium x z q π)
    (hc_pos : ∀ i : I, 0 < unitCost (M.utility i) π) :
    ∃ (π' : G ⊕ I → ℝ) (x' : I → ℝ) (z' : K ⊕ I → G → ℝ) (q' : K ⊕ I → ℝ),
      (∀ g, π' (Sum.inl g) = π g) ∧
      (∀ i, z' (Sum.inr i) = x i) ∧
      (∀ k, z' (Sum.inl k) = z k) ∧
      (∀ k, q' (Sum.inl k) = q k) ∧
      M.IsSystemGFeasible π' x' z' q' := by
  let π' : G ⊕ I → ℝ := Sum.elim π fun i => unitCost (M.utility i) π
  let x' : I → ℝ := fun i => expenditure π (M.endowment i) / unitCost (M.utility i) π
  let z' : K ⊕ I → G → ℝ := Sum.elim z x
  let q' : K ⊕ I → ℝ := Sum.elim q x'
  refine ⟨π', x', z', q', fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    heq.1, hc_pos,
    fun i => div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i).le,
    fun k g => by cases k with | inl k => exact (heq.2.1 k).1 g | inr i =>
      exact (Market.mem_demandSet.1 (heq.2.2.1 i)).1.1 g,
    fun k => by cases k with | inl k => exact (heq.2.1 k).2.1 | inr i =>
      exact div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i).le,
    fun i => by
      dsimp only [π', x']; simp only [Sum.elim_inr]
      rw [mul_div_cancel₀ _ (hc_pos i).ne']; rfl,
    fun k => (heq.2.1 k).2.2.1,
    fun i => div_unitCost_le_utility_of_mem_demandSet (hutil_hom i) (hutil_pos i) heq.1
      (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i) (heq.2.2.1 i),
    fun k => (le_unitCost_iff_forall_mul_le (hprod_hom k) (hprod_pos k) heq.1 (heq.1 _)).2
      (heq.2.1 k).2.2.2.1,
    fun i => le_rfl,
    fun g => by
      have hclr := heq.2.2.2.1 g
      rw [excessDemand, sub_nonpos, add_comm] at hclr
      exact hclr,
    fun i => le_rfl⟩

/-- **Consumer-utility elimination `M → M'` (forward direction)** ([CodenottiVaradarajan2007],
Section 6.6, pp. 153–154): any equilibrium `(x, z, q, π)` of `M` with positive consumer-utility
unit costs lifts to an equilibrium of `M.elimConsumerUtilities`. -/
theorem isEquilibrium_elimConsumerUtilities_of_isEquilibrium [DecidableEq I] [DecidableEq G]
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    (hutil_pos : ∀ i : I, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {x : I → G → ℝ} {z : K → G → ℝ} {q : K → ℝ} {π : G → ℝ}
    (heq : M.IsEquilibrium x z q π)
    (hc_pos : ∀ i : I, 0 < unitCost (M.utility i) π) :
    let π' : G ⊕ I → ℝ := Sum.elim π fun i => unitCost (M.utility i) π
    let x' : I → G ⊕ I → ℝ := fun i =>
      (expenditure π (M.endowment i) / unitCost (M.utility i) π) • Pi.single (Sum.inr i) 1
    let z' : K ⊕ I → G ⊕ I → ℝ :=
      Sum.elim (fun k => Sum.elim (z k) 0) (fun i => Sum.elim (x i) 0)
    let q' : K ⊕ I → ℝ :=
      Sum.elim q (fun i => expenditure π (M.endowment i) / unitCost (M.utility i) π)
    M.elimConsumerUtilities.IsEquilibrium x' z' q' π' := by
  intro π' x' z' q'
  have hπ'_nn : ∀ g : G ⊕ I, 0 ≤ π' g := fun g => by
    cases g with | inl g => exact heq.1 g | inr i => exact (hc_pos i).le
  have hexp_elim : ∀ (b : G → ℝ), expenditure π' (Sum.elim b 0) = expenditure π b := fun b => by
    rw [expenditure_eq_sum, Fintype.sum_sum_type, expenditure_eq_sum]
    simp [π']
  have hexp_ge_inl : ∀ (v : G ⊕ I → ℝ), (∀ j, 0 ≤ v j) →
      expenditure π (v ∘ Sum.inl) ≤ expenditure π' v := fun v hv => by
    rw [expenditure_eq_sum, expenditure_eq_sum, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hc_pos i).le (hv (Sum.inr i)))
  have hqI_le_u : ∀ i : I, q' (Sum.inr i) ≤ M.utility i (x i) := fun i =>
    div_unitCost_le_utility_of_mem_demandSet (hutil_hom i) (hutil_pos i) heq.1
      (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i) (heq.2.2.1 i)
  have hexp_x_eq : ∀ i : I, expenditure π (x i) = expenditure π (M.endowment i) := fun i => by
    have hdem := Market.mem_demandSet.1 (heq.2.2.1 i)
    have hle1 : unitCost (M.utility i) π * M.utility i (x i) ≤ expenditure π (x i) :=
      (le_unitCost_iff_forall_mul_le (hutil_hom i) (hutil_pos i) heq.1 (hc_pos i).le).1
        le_rfl (x i) hdem.1.1
    have hle2 : expenditure π (M.endowment i) ≤ unitCost (M.utility i) π * M.utility i (x i) := by
      have h1 := mul_le_mul_of_nonneg_left (hqI_le_u i) (hc_pos i).le
      simp only [q', Sum.elim_inr, mul_div_cancel₀ _ (hc_pos i).ne'] at h1
      exact h1
    exact le_antisymm hdem.1.2 (hle2.trans hle1)
  have hex_inl : ∀ g : G, M.elimConsumerUtilities.excessDemand x' z' q' (Sum.inl g) =
      M.excessDemand x z q g := fun g => by
    rw [excessDemand, excessDemand, totalEndowment, totalEndowment, totalOutput, totalOutput]
    have hx0 : ∑ i : I, x' i (Sum.inl g) = 0 := sum_eq_zero fun i _ => by simp [x']
    have hz_sum : ∑ k : K ⊕ I, z' k (Sum.inl g) = (∑ k : K, z k g) + ∑ i : I, x i g := by
      rw [Fintype.sum_sum_type]; rfl
    have hq_sum : ∑ k ∈ univ.filter (fun k : K ⊕ I =>
          M.elimConsumerUtilities.outputGood k = Sum.inl g), q' k =
        ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k := by
      rw [sum_filter_sum_type]
      simp [elimConsumerUtilities, q']
    rw [hx0, zero_add, hz_sum, hq_sum]
    change ((∑ k : K, z k g) + ∑ i : I, x i g) -
        ((∑ i : I, M.endowment i g) + ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k) =
      ((∑ i : I, x i g) + ∑ k : K, z k g) -
        ((∑ i : I, M.endowment i g) + ∑ k ∈ univ.filter (fun k : K => M.outputGood k = g), q k)
    ring
  have hex_inr : ∀ i : I,
      M.elimConsumerUtilities.excessDemand x' z' q' (Sum.inr i) = 0 := fun i => by
    rw [excessDemand, totalEndowment, totalOutput]
    have hx_sum : ∑ j : I, x' j (Sum.inr i) = q' (Sum.inr i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by
          simp [x', Pi.single_eq_of_ne (fun h => hj (Sum.inr.inj h).symm)])
        (fun h => (h (mem_univ i)).elim)]
      simp [x', q']
    have hz0 : ∑ k : K ⊕ I, z' k (Sum.inr i) = 0 := by
      rw [Fintype.sum_sum_type]; simp [z']
    have hend0 : ∑ j : I, M.elimConsumerUtilities.endowment j (Sum.inr i) = 0 :=
      sum_eq_zero fun _ _ => rfl
    have hq_sum : ∑ k ∈ univ.filter (fun k : K ⊕ I =>
          M.elimConsumerUtilities.outputGood k = Sum.inr i), q' k = q' (Sum.inr i) := by
      rw [sum_filter_sum_type]
      simp [elimConsumerUtilities, Finset.filter_eq']
    rw [hx_sum, hz0, hend0, hq_sum]; ring
  refine ⟨hπ'_nn, fun k => ?_, fun i => ?_, fun g => ?_, fun g => ?_⟩
  · cases k with
    | inl k =>
      refine ⟨fun g => by cases g with | inl g => exact (heq.2.1 k).1 g | inr _ => exact le_rfl,
        (heq.2.1 k).2.1, (heq.2.1 k).2.2.1, fun v hv => ?_, ?_⟩
      · exact ((heq.2.1 k).2.2.2.1 (v ∘ Sum.inl) fun g => hv (Sum.inl g)).trans (hexp_ge_inl v hv)
      · simp only [z', q', π', elimConsumerUtilities, Sum.elim_inl]
        rw [hexp_elim, (heq.2.1 k).2.2.2.2]
    | inr i =>
      have hdem := Market.mem_demandSet.1 (heq.2.2.1 i)
      refine ⟨fun g => by cases g with | inl g => exact hdem.1.1 g | inr _ => exact le_rfl,
        div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i).le,
        hqI_le_u i, fun v hv => ?_, ?_⟩
      · exact ((le_unitCost_iff_forall_mul_le (hutil_hom i) (hutil_pos i) heq.1 (hc_pos i).le).1
          le_rfl (v ∘ Sum.inl) fun g => hv (Sum.inl g)).trans (hexp_ge_inl v hv)
      · simp only [z', q', π', elimConsumerUtilities, Sum.elim_inr]
        rw [hexp_elim, mul_div_cancel₀ _ (hc_pos i).ne', hexp_x_eq i]
  · rw [Market.mem_demandSet]
    have hinc : expenditure π' (M.elimConsumerUtilities.endowment i) =
        expenditure π (M.endowment i) := by
      simp only [expenditure_eq_sum, Fintype.sum_sum_type, elimConsumerUtilities, π',
        Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
    rw [hinc]
    refine ⟨⟨fun g => by
        simp only [x', Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        split_ifs
        · exact mul_nonneg (div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i))
            (hc_pos i).le) zero_le_one
        · simp,
      by
        dsimp only [x']
        rw [expenditure_smul_right, expenditure_eq_sum π' (Pi.single (Sum.inr i) 1),
          Finset.sum_eq_single (Sum.inr i) (fun g _ hg => by simp [Pi.single_eq_of_ne hg])
            (fun h => (h (mem_univ _)).elim)]
        simp only [Pi.single_eq_same, mul_one, π', Sum.elim_inr]
        rw [div_mul_cancel₀ _ (hc_pos i).ne']⟩,
      fun b hb => ?_⟩
    have h1 : π' (Sum.inr i) * b (Sum.inr i) ≤ expenditure π' b :=
      (expenditure_eq_sum π' b).symm ▸
        single_le_sum (fun g _ => mul_nonneg (hπ'_nn g) (hb.1 g)) (mem_univ (Sum.inr i))
    have h2 : b (Sum.inr i) ≤ expenditure π (M.endowment i) / unitCost (M.utility i) π :=
      (le_div_iff₀' (hc_pos i)).2 (h1.trans hb.2)
    simpa only [elimConsumerUtilities, x', Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      using h2
  · cases g with
    | inl g => rw [hex_inl]; exact heq.2.2.2.1 g
    | inr i => rw [hex_inr]
  · cases g with
    | inl g => rw [hex_inl]; exact heq.2.2.2.2 g
    | inr i => rw [hex_inr, mul_zero]

/-- **Consumer-utility elimination `M → M'` (converse direction)** ([CodenottiVaradarajan2007],
Section 6.6, pp. 153–154): any equilibrium `(x', z', q', π')` of `M.elimConsumerUtilities` with
positive consumer-good prices `∀ i, 0 < π' (Sum.inr i)` projects to an equilibrium of `M`. -/
theorem isEquilibrium_of_elimConsumerUtilities [DecidableEq I] [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hprod_pos : ∀ k : K, ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < M.prodFn k z)
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    (hutil_pos : ∀ i : I, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {x' : I → G ⊕ I → ℝ} {z' : K ⊕ I → G ⊕ I → ℝ} {q' : K ⊕ I → ℝ} {π' : G ⊕ I → ℝ}
    (heq' : M.elimConsumerUtilities.IsEquilibrium x' z' q' π')
    (hπI : ∀ i : I, 0 < π' (Sum.inr i)) :
    M.IsEquilibrium (fun i g => z' (Sum.inr i) (Sum.inl g))
      (fun k g => z' (Sum.inl k) (Sum.inl g)) (fun k => q' (Sum.inl k)) (π' ∘ Sum.inl) := by
  have hSys : M.IsSystemGFeasible π' (fun i => x' i (Sum.inr i))
      (fun k g => z' k (Sum.inl g)) q' := by
    refine ⟨fun g => heq'.1 (Sum.inl g), hπI,
      fun i => (Market.mem_demandSet.1 (heq'.2.2.1 i)).1.1 (Sum.inr i),
      fun k g => (heq'.2.1 k).1 (Sum.inl g),
      fun k => (heq'.2.1 k).2.1,
      fun i => ?_,
      fun k => (heq'.2.1 (Sum.inl k)).2.2.1,
      fun i => (heq'.2.1 (Sum.inr i)).2.2.1,
      fun k => ?_,
      fun i => ?_,
      fun g => ?_,
      fun i => ?_⟩
    · have hdem := Market.mem_demandSet.1 (heq'.2.2.1 i)
      have hinc : expenditure π' (M.elimConsumerUtilities.endowment i) =
          expenditure (π' ∘ Sum.inl) (M.endowment i) := by
        rw [expenditure_eq_sum, Fintype.sum_sum_type, expenditure_eq_sum]
        simp [elimConsumerUtilities]
      set m : ℝ := expenditure (π' ∘ Sum.inl) (M.endowment i)
      have hm_nn : 0 ≤ m := expenditure_nonneg (fun g => heq'.1 (Sum.inl g)) (M.endowment_nonneg i)
      have hopt := hdem.2 ((m / π' (Sum.inr i)) • Pi.single (Sum.inr i) 1)
        ⟨fun g => by
            simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
            split_ifs
            · exact mul_nonneg (div_nonneg hm_nn (hπI i).le) zero_le_one
            · simp,
          by
            rw [hinc, expenditure_smul_right, expenditure_eq_sum,
              Finset.sum_eq_single (Sum.inr i) (fun g _ hg => by simp [Pi.single_eq_of_ne hg])
                (fun h => (h (mem_univ _)).elim)]
            simp only [Pi.single_eq_same, mul_one]
            rw [div_mul_cancel₀ m (hπI i).ne']⟩
      simp only [elimConsumerUtilities, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        at hopt
      exact (div_le_iff₀' (hπI i)).1 hopt
    · rw [le_unitCost_iff_forall_mul_le (hprod_hom k) (hprod_pos k) (π := π' ∘ Sum.inl)
        (fun g => heq'.1 (Sum.inl g)) (heq'.1 (Sum.inl _))]
      intro b hb
      have h1 := (heq'.2.1 (Sum.inl k)).2.2.2.1 (Sum.elim b 0) fun g => by
        cases g with | inl g => exact hb g | inr _ => exact le_rfl
      have hexp : expenditure π' (Sum.elim b 0) = expenditure (π' ∘ Sum.inl) b := by
        simp only [expenditure_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, sum_const_zero, add_zero, Function.comp_apply]
      have hcomp : Sum.elim b (0 : I → ℝ) ∘ Sum.inl = b := funext fun _ => rfl
      simpa only [elimConsumerUtilities, hexp, hcomp] using h1
    · rw [le_unitCost_iff_forall_mul_le (hutil_hom i) (hutil_pos i) (π := π' ∘ Sum.inl)
        (fun g => heq'.1 (Sum.inl g)) (hπI i).le]
      intro b hb
      have h1 := (heq'.2.1 (Sum.inr i)).2.2.2.1 (Sum.elim b 0) fun g => by
        cases g with | inl g => exact hb g | inr _ => exact le_rfl
      have hexp : expenditure π' (Sum.elim b 0) = expenditure (π' ∘ Sum.inl) b := by
        simp only [expenditure_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.zero_apply, mul_zero, sum_const_zero, add_zero, Function.comp_apply]
      have hcomp : Sum.elim b (0 : I → ℝ) ∘ Sum.inl = b := funext fun _ => rfl
      simpa only [elimConsumerUtilities, hexp, hcomp] using h1
    · have hclr := heq'.2.2.2.1 (Sum.inl g)
      rw [excessDemand, sub_nonpos, totalEndowment, totalOutput, Fintype.sum_sum_type,
        sum_filter_sum_type] at hclr
      simp only [elimConsumerUtilities, Sum.inl.injEq, reduceCtorEq, filter_false, sum_empty,
        add_zero] at hclr
      have hx_nn : 0 ≤ ∑ i : I, x' i (Sum.inl g) :=
        sum_nonneg fun i _ => (Market.mem_demandSet.1 (heq'.2.2.1 i)).1.1 (Sum.inl g)
      change (∑ k : K, z' (Sum.inl k) (Sum.inl g)) + ∑ i : I, z' (Sum.inr i) (Sum.inl g) ≤
        M.totalEndowment g + M.totalOutput (fun k => q' (Sum.inl k)) g
      rw [totalEndowment, totalOutput]
      linarith
    · have hclr := heq'.2.2.2.1 (Sum.inr i)
      rw [excessDemand, sub_nonpos, totalEndowment, totalOutput, sum_filter_sum_type] at hclr
      simp only [elimConsumerUtilities, reduceCtorEq, filter_false, sum_empty, zero_add,
        Sum.inr.injEq, sum_const_zero] at hclr
      have hq_eq : ∑ j ∈ univ.filter (fun j : I => j = i), q' (Sum.inr j) = q' (Sum.inr i) := by
        rw [Finset.filter_eq', ite_eq_left (Finset.mem_univ i), sum_singleton]
      have hx_le : x' i (Sum.inr i) ≤ ∑ j : I, x' j (Sum.inr i) :=
        single_le_sum (fun j _ => (Market.mem_demandSet.1 (heq'.2.2.1 j)).1.1 (Sum.inr i))
          (mem_univ i)
      have hz_nn : 0 ≤ ∑ k : K ⊕ I, z' k (Sum.inr i) :=
        sum_nonneg fun k _ => (heq'.2.1 k).1 (Sum.inr i)
      linarith
  exact M.isEquilibrium_of_isSystemGFeasible hprod_hom hprod_pos hutil_hom hutil_pos hSys

/-! ### Log-price substitution `π_j = e^{ψ_j}` and convex feasibility (`§6.6.2`, p. 155) -/

/-- **Log-price feasibility program for CRS production economies** ([CodenottiVaradarajan2007],
Section 6.6.2, p. 155): obtained from System `G` `(6.10)`–`(6.14)` by substituting
`π_j = Real.exp (ψ_j)` and dividing `(6.10)` by `Real.exp (ψ (Sum.inr i))`. -/
@[expose] def IsLogPriceFeasible [DecidableEq G]
    (ψ : G ⊕ I → ℝ) (x : I → ℝ) (z : K ⊕ I → G → ℝ) (q : K ⊕ I → ℝ) : Prop :=
  (∀ i : I, 0 ≤ x i) ∧
  (∀ k g, 0 ≤ z k g) ∧
  (∀ k, 0 ≤ q k) ∧
  (∀ i : I, ∑ g : G, M.endowment i g * Real.exp (ψ (Sum.inl g) - ψ (Sum.inr i)) ≤ x i) ∧
  (∀ k : K, q (Sum.inl k) ≤ M.prodFn k (z (Sum.inl k))) ∧
  (∀ i : I, q (Sum.inr i) ≤ M.utility i (z (Sum.inr i))) ∧
  (∀ k : K, Real.exp (ψ (Sum.inl (M.outputGood k))) ≤
    unitCost (M.prodFn k) (fun g => Real.exp (ψ (Sum.inl g)))) ∧
  (∀ i : I, Real.exp (ψ (Sum.inr i)) ≤
    unitCost (M.utility i) (fun g => Real.exp (ψ (Sum.inl g)))) ∧
  (∀ g : G, (∑ k : K, z (Sum.inl k) g) + (∑ i : I, z (Sum.inr i) g) ≤
    M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g) ∧
  (∀ i : I, x i ≤ q (Sum.inr i))

/-- Exact equivalence between `IsLogPriceFeasible ψ x z q` and `IsSystemGFeasible (exp ∘ ψ) x z q`
([CodenottiVaradarajan2007], Section 6.6.2, p. 155). -/
theorem isLogPriceFeasible_iff_isSystemGFeasible_exp [DecidableEq G]
    (ψ : G ⊕ I → ℝ) (x : I → ℝ) (z : K ⊕ I → G → ℝ) (q : K ⊕ I → ℝ) :
    M.IsLogPriceFeasible ψ x z q ↔ M.IsSystemGFeasible (fun j => Real.exp (ψ j)) x z q := by
  have h610_iff : ∀ i : I,
      (∑ g : G, M.endowment i g * Real.exp (ψ (Sum.inl g) - ψ (Sum.inr i)) ≤ x i) ↔
      expenditure (fun g => Real.exp (ψ (Sum.inl g))) (M.endowment i) ≤
        Real.exp (ψ (Sum.inr i)) * x i := fun i => by
    have hsum : ∑ g : G, M.endowment i g * Real.exp (ψ (Sum.inl g) - ψ (Sum.inr i)) =
        expenditure (fun g => Real.exp (ψ (Sum.inl g))) (M.endowment i) /
          Real.exp (ψ (Sum.inr i)) := by
      rw [expenditure_eq_sum, sum_div]
      exact sum_congr rfl fun g _ => by rw [Real.exp_sub]; ring
    rw [hsum, div_le_iff₀' (Real.exp_pos _)]
  constructor
  · rintro ⟨hx, hz, hq, h610, h611K, h611I, h612K, h612I, h613, h614⟩
    exact ⟨fun _ => (Real.exp_pos _).le, fun _ => Real.exp_pos _, hx, hz, hq,
      fun i => (h610_iff i).1 (h610 i), h611K, h611I, h612K, h612I, h613, h614⟩
  · rintro ⟨-, -, hx, hz, hq, h610, h611K, h611I, h612K, h612I, h613, h614⟩
    exact ⟨hx, hz, hq, fun i => (h610_iff i).2 (h610 i), h611K, h611I, h612K, h612I, h613, h614⟩

/-- **Convexity of the CRS log-price feasibility set** ([CodenottiVaradarajan2007], Section 6.6.2,
p. 155): whenever every production function and consumer utility is concave on `ℝ_+^G` and its
log-price unit-cost constraint `(6.12)` is convex (automatically satisfied by linear, Cobb–Douglas,
and `0 < ρ < 1` CES functions via `convex_logPriceUnitCost_linear`,
`convex_logPriceUnitCost_cobbDouglas`, and `convex_logPriceUnitCost_ces`), the feasible set of
`IsLogPriceFeasible` is convex in `(ψ, x, z, q)`. -/
theorem convex_setOf_isLogPriceFeasible [DecidableEq G]
    (hprod_conc : ∀ k : K, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.prodFn k))
    (hutil_conc : ∀ i : I, ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (M.utility i))
    (hprod_uc : ∀ k : K, Convex ℝ {ψ : G ⊕ I → ℝ |
      Real.exp (ψ (Sum.inl (M.outputGood k))) ≤
        unitCost (M.prodFn k) (fun g => Real.exp (ψ (Sum.inl g)))})
    (hutil_uc : ∀ i : I, Convex ℝ {ψ : G ⊕ I → ℝ |
      Real.exp (ψ (Sum.inr i)) ≤
        unitCost (M.utility i) (fun g => Real.exp (ψ (Sum.inl g)))}) :
    Convex ℝ {v : (G ⊕ I → ℝ) × (I → ℝ) × (K ⊕ I → G → ℝ) × (K ⊕ I → ℝ) |
      let (ψ, x, z, q) := v; M.IsLogPriceFeasible ψ x z q} := by
  rintro ⟨ψ₁, x₁, z₁, q₁⟩ ⟨hx₁, hz₁, hq₁, h610₁, h611K₁, h611I₁, h612K₁, h612I₁, h613₁, h614₁⟩
    ⟨ψ₂, x₂, z₂, q₂⟩ ⟨hx₂, hz₂, hq₂, h610₂, h611K₂, h611I₂, h612K₂, h612I₂, h613₂, h614₂⟩
    a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₁ i)) (mul_nonneg hb (hx₂ i)),
    fun k g => add_nonneg (mul_nonneg ha (hz₁ k g)) (mul_nonneg hb (hz₂ k g)),
    fun k => add_nonneg (mul_nonneg ha (hq₁ k)) (mul_nonneg hb (hq₂ k)),
    fun i => ?_, fun k => ?_, fun i => ?_,
    fun k => hprod_uc k (h612K₁ k) (h612K₂ k) ha hb hab,
    fun i => hutil_uc i (h612I₁ i) (h612I₂ i) ha hb hab,
    fun g => ?_, fun i => ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_le : ∑ g : G, M.endowment i g *
          Real.exp ((a * ψ₁ (Sum.inl g) + b * ψ₂ (Sum.inl g)) -
            (a * ψ₁ (Sum.inr i) + b * ψ₂ (Sum.inr i))) ≤
        a * (∑ g : G, M.endowment i g * Real.exp (ψ₁ (Sum.inl g) - ψ₁ (Sum.inr i))) +
          b * (∑ g : G, M.endowment i g * Real.exp (ψ₂ (Sum.inl g) - ψ₂ (Sum.inr i))) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      have harg : (a * ψ₁ (Sum.inl g) + b * ψ₂ (Sum.inl g)) -
            (a * ψ₁ (Sum.inr i) + b * ψ₂ (Sum.inr i)) =
          a • (ψ₁ (Sum.inl g) - ψ₁ (Sum.inr i)) + b • (ψ₂ (Sum.inl g) - ψ₂ (Sum.inr i)) := by
        simp only [smul_eq_mul]; ring
      rw [harg]
      have hexp := convexOn_exp.2 (mem_univ (ψ₁ (Sum.inl g) - ψ₁ (Sum.inr i)))
        (mem_univ (ψ₂ (Sum.inl g) - ψ₂ (Sum.inr i))) ha hb hab
      simp only [smul_eq_mul] at hexp ⊢
      have hmul := mul_le_mul_of_nonneg_left hexp (M.endowment_nonneg i g)
      linarith
    nlinarith [h610₁ i, h610₂ i]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := (hprod_conc k).2 (hz₁ (Sum.inl k)) (hz₂ (Sum.inl k)) ha hb hab
    simp only [smul_eq_mul] at hc
    have hz_eq : (a • z₁ + b • z₂) (Sum.inl k) = a • z₁ (Sum.inl k) + b • z₂ (Sum.inl k) := rfl
    change a * q₁ (Sum.inl k) + b * q₂ (Sum.inl k) ≤ M.prodFn k ((a • z₁ + b • z₂) (Sum.inl k))
    rw [hz_eq]
    nlinarith [h611K₁ k, h611K₂ k]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := (hutil_conc i).2 (hz₁ (Sum.inr i)) (hz₂ (Sum.inr i)) ha hb hab
    simp only [smul_eq_mul] at hc
    have hz_eq : (a • z₁ + b • z₂) (Sum.inr i) = a • z₁ (Sum.inr i) + b • z₂ (Sum.inr i) := rfl
    change a * q₁ (Sum.inr i) + b * q₂ (Sum.inr i) ≤ M.utility i ((a • z₁ + b • z₂) (Sum.inr i))
    rw [hz_eq]
    nlinarith [h611I₁ i, h611I₂ i]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      totalOutput, sum_add_distrib, ← mul_sum]
    have hW : M.totalEndowment g = a * M.totalEndowment g + b * M.totalEndowment g := by
      rw [← add_mul, hab, one_mul]
    have h1 := h613₁ g
    have h2 := h613₂ g
    rw [totalOutput] at h1 h2
    nlinarith
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h614₁ i, h614₂ i]

end SystemG

end CRSProductionEconomy

end Cslib.GameTheory.Market
