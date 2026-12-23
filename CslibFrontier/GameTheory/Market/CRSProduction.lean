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
import CslibFrontier.Foundations.Analysis.SpecialFunctions.WeightedGeomMean
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-returns-to-scale production economies and log-price convex programs

Following Jain and Varadarajan (2006) as presented in [CodenottiVaradarajan2007], Section 6.6,
pp. 152–155, this module formalizes constant-returns-to-scale (CRS) production economies, their
bridge to `ProductionEconomy`, the consumer-elimination reduction `M → M'`, the exact equilibrium
characterization via inequality system `G` `(6.10)`–`(6.14)`, and the `π_j = e^{ψ_j}` convex
feasibility program for linear, Cobb–Douglas, and substitutes CES (`0 < ρ < 1`) technologies:

1. **Unit cost functions (`unitCost`, p. 153):**
   for a positively homogeneous degree-`1` technology `f : (G → ℝ) → ℝ`, the extended-real unit cost
   `unitCost f π = sInf {(expenditure π z : EReal) | z ≥ 0 ∧ 1 ≤ f z} : EReal` (returning `⊤` for
   dormant technologies with no nonnegative unit-output bundle) characterizes bounded (zero)
   maximum profit without requiring productivity:
   `(p₀ : EReal) ≤ unitCost f π ↔ ∀ z ≥ 0, p₀ * f z ≤ expenditure π z`
   (`le_unitCost_iff_forall_mul_le`). Exact closed-form formulas are derived for linear,
   Cobb–Douglas, and CES (`0 < ρ < 1`) functions (`le_unitCost_linearUtility_iff`,
   `unitCost_cobbDouglasUtility`, `unitCost_cesUtility`), together with convexity of the log-price
   zero-profit constraints `(exp (ψ o) : EReal) ≤ unitCost f (exp ∘ ψ)` (`§6.6.2`, p. 155).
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

* `Cslib.GameTheory.Market.unitCost`: minimum unit production cost `c_k(π) : EReal`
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

/-- **Unit cost function** `c_f(π) = inf {(expenditure π z : EReal) | z ≥ 0 ∧ 1 ≤ f z} : EReal`
for a CRS technology `f : (G → ℝ) → ℝ` at price vector `π` ([CodenottiVaradarajan2007],
Section 6.6, p. 153). Taking the infimum in `EReal` sends dormant/infeasible technologies
(`∀ z ≥ 0, f z < 1`) to `⊤` (`+∞`) rather than collapsing `Real.sInf ∅` to `0`. -/
noncomputable def unitCost (f : (G → ℝ) → ℝ) (π : G → ℝ) : EReal :=
  sInf {c : EReal | ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 1 ≤ f z ∧ c = (expenditure π z : EReal)}

/-- Every nonnegative unit-output input bundle bounds `unitCost f π` from above. -/
theorem unitCost_le_expenditure {f : (G → ℝ) → ℝ} {π z : G → ℝ}
    (hz : ∀ g, 0 ≤ z g) (hf : 1 ≤ f z) :
    unitCost f π ≤ (expenditure π z : EReal) :=
  sInf_le ⟨z, hz, hf, rfl⟩

/-- Under nonnegative prices `π ≥ 0`, `unitCost f π` is nonnegative in `EReal` (including `⊤` when
no nonnegative bundle achieves output `≥ 1`). -/
theorem unitCost_nonneg (f : (G → ℝ) → ℝ) {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g) :
    0 ≤ unitCost f π :=
  le_sInf fun _ ⟨_, hz_nn, _, hEq⟩ => hEq ▸ EReal.coe_nonneg.2 (expenditure_nonneg hπ hz_nn)

/-- `unitCost f π = ⊤` if and only if no nonnegative input bundle achieves output at least `1`
(in particular, for every dormant technology `f ≡ 0`). -/
theorem unitCost_eq_top_iff (f : (G → ℝ) → ℝ) (π : G → ℝ) :
    unitCost f π = ⊤ ↔ ∀ z : G → ℝ, (∀ g, 0 ≤ z g) → f z < 1 := by
  constructor
  · intro htop z hz
    by_contra h1
    have hle : unitCost f π ≤ (expenditure π z : EReal) :=
      unitCost_le_expenditure hz (not_lt.1 h1)
    rw [htop] at hle
    exact EReal.coe_ne_top _ (top_unique hle)
  · intro hlt
    exact top_unique <| le_sInf fun _ ⟨z, hz, hf1, _⟩ => absurd hf1 (not_le.2 (hlt z hz))

/-- A productive positively homogeneous degree-`1` technology has finite `unitCost f π ≠ ⊤`. -/
theorem unitCost_ne_top {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    (hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < f z) (π : G → ℝ) :
    unitCost f π ≠ ⊤ := by
  obtain ⟨z₀, hz₀_nn, hz₀_pos⟩ := hprod
  intro htop
  have h1 : f ((f z₀)⁻¹ • z₀) < 1 :=
    (unitCost_eq_top_iff f π).1 htop _ fun g => mul_nonneg (inv_pos.2 hz₀_pos).le (hz₀_nn g)
  rw [hhom hz₀_nn (inv_pos.2 hz₀_pos), inv_mul_cancel₀ hz₀_pos.ne'] at h1
  exact lt_irrefl 1 h1

/-- **Zero-profit characterization via `unitCost`** ([CodenottiVaradarajan2007], Section 6.6,
p. 153): for any positively homogeneous degree-`1` technology `f` (including dormant technologies
`f ≡ 0`), nonnegative input prices `π ≥ 0`, and output price `p₀ ≥ 0`, `(p₀ : EReal) ≤ unitCost f π`
holds if and only if no nonnegative input plan makes strictly positive profit
(`∀ z ≥ 0, p₀ * f z ≤ expenditure π z`). -/
theorem le_unitCost_iff_forall_mul_le {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    {π : G → ℝ} (hπ : ∀ g, 0 ≤ π g) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    (p₀ : EReal) ≤ unitCost f π ↔ ∀ z : G → ℝ, (∀ g, 0 ≤ z g) → p₀ * f z ≤ expenditure π z := by
  constructor
  · intro hle z hz
    rcases le_or_gt (f z) 0 with hf0 | hf_pos
    · exact (mul_nonpos_of_nonneg_of_nonpos hp₀ hf0).trans (expenditure_nonneg hπ hz)
    · have hinf : (p₀ : EReal) ≤ (expenditure π ((f z)⁻¹ • z) : EReal) :=
        hle.trans <| unitCost_le_expenditure
          (fun g => mul_nonneg (inv_pos.2 hf_pos).le (hz g))
          (by rw [hhom hz (inv_pos.2 hf_pos), inv_mul_cancel₀ hf_pos.ne'])
      have hle' := EReal.coe_le_coe_iff.1 hinf
      rw [expenditure_smul_right, le_inv_mul_iff₀ hf_pos] at hle'
      linarith
  · exact fun hall => le_sInf fun _ ⟨z, hz, hf1, hEq⟩ =>
      hEq ▸ EReal.coe_le_coe_iff.2
        (((mul_one p₀).symm.le.trans (mul_le_mul_of_nonneg_left hf1 hp₀)).trans (hall z hz))

/-- **Linear technology unit-cost characterization** ([CodenottiVaradarajan2007], Section 6.6.2,
p. 155): for any linear technology `linearUtility a` (including dormant `a = 0`), `π ≥ 0`, and
`p₀ ≥ 0`, `(p₀ : EReal) ≤ unitCost (linearUtility a) π` holds iff `a g * p₀ ≤ π g` for every
good `g`. -/
theorem le_unitCost_linearUtility_iff {a π : G → ℝ}
    (hπ : ∀ g, 0 ≤ π g) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    (p₀ : EReal) ≤ unitCost (linearUtility a) π ↔ ∀ g : G, a g * p₀ ≤ π g := by
  classical
  have hnn (g k : G) : 0 ≤ (Pi.single g (1 : ℝ) : G → ℝ) k := by by_cases h : k = g <;> simp [h]
  rw [le_unitCost_iff_forall_mul_le (isHomogeneousDegOne_linearUtility a) hπ hp₀]
  refine ⟨fun hall g => ?_, fun hle z hz => ?_⟩
  · have h1 := hall (Pi.single g 1) (hnn g)
    simp only [linearUtility_eq_sum, expenditure_eq_sum, Pi.single_apply, mul_ite, mul_one,
      mul_zero, sum_ite_eq', Finset.mem_univ, ite_true] at h1
    linarith
  · rw [linearUtility_eq_sum, expenditure_eq_sum, mul_sum]
    exact sum_le_sum fun g _ => by nlinarith [hle g, hz g]

/-- **Closed-form Cobb–Douglas unit cost** ([CodenottiVaradarajan2007], Section 6.6.2, p. 155):
for positive exponents `a > 0` summing to `1` and positive prices `π > 0`,
`unitCost (cobbDouglasUtility a) π = ((∏ g, (π g / a g) ^ (a g) : ℝ) : EReal)`. -/
theorem unitCost_cobbDouglasUtility {a π : G → ℝ} (ha : ∀ g, 0 < a g) (ha_sum : ∑ g : G, a g = 1)
    (hπ : ∀ g, 0 < π g) :
    unitCost (cobbDouglasUtility a) π = ((∏ g : G, (π g / a g) ^ (a g) : ℝ) : EReal) := by
  have hhom : IsHomogeneousDegOne (cobbDouglasUtility a) :=
    fun _ hb _ hc => cobbDouglasUtility_smul ha_sum hb hc
  set C : ℝ := ∏ g : G, (π g / a g) ^ (a g)
  have hC_pos : 0 < C := prod_pos fun g _ => Real.rpow_pos_of_pos (div_pos (hπ g) (ha g)) _
  refine le_antisymm ?_ ?_
  · let z : G → ℝ := fun g => (a g / π g) * C
    have hfz : cobbDouglasUtility a z = 1 := by
      simp only [cobbDouglasUtility_eq_prod, z, mul_comm _ C]
      rw [Real.prod_mul_rpow_of_sum_eq_one_of_pos ha_sum hC_pos fun g _ =>
          div_nonneg (ha g).le (hπ g).le, ← prod_mul_distrib]
      exact prod_eq_one fun g _ => by
        rw [← Real.mul_rpow (div_nonneg (hπ g).le (ha g).le) (div_nonneg (ha g).le (hπ g).le),
          div_mul_div_cancel₀ (ha g).ne', div_self (hπ g).ne', Real.one_rpow]
    have hexp : expenditure π z = C := by
      rw [expenditure_eq_sum, sum_congr rfl fun g _ =>
        show π g * z g = a g * C by rw [← mul_assoc, mul_div_cancel₀ _ (hπ g).ne'],
        ← sum_mul, ha_sum, one_mul]
    exact hexp ▸ unitCost_le_expenditure
      (fun g => mul_nonneg (div_nonneg (ha g).le (hπ g).le) hC_pos.le) hfz.ge
  · rw [le_unitCost_iff_forall_mul_le hhom (fun g => (hπ g).le) hC_pos.le]
    intro z hz
    have hgm := Real.geom_mean_le_arith_mean_weighted univ a (fun g => π g * z g / a g)
      (fun g _ => (ha g).le) ha_sum fun g _ => div_nonneg (mul_nonneg (hπ g).le (hz g)) (ha g).le
    rw [show ∑ g : G, a g * (π g * z g / a g) = expenditure π z from
        (expenditure_eq_sum π z).symm ▸ sum_congr rfl fun g _ => mul_div_cancel₀ _ (ha g).ne',
      show ∏ g : G, (π g * z g / a g) ^ (a g) = C * cobbDouglasUtility a z by
        rw [cobbDouglasUtility_eq_prod, ← prod_mul_distrib]
        exact prod_congr rfl fun g _ => by
          rw [mul_div_right_comm, Real.mul_rpow (div_nonneg (hπ g).le (ha g).le) (hz g)]] at hgm
    exact hgm

/-- **Closed-form CES unit cost** ([CodenottiVaradarajan2007], Section 6.6.2, p. 155): for
`a > 0`, `0 < ρ < 1`, `σ = 1 / (1 - ρ)`, and positive prices `π > 0`,
`unitCost (cesUtility a ρ) π = ((∑ g, (a g) ^ σ * (π g) ^ (1 - σ)) ^ (1 / (1 - σ)) : EReal)`. -/
theorem unitCost_cesUtility [Nonempty G] {a π : G → ℝ} {ρ : ℝ}
    (ha : ∀ g, 0 < a g) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hπ : ∀ g, 0 < π g) :
    let σ : ℝ := 1 / (1 - ρ)
    unitCost (cesUtility a ρ) π =
      (((∑ g : G, (a g) ^ σ * (π g) ^ (1 - σ)) ^ (1 / (1 - σ)) : ℝ) : EReal) := by
  intro σ
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have h1σ_eq : 1 - σ = -ρ / (1 - ρ) := by
    rw [eq_div_iff h1ρ_pos.ne', sub_mul, one_mul, one_div_mul_cancel h1ρ_pos.ne']
    ring
  set D : ℝ := ∑ g : G, (a g) ^ σ * (π g) ^ (1 - σ)
  have hD_pos : 0 < D := sum_pos
    (fun g _ => mul_pos (Real.rpow_pos_of_pos (ha g) _) (Real.rpow_pos_of_pos (hπ g) _))
    univ_nonempty
  set C : ℝ := D ^ (1 / (1 - σ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hD_pos _
  have hhom : IsHomogeneousDegOne (cesUtility a ρ) :=
    isHomogeneousDegOne_cesUtility (fun g => (ha g).le) hρ0.ne'
  have hD_eq_ces : D = ∑ g : G, (a g) ^ (1 / (1 - ρ)) * (π g) ^ (-ρ / (1 - ρ)) :=
    sum_congr rfl fun g _ => by rw [h1σ_eq]
  have hdem_pos (m : ℝ) (hm : 0 < m) (g : G) : 0 < cesDemand a ρ π m g := by
    rw [cesDemand_apply, ← hD_eq_ces]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (ha g) _) (Real.rpow_pos_of_pos (hπ g) _))
      (div_pos hm hD_pos)
  have hces_at_dem (m : ℝ) (hm : 0 < m) :
      cesUtility a ρ (cesDemand a ρ π m) = m * D ^ ((1 - ρ) / ρ) := by
    rw [cesUtility_of_bundle_pos a ρ (hdem_pos m hm)]
    have hterm (g : G) : a g * (cesDemand a ρ π m g) ^ ρ =
        ((a g) ^ σ * (π g) ^ (1 - σ)) * (m / D) ^ ρ := by
      have hag := ha g
      have hπg := hπ g
      rw [cesDemand_apply, ← hD_eq_ces, h1σ_eq]
      dsimp only [σ]
      real_log
    simp_rw [hterm, ← sum_mul]
    real_log
  have hC_mul_inv : C * D ^ ((1 - ρ) / ρ) = 1 := by
    dsimp only [C]
    rw [h1σ_eq]
    real_log
  refine le_antisymm ?_ ?_
  · exact expenditure_cesDemand ha hρ1 hπ C ▸
      unitCost_le_expenditure (fun g => (hdem_pos C hC_pos g).le)
        ((hces_at_dem C hC_pos).trans hC_mul_inv).ge
  · rw [le_unitCost_iff_forall_mul_le hhom (fun g => (hπ g).le) hC_pos.le]
    intro z hz
    rcases (expenditure_nonneg (fun g => (hπ g).le) hz).eq_or_lt with h0 | hm_pos
    · rw [IsBudgetFeasible.eq_zero_of_zero hπ ⟨hz, h0.symm.le⟩, expenditure_zero_right]
      simp [cesUtility_of_pos_exp hρ0, Real.zero_rpow hρ0.ne',
        Real.zero_rpow (inv_ne_zero hρ0.ne')]
    · have hopt := (Market.mem_demandSet.1
        (cesDemand_mem_demandSet ha hρ1 hρ0.ne' hπ hm_pos.le)).2 z ⟨hz, le_rfl⟩
      have hmul := mul_le_mul_of_nonneg_left (hces_at_dem _ hm_pos ▸ hopt) hC_pos.le
      rwa [mul_left_comm, hC_mul_inv, mul_one] at hmul

/-- Nonnegatively weighted exponential of an affine difference `c * (ψ u - ψ v)` is convex in
`ψ`. -/
private theorem mul_exp_affine_convex_le {α : Type*} {w c s t : ℝ} (hw : 0 ≤ w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (ψ₁ ψ₂ : α → ℝ) (u v : α) :
    w * Real.exp (c * ((s • ψ₁ + t • ψ₂) u - (s • ψ₁ + t • ψ₂) v)) ≤
      s * (w * Real.exp (c * (ψ₁ u - ψ₁ v))) + t * (w * Real.exp (c * (ψ₂ u - ψ₂ v))) := by
  have harg : c * ((s • ψ₁ + t • ψ₂) u - (s • ψ₁ + t • ψ₂) v) =
      s • (c * (ψ₁ u - ψ₁ v)) + t • (c * (ψ₂ u - ψ₂ v)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [harg]
  have hexp := convexOn_exp.2 (mem_univ (c * (ψ₁ u - ψ₁ v))) (mem_univ (c * (ψ₂ u - ψ₂ v)))
    hs ht hst
  simp only [smul_eq_mul] at hexp ⊢
  nlinarith [mul_le_mul_of_nonneg_left hexp hw]

/-- Convexity of the log-price zero-profit constraint `(exp (ψ o) : EReal) ≤
unitCost (linearUtility a) (exp ∘ ψ ∘ inl)` ([CodenottiVaradarajan2007], Section 6.6.2, p. 155),
including dormant `a = 0`. -/
theorem convex_logPriceUnitCost_linear {I : Type*} {a : G → ℝ} (ha : ∀ g, 0 ≤ a g)
    (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      (Real.exp (ψ o) : EReal) ≤
        unitCost (linearUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  have heq : {ψ : G ⊕ I → ℝ |
        (Real.exp (ψ o) : EReal) ≤
          unitCost (linearUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ | ∀ g : G, a g * Real.exp (ψ o - ψ (Sum.inl g)) ≤ 1} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      le_unitCost_linearUtility_iff (fun g => (Real.exp_pos _).le) (Real.exp_pos _).le]
    exact forall_congr' fun g => by
      rw [Real.exp_sub, ← mul_div_assoc, div_le_one (Real.exp_pos _)]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst g
  have hle := mul_exp_affine_convex_le (c := 1) (ha g) hs ht hst ψ₁ ψ₂ o (Sum.inl g)
  simp only [one_mul, mem_ofPred_eq] at hle h₁ h₂ ⊢
  nlinarith [h₁ g, h₂ g]

/-- Convexity of the log-price zero-profit constraint `(exp (ψ o) : EReal) ≤
unitCost (cobbDouglasUtility a) (exp ∘ ψ ∘ inl)` ([CodenottiVaradarajan2007], Section 6.6.2,
p. 155). -/
theorem convex_logPriceUnitCost_cobbDouglas {I : Type*} {a : G → ℝ}
    (ha : ∀ g, 0 < a g) (ha_sum : ∑ g : G, a g = 1) (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      (Real.exp (ψ o) : EReal) ≤
        unitCost (cobbDouglasUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  have heq : {ψ : G ⊕ I → ℝ |
        (Real.exp (ψ o) : EReal) ≤
          unitCost (cobbDouglasUtility a) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ | ψ o ≤ ∑ g : G, a g * (ψ (Sum.inl g) - Real.log (a g))} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      unitCost_cobbDouglasUtility ha ha_sum (fun g => Real.exp_pos _), EReal.coe_le_coe_iff]
    have hprod_pos : 0 < ∏ g : G, (Real.exp (ψ (Sum.inl g)) / a g) ^ (a g) :=
      prod_pos fun g _ => Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (ha g)) _
    rw [← Real.log_le_log_iff (Real.exp_pos _) hprod_pos, Real.log_exp,
      Real.log_prod fun g _ => (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (ha g)) _).ne']
    rw [sum_congr rfl fun g _ => by
      rw [Real.log_rpow (div_pos (Real.exp_pos _) (ha g)),
        Real.log_div (Real.exp_pos _).ne' (ha g).ne', Real.log_exp]]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  have hexp : ∑ g : G, a g * (s * ψ₁ (Sum.inl g) + t * ψ₂ (Sum.inl g) - Real.log (a g)) -
      (s * ∑ g : G, a g * (ψ₁ (Sum.inl g) - Real.log (a g)) +
        t * ∑ g : G, a g * (ψ₂ (Sum.inl g) - Real.log (a g))) =
      (s + t - 1) * ∑ g : G, a g * Real.log (a g) := by sum_ring
  rw [hst, sub_self, zero_mul] at hexp
  nlinarith

/-- Convexity of the log-price zero-profit constraint `(exp (ψ o) : EReal) ≤
unitCost (cesUtility a ρ) (exp ∘ ψ ∘ inl)` for `0 < ρ < 1` ([CodenottiVaradarajan2007],
Section 6.6.2, p. 155). -/
theorem convex_logPriceUnitCost_ces [Nonempty G] {I : Type*} {a : G → ℝ} {ρ : ℝ}
    (ha : ∀ g, 0 < a g) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (o : G ⊕ I) :
    Convex ℝ {ψ : G ⊕ I → ℝ |
      (Real.exp (ψ o) : EReal) ≤
        unitCost (cesUtility a ρ) (fun g => Real.exp (ψ (Sum.inl g)))} := by
  set σ : ℝ := 1 / (1 - ρ)
  have h1σ_neg : 1 - σ < 0 := sub_neg.mpr (one_lt_one_div (by linarith) (by linarith))
  have heq : {ψ : G ⊕ I → ℝ |
        (Real.exp (ψ o) : EReal) ≤
          unitCost (cesUtility a ρ) (fun g => Real.exp (ψ (Sum.inl g)))} =
      {ψ : G ⊕ I → ℝ |
        ∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ (Sum.inl g) - ψ o)) ≤ 1} := by
    ext ψ
    rw [mem_ofPred_eq, mem_ofPred_eq,
      unitCost_cesUtility ha hρ0 hρ1 (fun g => Real.exp_pos _), EReal.coe_le_coe_iff]
    set D : ℝ := ∑ g : G, (a g) ^ σ * (Real.exp (ψ (Sum.inl g))) ^ (1 - σ)
    have hD_pos : 0 < D := sum_pos
      (fun g _ => mul_pos (Real.rpow_pos_of_pos (ha g) _)
        (Real.rpow_pos_of_pos (Real.exp_pos _) _)) univ_nonempty
    have hpow_iff : Real.exp (ψ o) ≤ D ^ (1 / (1 - σ)) ↔ D ≤ (Real.exp (ψ o)) ^ (1 - σ) := by
      have h1 := (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hD_pos (1 / (1 - σ)))
        (Real.exp_pos (ψ o)) h1σ_neg).symm
      rwa [← Real.rpow_mul hD_pos.le, one_div_mul_cancel h1σ_neg.ne, Real.rpow_one] at h1
    rw [hpow_iff, ← div_le_one (Real.rpow_pos_of_pos (Real.exp_pos _) (1 - σ)),
      show D / (Real.exp (ψ o)) ^ (1 - σ) =
          ∑ g : G, (a g) ^ σ * Real.exp ((1 - σ) * (ψ (Sum.inl g) - ψ o)) by
        rw [sum_div]
        exact sum_congr rfl fun g _ => by
          have hag := ha g
          real_log]
  rw [heq]
  intro ψ₁ h₁ ψ₂ h₂ s t hs ht hst
  have hsum := sum_le_sum fun g (_ : g ∈ Finset.univ) =>
    mul_exp_affine_convex_le (c := 1 - σ) (Real.rpow_nonneg (ha g).le σ) hs ht hst ψ₁ ψ₂
      (Sum.inl g) o
  simp only [sum_add_distrib, ← mul_sum, mem_ofPred_eq] at hsum h₁ h₂ ⊢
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
  rw [expenditure_sub, expenditure_smul_right]
  simp only [expenditure_eq_sum, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    Finset.mem_univ, ite_true, mul_comm q_k]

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
  have hf0 (k : K) : M.prodFn k 0 = 0 := by
    have h2 := hhom k (b := 0) (fun _ => le_rfl) two_pos
    rw [smul_zero] at h2
    linarith
  have hy_mem (k : K) : y k ∈ E.productionSet k := ⟨z k, q k, hz_nn k, hq_nn k, hq_le k, rfl⟩
  have hex_eq (g : G) : E.excessDemand x y g = M.excessDemand x z q g := by
    simp only [E, toProductionEconomy, y, ProductionEconomy.excessDemand_eq,
      ProductionEconomy.totalSupply_eq, ProductionEconomy.totalEndowment_eq_sum,
      ProductionEconomy.totalProduction_eq_sum, CRSProductionEconomy.excessDemand,
      CRSProductionEconomy.totalEndowment, CRSProductionEconomy.totalOutput, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      eq_comm (a := g), ← sum_filter]
    ring
  have hsup_iff (k : K) (hπ : ∀ g, 0 ≤ π g) :
      M.IsProfitMaxPlan π k (z k) (q k) ↔ y k ∈ E.supplySet π k := by
    rw [ProductionEconomy.mem_supplySet]
    refine ⟨?_, ?_⟩
    · rintro ⟨-, -, -, hno_pos, hzero⟩
      refine ⟨hy_mem k, ?_⟩
      rintro _ ⟨z', q', hz', -, hq', rfl⟩
      rw [expenditure_netOutput, expenditure_netOutput, hzero, sub_self]
      linarith [mul_le_mul_of_nonneg_left hq' (hπ (M.outputGood k)), hno_pos z' hz']
    · rintro ⟨-, hmax⟩
      have hno_pos (z' : G → ℝ) (hz' : ∀ g, 0 ≤ z' g) :
          π (M.outputGood k) * M.prodFn k z' ≤ expenditure π z' := by
        by_contra! hpos
        let P : ℝ := π (M.outputGood k) * M.prodFn k z' - expenditure π z'
        have hP_pos : 0 < P := sub_pos.2 hpos
        let c : ℝ := (max 0 (expenditure π (y k)) + 1) / P
        have hc_pos : 0 < c := div_pos (by positivity) hP_pos
        have hle := hmax _ ⟨c • z', M.prodFn k (c • z'), fun g => mul_nonneg hc_pos.le (hz' g),
          hf_nn k _ fun g => mul_nonneg hc_pos.le (hz' g), le_rfl, rfl⟩
        rw [expenditure_netOutput, hhom k hz' hc_pos, expenditure_smul_right] at hle
        nlinarith [div_mul_cancel₀ (max 0 (expenditure π (y k)) + 1) hP_pos.ne',
          le_max_right (0 : ℝ) (expenditure π (y k))]
      have hge0 : 0 ≤ expenditure π (y k) := by
        simpa only [expenditure_zero_right] using
          hmax 0 ⟨0, 0, fun _ => le_rfl, le_rfl, (hf0 k).ge, by simp⟩
      have hle0 : expenditure π (y k) ≤ 0 := by
        rw [expenditure_netOutput]
        linarith [mul_le_mul_of_nonneg_left (hq_le k) (hπ (M.outputGood k)),
          hno_pos (z k) (hz_nn k)]
      exact ⟨hz_nn k, hq_nn k, hq_le k, hno_pos,
        sub_eq_zero.1 ((expenditure_netOutput _ _ _ _).symm.trans (le_antisymm hle0 hge0))⟩
  have hdem_iff (hpm : ∀ k, M.IsProfitMaxPlan π k (z k) (q k)) (i : I) :
      x i ∈ Market.demandSet (M.utility i) π (expenditure π (M.endowment i)) ↔
        x i ∈ E.demandSet π y i := by
    have hprof0 (k : K) : expenditure π (y k) = 0 := by
      rw [expenditure_netOutput, (hpm k).2.2.2.2, sub_self]
    have hinc : E.income π y i = expenditure π (M.endowment i) := by
      simp [E, toProductionEconomy, ProductionEconomy.income_eq, hprof0]
    rw [ProductionEconomy.mem_demandSet, Market.mem_demandSetOn, Market.mem_demandSet, hinc]
    rfl
  exact ⟨fun ⟨hπ, hpm, hdem, hclr, hcs⟩ =>
      ⟨hπ, fun k => (hsup_iff k hπ).1 (hpm k), fun i => (hdem_iff hpm i).1 (hdem i),
        fun g => (hex_eq g).symm ▸ hclr g, fun g => (hex_eq g).symm ▸ hcs g⟩,
    fun ⟨hπ, hsup, hdem, hclr, hcs⟩ =>
      let hpm k := (hsup_iff k hπ).2 (hsup k)
      ⟨hπ, hpm, fun i => (hdem_iff hpm i).2 (hdem i),
        fun g => hex_eq g ▸ hclr g, fun g => hex_eq g ▸ hcs g⟩⟩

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
  -- `(6.12)`: zero-profit unit-cost inequality `(π_{o_k} : EReal) ≤ c_k(π_1, …, π_n)`.
  (∀ k : K, (π (Sum.inl (M.outputGood k)) : EReal) ≤ unitCost (M.prodFn k) (π ∘ Sum.inl)) ∧
  (∀ i : I, (π (Sum.inr i) : EReal) ≤ unitCost (M.utility i) (π ∘ Sum.inl)) ∧
  -- `(6.13)`: market clearing for original goods `1, …, n`.
  (∀ g : G, (∑ k : K, z (Sum.inl k) g) + (∑ i : I, z (Sum.inr i) g) ≤
    M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g) ∧
  -- `(6.14)`: market clearing for consumer goods `n + 1, …, n + m`.
  (∀ i : I, x i ≤ q (Sum.inr i))

/-- **Every feasible solution of System `G` yields a competitive equilibrium of `M`**
([CodenottiVaradarajan2007], Section 6.6.1, pp. 154–155): the dual sum-of-inequalities argument
forces exact zero-profit production, exact budget exhaustion, Marshallian demand optimality for
every consumer, and complementary slackness (including for dormant CRS producers). -/
theorem isEquilibrium_of_isSystemGFeasible [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    {π : G ⊕ I → ℝ} {x : I → ℝ} {z : K ⊕ I → G → ℝ} {q : K ⊕ I → ℝ}
    (hG : M.IsSystemGFeasible π x z q) :
    M.IsEquilibrium (fun i => z (Sum.inr i)) (fun k => z (Sum.inl k))
      (fun k => q (Sum.inl k)) (π ∘ Sum.inl) := by
  obtain ⟨hπG, hπI, _, hz_nn, hq_nn, h610, h611K, h611I, h612K, h612I, h613, h614⟩ := hG
  set p : G → ℝ := π ∘ Sum.inl
  set ex : G → ℝ := M.excessDemand (fun i => z (Sum.inr i)) (fun k => z (Sum.inl k))
    (fun k => q (Sum.inl k))
  have hex_le (g : G) : ex g ≤ 0 := by
    dsimp only [ex]
    rw [excessDemand, sub_nonpos, add_comm]
    exact h613 g
  have hno_posK (k : K) : ∀ z', (∀ g, 0 ≤ z' g) →
      p (M.outputGood k) * M.prodFn k z' ≤ expenditure p z' :=
    (le_unitCost_iff_forall_mul_le (hprod_hom k) hπG (hπG _)).1 (h612K k)
  have hno_posI (i : I) : ∀ b, (∀ g, 0 ≤ b g) →
      π (Sum.inr i) * M.utility i b ≤ expenditure p b :=
    (le_unitCost_iff_forall_mul_le (hutil_hom i) hπG (hπI i).le).1 (h612I i)
  have hK_nn (k : K) : 0 ≤ expenditure p (z (Sum.inl k)) - p (M.outputGood k) * q (Sum.inl k) :=
    sub_nonneg.2 <| (mul_le_mul_of_nonneg_left (h611K k) (hπG _)).trans (hno_posK k _ (hz_nn _))
  have hI_nn (i : I) : 0 ≤ expenditure p (z (Sum.inr i)) - expenditure p (M.endowment i) :=
    sub_nonneg.2 <| (h610 i).trans <|
      (mul_le_mul_of_nonneg_left ((h614 i).trans (h611I i)) (hπI i).le).trans
        (hno_posI i _ (hz_nn _))
  have hG_nn (g : G) : 0 ≤ -(p g * ex g) :=
    neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hπG g) (hex_le g))
  have hsum_out : ∑ g : G, p g * M.totalOutput (fun k => q (Sum.inl k)) g =
      ∑ k : K, p (M.outputGood k) * q (Sum.inl k) := by
    rw [← sum_fiberwise_of_maps_to (g := M.outputGood) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun g _ => by
      rw [totalOutput, mul_sum]
      exact sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  have hslack_sum :
      (∑ i : I, (expenditure p (z (Sum.inr i)) - expenditure p (M.endowment i))) +
      (∑ k : K, (expenditure p (z (Sum.inl k)) - p (M.outputGood k) * q (Sum.inl k))) +
      (∑ g : G, -(p g * ex g)) = 0 := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib, ← hsum_out, ← expenditure_eq_sum,
      ← expenditure_eq_sum, ← expenditure_sum, ← expenditure_sum, ← expenditure_sum]
    rw [show expenditure p ex =
        (expenditure p (fun g => ∑ i, z (Sum.inr i) g) +
          expenditure p (fun g => ∑ k, z (Sum.inl k) g)) -
        (expenditure p (fun g => ∑ i, M.endowment i g) +
          expenditure p (M.totalOutput fun k => q (Sum.inl k))) by
      rw [← expenditure_add, ← expenditure_add, ← expenditure_sub]
      rfl]
    ring
  have hsumI := sum_nonneg fun i (_ : i ∈ Finset.univ) => hI_nn i
  have hsumK := sum_nonneg fun k (_ : k ∈ Finset.univ) => hK_nn k
  have hsumG := sum_nonneg fun g (_ : g ∈ Finset.univ) => hG_nn g
  refine ⟨hπG, fun k => ⟨hz_nn _, hq_nn _, h611K k, hno_posK k,
      (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => hK_nn j).1 (by linarith) k
        (mem_univ k))).symm⟩, fun i => ?_, hex_le,
    fun g => neg_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun g' _ => hG_nn g').1 (by linarith) g
      (mem_univ g))⟩
  refine Market.mem_demandSet.2 ⟨⟨hz_nn (Sum.inr i),
      (sub_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ => hI_nn j).1 (by linarith) i
        (mem_univ i))).le⟩, fun b hb => le_of_mul_le_mul_left ?_ (hπI i)⟩
  exact ((hno_posI i b hb.1).trans hb.2).trans <| (h610 i).trans <|
    mul_le_mul_of_nonneg_left ((h614 i).trans (h611I i)) (hπI i).le

/-- Shared helper: a productive homogeneous technology with `0 < unitCost f π` has finite positive
real value `(unitCost f π).toReal`. -/
private theorem coe_toReal_unitCost {f : (G → ℝ) → ℝ} (hhom : IsHomogeneousDegOne f)
    (hprod : ∃ z : G → ℝ, (∀ g, 0 ≤ z g) ∧ 0 < f z) {π : G → ℝ}
    (hc_pos : 0 < unitCost f π) :
    ((unitCost f π).toReal : EReal) = unitCost f π ∧ 0 < (unitCost f π).toReal := by
  have hcoe : ((unitCost f π).toReal : EReal) = unitCost f π :=
    EReal.coe_toReal (unitCost_ne_top hhom hprod π) (ne_of_gt (lt_trans (EReal.bot_lt_zero) hc_pos))
  exact ⟨hcoe, EReal.coe_pos.1 (hcoe.symm ▸ hc_pos)⟩

/-- Shared helper: for any homogeneous-of-degree-`1` productive utility `u` with positive unit cost
`0 < unitCost u π`, every optimal demand bundle `b ∈ demandSet u π m` attains utility at least
`m / (unitCost u π).toReal`. -/
private theorem div_unitCost_le_utility_of_mem_demandSet {u : (G → ℝ) → ℝ} {π b : G → ℝ} {m : ℝ}
    (hhom : IsHomogeneousDegOne u) (hprod : ∃ y : G → ℝ, (∀ g, 0 ≤ y g) ∧ 0 < u y)
    (hm : 0 ≤ m) (hc_pos : 0 < unitCost u π)
    (hb : b ∈ demandSet u π m) :
    m / (unitCost u π).toReal ≤ u b := by
  obtain ⟨hcoe, hc_rpos⟩ := coe_toReal_unitCost hhom hprod hc_pos
  have hdem := Market.mem_demandSet.1 hb
  rcases hm.eq_or_lt with rfl | hm_pos
  · have hu0 : u 0 = 0 := by
      have h2 := hhom (b := 0) (fun _ => le_rfl) two_pos
      rw [smul_zero] at h2
      linarith
    rw [zero_div]
    exact hu0 ▸ hdem.2 0 ⟨fun _ => le_rfl, by rw [expenditure_zero_right]⟩
  · have hbound (y : G → ℝ) (hy_nn : ∀ g, 0 ≤ y g) (hy_u1 : 1 ≤ u y) :
        m / expenditure π y ≤ u b := by
      have hpy_pos : 0 < expenditure π y :=
        hc_rpos.trans_le <|
          EReal.coe_le_coe_iff.1 (hcoe.trans_le (unitCost_le_expenditure hy_nn hy_u1))
      have hscale := hdem.2 ((m / expenditure π y) • y)
        ⟨fun g => mul_nonneg (div_pos hm_pos hpy_pos).le (hy_nn g),
          by rw [expenditure_smul_right, div_mul_cancel₀ m hpy_pos.ne']⟩
      rw [hhom hy_nn (div_pos hm_pos hpy_pos)] at hscale
      nlinarith [div_pos hm_pos hpy_pos]
    obtain ⟨y₀, hy₀_nn, hy₀_pos⟩ := hprod
    let y₁ : G → ℝ := (u y₀)⁻¹ • y₀
    have hy₁_nn : ∀ g, 0 ≤ y₁ g := fun g => mul_nonneg (inv_pos.2 hy₀_pos).le (hy₀_nn g)
    have hy₁_u1 : 1 ≤ u y₁ := by
      rw [hhom hy₀_nn (inv_pos.2 hy₀_pos), inv_mul_cancel₀ hy₀_pos.ne']
    have hpy₁_pos : 0 < expenditure π y₁ :=
      hc_rpos.trans_le <|
        EReal.coe_le_coe_iff.1 (hcoe.trans_le (unitCost_le_expenditure hy₁_nn hy₁_u1))
    have hub_pos : 0 < u b := (div_pos hm_pos hpy₁_pos).trans_le (hbound y₁ hy₁_nn hy₁_u1)
    refine (div_le_comm₀ hc_rpos hub_pos).2 (EReal.coe_le_coe_iff.1 ?_)
    rw [hcoe]
    refine le_sInf fun _ ⟨y, hy_nn, hy_u1, hEq⟩ => hEq ▸ EReal.coe_le_coe_iff.2 ?_
    have hpy_pos : 0 < expenditure π y :=
      hc_rpos.trans_le <|
        EReal.coe_le_coe_iff.1 (hcoe.trans_le (unitCost_le_expenditure hy_nn hy_u1))
    exact (div_le_comm₀ hub_pos hpy_pos).2 (hbound y hy_nn hy_u1)

/-- Splitting a filtered finite sum over a sum type `α ⊕ β`. -/
private theorem sum_filter_sum_type {α β : Type*} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] (f : α ⊕ β → ℝ) :
    ∑ x ∈ univ.filter p, f x =
      (∑ a ∈ univ.filter (fun a => p (Sum.inl a)), f (Sum.inl a)) +
        ∑ b ∈ univ.filter (fun b => p (Sum.inr b)), f (Sum.inr b) := by
  simp only [sum_filter, Fintype.sum_sum_type]

/-- **Converse of System `G` characterization** ([CodenottiVaradarajan2007], Section 6.6.1,
p. 154): any equilibrium `(x, z, q, π)` of `M` (including economies with dormant CRS producers) for
which each consumer's utility unit cost `c_i(π) = unitCost (M.utility i) π` is strictly positive
yields a feasible solution of System `G` with `π'_{inl g} = π g` and
`π'_{inr i} = (unitCost (M.utility i) π).toReal`. -/
theorem exists_isSystemGFeasible_of_isEquilibrium [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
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
  have hspec (i : I) := coe_toReal_unitCost (hutil_hom i) (hutil_pos i) (hc_pos i)
  let π' : G ⊕ I → ℝ := Sum.elim π fun i => (unitCost (M.utility i) π).toReal
  let x' : I → ℝ := fun i => expenditure π (M.endowment i) / (unitCost (M.utility i) π).toReal
  let z' : K ⊕ I → G → ℝ := Sum.elim z x
  let q' : K ⊕ I → ℝ := Sum.elim q x'
  have hx'_nn (i : I) : 0 ≤ x' i :=
    div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hspec i).2.le
  refine ⟨π', x', z', q', fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    heq.1, fun i => (hspec i).2, hx'_nn,
    Sum.rec (fun k => (heq.2.1 k).1) fun i => (Market.mem_demandSet.1 (heq.2.2.1 i)).1.1,
    Sum.rec (fun k => (heq.2.1 k).2.1) hx'_nn,
    fun i => by
      simp only [π', x', Sum.elim_inr, mul_div_cancel₀ _ (hspec i).2.ne']
      exact le_rfl,
    fun k => (heq.2.1 k).2.2.1,
    fun i => div_unitCost_le_utility_of_mem_demandSet (hutil_hom i) (hutil_pos i)
      (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i) (heq.2.2.1 i),
    fun k => (le_unitCost_iff_forall_mul_le (hprod_hom k) heq.1 (heq.1 _)).2
      (heq.2.1 k).2.2.2.1,
    fun i => (hspec i).1.le,
    fun g => by
      have hclr := heq.2.2.2.1 g
      rw [excessDemand, sub_nonpos, add_comm] at hclr
      exact hclr,
    fun _ => le_rfl⟩

/-- Spending all wealth `m ≥ 0` on consumer `i`'s dedicated good `Sum.inr i` at positive price
`π' (Sum.inr i) > 0` is budget-feasible. -/
private theorem isBudgetFeasible_smul_single [DecidableEq I] [DecidableEq G]
    {π' : G ⊕ I → ℝ} {i : I} {m : ℝ} (hπI : 0 < π' (Sum.inr i)) (hm : 0 ≤ m) :
    IsBudgetFeasible π' m ((m / π' (Sum.inr i)) • Pi.single (Sum.inr i) 1) := by
  refine ⟨fun g => ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs
    · positivity
    · simp
  · rw [expenditure_smul_right]
    simp only [expenditure_eq_sum, Pi.single_apply, mul_ite, mul_one, mul_zero,
      sum_ite_eq', Finset.mem_univ, ite_true, div_mul_cancel₀ _ hπI.ne', le_rfl]

/-- **Consumer-utility elimination `M → M'` (forward direction)** ([CodenottiVaradarajan2007],
Section 6.6, pp. 153–154): any equilibrium `(x, z, q, π)` of `M` with positive consumer-utility
unit costs lifts to an equilibrium of `M.elimConsumerUtilities`. -/
theorem isEquilibrium_elimConsumerUtilities_of_isEquilibrium [DecidableEq I] [DecidableEq G]
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    (hutil_pos : ∀ i : I, ∃ b : G → ℝ, (∀ g, 0 ≤ b g) ∧ 0 < M.utility i b)
    {x : I → G → ℝ} {z : K → G → ℝ} {q : K → ℝ} {π : G → ℝ}
    (heq : M.IsEquilibrium x z q π)
    (hc_pos : ∀ i : I, 0 < unitCost (M.utility i) π) :
    let π' : G ⊕ I → ℝ := Sum.elim π fun i => (unitCost (M.utility i) π).toReal
    let x' : I → G ⊕ I → ℝ := fun i =>
      (expenditure π (M.endowment i) / (unitCost (M.utility i) π).toReal) •
        Pi.single (Sum.inr i) 1
    let z' : K ⊕ I → G ⊕ I → ℝ :=
      Sum.elim (fun k => Sum.elim (z k) 0) (fun i => Sum.elim (x i) 0)
    let q' : K ⊕ I → ℝ :=
      Sum.elim q (fun i => expenditure π (M.endowment i) / (unitCost (M.utility i) π).toReal)
    M.elimConsumerUtilities.IsEquilibrium x' z' q' π' := by
  intro π' x' z' q'
  have hspec (i : I) := coe_toReal_unitCost (hutil_hom i) (hutil_pos i) (hc_pos i)
  have hπ'_nn : ∀ g : G ⊕ I, 0 ≤ π' g := Sum.rec heq.1 fun i => (hspec i).2.le
  have hexp_elim (b : G → ℝ) : expenditure π' (Sum.elim b 0) = expenditure π b := by
    simp [expenditure_eq_sum, Fintype.sum_sum_type, π']
  have hexp_ge_inl (v : G ⊕ I → ℝ) (hv : ∀ j, 0 ≤ v j) :
      expenditure π (v ∘ Sum.inl) ≤ expenditure π' v := by
    rw [expenditure_eq_sum, expenditure_eq_sum, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right
      (sum_nonneg fun i _ => mul_nonneg (hspec i).2.le (hv (Sum.inr i)))
  have hqI_le_u (i : I) : q' (Sum.inr i) ≤ M.utility i (x i) :=
    div_unitCost_le_utility_of_mem_demandSet (hutil_hom i) (hutil_pos i)
      (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hc_pos i) (heq.2.2.1 i)
  have hexp_x_eq (i : I) : expenditure π (x i) = expenditure π (M.endowment i) := by
    have hdem := Market.mem_demandSet.1 (heq.2.2.1 i)
    have hle1 := (le_unitCost_iff_forall_mul_le (hutil_hom i) heq.1
      (hspec i).2.le).1 (hspec i).1.le (x i) hdem.1.1
    exact le_antisymm hdem.1.2 (((div_le_iff₀' (hspec i).2).1 (hqI_le_u i)).trans hle1)
  have hex_inl (g : G) : M.elimConsumerUtilities.excessDemand x' z' q' (Sum.inl g) =
      M.excessDemand x z q g := by
    rw [excessDemand, excessDemand, totalEndowment, totalEndowment, totalOutput, totalOutput,
      sum_filter_sum_type]
    simp only [elimConsumerUtilities, x', z', q', Fintype.sum_sum_type, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq,
      ite_false, mul_zero, sum_const_zero, zero_add, filter_false, sum_empty, add_zero]
    ring
  have hex_inr (i : I) : M.elimConsumerUtilities.excessDemand x' z' q' (Sum.inr i) = 0 := by
    rw [excessDemand, totalEndowment, totalOutput, sum_filter_sum_type]
    simp only [elimConsumerUtilities, x', z', q', Fintype.sum_sum_type, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inr.injEq,
      Pi.zero_apply, mul_ite, mul_one, mul_zero, sum_const_zero, filter_false, sum_empty,
      zero_add, add_zero, Finset.filter_eq', Finset.mem_univ, ite_true, sum_singleton,
      eq_comm (a := i), sum_ite_eq', sub_self]
  refine ⟨hπ'_nn, ?_, fun i => ?_,
    Sum.rec (fun g => hex_inl g ▸ heq.2.2.2.1 g) fun i => (hex_inr i).le,
    Sum.rec (fun g => hex_inl g ▸ heq.2.2.2.2 g) fun i => by rw [hex_inr i, mul_zero]⟩
  · rintro (k | i)
    · refine ⟨Sum.rec (heq.2.1 k).1 fun _ => le_rfl, (heq.2.1 k).2.1, (heq.2.1 k).2.2.1,
        fun v hv => ((heq.2.1 k).2.2.2.1 _ fun g => hv (Sum.inl g)).trans (hexp_ge_inl v hv), ?_⟩
      simp only [z', q', π', elimConsumerUtilities, Sum.elim_inl]
      rw [hexp_elim, (heq.2.1 k).2.2.2.2]
    · have hdem := Market.mem_demandSet.1 (heq.2.2.1 i)
      refine ⟨Sum.rec hdem.1.1 fun _ => le_rfl,
        div_nonneg (expenditure_nonneg heq.1 (M.endowment_nonneg i)) (hspec i).2.le, hqI_le_u i,
        fun v hv => ((le_unitCost_iff_forall_mul_le (hutil_hom i) heq.1
          (hspec i).2.le).1 (hspec i).1.le _ fun g => hv (Sum.inl g)).trans (hexp_ge_inl v hv), ?_⟩
      simp only [z', q', π', elimConsumerUtilities, Sum.elim_inr]
      rw [hexp_elim, mul_div_cancel₀ _ (hspec i).2.ne', hexp_x_eq i]
  · have hinc : expenditure π' (M.elimConsumerUtilities.endowment i) =
        expenditure π (M.endowment i) := by
      simp [expenditure_eq_sum, Fintype.sum_sum_type, elimConsumerUtilities, π']
    rw [Market.mem_demandSet, hinc]
    refine ⟨isBudgetFeasible_smul_single (hspec i).2
        (expenditure_nonneg heq.1 (M.endowment_nonneg i)), fun b hb => ?_⟩
    have h1 : π' (Sum.inr i) * b (Sum.inr i) ≤ expenditure π' b :=
      (expenditure_eq_sum π' b).symm ▸
        single_le_sum (fun g _ => mul_nonneg (hπ'_nn g) (hb.1 g)) (mem_univ (Sum.inr i))
    simpa only [elimConsumerUtilities, x', Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] using (le_div_iff₀' (hspec i).2).2 (h1.trans hb.2)

/-- **Consumer-utility elimination `M → M'` (converse direction)** ([CodenottiVaradarajan2007],
Section 6.6, pp. 153–154): any equilibrium `(x', z', q', π')` of `M.elimConsumerUtilities` with
positive consumer-good prices `∀ i, 0 < π' (Sum.inr i)` projects to an equilibrium of `M`. -/
theorem isEquilibrium_of_elimConsumerUtilities [DecidableEq I] [DecidableEq G]
    (hprod_hom : ∀ k : K, IsHomogeneousDegOne (M.prodFn k))
    (hutil_hom : ∀ i : I, IsHomogeneousDegOne (M.utility i))
    {x' : I → G ⊕ I → ℝ} {z' : K ⊕ I → G ⊕ I → ℝ} {q' : K ⊕ I → ℝ} {π' : G ⊕ I → ℝ}
    (heq' : M.elimConsumerUtilities.IsEquilibrium x' z' q' π')
    (hπI : ∀ i : I, 0 < π' (Sum.inr i)) :
    M.IsEquilibrium (fun i g => z' (Sum.inr i) (Sum.inl g))
      (fun k g => z' (Sum.inl k) (Sum.inl g)) (fun k => q' (Sum.inl k)) (π' ∘ Sum.inl) := by
  have hSys : M.IsSystemGFeasible π' (fun i => x' i (Sum.inr i))
      (fun k g => z' k (Sum.inl g)) q' := by
    have huc (k' : K ⊕ I) (b : G → ℝ) (hb : ∀ g, 0 ≤ b g) :
        π' (M.elimConsumerUtilities.outputGood k') *
          M.elimConsumerUtilities.prodFn k' (Sum.elim b 0) ≤ expenditure (π' ∘ Sum.inl) b := by
      simpa [expenditure_eq_sum, Fintype.sum_sum_type] using
        (heq'.2.1 k').2.2.2.1 (Sum.elim b 0) (Sum.rec hb fun _ => le_rfl)
    refine ⟨fun g => heq'.1 (Sum.inl g), hπI,
      fun i => (Market.mem_demandSet.1 (heq'.2.2.1 i)).1.1 (Sum.inr i),
      fun k g => (heq'.2.1 k).1 (Sum.inl g),
      fun k => (heq'.2.1 k).2.1,
      fun i => ?_,
      fun k => (heq'.2.1 (Sum.inl k)).2.2.1,
      fun i => (heq'.2.1 (Sum.inr i)).2.2.1,
      fun k => (le_unitCost_iff_forall_mul_le (hprod_hom k)
        (π := π' ∘ Sum.inl) (fun g => heq'.1 (Sum.inl g)) (heq'.1 (Sum.inl _))).2
        (huc (Sum.inl k)),
      fun i => (le_unitCost_iff_forall_mul_le (hutil_hom i)
        (π := π' ∘ Sum.inl) (fun g => heq'.1 (Sum.inl g)) (hπI i).le).2
        (huc (Sum.inr i)),
      fun g => ?_, fun i => ?_⟩
    · have hdem := Market.mem_demandSet.1 (heq'.2.2.1 i)
      have hinc : expenditure π' (M.elimConsumerUtilities.endowment i) =
          expenditure (π' ∘ Sum.inl) (M.endowment i) := by
        simp [expenditure_eq_sum, Fintype.sum_sum_type, elimConsumerUtilities]
      rw [hinc] at hdem
      have hopt := hdem.2 _ (isBudgetFeasible_smul_single (hπI i)
        (expenditure_nonneg (fun g => heq'.1 (Sum.inl g)) (M.endowment_nonneg i)))
      simp only [elimConsumerUtilities, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at hopt
      exact (div_le_iff₀' (hπI i)).1 hopt
    · have hclr := heq'.2.2.2.1 (Sum.inl g)
      rw [excessDemand, sub_nonpos, totalEndowment, totalOutput, Fintype.sum_sum_type,
        sum_filter_sum_type] at hclr
      simp only [elimConsumerUtilities, Sum.inl.injEq, reduceCtorEq, filter_false, sum_empty,
        add_zero] at hclr
      rw [totalEndowment, totalOutput]
      have hx_nn : 0 ≤ ∑ i : I, x' i (Sum.inl g) :=
        sum_nonneg fun i _ => (Market.mem_demandSet.1 (heq'.2.2.1 i)).1.1 (Sum.inl g)
      linarith
    · have hclr := heq'.2.2.2.1 (Sum.inr i)
      rw [excessDemand, sub_nonpos, totalEndowment, totalOutput, sum_filter_sum_type] at hclr
      simp only [elimConsumerUtilities, reduceCtorEq, filter_false, sum_empty, zero_add,
        Sum.inr.injEq, sum_const_zero, Finset.filter_eq', Finset.mem_univ, ite_true,
        sum_singleton] at hclr
      have hx_le := single_le_sum
        (fun j _ => (Market.mem_demandSet.1 (heq'.2.2.1 j)).1.1 (Sum.inr i)) (mem_univ i)
      have hz_nn : 0 ≤ ∑ k : K ⊕ I, z' k (Sum.inr i) :=
        sum_nonneg fun k _ => (heq'.2.1 k).1 (Sum.inr i)
      linarith
  exact M.isEquilibrium_of_isSystemGFeasible hprod_hom hutil_hom hSys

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
  (∀ k : K, (Real.exp (ψ (Sum.inl (M.outputGood k))) : EReal) ≤
    unitCost (M.prodFn k) (fun g => Real.exp (ψ (Sum.inl g)))) ∧
  (∀ i : I, (Real.exp (ψ (Sum.inr i)) : EReal) ≤
    unitCost (M.utility i) (fun g => Real.exp (ψ (Sum.inl g)))) ∧
  (∀ g : G, (∑ k : K, z (Sum.inl k) g) + (∑ i : I, z (Sum.inr i) g) ≤
    M.totalEndowment g + M.totalOutput (fun k => q (Sum.inl k)) g) ∧
  (∀ i : I, x i ≤ q (Sum.inr i))

/-- Exact equivalence between `IsLogPriceFeasible ψ x z q` and `IsSystemGFeasible (exp ∘ ψ) x z q`
([CodenottiVaradarajan2007], Section 6.6.2, p. 155). -/
theorem isLogPriceFeasible_iff_isSystemGFeasible_exp [DecidableEq G]
    (ψ : G ⊕ I → ℝ) (x : I → ℝ) (z : K ⊕ I → G → ℝ) (q : K ⊕ I → ℝ) :
    M.IsLogPriceFeasible ψ x z q ↔ M.IsSystemGFeasible (fun j => Real.exp (ψ j)) x z q := by
  have h610_iff (i : I) :
      (∑ g : G, M.endowment i g * Real.exp (ψ (Sum.inl g) - ψ (Sum.inr i)) ≤ x i) ↔
      expenditure (fun g => Real.exp (ψ (Sum.inl g))) (M.endowment i) ≤
        Real.exp (ψ (Sum.inr i)) * x i := by
    rw [show ∑ g : G, M.endowment i g * Real.exp (ψ (Sum.inl g) - ψ (Sum.inr i)) =
        expenditure (fun g => Real.exp (ψ (Sum.inl g))) (M.endowment i) /
          Real.exp (ψ (Sum.inr i)) by sum_ring [expenditure_eq_sum, Real.exp_sub],
      div_le_iff₀' (Real.exp_pos _)]
  constructor
  · rintro ⟨hx, hz, hq, h610, h611K, h611I, h612K, h612I, h613, h614⟩
    exact ⟨fun _ => (Real.exp_pos _).le, fun _ => Real.exp_pos _, hx, hz, hq,
      fun i => (h610_iff i).1 (h610 i), h611K, h611I, h612K, h612I, h613, h614⟩
  · rintro ⟨_, _, hx, hz, hq, h610, h611K, h611I, h612K, h612I, h613, h614⟩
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
      (Real.exp (ψ (Sum.inl (M.outputGood k))) : EReal) ≤
        unitCost (M.prodFn k) (fun g => Real.exp (ψ (Sum.inl g)))})
    (hutil_uc : ∀ i : I, Convex ℝ {ψ : G ⊕ I → ℝ |
      (Real.exp (ψ (Sum.inr i)) : EReal) ≤
        unitCost (M.utility i) (fun g => Real.exp (ψ (Sum.inl g)))}) :
    Convex ℝ {v : (G ⊕ I → ℝ) × (I → ℝ) × (K ⊕ I → G → ℝ) × (K ⊕ I → ℝ) |
      let (ψ, x, z, q) := v; M.IsLogPriceFeasible ψ x z q} := by
  rintro ⟨ψ₁, x₁, z₁, q₁⟩ ⟨hx₁, hz₁, hq₁, h610₁, h611K₁, h611I₁, h612K₁, h612I₁, h613₁, h614₁⟩
    ⟨ψ₂, x₂, z₂, q₂⟩ ⟨hx₂, hz₂, hq₂, h610₂, h611K₂, h611I₂, h612K₂, h612I₂, h613₂, h614₂⟩
    a b ha hb hab
  have h611 {f : (G → ℝ) → ℝ} (hf : ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} f)
      (k' : K ⊕ I) (h1 : q₁ k' ≤ f (z₁ k')) (h2 : q₂ k' ≤ f (z₂ k')) :
      a * q₁ k' + b * q₂ k' ≤ f (a • z₁ k' + b • z₂ k') := by
    have hc := hf.2 (hz₁ k') (hz₂ k') ha hb hab
    simp only [smul_eq_mul] at hc
    nlinarith
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx₁ i)) (mul_nonneg hb (hx₂ i)),
    fun k g => add_nonneg (mul_nonneg ha (hz₁ k g)) (mul_nonneg hb (hz₂ k g)),
    fun k => add_nonneg (mul_nonneg ha (hq₁ k)) (mul_nonneg hb (hq₂ k)),
    fun i => ?_,
    fun k => h611 (hprod_conc k) (Sum.inl k) (h611K₁ k) (h611K₂ k),
    fun i => h611 (hutil_conc i) (Sum.inr i) (h611I₁ i) (h611I₂ i),
    fun k => hprod_uc k (h612K₁ k) (h612K₂ k) ha hb hab,
    fun i => hutil_uc i (h612I₁ i) (h612I₂ i) ha hb hab,
    fun g => ?_, fun i => ?_⟩
  · have hsum := sum_le_sum fun g (_ : g ∈ Finset.univ) =>
      mul_exp_affine_convex_le (c := 1) (M.endowment_nonneg i g) ha hb hab ψ₁ ψ₂
        (Sum.inl g) (Sum.inr i)
    simp only [one_mul, sum_add_distrib, ← mul_sum, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hsum ⊢
    nlinarith [h610₁ i, h610₂ i]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      totalOutput, sum_add_distrib, ← mul_sum]
    have h1 := h613₁ g
    have h2 := h613₂ g
    rw [totalOutput] at h1 h2
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
      show a * M.totalEndowment g + b * M.totalEndowment g = M.totalEndowment g by
        rw [← add_mul, hab, one_mul]]
  · simp only [Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [h614₁ i, h614₂ i]

end SystemG

end CRSProductionEconomy

end Cslib.GameTheory.Market
