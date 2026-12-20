/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex feasibility programs for linear and CES exchange economies, and non-convexity for `ρ < -1`

Building on `CslibFrontier.GameTheory.Market.Basic` and
`CslibFrontier.GameTheory.Market.GrossSubstitutes`, this module formalizes Sections 6.4 and 6.5.1
of [CodenottiVaradarajan2007] (pp. 149–151):

1. **Convex feasibility program for linear exchange economies (§6.4.1, p. 149; Nenakov–Primak 1983,
   Jain 2004):** for a `LinearExchangeMarket I G` with marginal utilities `a_{ij} ≥ 0` and
   endowments `w_{ij} ≥ 0`, the logarithmic-price feasibility constraints
   `∑_k a_{ik} x_{ik} ≥ a_{ij} ∑_k w_{ik} exp(ψ_k - ψ_j)`, `∑_i x_{ij} = ∑_i w_{ij}`, `x ≥ 0`
   (`LinearExchangeMarket.IsConvexProgramFeasible`) define a convex set in `(ψ, x)`
   (`LinearExchangeMarket.convex_setOf_isConvexProgramFeasible`) whose feasible pairs correspond
   bijectively to positive-price competitive equilibria `(x, exp ∘ ψ)` whenever every trader desires
   at least one good (`LinearExchangeMarket.isConvexProgramFeasible_iff_isCompetitiveEquilibrium`).
2. **CES utility properties, strict demand uniqueness `(6.7)`, and Proposition 6.11 (§6.4.2,
   pp. 149–150):**
   * positive degree-`1` homogeneity (`cesUtility_smul`), monotonicity (`cesUtility_mono`), and
     concavity (`concaveOn_cesUtility`) of `cesUtility α ρ` on `ℝ_+^G` for `ρ ≤ 1, ρ ≠ 0`;
   * strict uniqueness of closed-form CES Marshallian demand `(6.7)` (`demandSet_cesUtility_eq`)
     for all `ρ < 1, ρ ≠ 0`;
   * `CESExchangeMarket` and its exact positive-price competitive-equilibrium characterization via
     `IsWalrasianEquilibrium`
     (`CESExchangeMarket.isCompetitiveEquilibrium_iff_isWalrasianEquilibrium`);
   * **Proposition 6.11** (`convexOn_cesTransformedDemand`, Equations `(6.8)`–`(6.9)`, p. 150): for
     `-1 ≤ ρ_i < 0` and transformed prices `σ_j = √(π_j)` (`ρ = -1`), the transformed demand
     `f_{ij}(σ) = σ_j x_{ij}(σ^2)` is convex on `ℝ_{++}^G`, so the transformed equilibrium price set
     `{σ ∈ ℝ_{++}^G | ∀ g, ∑_i f_{ig}(σ) ≤ σ_g ∑_i w_{ig}}` is convex and preconnected
     (`CESExchangeMarket.convex_setOf_transformedEquilibrium`).
3. **Multiple disconnected equilibria for `ρ < -1` (§6.5.1, p. 151; Gjerstad 1996):**
   in the 2-trader, 2-good CES exchange economy `gjerstadMarket` with endowments `(1, 0), (0, 1)`
   and utilities `((ax)^ρ + y^ρ)^{1/ρ}`, `((x/a)^ρ + y^ρ)^{1/ρ}`, `(1/2, 1/2)` is always a
   Walrasian equilibrium price, and for every `ρ < -1` and every `a > 0` with
   `a^{-ρ/(1-ρ)} < (-ρ - 1)/(1 - ρ)` there exists a unique `p ∈ (0, 1/2)` such that `(p, 1 - p)`
   and `(1 - p, p)` are Walrasian equilibria while `(q, 1 - q)` is not an equilibrium for any
   `q ∈ (0, 1/2) \ {p}` (`gjerstadMarket_exists_disconnected_equilibria`).

## Main definitions

* `Cslib.GameTheory.Market.LinearExchangeMarket.IsConvexProgramFeasible`: the Nenakov–Primak–Jain
  convex feasibility constraints for linear Arrow–Debreu exchange markets
  ([CodenottiVaradarajan2007], Section 6.4.1, p. 149).
* `Cslib.GameTheory.Market.CESExchangeMarket`: Arrow–Debreu exchange economy with CES utilities,
  together with `toExchangeMarket`, `excessDemandFn`, and `transformedEquilibriumSet`.
* `Cslib.GameTheory.Market.cesTransformedDemand`: transformed CES demand
  `f_{ij}(σ) = σ_j x_{ij}(σ^2)` ([CodenottiVaradarajan2007], Section 6.4.2, pp. 149–150).
* `Cslib.GameTheory.Market.gjerstadMarket`: the 2-trader, 2-good CES exchange economy of
  [CodenottiVaradarajan2007], Section 6.5.1, p. 151.

## Main results

* `LinearExchangeMarket.isConvexProgramFeasible_iff_isCompetitiveEquilibrium`,
  `LinearExchangeMarket.exists_isConvexProgramFeasible_of_isCompetitiveEquilibrium`, and
  `LinearExchangeMarket.convex_setOf_isConvexProgramFeasible`: exact equilibrium equivalence and
  convexity of the linear-exchange feasibility program ([CodenottiVaradarajan2007], Section 6.4.1,
  p. 149).
* `Cslib.GameTheory.Market.cesUtility_smul`, `Cslib.GameTheory.Market.cesUtility_mono`,
  `Cslib.GameTheory.Market.concaveOn_cesUtility`: positive homogeneity, monotonicity, and concavity
  of CES utility functions.
* `Cslib.GameTheory.Market.demandSet_cesUtility_eq`: strict uniqueness of closed-form CES demand
  `(6.7)` ([CodenottiVaradarajan2007], Section 6.4.2, p. 149).
* `Cslib.GameTheory.Market.convexOn_cesTransformedDemand`: **Proposition 6.11**
  ([CodenottiVaradarajan2007], Section 6.4.2, p. 150).
* `Cslib.GameTheory.Market.CESExchangeMarket.isWalrasianEquilibrium_sq_iff`,
  `Cslib.GameTheory.Market.CESExchangeMarket.convex_setOf_transformedEquilibrium`: convex
  feasibility characterization of positive CES equilibria for `-1 ≤ ρ_i < 0`.
* `Cslib.GameTheory.Market.gjerstadMarket_isWalrasianEquilibrium_half`,
  `Cslib.GameTheory.Market.gjerstadMarket_exists_disconnected_equilibria`: multiple disconnected
  equilibria for every `ρ < -1` ([CodenottiVaradarajan2007], Section 6.5.1, p. 151).

## References

* [CodenottiVaradarajan2007], Sections 6.4.1, 6.4.2, 6.5.1, and 6.7, pp. 149–151, 156
-/

public section

namespace Cslib.GameTheory.Market

open Finset Set
open scoped BigOperators

/-! ### §6.4.1 Convex feasibility program for linear exchange economies -/

namespace LinearExchangeMarket

section ConvexProgram

variable {I G : Type*} [Fintype I] [Fintype G] (E : LinearExchangeMarket I G)

/-- Feasibility constraints of the Nenakov–Primak–Jain convex program for a linear exchange economy
([CodenottiVaradarajan2007], Section 6.4.1, p. 149): logarithmic prices `ψ : G → ℝ` (representing
`π_g = exp (ψ g)`) and nonnegative allocations `x : I → G → ℝ` clearing every good's aggregate
supply and satisfying `∑_k a_{ik} x_{ik} ≥ a_{ij} ∑_k w_{ik} exp (ψ_k - ψ_j)` for all `i, j`. -/
@[expose] def IsConvexProgramFeasible (ψ : G → ℝ) (x : I → G → ℝ) : Prop :=
  (∀ i g, 0 ≤ x i g) ∧
  (∀ g, ∑ i : I, x i g = E.toExchangeMarket.totalSupply g) ∧
  ∀ i g, E.utility i g * (∑ k : G, E.endowment i k * Real.exp (ψ k - ψ g)) ≤
    ∑ k : G, E.utility i k * x i k

/-- **Equivalence of the linear-exchange convex program with positive-price competitive equilibria**
([CodenottiVaradarajan2007], Section 6.4.1, p. 149): when every trader desires at least one good,
`(ψ, x)` satisfies `E.IsConvexProgramFeasible ψ x` if and only if `(x, fun g => Real.exp (ψ g))` is
a competitive equilibrium of `E`. -/
theorem isConvexProgramFeasible_iff_isCompetitiveEquilibrium
    (hns : ∀ i : I, ∃ g : G, 0 < E.utility i g) (ψ : G → ℝ) (x : I → G → ℝ) :
    E.IsConvexProgramFeasible ψ x ↔
      E.IsCompetitiveEquilibrium x (fun g => Real.exp (ψ g)) := by
  set p : G → ℝ := fun g => Real.exp (ψ g)
  have hp : ∀ g : G, 0 < p g := fun g => Real.exp_pos (ψ g)
  have hrhs_eq (i : I) (g : G) :
      E.utility i g * (∑ k : G, E.endowment i k * Real.exp (ψ k - ψ g)) =
        (E.utility i g / p g) * E.toExchangeMarket.income p i := by
    sum_ring [ExchangeMarket.income_eq, toExchangeMarket_endowment, expenditure_eq_sum,
      Real.exp_sub, p]
  rw [E.isCompetitiveEquilibrium_iff_bangPerBuck hp hns]
  constructor
  · rintro ⟨hx_nn, hclear, hineq⟩
    have hmax (i : I) : ∃ g₀ : G, 0 < E.utility i g₀ / p g₀ ∧
        ∀ g : G, E.utility i g / p g ≤ E.utility i g₀ / p g₀ := by
      obtain ⟨g₁, hg₁⟩ := hns i
      obtain ⟨g₀, -, hg₀⟩ := exists_max_image univ (fun g => E.utility i g / p g) ⟨g₁, mem_univ g₁⟩
      exact ⟨g₀, (div_pos hg₁ (hp g₁)).trans_le (hg₀ g₁ (mem_univ g₁)), fun g => hg₀ g (mem_univ g)⟩
    choose g₀ hr_pos hr_ge using hmax
    let r (i : I) : ℝ := E.utility i (g₀ i) / p (g₀ i)
    have hterm_le (i : I) (k : G) : E.utility i k * x i k ≤ r i * (p k * x i k) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right ((div_le_iff₀ (hp k)).1 (hr_ge i k)) (hx_nn i k)
    have hutil_le_exp (i : I) : ∑ k : G, E.utility i k * x i k ≤ r i * expenditure p (x i) :=
      (sum_le_sum fun k _ => hterm_le i k).trans_eq (by rw [expenditure_eq_sum, mul_sum])
    have hinc_le_util (i : I) : r i * E.toExchangeMarket.income p i ≤ ∑ k, E.utility i k * x i k :=
      hrhs_eq i (g₀ i) ▸ hineq i (g₀ i)
    have hexp_eq (i : I) : expenditure p (x i) = E.toExchangeMarket.income p i :=
      ((sum_eq_sum_iff_of_le fun k _ =>
        le_of_mul_le_mul_left ((hinc_le_util k).trans (hutil_le_exp k)) (hr_pos k)).1
        ((E.toExchangeMarket.sum_income p).trans <|
          (congrArg (expenditure p) (funext hclear).symm).trans (expenditure_sum p univ x))
        i (mem_univ i)).symm
    refine ⟨hx_nn, hclear, hexp_eq, fun i g hxg g' => ?_⟩
    have hg_eq : E.utility i g * x i g = r i * p g * x i g := by
      simpa only [mul_assoc] using (sum_eq_sum_iff_of_le fun k _ => hterm_le i k).1
        ((le_antisymm (hutil_le_exp i) (hexp_eq i ▸ hinc_le_util i)).trans
          (by rw [expenditure_eq_sum, mul_sum])) g (mem_univ g)
    exact (hr_ge i g').trans_eq ((div_eq_iff (hp g).ne').2 (mul_right_cancel₀ hxg.ne' hg_eq)).symm
  · rintro ⟨hx_nn, hclear, hexp, hmax⟩
    refine ⟨hx_nn, hclear, fun i g => ?_⟩
    rw [hrhs_eq i g, ← hexp i, expenditure_eq_sum, mul_sum]
    exact sum_le_sum fun k _ => (hx_nn i k).eq_or_lt.elim (fun h => by simp [← h]) fun hxk => by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (hp k)).1 (hmax i k hxk g)) hxk.le

/-- When every trader desires some good and every good is desired by some trader, every competitive
equilibrium `(x, p)` of `E` has strictly positive prices and corresponds via `ψ g = Real.log (p g)`
to a feasible solution of the linear-exchange convex program ([CodenottiVaradarajan2007],
Section 6.4.1, p. 149). -/
theorem exists_isConvexProgramFeasible_of_isCompetitiveEquilibrium
    (hns : ∀ i : I, ∃ g : G, 0 < E.utility i g)
    (hgood : ∀ g : G, ∃ i : I, 0 < E.utility i g)
    {x : I → G → ℝ} {p : G → ℝ} (heq : E.IsCompetitiveEquilibrium x p) :
    ∃ ψ : G → ℝ, (∀ g, Real.exp (ψ g) = p g) ∧ E.IsConvexProgramFeasible ψ x := by
  have hp_pos (g : G) : 0 < p g :=
    let ⟨i, hi⟩ := hgood g
    price_pos_of_mem_demandSet_linearUtility heq.1
      (E.toExchangeMarket_utility i ▸ E.toExchangeMarket.mem_demandSet.1 (heq.2.1 i)) hi
  exact ⟨fun g => Real.log (p g), fun g => Real.exp_log (hp_pos g),
    (E.isConvexProgramFeasible_iff_isCompetitiveEquilibrium hns ..).2 <|
      (funext fun g => Real.exp_log (hp_pos g)).symm ▸ heq⟩

/-- **Convexity of the linear-exchange feasibility set** ([CodenottiVaradarajan2007], Section 6.4.1,
p. 149): the set of pairs `(ψ, x)` satisfying `E.IsConvexProgramFeasible ψ x` is convex. -/
theorem convex_setOf_isConvexProgramFeasible :
    Convex ℝ {q : (G → ℝ) × (I → G → ℝ) | E.IsConvexProgramFeasible q.1 q.2} := by
  rintro ⟨ψ₁, x₁⟩ ⟨hx₁_nn, hx₁_clr, hx₁_ineq⟩ ⟨ψ₂, x₂⟩ ⟨hx₂_nn, hx₂_clr, hx₂_ineq⟩ a b ha hb hab
  refine ⟨fun i g => add_nonneg (mul_nonneg ha (hx₁_nn i g)) (mul_nonneg hb (hx₂_nn i g)),
    fun g => by
      simp only [Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sum_add_distrib, ← mul_sum, hx₁_clr g, hx₂_clr g, ← add_mul, hab, one_mul],
    fun i g => ?_⟩
  simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hstep : E.utility i g * ∑ k : G, E.endowment i k *
        Real.exp ((a * ψ₁ k + b * ψ₂ k) - (a * ψ₁ g + b * ψ₂ g)) ≤
      E.utility i g * ∑ k : G, E.endowment i k *
        (a * Real.exp (ψ₁ k - ψ₁ g) + b * Real.exp (ψ₂ k - ψ₂ g)) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
      rw [show (a * ψ₁ k + b * ψ₂ k) - (a * ψ₁ g + b * ψ₂ g) =
        a • (ψ₁ k - ψ₁ g) + b • (ψ₂ k - ψ₂ g) by simp only [smul_eq_mul]; ring]
      simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
      (E.endowment_nonneg i k)) (E.utility_nonneg i g)
  have h1 : E.utility i g * ∑ k : G, E.endowment i k *
        (a * Real.exp (ψ₁ k - ψ₁ g) + b * Real.exp (ψ₂ k - ψ₂ g)) =
      a * (E.utility i g * ∑ k : G, E.endowment i k * Real.exp (ψ₁ k - ψ₁ g)) +
        b * (E.utility i g * ∑ k : G, E.endowment i k * Real.exp (ψ₂ k - ψ₂ g)) := by sum_ring
  have h2 : ∑ k : G, E.utility i k * (a * x₁ i k + b * x₂ i k) =
      a * (∑ k : G, E.utility i k * x₁ i k) + b * (∑ k : G, E.utility i k * x₂ i k) := by sum_ring
  nlinarith [hx₁_ineq i g, hx₂_ineq i g]

end ConvexProgram

end LinearExchangeMarket

/-! ### §6.4.2 CES utility homogeneity, concavity, strict demand uniqueness, and Proposition 6.11 -/

section CESProperties

variable {G : Type*} [Fintype G]

/-- Positive homogeneity of degree `1` for `cesUtility α ρ` on nonnegative bundles
([CodenottiVaradarajan2007], Section 6.1.5, p. 139). -/
theorem cesUtility_smul {α b : G → ℝ} {ρ c : ℝ}
    (hα : ∀ g, 0 ≤ α g) (hρ : ρ ≠ 0) (hb : ∀ g, 0 ≤ b g) (hc : 0 < c) :
    cesUtility α ρ (c • b) = c * cesUtility α ρ b := by
  have hsum_eq : (∑ g : G, α g * ((c • b) g) ^ ρ) ^ (1 / ρ) =
      c * (∑ g : G, α g * (b g) ^ ρ) ^ (1 / ρ) := by
    rw [show ∑ g : G, α g * ((c • b) g) ^ ρ = c ^ ρ * ∑ g : G, α g * (b g) ^ ρ from
        (sum_congr rfl fun g _ => by
          simp only [Pi.smul_apply, smul_eq_mul, Real.mul_rpow hc.le (hb g)]
          ring).trans (mul_sum ..).symm,
      Real.mul_rpow (Real.rpow_nonneg hc.le ρ)
        (sum_nonneg fun g _ => mul_nonneg (hα g) (Real.rpow_nonneg (hb g) ρ)),
      ← Real.rpow_mul hc.le, mul_one_div_cancel hρ, Real.rpow_one]
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · by_cases h0 : ∃ g : G, b g ≤ 0
    · obtain ⟨g, hg⟩ := h0
      rw [cesUtility_of_neg_of_exists_nonpos α hneg ⟨g, mul_nonpos_of_nonneg_of_nonpos hc.le hg⟩,
        cesUtility_of_neg_of_exists_nonpos α hneg ⟨g, hg⟩, mul_zero]
    · push Not at h0
      rw [cesUtility_of_bundle_pos α ρ (b := c • b) fun g => mul_pos hc (h0 g),
        cesUtility_of_bundle_pos α ρ h0, hsum_eq]
  · rw [cesUtility_of_pos_exp hpos, cesUtility_of_pos_exp hpos, hsum_eq]

/-- Monotonicity of `cesUtility α ρ` on nonnegative bundles for `α ≥ 0` and `ρ ≠ 0`. -/
theorem cesUtility_mono {α b₁ b₂ : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 ≤ α g) (hρ : ρ ≠ 0) (hb₁ : ∀ g, 0 ≤ b₁ g) (hle : ∀ g, b₁ g ≤ b₂ g) :
    cesUtility α ρ b₁ ≤ cesUtility α ρ b₂ := by
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · by_cases h1 : ∃ g : G, b₁ g ≤ 0
    · exact (cesUtility_of_neg_of_exists_nonpos α hneg h1).symm ▸
        cesUtility_nonneg hα ρ fun g => (hb₁ g).trans (hle g)
    · push Not at h1
      have h2 : ∀ g, 0 < b₂ g := fun g => lt_of_lt_of_le (h1 g) (hle g)
      rw [cesUtility_of_bundle_pos α ρ h1, cesUtility_of_bundle_pos α ρ h2]
      rcases eq_or_lt_of_le (sum_nonneg fun g _ =>
          mul_nonneg (hα g) (Real.rpow_nonneg (h2 g).le ρ)) with hsum20 | hsum2_pos
      · have hα0 (g : G) : α g = 0 :=
          (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun k _ =>
            mul_nonneg (hα k) (Real.rpow_nonneg (h2 k).le ρ)).1 hsum20.symm g (mem_univ g))
          ).resolve_right (Real.rpow_pos_of_pos (h2 g) ρ).ne'
        simp [hα0]
      · exact Real.rpow_le_rpow_of_nonpos hsum2_pos
          (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (h1 g) (hle g) hneg.le) (hα g))
          (one_div_nonpos.2 hneg.le)
  · rw [cesUtility_of_pos_exp hpos, cesUtility_of_pos_exp hpos]
    exact Real.rpow_le_rpow
      (sum_nonneg fun g _ => mul_nonneg (hα g) (Real.rpow_nonneg (hb₁ g) ρ))
      (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hb₁ g) (hle g) hpos.le) (hα g))
      (one_div_nonneg.2 hpos.le)

/-- **Concavity of CES utilities** ([CodenottiVaradarajan2007], Section 6.1.5, p. 139 and
Section 6.4.2, p. 150): for strictly positive weights `α > 0` and any exponent `ρ ≤ 1` with
`ρ ≠ 0`, `cesUtility α ρ` is concave on `{b : G → ℝ | ∀ g, 0 ≤ b g}`. -/
theorem concaveOn_cesUtility {α : G → ℝ} {ρ : ℝ}
    (hα : ∀ g, 0 < α g) (hρ_le : ρ ≤ 1) (hρ_ne : ρ ≠ 0) :
    ConcaveOn ℝ {b : G → ℝ | ∀ g, 0 ≤ b g} (cesUtility α ρ) := by
  have hα_nn (g : G) : 0 ≤ α g := (hα g).le
  refine ⟨fun _ hx _ hy _ _ ha hb hab g => convex_Ici (0 : ℝ) (hx g) (hy g) ha hb hab,
    fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos
  · simp [show a = 1 by linarith]
  have hside {u v : G → ℝ} {c : ℝ} (hu : ∀ g, 0 ≤ u g) (hv : ∀ g, 0 ≤ v g) (hc : 0 < c) :
      c * cesUtility α ρ v ≤ cesUtility α ρ (u + c • v) :=
    (cesUtility_smul hα_nn hρ_ne hv hc).symm.trans_le <| cesUtility_mono hα_nn hρ_ne
      (fun g => mul_nonneg hc.le (hv g)) fun g => le_add_of_nonneg_left (hu g)
  rcases (cesUtility_nonneg hα_nn ρ hx).eq_or_lt with hX0 | hX_pos
  · simpa only [← hX0, mul_zero, zero_add] using
      hside (u := a • x) (fun g => mul_nonneg ha (hx g)) hy hb_pos
  rcases (cesUtility_nonneg hα_nn ρ hy).eq_or_lt with hY0 | hY_pos
  · simpa only [← hY0, mul_zero, add_zero, add_comm (b • y)] using
      hside (u := b • y) (fun g => mul_nonneg hb (hy g)) hx ha_pos
  set X := cesUtility α ρ x
  set Y := cesUtility α ρ y
  set W := a * X + b * Y
  set t := a * X / W
  set s := b * Y / W
  let w : G → ℝ := t • (X⁻¹ • x) + s • (Y⁻¹ • y)
  have hts : t + s = 1 := by rw [← add_div, div_self (by positivity : W ≠ 0)]
  have hpos_neg {z : G → ℝ} (hneg : ρ < 0) (huz : 0 < cesUtility α ρ z) (g : G) : 0 < z g :=
    by_contra fun h => lt_irrefl 0 (cesUtility_of_neg_of_exists_nonpos α hneg ⟨g, not_lt.1 h⟩ ▸ huz)
  have hnorm {z : G → ℝ} (hz : ∀ g, 0 ≤ z g) (huz : 0 < cesUtility α ρ z) :
      ∑ g : G, α g * ((cesUtility α ρ z)⁻¹ • z) g ^ ρ = 1 := by
    have hz' (g : G) : 0 ≤ ((cesUtility α ρ z)⁻¹ • z) g := mul_nonneg (inv_nonneg.2 huz.le) (hz g)
    rw [← Real.one_rpow ρ, ← inv_mul_cancel₀ huz.ne',
      ← cesUtility_smul hα_nn hρ_ne hz (inv_pos.2 huz),
      (lt_or_gt_of_ne hρ_ne).elim (fun h => cesUtility_of_bundle_pos (b := _ • z) α ρ fun g =>
          mul_pos (inv_pos.2 huz) (hpos_neg h huz g)) (fun h => cesUtility_of_pos_exp h _),
      ← Real.rpow_mul (sum_nonneg fun g _ => mul_nonneg (hα_nn g) (Real.rpow_nonneg (hz' g) ρ)),
      one_div_mul_cancel hρ_ne, Real.rpow_one]
  have hcomb : ∑ g : G, α g * (t * (X⁻¹ • x) g ^ ρ + s * (Y⁻¹ • y) g ^ ρ) = 1 := by
    rw [show ∑ g : G, α g * (t * (X⁻¹ • x) g ^ ρ + s * (Y⁻¹ • y) g ^ ρ) =
        t * (∑ g, α g * (X⁻¹ • x) g ^ ρ) + s * (∑ g, α g * (Y⁻¹ • y) g ^ ρ) by sum_ring,
      hnorm hx hX_pos, hnorm hy hY_pos, mul_one, mul_one, hts]
  rw [show a • x + b • y = W • w from funext fun g => by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t, s]
      field_simp [hX_pos.ne', hY_pos.ne', (by positivity : W ≠ 0)],
    cesUtility_smul (b := w) hα_nn hρ_ne (fun g => add_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (hx g))) (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (hy g)))) (by positivity)]
  refine le_mul_of_one_le_right (by positivity) ?_
  rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
  · have hx' (g : G) : 0 < (X⁻¹ • x) g := mul_pos (inv_pos.2 hX_pos) (hpos_neg hneg hX_pos g)
    have hy' (g : G) : 0 < (Y⁻¹ • y) g := mul_pos (inv_pos.2 hY_pos) (hpos_neg hneg hY_pos g)
    have hw (g : G) : 0 < w g :=
      add_pos (mul_pos (by positivity) (hx' g)) (mul_pos (by positivity) (hy' g))
    rw [cesUtility_of_bundle_pos α ρ hw]
    refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sum_pos (fun g _ => mul_pos (hα g)
        (Real.rpow_pos_of_pos (hw g) ρ)) (Finset.ne_empty_iff_nonempty.1 fun h => by
        simpa [h] using hnorm hx hX_pos)) ((sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_
        (hα_nn g)).trans_eq hcomb) (one_div_nonpos.2 hneg.le)
    have h1 := hx' g
    have h2 := hy' g
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (Real.geom_mean_le_arith_mean2_weighted
      (by positivity) (by positivity) h1.le h2.le hts) hneg.le).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1.le, ← Real.rpow_mul h2.le,
      mul_comm t, mul_comm s, Real.rpow_mul h1.le, Real.rpow_mul h2.le]
    exact Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (by positivity) (by positivity) hts
  · rw [cesUtility_of_pos_exp hpos]
    refine Real.one_le_rpow (hcomb.symm.trans_le
      (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (hα_nn g))) (one_div_nonneg.2 hpos.le)
    simpa only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (Real.concaveOn_rpow hpos.le hρ_le).2 (mul_nonneg (inv_nonneg.2 hX_pos.le) (hx g))
        (mul_nonneg (inv_nonneg.2 hY_pos.le) (hy g)) (by positivity) (by positivity) hts

/-- Unified strict tangent inequality for `z ↦ z ^ ρ` at `z = 1` when `ρ < 1`, `ρ ≠ 0`:
`(z ^ ρ - 1) / ρ < z - 1` for every `z ≠ 1` (`z ≥ 0`, with `z > 0` when `ρ < 0`), proved via
strict weighted AM–GM. -/
private theorem rpow_sub_one_div_lt {ρ z : ℝ} (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0)
    (hz : 0 ≤ z) (hz_pos : ρ < 0 → 0 < z) (hne : z ≠ 1) :
    (z ^ ρ - 1) / ρ < z - 1 := by
  rcases lt_or_gt_of_ne hρ0 with hneg | hpos
  · have h1ρ : 0 < 1 - ρ := by linarith
    have hz' : 0 < z := hz_pos hneg
    have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
      (div_pos one_pos h1ρ) (div_pos (neg_pos.2 hneg) h1ρ) (Real.rpow_nonneg hz ρ) hz
      (by rw [← add_div, ← sub_eq_add_neg, div_self h1ρ.ne'])).2 fun heq => hne (by real_log [heq])
    rw [show (z ^ ρ) ^ (1 / (1 - ρ)) * z ^ (-ρ / (1 - ρ)) = 1 by real_log] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt h1ρ
    field_simp [h1ρ.ne'] at hmul
    exact (div_lt_iff_of_neg hneg).2 (by linarith)
  · have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hpos (sub_pos.2 hρ1)
      hz zero_le_one (by ring)).2 hne
    rw [Real.one_rpow, mul_one, mul_one] at hlt
    exact (div_lt_iff₀ hpos).2 (by linarith)

/-- **Strict uniqueness of CES Marshallian demand (Equation `(6.7)`)** ([CodenottiVaradarajan2007],
Section 6.4.2, p. 149): for strictly positive weights `α > 0`, exponent `ρ < 1` with `ρ ≠ 0`,
strictly positive prices `p > 0`, and budget `m ≥ 0`, `cesDemand α ρ p m` is the **unique**
optimal bundle in `demandSet (cesUtility α ρ) p m`. -/
theorem demandSet_cesUtility_eq [Nonempty G] {α p : G → ℝ} {ρ m : ℝ}
    (hα : ∀ g, 0 < α g) (hρ_lt : ρ < 1) (hρ_ne : ρ ≠ 0) (hp : ∀ g, 0 < p g) (hm : 0 ≤ m) :
    demandSet (cesUtility α ρ) p m = {cesDemand α ρ p m} := by
  refine Set.Subset.antisymm (fun b hb => ?_)
    (Set.singleton_subset_iff.2 (cesDemand_mem_demandSet hα hρ_lt hρ_ne hp hm))
  rw [mem_demandSet] at hb
  rw [Set.mem_singleton_iff]
  set xStar := cesDemand α ρ p m
  rcases hm.eq_or_lt with rfl | hm_pos
  · exact (hb.1.eq_zero_of_zero hp).trans <| funext fun g => by simp [xStar, cesDemand_apply]
  set D : ℝ := ∑ k : G, (α k) ^ (1 / (1 - ρ)) * (p k) ^ (-ρ / (1 - ρ))
  have hD_pos : 0 < D :=
    sum_pos (fun k _ => mul_pos (Real.rpow_pos_of_pos (hα k) _) (Real.rpow_pos_of_pos (hp k) _))
      univ_nonempty
  have hx_pos (g : G) : 0 < xStar g := show 0 < cesDemand α ρ p m g from
    cesDemand_apply α ρ p m g ▸
      mul_pos (div_pos (Real.rpow_pos_of_pos (hα g) _) (Real.rpow_pos_of_pos (hp g) _))
        (div_pos hm_pos hD_pos)
  set c : ℝ := (m / D) ^ (ρ - 1)
  have hge : cesUtility α ρ xStar ≤ cesUtility α ρ b :=
    hb.2 xStar (mem_demandSet.1 (cesDemand_mem_demandSet hα hρ_lt hρ_ne hp hm)).1
  have hterm_eq (g : G) : α g * (xStar g) ^ ρ = c * (p g * xStar g) := by
    have := hα g
    have := hp g
    dsimp only [xStar, c]
    rw [cesDemand_apply,
      show (∑ k : G, (α k) ^ (1 / (1 - ρ)) * (p k) ^ (-ρ / (1 - ρ))) = D from rfl]
    real_log
  by_contra hne
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  have hS_pos : 0 < ∑ k : G, α k * (xStar k) ^ ρ :=
    sum_pos (fun k _ => mul_pos (hα k) (Real.rpow_pos_of_pos (hx_pos k) ρ)) univ_nonempty
  have hb_pos_of_neg (hneg : ρ < 0) (g : G) : 0 < b g := by_contra fun h =>
    (Real.rpow_pos_of_pos hS_pos (1 / ρ)).not_ge <| by
      rwa [cesUtility_of_neg_of_exists_nonpos α hneg ⟨g, not_lt.1 h⟩,
        cesUtility_of_bundle_pos α ρ hx_pos] at hge
  have hlt_at (g : G) (hg : b g ≠ xStar g) :
      (α g * (b g) ^ ρ - α g * (xStar g) ^ ρ) / ρ < c * (p g * b g - p g * xStar g) := by
    have h := mul_lt_mul_of_pos_left
      (rpow_sub_one_div_lt hρ_lt hρ_ne (div_nonneg (hb.1.1 g) (hx_pos g).le)
        (fun h => div_pos (hb_pos_of_neg h g) (hx_pos g))
        fun h1 => hg ((div_eq_one_iff_eq (hx_pos g).ne').1 h1))
      (mul_pos (hα g) (Real.rpow_pos_of_pos (hx_pos g) ρ))
    rwa [Real.div_rpow (hb.1.1 g) (hx_pos g).le,
      show α g * (xStar g) ^ ρ * (((b g) ^ ρ / (xStar g) ^ ρ - 1) / ρ) =
        (α g * (b g) ^ ρ - α g * (xStar g) ^ ρ) / ρ by
          field_simp [(Real.rpow_pos_of_pos (hx_pos g) ρ).ne'],
      show α g * (xStar g) ^ ρ * (b g / xStar g - 1) = c * (p g * b g - p g * xStar g) by
          rw [hterm_eq g]
          field_simp [(hx_pos g).ne']] at h
  have hsum_lt := sum_lt_sum (s := univ) (fun g _ => (eq_or_ne (b g) (xStar g)).elim
    (fun h => by simp [h]) (fun h => (hlt_at g h).le)) ⟨g₀, mem_univ g₀, hlt_at g₀ hg₀⟩
  rw [← sum_div, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← expenditure_eq_sum p b,
    ← expenditure_eq_sum p xStar, expenditure_cesDemand hα hρ_lt hp m] at hsum_lt
  have hquot_neg :=
    hsum_lt.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 hb.1.2))
  rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
  · rw [cesUtility_of_bundle_pos α ρ (hb_pos_of_neg hneg),
      cesUtility_of_bundle_pos α ρ hx_pos] at hge
    exact not_lt_of_ge hge (Real.rpow_lt_rpow_of_neg hS_pos
      (by linarith [(div_lt_iff_of_neg hneg).1 hquot_neg]) (one_div_neg.2 hneg))
  · rw [cesUtility_of_pos_exp hpos, cesUtility_of_pos_exp hpos] at hge
    exact not_lt_of_ge hge (Real.rpow_lt_rpow
      (sum_nonneg fun g _ => mul_nonneg (hα g).le (Real.rpow_nonneg (hb.1.1 g) ρ))
      (by linarith [(div_lt_iff₀ hpos).1 hquot_neg]) (one_div_pos.2 hpos))

/-- Transformed CES demand `f_{ij}(σ) = σ_j * x_{ij}(σ^2)` under the change of variables
`σ_k = π_k^{1 / (1 - ρ)} = √(π_k)` (`ρ = -1`) of [CodenottiVaradarajan2007], Section 6.4.2,
pp. 149–150. -/
noncomputable def cesTransformedDemand (α w : G → ℝ) (ρ_i : ℝ) (σ : G → ℝ) (g : G) : ℝ :=
  σ g * cesDemand α ρ_i (fun k => (σ k) ^ 2) (expenditure (fun k => (σ k) ^ 2) w) g

theorem cesTransformedDemand_apply (α w : G → ℝ) (ρ_i : ℝ) (σ : G → ℝ) (g : G) :
    cesTransformedDemand α w ρ_i σ g =
      σ g * cesDemand α ρ_i (fun k => (σ k) ^ 2) (expenditure (fun k => (σ k) ^ 2) w) g := by rfl

/-- **Proposition 6.11** ([CodenottiVaradarajan2007], Section 6.4.2, Equations `(6.8)`–`(6.9)`,
p. 150): for strictly positive CES weights `α > 0`, nonnegative endowment `w ≥ 0`, and CES exponent
`-1 ≤ ρ_i < 0`, the transformed demand `σ ↦ cesTransformedDemand α w ρ_i σ g` (`σ_k = √(π_k)`) is a
**convex function** on the positive orthant `{σ : G → ℝ | ∀ k, 0 < σ k}`. -/
theorem convexOn_cesTransformedDemand [Nonempty G] {α w : G → ℝ} {ρ_i : ℝ}
    (hα : ∀ k, 0 < α k) (hw : ∀ k, 0 ≤ w k) (hρ_lo : -1 ≤ ρ_i) (hρ_hi : ρ_i < 0) (g : G) :
    ConvexOn ℝ {σ : G → ℝ | ∀ k, 0 < σ k} (fun σ => cesTransformedDemand α w ρ_i σ g) := by
  refine ⟨fun _ hx _ hy _ _ ha hb hab k => convex_Ioi (0 : ℝ) (hx k) (hy k) ha hb hab,
    fun σ₁ hσ₁ σ₂ hσ₂ c₁ c₂ hc₁ hc₂ hcsum => ?_⟩
  by_cases hw0 : ∀ k : G, w k = 0
  · simp [cesTransformedDemand_apply, cesDemand_apply, expenditure_eq_sum, hw0]
  obtain ⟨k₀, hk₀_ne⟩ := not_forall.1 hw0
  have hk₀_pos : 0 < w k₀ := lt_of_le_of_ne (hw k₀) (Ne.symm hk₀_ne)
  have h1ρi_pos : 0 < 1 - ρ_i := by linarith
  set q : ℝ := (-2 * ρ_i) / (1 - ρ_i)
  have hq_pos : 0 < q := div_pos (by linarith) h1ρi_pos
  set a₁ : ℝ := 1 / 2
  set a₂ : ℝ := (ρ_i + 1) / (2 * (1 - ρ_i))
  set a₃ : ℝ := (-ρ_i) / (1 - ρ_i)
  have ha₂ : 0 ≤ a₂ := div_nonneg (by linarith) (by positivity)
  have ha₃ : 0 ≤ a₃ := div_nonneg (by linarith) h1ρi_pos.le
  have ha_sum : a₁ + a₂ + a₃ = 1 := by
    dsimp only [a₁, a₂, a₃]
    field_simp [h1ρi_pos.ne']
    ring
  let β (k : G) : ℝ := (α k) ^ (1 / (1 - ρ_i))
  have hβ_pos (k : G) : 0 < β k := Real.rpow_pos_of_pos (hα k) _
  let M (σ : G → ℝ) : ℝ := Real.sqrt (expenditure (fun k => (σ k) ^ 2) w)
  let f (σ : G → ℝ) : ℝ := cesTransformedDemand α w ρ_i σ g
  let v (σ : G → ℝ) : ℝ := cesUtility β q σ
  have hkey (σ : G → ℝ) (hσ : ∀ k, 0 < σ k) :
      0 < f σ ∧ 0 < v σ ∧ 0 < M σ ∧ (β g) ^ a₁ * M σ = (f σ) ^ a₁ * (σ g) ^ a₂ * (v σ) ^ a₃ := by
    have hinc_pos : 0 < expenditure (fun k => (σ k) ^ 2) w :=
      expenditure_eq_sum (fun k => (σ k) ^ 2) w ▸ (sum_pos_iff_of_nonneg fun k _ =>
        mul_nonneg (sq_nonneg _) (hw k)).2 ⟨k₀, mem_univ _, mul_pos (sq_pos_of_pos (hσ k₀)) hk₀_pos⟩
    set D : ℝ := ∑ k : G, β k * (σ k) ^ q
    have hD_pos : 0 < D :=
      sum_pos (fun k _ => mul_pos (hβ_pos k) (Real.rpow_pos_of_pos (hσ k) _)) univ_nonempty
    have hD_eq : ∑ k : G, (α k) ^ (1 / (1 - ρ_i)) * ((σ k) ^ 2) ^ (-ρ_i / (1 - ρ_i)) = D :=
      sum_congr rfl fun k _ => by
        rw [← Real.rpow_two (σ k), ← Real.rpow_mul (hσ k).le, ← mul_div_assoc, mul_neg, ← neg_mul]
    have hv_eq : v σ = D ^ (1 / q) := cesUtility_of_pos_exp hq_pos σ
    have := hα g
    have := hσ g
    have : ρ_i ≠ 0 := hρ_hi.ne
    refine ⟨by
        rw [show f σ = _ from cesTransformedDemand_apply α w ρ_i σ g, cesDemand_apply, hD_eq]
        positivity,
      hv_eq ▸ Real.rpow_pos_of_pos hD_pos _, Real.sqrt_pos.2 hinc_pos, ?_⟩
    simp only [M, f, hv_eq, cesTransformedDemand_apply, cesDemand_apply, hD_eq, a₁, a₂, a₃, q, β]
    real_log
  set σ := c₁ • σ₁ + c₂ • σ₂
  have hσ_pos (k : G) : 0 < σ k := convex_Ioi (0 : ℝ) (hσ₁ k) (hσ₂ k) hc₁ hc₂ hcsum
  obtain ⟨hf₁_pos, hv₁_pos, hM₁_pos, hM₁⟩ := hkey σ₁ hσ₁
  obtain ⟨hf₂_pos, hv₂_pos, hM₂_pos, hM₂⟩ := hkey σ₂ hσ₂
  obtain ⟨hf_pos, hv_pos, -, hM⟩ := hkey σ hσ_pos
  have hM_conv : M σ ≤ c₁ * M σ₁ + c₂ * M σ₂ := by
    have hsq (z : G → ℝ) : M z ^ 2 = ∑ k, (z k) ^ 2 * w k :=
      (Real.sq_sqrt (expenditure_nonneg (fun _ => sq_nonneg _) hw)).trans (expenditure_eq_sum _ _)
    have hcs : ∑ k, w k * (M σ₂ * σ₁ k - M σ₁ * σ₂ k) ^ 2 =
        (M σ₂) ^ 2 * (∑ k, (σ₁ k) ^ 2 * w k) + (M σ₁) ^ 2 * (∑ k, (σ₂ k) ^ 2 * w k) -
          2 * M σ₁ * M σ₂ * ∑ k, w k * σ₁ k * σ₂ k := by sum_ring
    rw [← hsq σ₁, ← hsq σ₂] at hcs
    have hdot : ∑ k, w k * σ₁ k * σ₂ k ≤ M σ₁ * M σ₂ := by
      nlinarith [sum_nonneg (s := univ) fun k _ =>
        mul_nonneg (hw k) (sq_nonneg (M σ₂ * σ₁ k - M σ₁ * σ₂ k)), mul_pos hM₁_pos hM₂_pos]
    have hexp : expenditure (fun k => (σ k) ^ 2) w = c₁ ^ 2 * (M σ₁) ^ 2 +
        2 * c₁ * c₂ * (∑ k, w k * σ₁ k * σ₂ k) + c₂ ^ 2 * (M σ₂) ^ 2 := by
      sum_ring [expenditure_eq_sum, σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsq]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [mul_nonneg hc₁ hc₂]⟩
  have := hσ_pos g
  simp only [smul_eq_mul]
  refine (Real.rpow_le_rpow_iff hf_pos.le (by positivity) (by norm_num : (0 : ℝ) < a₁)).1 <|
    le_of_mul_le_mul_right ?_
      (mul_pos (Real.rpow_pos_of_pos (hσ_pos g) a₂) (Real.rpow_pos_of_pos hv_pos a₃))
  calc (f σ) ^ a₁ * ((σ g) ^ a₂ * (v σ) ^ a₃)
      ≤ c₁ * ((f σ₁) ^ a₁ * (σ₁ g) ^ a₂ * (v σ₁) ^ a₃) +
          c₂ * ((f σ₂) ^ a₁ * (σ₂ g) ^ a₂ * (v σ₂) ^ a₃) := by
            nlinarith [hM_conv, hM, hM₁, hM₂, Real.rpow_pos_of_pos (hβ_pos g) a₁]
    _ ≤ (c₁ * f σ₁ + c₂ * f σ₂) ^ a₁ * (σ g) ^ a₂ * (c₁ * v σ₁ + c₂ * v σ₂) ^ a₃ := by
          simpa only [cobbDouglasUtility_eq_prod, Fin.prod_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, ← mul_assoc, σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            (concaveOn_cobbDouglasUtility (α := ![a₁, a₂, a₃])
              (fun k => by fin_cases k <;> simp [a₁, ha₂, ha₃])
              (by simpa [Fin.sum_univ_three] using ha_sum)).2
              (x := ![f σ₁, σ₁ g, v σ₁]) (y := ![f σ₂, σ₂ g, v σ₂])
              (fun k => by fin_cases k <;> simp [hf₁_pos.le, (hσ₁ g).le, hv₁_pos.le])
              (fun k => by fin_cases k <;> simp [hf₂_pos.le, (hσ₂ g).le, hv₂_pos.le]) hc₁ hc₂ hcsum
    _ ≤ (c₁ * f σ₁ + c₂ * f σ₂) ^ a₁ * ((σ g) ^ a₂ * (v σ) ^ a₃) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by
            simpa only [smul_eq_mul] using
              (concaveOn_cesUtility hβ_pos ((div_le_one h1ρi_pos).2 (by linarith)) hq_pos.ne').2
                (fun k => (hσ₁ k).le) (fun k => (hσ₂ k).le) hc₁ hc₂ hcsum) ha₃) (by positivity)

end CESProperties

/-! ### CES Arrow–Debreu exchange markets and convex feasibility for `-1 ≤ ρ_i < 0` -/

/-- A **CES Arrow–Debreu exchange economy** ([CodenottiVaradarajan2007], Section 6.4.2, p. 149):
each trader `i : I` has nonnegative endowment `endowment i`, strictly positive CES weights
`weight i`, and substitution parameter `rho i < 1` with `rho i ≠ 0`. -/
structure CESExchangeMarket (I G : Type*) where
  /-- Initial endowment `endowment i g` of good `g` held by trader `i`. -/
  endowment : I → G → ℝ
  /-- CES utility weights `weight i g > 0`. -/
  weight : I → G → ℝ
  /-- CES substitution parameter `rho i ∈ (-∞, 1) \ {0}` of trader `i`. -/
  rho : I → ℝ
  /-- Initial endowments are nonnegative. -/
  endowment_nonneg : ∀ (i : I) (g : G), 0 ≤ endowment i g
  /-- CES utility weights are strictly positive. -/
  weight_pos : ∀ (i : I) (g : G), 0 < weight i g
  /-- Each trader's CES parameter satisfies `rho i < 1`. -/
  rho_lt_one : ∀ i : I, rho i < 1
  /-- Each trader's CES parameter is nonzero. -/
  rho_ne_zero : ∀ i : I, rho i ≠ 0

namespace CESExchangeMarket

variable {I G : Type*} [Fintype I] [Fintype G] (E : CESExchangeMarket I G)

/-- View `E` as a general `ExchangeMarket I G` with `cesUtility (E.weight i) (E.rho i)`. -/
noncomputable def toExchangeMarket : ExchangeMarket I G where
  endowment := E.endowment
  utility i := cesUtility (E.weight i) (E.rho i)
  endowment_nonneg := E.endowment_nonneg

omit [Fintype I] in
@[simp] theorem toExchangeMarket_endowment : E.toExchangeMarket.endowment = E.endowment := by rfl

omit [Fintype I] in
@[simp] theorem toExchangeMarket_utility (i : I) :
    E.toExchangeMarket.utility i = cesUtility (E.weight i) (E.rho i) := by rfl

/-- Single-valued aggregate excess-demand function `Z(p)_g = ∑_i x_{ig}(p) - ∑_i w_{ig}` of CES
exchange economy `E` via Equation `(6.7)` ([CodenottiVaradarajan2007], Section 6.4.2, p. 149). -/
noncomputable def excessDemandFn (p : G → ℝ) (g : G) : ℝ :=
  (∑ i : I, cesDemand (E.weight i) (E.rho i) p (expenditure p (E.endowment i)) g) -
    E.toExchangeMarket.totalSupply g

theorem excessDemandFn_eq (p : G → ℝ) (g : G) :
    E.excessDemandFn p g =
      (∑ i : I, cesDemand (E.weight i) (E.rho i) p (expenditure p (E.endowment i)) g) -
        E.toExchangeMarket.totalSupply g := by rfl

theorem isHomogeneousDegZero_excessDemandFn : IsHomogeneousDegZero E.excessDemandFn := by
  intro c hc p hp
  funext g
  refine congrArg (· - _) <| sum_congr rfl fun i _ => ?_
  have h1ρ : 1 - E.rho i ≠ 0 := by linarith [E.rho_lt_one i]
  set D := ∑ k : G, (E.weight i k) ^ (1 / (1 - E.rho i)) * (p k) ^ (-E.rho i / (1 - E.rho i))
  have hden : ∑ k : G, (E.weight i k) ^ (1 / (1 - E.rho i)) *
        (c * p k) ^ (-E.rho i / (1 - E.rho i)) = c ^ (-E.rho i / (1 - E.rho i)) * D :=
    (sum_congr rfl fun k _ => by
      rw [Real.mul_rpow hc.le (hp k).le, mul_left_comm]).trans (mul_sum ..).symm
  have hD_pos : 0 < D := sum_pos
    (fun k _ => mul_pos (Real.rpow_pos_of_pos (E.weight_pos i k) _) (Real.rpow_pos_of_pos (hp k) _))
    ⟨g, mem_univ g⟩
  have hmul : (E.weight i g) ^ (1 / (1 - E.rho i)) / (c * p g) ^ (1 / (1 - E.rho i)) *
      (c / (c ^ (-E.rho i / (1 - E.rho i)) * D)) =
      (E.weight i g) ^ (1 / (1 - E.rho i)) / (p g) ^ (1 / (1 - E.rho i)) / D := by
    have := E.weight_pos i g
    have := hp g
    real_log
  simp only [cesDemand_apply, expenditure_smul_left, Pi.smul_apply, smul_eq_mul, hden]
  linear_combination expenditure p (E.endowment i) * hmul

theorem satisfiesWalrasLaw_excessDemandFn [Nonempty G] : SatisfiesWalrasLaw E.excessDemandFn := by
  intro p hp
  rw [show expenditure p (E.excessDemandFn p) =
      (∑ i : I, expenditure p
          (cesDemand (E.weight i) (E.rho i) p (expenditure p (E.endowment i)))) -
        expenditure p E.toExchangeMarket.totalSupply by
        sum_ring [expenditure_eq_sum, excessDemandFn_eq],
    sum_congr rfl fun i _ => expenditure_cesDemand (E.weight_pos i) (E.rho_lt_one i) hp _,
    ← E.toExchangeMarket.sum_income p]
  simp only [ExchangeMarket.income_eq, toExchangeMarket_endowment, sub_self]

/-- Because CES demand `(6.7)` is unique, a positive price vector `p > 0` and allocation `x` form
a competitive equilibrium of `E.toExchangeMarket` if and only if `x` equals the closed-form CES
demand profile and `IsWalrasianEquilibrium E.excessDemandFn p`. -/
theorem isCompetitiveEquilibrium_iff_isWalrasianEquilibrium [Nonempty G]
    {x : I → G → ℝ} {p : G → ℝ} (hp : ∀ g, 0 < p g) :
    E.toExchangeMarket.IsCompetitiveEquilibrium x p ↔
      (∀ i, x i = cesDemand (E.weight i) (E.rho i) p (expenditure p (E.endowment i))) ∧
        IsWalrasianEquilibrium E.excessDemandFn p := by
  have hp_nn : ∀ g, 0 ≤ p g := fun g => (hp g).le
  have hdem_iff (i : I) : x i ∈ E.toExchangeMarket.demandSet p i ↔
      x i = cesDemand (E.weight i) (E.rho i) p (expenditure p (E.endowment i)) := by
    rw [ExchangeMarket.mem_demandSet, toExchangeMarket_utility, ExchangeMarket.income_eq,
      toExchangeMarket_endowment,
      demandSet_cesUtility_eq (E.weight_pos i) (E.rho_lt_one i) (E.rho_ne_zero i) hp
        (expenditure_nonneg hp_nn (E.endowment_nonneg i)),
      Set.mem_singleton_iff]
  refine ⟨fun heq => ?_, fun ⟨hx_eq, heq⟩ => ?_⟩
  · have hx_eq (i : I) := (hdem_iff i).1 (heq.2.1 i)
    exact ⟨hx_eq, hp, fun g => by
      simpa only [excessDemandFn_eq, ← hx_eq, ← ExchangeMarket.excessDemand_eq] using heq.2.2.1 g⟩
  · have hz0 := E.satisfiesWalrasLaw_excessDemandFn.eq_zero_of_isWalrasianEquilibrium heq
    have hex_eq (g : G) : E.toExchangeMarket.excessDemand x g = 0 := by
      simpa only [ExchangeMarket.excessDemand_eq, excessDemandFn_eq, hx_eq, Pi.zero_apply] using
        congrFun hz0 g
    exact ⟨hp_nn, fun i => (hdem_iff i).2 (hx_eq i),
      fun g => (hex_eq g).le, fun g => by rw [hex_eq, mul_zero]⟩

/-- Transformed equilibrium price set `{σ ∈ ℝ_{++}^G | ∀ g, ∑_i f_{ig}(σ) ≤ σ_g ∑_i w_{ig}}` under
`σ_g = √(π_g)` ([CodenottiVaradarajan2007], Section 6.4.2, pp. 149–150). -/
@[expose] def transformedEquilibriumSet : Set (G → ℝ) :=
  {σ : G → ℝ | (∀ g, 0 < σ g) ∧
    ∀ g : G, ∑ i : I, cesTransformedDemand (E.weight i) (E.endowment i) (E.rho i) σ g ≤
      σ g * E.toExchangeMarket.totalSupply g}

/-- Equivalence between `σ ∈ E.transformedEquilibriumSet` and `IsWalrasianEquilibrium
E.excessDemandFn (fun k => (σ k) ^ 2)` ([CodenottiVaradarajan2007], Section 6.4.2, p. 149). -/
theorem isWalrasianEquilibrium_sq_iff {σ : G → ℝ} (hσ : ∀ g, 0 < σ g) :
    IsWalrasianEquilibrium E.excessDemandFn (fun k => (σ k) ^ 2) ↔
      σ ∈ E.transformedEquilibriumSet := by
  simp only [IsWalrasianEquilibrium, transformedEquilibriumSet, Set.mem_ofPred_eq,
    excessDemandFn_eq, sub_nonpos, cesTransformedDemand_apply, ← mul_sum]
  exact and_congr (iff_of_true (fun g => sq_pos_of_pos (hσ g)) hσ)
    (forall_congr' fun g => (mul_le_mul_iff_right₀ (hσ g)).symm)

/-- **Convex feasibility characterization of CES exchange equilibria for `-1 ≤ ρ_i < 0`**
([CodenottiVaradarajan2007], Section 6.4.2, Proposition 6.11 corollary, pp. 149–150): when every
trader's CES parameter lies in `[-1, 0)`, the transformed equilibrium price set
`E.transformedEquilibriumSet` is convex (and hence preconnected). -/
theorem convex_setOf_transformedEquilibrium [Nonempty G]
    (hρ_lo : ∀ i : I, -1 ≤ E.rho i) (hρ_hi : ∀ i : I, E.rho i < 0) :
    Convex ℝ E.transformedEquilibriumSet := by
  intro σ₁ hσ₁ σ₂ hσ₂ a b ha hb hab
  refine ⟨fun g => convex_Ioi (0 : ℝ) (hσ₁.1 g) (hσ₂.1 g) ha hb hab, fun g => ?_⟩
  calc ∑ i : I, cesTransformedDemand (E.weight i) (E.endowment i) (E.rho i) (a • σ₁ + b • σ₂) g
      ≤ ∑ i : I, (a * cesTransformedDemand (E.weight i) (E.endowment i) (E.rho i) σ₁ g +
          b * cesTransformedDemand (E.weight i) (E.endowment i) (E.rho i) σ₂ g) :=
          sum_le_sum fun i _ => by
            simpa only [smul_eq_mul] using
              (convexOn_cesTransformedDemand (E.weight_pos i) (E.endowment_nonneg i)
                (hρ_lo i) (hρ_hi i) g).2 hσ₁.1 hσ₂.1 ha hb hab
    _ ≤ (a • σ₁ + b • σ₂) g * E.toExchangeMarket.totalSupply g := by
          simp only [sum_add_distrib, ← mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hσ₁.2 g, hσ₂.2 g]

end CESExchangeMarket

/-! ### §6.5.1 Multiple disconnected equilibria for `ρ < -1` (Gjerstad's example) -/

section DisconnectedCES

/-- **Gjerstad's 2-trader, 2-good CES exchange economy** ([CodenottiVaradarajan2007],
Section 6.5.1, p. 151): trader `0` holds endowment `(1, 0)` and utility `((a x)^ρ + y^ρ)^{1/ρ}`
(weights `![a^ρ, 1]`), while trader `1` holds endowment `(0, 1)` and utility
`((x / a)^ρ + y^ρ)^{1/ρ}` (weights `![a^{-ρ}, 1]`). -/
noncomputable def gjerstadMarket (ρ a : ℝ) (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) :
    CESExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![0, 1]]
  weight := ![![a ^ ρ, 1], ![a ^ (-ρ), 1]]
  rho := fun _ => ρ
  endowment_nonneg := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  weight_pos := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨Real.rpow_pos_of_pos ha ρ, zero_lt_one⟩, ⟨Real.rpow_pos_of_pos ha (-ρ), zero_lt_one⟩⟩
  rho_lt_one _ := hρ1
  rho_ne_zero _ := hρ0

@[simp] theorem gjerstadMarket_endowment (ρ a : ℝ) (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) :
    (gjerstadMarket ρ a hρ1 hρ0 ha).endowment = ![![1, 0], ![0, 1]] := by rfl

@[simp] theorem gjerstadMarket_weight (ρ a : ℝ) (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) :
    (gjerstadMarket ρ a hρ1 hρ0 ha).weight = ![![a ^ ρ, 1], ![a ^ (-ρ), 1]] := by rfl

@[simp] theorem gjerstadMarket_rho (ρ a : ℝ) (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) (i : Fin 2) :
    (gjerstadMarket ρ a hρ1 hρ0 ha).rho i = ρ := by rfl

/-- Equilibrium characterization of `![p, 1 - p]` (`0 < p < 1`) in `gjerstadMarket ρ a`: by
Walras's law it holds if and only if `b * (t - 1) = t ^ γ - t ^ (1 - γ)` where `t = (1 - p) / p`,
`γ = -ρ / (1 - ρ)`, and `b = a ^ γ`. -/
private theorem gjerstadMarket_isWalrasianEquilibrium_iff {ρ a p : ℝ}
    (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) (hp0 : 0 < p) (hp1 : p < 1) :
    IsWalrasianEquilibrium (gjerstadMarket ρ a hρ1 hρ0 ha).excessDemandFn ![p, 1 - p] ↔
      a ^ (-ρ / (1 - ρ)) * ((1 - p) / p - 1) =
        ((1 - p) / p) ^ (-ρ / (1 - ρ)) - ((1 - p) / p) ^ (1 - -ρ / (1 - ρ)) := by
  set γ := -ρ / (1 - ρ)
  set b := a ^ γ
  set t := (1 - p) / p
  set E := gjerstadMarket ρ a hρ1 hρ0 ha
  have h1ρ : 0 < 1 - ρ := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hp_pos : ∀ g : Fin 2, 0 < (![p, 1 - p] : Fin 2 → ℝ) g :=
    fun g => by fin_cases g <;> simp [hp0, hq0]
  rw [E.satisfiesWalrasLaw_excessDemandFn.isWalrasianEquilibrium_iff_eq_zero,
    and_iff_right hp_pos]
  have hZ0_iff : E.excessDemandFn ![p, 1 - p] = 0 ↔ E.excessDemandFn ![p, 1 - p] 0 = 0 :=
    ⟨fun h => congrFun h 0, fun h0 => funext fun g => by
      fin_cases g
      · exact h0
      · have hw := E.satisfiesWalrasLaw_excessDemandFn hp_pos
        simp only [expenditure_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          h0, mul_zero, zero_add] at hw
        exact (mul_eq_zero.1 hw).resolve_left hq0.ne'⟩
  have ht_pow : (1 - p) ^ γ = p ^ γ * t ^ γ := by
    dsimp only [t]
    real_log
  have hp_pow : p ^ (-ρ / (1 - ρ)) * p ^ (1 / (1 - ρ)) = p := by real_log
  have hdem (w m c : ℝ) (hc_eq : w ^ (1 / (1 - ρ)) = c) :
      cesDemand ![w, 1] ρ ![p, 1 - p] m 0 = c * (m / p) / (c + t ^ γ) := by
    simp only [cesDemand_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.one_rpow, one_mul, hc_eq]
    change c / p ^ (1 / (1 - ρ)) * (m / (c * p ^ γ + (1 - p) ^ γ)) = _
    rw [ht_pow, mul_comm c (p ^ γ), ← mul_add, div_mul_div_comm, ← mul_assoc,
      mul_comm (p ^ (1 / (1 - ρ))), hp_pow, div_mul_eq_div_div, mul_div_assoc]
  have halg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ^ γ * x ^ (1 - γ) = x) :
      y⁻¹ * 1 / (y⁻¹ + x ^ γ) + y * x / (y + x ^ γ) - 1 = 0 ↔
        y * (x - 1) = x ^ γ - x ^ (1 - γ) := by
    have hxγ : 0 < x ^ γ := Real.rpow_pos_of_pos hx γ
    rw [show y⁻¹ * 1 / (y⁻¹ + x ^ γ) + y * x / (y + x ^ γ) - 1 =
        y * x ^ γ * (y * (x - 1) - (x ^ γ - x ^ (1 - γ))) / ((1 + y * x ^ γ) * (y + x ^ γ)) by
      field_simp [hy.ne', (by positivity : 0 < 1 + y * x ^ γ).ne',
        (by positivity : 0 < y + x ^ γ).ne', (add_pos (inv_pos.2 hy) hxγ).ne']
      linear_combination -y * hxy, div_eq_zero_iff]
    simp only [(by positivity : (1 + y * x ^ γ) * (y + x ^ γ) ≠ 0), or_false, mul_eq_zero,
      (by positivity : y * x ^ γ ≠ 0), false_or, sub_eq_zero]
  rw [hZ0_iff]
  simp only [E, CESExchangeMarket.excessDemandFn_eq, ExchangeMarket.totalSupply_eq_sum,
    CESExchangeMarket.toExchangeMarket_endowment, gjerstadMarket, expenditure_eq_sum,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
    add_zero, zero_add]
  rw [hdem (a ^ ρ) p b⁻¹ (by real_log : (a ^ ρ) ^ (1 / (1 - ρ)) = (a ^ (-ρ / (1 - ρ)))⁻¹),
    hdem (a ^ (-ρ)) (1 - p) b (by real_log : (a ^ (-ρ)) ^ (1 / (1 - ρ)) = a ^ (-ρ / (1 - ρ))),
    div_self hp0.ne']
  exact halg t b (div_pos hq0 hp0) (Real.rpow_pos_of_pos ha γ) (by real_log)

/-- **Part `(i)` of §6.5.1** ([CodenottiVaradarajan2007], p. 151): for every `ρ < 1` (`ρ ≠ 0`) and
`a > 0`, `![1/2, 1/2]` is a Walrasian equilibrium price of `gjerstadMarket ρ a`. -/
theorem gjerstadMarket_isWalrasianEquilibrium_half {ρ a : ℝ}
    (hρ1 : ρ < 1) (hρ0 : ρ ≠ 0) (ha : 0 < a) :
    IsWalrasianEquilibrium (gjerstadMarket ρ a hρ1 hρ0 ha).excessDemandFn ![1 / 2, 1 / 2] := by
  rw [show (![1 / 2, 1 / 2] : Fin 2 → ℝ) = ![1 / 2, 1 - (1 / 2 : ℝ)] from
      funext fun g => by fin_cases g <;> norm_num,
    gjerstadMarket_isWalrasianEquilibrium_iff hρ1 hρ0 ha (by norm_num) (by norm_num)]
  norm_num

/-- For `0 < b < α < 1`, the ratio `u ↦ Real.sinh (α * u) / Real.sinh u` is strictly decreasing on
`(0, ∞)` and attains the value `b` at a unique `u > 0`. -/
private theorem existsUnique_sinh_div_sinh_eq {α b : ℝ} (hb0 : 0 < b) (hba : b < α) (hα1 : α < 1) :
    ∃! u : ℝ, 0 < u ∧ Real.sinh (α * u) / Real.sinh u = b := by
  have hα0 : 0 < α := hb0.trans hba
  let ψ (u : ℝ) : ℝ := α * Real.cosh (α * u) * Real.sinh u - Real.sinh (α * u) * Real.cosh u
  have hsinh_α (u : ℝ) : HasDerivAt (fun s => Real.sinh (α * s)) (Real.cosh (α * u) * α) u :=
    (Real.hasDerivAt_sinh (α * u)).comp u
      (by simpa only [mul_one] using (hasDerivAt_id' u).const_mul α)
  have hcosh_α (x : ℝ) : HasDerivAt (fun s => Real.cosh (α * s)) (Real.sinh (α * x) * α) x :=
    (Real.hasDerivAt_cosh (α * x)).comp x
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul α)
  have hψ_neg (u : ℝ) (hu : 0 < u) : ψ u < 0 := by
    have hψ_d (x : ℝ) : HasDerivAt ψ ((α ^ 2 - 1) * Real.sinh (α * x) * Real.sinh x) x := by
      convert (((hcosh_α x).const_mul α).fun_mul (Real.hasDerivAt_sinh x)).fun_sub
        ((hsinh_α x).fun_mul (Real.hasDerivAt_cosh x)) using 1
      ring
    simpa [ψ] using strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ => (hψ_d x).continuousAt.continuousWithinAt) (fun x hx => by
        rw [interior_Ici] at hx
        rw [(hψ_d x).deriv]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (by nlinarith) (Real.sinh_pos_iff.2 (mul_pos hα0 hx)))
          (Real.sinh_pos_iff.2 hx)) (mem_Ici.2 le_rfl) (mem_Ici.2 hu.le) hu
  have hdiv (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun s => Real.sinh (α * s) / Real.sinh s) (ψ u / Real.sinh u ^ 2) u := by
    convert (hsinh_α u).fun_div (Real.hasDerivAt_sinh u) (Real.sinh_pos_iff.2 hu).ne' using 1
    dsimp only [ψ]
    ring
  have hanti : StrictAntiOn (fun u : ℝ => Real.sinh (α * u) / Real.sinh u) (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun u hu => (hdiv u hu).continuousAt.continuousWithinAt) fun u hu => by
        rw [interior_Ioi] at hu
        rw [(hdiv u hu).deriv]
        exact div_neg_of_neg_of_pos (hψ_neg u hu) (sq_pos_of_pos (Real.sinh_pos_iff.2 hu))
  have hd : HasDerivAt (fun u => Real.sinh (α * u) - b * Real.sinh u) (α - b) 0 := by
    simpa only [mul_zero, Real.cosh_zero, one_mul, mul_one] using
      (hsinh_α 0).fun_sub ((Real.hasDerivAt_sinh 0).const_mul b)
  obtain ⟨uL, huL_gt, huL_pos⟩ :=
    (((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi (0 : ℝ)) => hx.ne')).eventually
      (Ioi_mem_nhds (sub_pos.2 hba))).and self_mem_nhdsWithin |>.exists
  simp only [slope_def_field, sub_zero, mul_zero, Real.sinh_zero, sub_self] at huL_gt
  have huL_b : b < Real.sinh (α * uL) / Real.sinh uL :=
    (lt_div_iff₀ (Real.sinh_pos_iff.2 huL_pos)).2
      (by linarith [(div_pos_iff_of_pos_right huL_pos).1 huL_gt])
  set uR : ℝ := max (uL + 1) ((Real.log (2 / b) + 1) / (1 - α))
  have huR_ge1 : 1 ≤ uR := (by linarith : (1 : ℝ) ≤ uL + 1).trans (le_max_left _ _)
  have huR_lt : Real.sinh (α * uR) / Real.sinh uR < b := by
    have h2e : 2 * Real.exp (-uR) ≤ Real.exp uR := by
      real_log [show (2 : ℝ) ≤ Real.exp (2 * uR) by linarith [Real.add_one_le_exp (2 * uR)]]
    have h2_lt : 2 * Real.exp (α * uR) < b * Real.exp uR := by
      real_log [(div_le_iff₀ (sub_pos.2 hα1)).1
        (show (Real.log (2 / b) + 1) / (1 - α) ≤ uR from le_max_right _ _)]
    rw [div_lt_iff₀ (Real.sinh_pos_iff.2 (zero_lt_one.trans_le huR_ge1)),
      Real.sinh_eq, Real.sinh_eq]
    nlinarith [Real.exp_pos (-(α * uR))]
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := intermediate_value_Icc'
    (lt_of_lt_of_le (by linarith) (le_max_left _ _)).le
    (fun u hu => (hdiv u (huL_pos.trans_le hu.1)).continuousAt.continuousWithinAt)
    ⟨huR_lt.le, huL_b.le⟩
  exact ⟨uStar, ⟨huL_pos.trans_le huStar_mem.1, huStar_eq⟩,
    fun u ⟨hu_pos, hu_eq⟩ => hanti.injOn hu_pos (huL_pos.trans_le huStar_mem.1)
      (hu_eq.trans huStar_eq.symm)⟩

/-- **NRTV §6.5.1 — Multiple disconnected equilibria for `ρ < -1`** ([CodenottiVaradarajan2007],
Section 6.5.1, p. 151; Gjerstad 1996): for every `ρ < -1` and every `a > 0` satisfying
`a ^ (-ρ / (1 - ρ)) < (-ρ - 1) / (1 - ρ)`:
1. `![1/2, 1/2]` is a Walrasian equilibrium price of `gjerstadMarket ρ a`;
2. there exists a unique `p ∈ (0, 1/2)` such that `![p, 1 - p]` (and symmetrically `![1 - p, p]`)
   is a Walrasian equilibrium price;
3. for every `q` with `p < q < 1/2` (indeed every `q ∈ (0, 1/2) \ {p}`), `![q, 1 - q]` is **not**
   a Walrasian equilibrium price. -/
theorem gjerstadMarket_exists_disconnected_equilibria {ρ a : ℝ}
    (hρ : ρ < -1) (ha : 0 < a) (ha_small : a ^ (-ρ / (1 - ρ)) < (-ρ - 1) / (1 - ρ)) :
    let hρ1 : ρ < 1 := by linarith
    let hρ0 : ρ ≠ 0 := by linarith
    let E := gjerstadMarket ρ a hρ1 hρ0 ha
    IsWalrasianEquilibrium E.excessDemandFn ![1 / 2, 1 / 2] ∧
      ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧
        IsWalrasianEquilibrium E.excessDemandFn ![p, 1 - p] ∧
        IsWalrasianEquilibrium E.excessDemandFn ![1 - p, p] ∧
        (∀ q : ℝ, 0 < q → q < 1 / 2 → q ≠ p →
          ¬ IsWalrasianEquilibrium E.excessDemandFn ![q, 1 - q]) := by
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : ρ ≠ 0 := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set γ : ℝ := -ρ / (1 - ρ)
  set α : ℝ := 2 * γ - 1
  set b : ℝ := a ^ γ
  have hα_eq : α = (-ρ - 1) / (1 - ρ) := by
    dsimp only [α, γ]
    field_simp [h1ρ.ne']
    ring
  have hH_eq (u : ℝ) :
      ((Real.exp (2 * u)) ^ γ - (Real.exp (2 * u)) ^ (1 - γ)) / (Real.exp (2 * u) - 1) =
        Real.sinh (α * u) / Real.sinh u := by
    have hs (x : ℝ) : Real.exp (u + x) - Real.exp (u - x) = 2 * Real.exp u * Real.sinh x := by
      rw [Real.exp_add, Real.exp_sub, Real.sinh_eq, Real.exp_neg]
      ring
    rw [← Real.exp_mul, ← Real.exp_mul,
      show 2 * u * γ = u + α * u by dsimp only [α]; ring,
      show 2 * u * (1 - γ) = u - α * u by dsimp only [α]; ring,
      show Real.exp (2 * u) - 1 = Real.exp (u + u) - Real.exp (u - u) by
        rw [← two_mul, sub_self, Real.exp_zero],
      hs (α * u), hs u, mul_div_mul_left _ _ (by positivity)]
  obtain ⟨uStar, ⟨huStar_pos, huStar_eq⟩, huStar_uniq⟩ := existsUnique_sinh_div_sinh_eq
    (Real.rpow_pos_of_pos ha γ) (hα_eq ▸ ha_small)
    (hα_eq ▸ (div_lt_one h1ρ).2 (by linarith))
  set tStar : ℝ := Real.exp (2 * uStar)
  have htStar_gt1 : 1 < tStar := Real.one_lt_exp_iff.2 (by linarith)
  set pStar : ℝ := 1 / (1 + tStar)
  have hpStar_pos : 0 < pStar := one_div_pos.2 (by linarith)
  have hpStar_lt_half : pStar < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have htStar_eq : (1 - pStar) / pStar = tStar := by
    simp only [pStar, one_div, div_inv_eq_mul, sub_mul, one_mul,
      inv_mul_cancel₀ (by linarith : 1 + tStar ≠ 0), add_sub_cancel_left]
  have hroot : b * (tStar - 1) = tStar ^ γ - tStar ^ (1 - γ) :=
    ((div_eq_iff (sub_pos.2 htStar_gt1).ne').1 ((hH_eq uStar).trans huStar_eq)).symm
  have heq_sym : IsWalrasianEquilibrium (gjerstadMarket ρ a hρ1 hρ0 ha).excessDemandFn
      ![1 - pStar, pStar] := by
    rw [show (![1 - pStar, pStar] : Fin 2 → ℝ) = ![1 - pStar, 1 - (1 - pStar)] from
        funext fun g => by fin_cases g <;> simp,
      gjerstadMarket_isWalrasianEquilibrium_iff hρ1 hρ0 ha (by linarith) (by linarith),
      show (1 - (1 - pStar)) / (1 - pStar) = Real.exp (2 * (-uStar)) by
        rw [sub_sub_cancel, ← inv_div, htStar_eq, ← Real.exp_neg, mul_neg]]
    exact ((div_eq_iff (sub_neg.2 (Real.exp_lt_one_iff.2 (by linarith))).ne).1 <|
      (hH_eq (-uStar)).trans (by
        rw [mul_neg, Real.sinh_neg, Real.sinh_neg, neg_div_neg_eq, huStar_eq])).symm
  refine ⟨gjerstadMarket_isWalrasianEquilibrium_half hρ1 hρ0 ha, pStar, hpStar_pos, hpStar_lt_half,
    (gjerstadMarket_isWalrasianEquilibrium_iff hρ1 hρ0 ha hpStar_pos (by linarith)).2
      (htStar_eq.symm ▸ hroot),
    heq_sym, fun q hq0 hq_half hq_ne heq_q => ?_⟩
  rw [gjerstadMarket_isWalrasianEquilibrium_iff hρ1 hρ0 ha hq0 (by linarith)] at heq_q
  have htq_gt1 : 1 < (1 - q) / q := (one_lt_div hq0).2 (by linarith)
  have huq_pos : 0 < Real.log ((1 - q) / q) / 2 := div_pos (Real.log_pos htq_gt1) two_pos
  have hexp_uq : Real.exp (2 * (Real.log ((1 - q) / q) / 2)) = (1 - q) / q := by real_log
  have htq_eq : (1 - q) / q = (1 - pStar) / pStar :=
    hexp_uq.symm.trans <| (congrArg (fun u => Real.exp (2 * u)) <| huStar_uniq _ ⟨huq_pos, by
      rw [← hH_eq, hexp_uq, ← heq_q, mul_div_cancel_right₀ _ (sub_pos.2 htq_gt1).ne']⟩).trans
        htStar_eq.symm
  apply hq_ne
  field_simp [hq0.ne', hpStar_pos.ne'] at htq_eq
  linarith

end DisconnectedCES

end Cslib.GameTheory.Market
