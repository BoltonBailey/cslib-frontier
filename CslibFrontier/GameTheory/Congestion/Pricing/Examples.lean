/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Pricing.Oligopoly
public import CslibFrontier.GameTheory.Congestion.Pricing.ParallelSerial
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Worked examples and boundary families for network pricing games

This module formalizes the canonical worked example and the two unbounded-inefficiency boundary
families of [OzdaglarSrikant2007], Section 22.2:

1. **NRTV Example 22.1** ([OzdaglarSrikant2007], §22.2.1, Figure 22.1, pp. 579–580):
   Two parallel links routing `d = 1` unit of traffic with reservation utility `R = 1` and
   latencies `l₀(x) = x² / 3`, `l₁(x) = 2 x / 3`. We verify all four regimes:
   * unique social optimum `x^S = ![2 / 3, 1 / 3]` with surplus `67 / 81` and Pigovian tolls
     `![8 / 27, 2 / 9]`;
   * unique unpriced Wardrop flow `x^{WE} = ![√3 - 1, 2 - √3]` (`0.73 < x^{WE}_0 < 0.74`,
     strictly suboptimal);
   * Monopoly Equilibrium `(![23 / 27, 7 / 9], ![2 / 3, 1 / 3])` achieving `100%` efficiency and
     zero consumer surplus;
   * Duopoly Oligopoly Equilibrium
     `x^{OE} = ![(2 √6 - 2) / 5, (7 - 2 √6) / 5]` (`0.57 < x^{OE}_0 < 0.59 < 2 / 3`),
     `p^{OE} = ![(4 √6 + 36) / 75, (16 √6 - 6) / 75]` (`0.60 < p^{OE}_0 < 0.62`,
     `0.43 < p^{OE}_1 < 0.45`), satisfying Eq. (22.27), strictly positive consumer surplus, and
     strictly lower social surplus than the monopoly equilibrium.
2. **Elastic-traffic unbounded inefficiency without concave marginal utility**
   ([OzdaglarSrikant2007], §22.2.6, p. 585): using the smooth strictly increasing, strictly concave
   utility `u(x) = 1 - (1 + x)⁻¹ + (1 / 8) log (1 + x)` (whose marginal utility `u'` is not
   concave) on a single linear-latency link `l(x) = δ x`, pure-strategy elastic oligopoly
   efficiency becomes arbitrarily close to `0` as `δ → 0⁺`, showing concavity of `u'` in Theorem
   22.4 is indispensable.
3. **Parallel-serial unbounded inefficiency with positive zero-flow latency `l_i(0) > 0`**
   ([OzdaglarSrikant2007], §22.2.6, p. 586; [AcemogluOzdaglar2007JSAC]): relaxing `l_i(0) = 0` on
   a two-path parallel-serial network yields full-demand strict oligopoly equilibria
   (`IsStrongSerialOligopolyEquilibrium`) with social surplus arbitrarily close to `0` against
   optimal surplus `1`, showing `l_i(0) = 0` in Theorem 22.5 is indispensable.

## Main definitions

* `Cslib.GameTheory.twoLinkQuadLatency`, `twoLinkQuadLatencyDeriv`, `twoLinkQuadUnpricedFlow`,
  `twoLinkQuadDuopolyFlow`, `twoLinkQuadDuopolyPrice`: data of Example 22.1 ([OzdaglarSrikant2007],
  pp. 579–580).
* `Cslib.GameTheory.nonConcaveDerivUtility`, `nonConcaveDerivUtilityDeriv`: smooth strictly concave
  utility with convex marginal utility for the elastic-traffic boundary family.
* `Cslib.GameTheory.SerialPosBaseLink`, `serialPosBaseLatency`, `serialPosBasePrice`,
  `serialPosBaseFlow`: two-path parallel-serial family with positive zero-flow latency `l₁(0) > 0`.

## Main results

* `Cslib.GameTheory.ex22_1_isSocialOptimum`, `ex22_1_socialSurplus_opt`, `ex22_1_pigovianPrice`,
  `ex22_1_isPricedWardrop_unpriced`, `ex22_1_unpriced_bounds`, `ex22_1_monopoly_properties`,
  `ex22_1_duopoly_isOligopolyEquilibrium`, `ex22_1_duopoly_markup`,
  `ex22_1_duopoly_consumerSurplus_pos`, `ex22_1_duopoly_surplus_lt_opt`, `ex22_1_duopoly_bounds`:
  full analysis of Example 22.1 ([OzdaglarSrikant2007], pp. 579–580).
* `Cslib.GameTheory.elasticNonConcaveDeriv_efficiency_lt`: elastic oligopoly efficiency can be
  arbitrarily close to `0` without concave `u'` ([OzdaglarSrikant2007], §22.2.6, p. 585).
* `Cslib.GameTheory.serialPosBase_isStrongSerialOligopolyEquilibrium`,
  `Cslib.GameTheory.serialPosBase_efficiency_lt`: full-demand strict serial OE efficiency can be
  arbitrarily close to `0` when `l_i(0) > 0` ([OzdaglarSrikant2007], §22.2.6, p. 586).

## References

* [AcemogluOzdaglar2007JSAC]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

/-! ### 1. NRTV Example 22.1 (pp. 579–580) -/

section Example22_1

/-- Latency functions `l₀(x) = x² / 3` and `l₁(x) = 2 x / 3` of NRTV Example 22.1
([OzdaglarSrikant2007], §22.2.1, Figure 22.1, pp. 579–580). -/
@[expose] noncomputable def twoLinkQuadLatency (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then x ^ 2 / 3 else 2 * x / 3

/-- Latency derivatives `l₀'(x) = 2 x / 3` and `l₁'(x) = 2 / 3` of `twoLinkQuadLatency`. -/
@[expose] noncomputable def twoLinkQuadLatencyDeriv (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then 2 * x / 3 else 2 / 3

/-- Unique unpriced Wardrop flow `x^{WE} = ![√3 - 1, 2 - √3]` of NRTV Example 22.1. -/
@[expose] noncomputable def twoLinkQuadUnpricedFlow : Fin 2 → ℝ :=
  ![Real.sqrt 3 - 1, 2 - Real.sqrt 3]

/-- Duopoly equilibrium flow `x^{OE} = ![(2 √6 - 2) / 5, (7 - 2 √6) / 5]` of NRTV Example 22.1. -/
@[expose] noncomputable def twoLinkQuadDuopolyFlow : Fin 2 → ℝ :=
  ![(2 * Real.sqrt 6 - 2) / 5, (7 - 2 * Real.sqrt 6) / 5]

/-- Duopoly equilibrium prices `p^{OE} = ![(4 √6 + 36) / 75, (16 √6 - 6) / 75]` of NRTV
Example 22.1. -/
@[expose] noncomputable def twoLinkQuadDuopolyPrice : Fin 2 → ℝ :=
  ![(4 * Real.sqrt 6 + 36) / 75, (16 * Real.sqrt 6 - 6) / 75]

theorem ex22_1_smoothConvex :
    SmoothConvexLatencies twoLinkQuadLatency twoLinkQuadLatencyDeriv where
  zero_at_zero i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [twoLinkQuadLatency]
  monotoneOn i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · intro a ha b _ hab
      simp only [twoLinkQuadLatency, ↓reduceIte]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) (by positivity)
    · intro a _ b _ hab
      simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
      linarith
  convexOn i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨convex_Ici 0, fun a _ b _ w₁ w₂ hw₁ hw₂ hw => ?_⟩
      simp only [twoLinkQuadLatency, ↓reduceIte, smul_eq_mul]
      have hdiff : w₁ * (a ^ 2 / 3) + w₂ * (b ^ 2 / 3) - (w₁ * a + w₂ * b) ^ 2 / 3 =
          w₁ * w₂ * (a - b) ^ 2 / 3 := by
        rw [show w₁ = 1 - w₂ by linarith]
        ring
      have hnn : 0 ≤ w₁ * w₂ * (a - b) ^ 2 / 3 := by positivity
      linarith
    · refine ⟨convex_Ici 0, fun a _ b _ w₁ w₂ _ _ _ => ?_⟩
      simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte, smul_eq_mul]
      linarith
  hasDerivAt i x _ := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [twoLinkQuadLatencyDeriv, ↓reduceIte]
      have hfun : twoLinkQuadLatency 0 = fun y => (y * y) / 3 := by
        ext y; simp only [twoLinkQuadLatency, ↓reduceIte]; ring
      rw [hfun]
      convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 3) using 1
      ring
    · simp only [twoLinkQuadLatencyDeriv, one_ne_zero, ↓reduceIte]
      have hfun : twoLinkQuadLatency 1 = fun y => (2 * y) / 3 := by
        ext y; simp [twoLinkQuadLatency, one_ne_zero]
      rw [hfun]
      convert (((hasDerivAt_id' x).const_mul 2).div_const 3) using 1
      ring

private theorem ex22_1_strictMonoOn (i : Fin 2) :
    StrictMonoOn (twoLinkQuadLatency i) (Set.Ici 0) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · intro a ha b _ hab
    simp only [twoLinkQuadLatency, ↓reduceIte]
    have hsq : a ^ 2 < b ^ 2 := by nlinarith [Set.mem_Ici.mp ha]
    linarith
  · intro a _ b _ hab
    simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
    linarith

/-- Optimal social surplus `67 / 81` at `x^S = ![2 / 3, 1 / 3]` in Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_socialSurplus_opt :
    socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] = 67 / 81 := by
  simp [socialSurplus, Fin.sum_univ_two, twoLinkQuadLatency]
  norm_num

/-- Pigovian marginal-congestion tolls `![8 / 27, 2 / 9]` at `x^S = ![2 / 3, 1 / 3]` in
Example 22.1 ([OzdaglarSrikant2007], §22.2.1–22.2.2, pp. 579–581). -/
theorem ex22_1_pigovianPrice :
    pigovianPrice twoLinkQuadLatencyDeriv ![2 / 3, 1 / 3] = ![8 / 27, 2 / 9] := by
  funext i
  fin_cases i <;> simp [pigovianPrice, twoLinkQuadLatencyDeriv] <;> norm_num

/-- Unique social optimum `x^S = ![2 / 3, 1 / 3]` in Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_isSocialOptimum :
    IsSocialOptimum 1 1 twoLinkQuadLatency ![2 / 3, 1 / 3] ∧
      ∀ y, IsSocialOptimum 1 1 twoLinkQuadLatency y → y = ![2 / 3, 1 / 3] := by
  have hopt : IsSocialOptimum 1 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
    rw [ex22_1_smoothConvex.isSocialOptimum_iff_kkt]
    refine ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      5 / 9, by norm_num, by simp [Fin.sum_univ_two]; norm_num,
      fun i => ?_, fun i _ => ?_⟩
    · fin_cases i <;> simp [twoLinkQuadLatency, twoLinkQuadLatencyDeriv] <;> norm_num
    · fin_cases i <;> simp [twoLinkQuadLatency, twoLinkQuadLatencyDeriv] <;> norm_num
  refine ⟨hopt, fun y hy => ?_⟩
  have hge : (67 : ℝ) / 81 ≤ socialSurplus 1 twoLinkQuadLatency y := by
    rw [← ex22_1_socialSurplus_opt]
    exact hy.2 ![2 / 3, 1 / 3] hopt.1
  have hid : 67 / 81 - socialSurplus 1 twoLinkQuadLatency y =
      (5 / 9) * (1 - y 0 - y 1) + (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 +
        (2 / 3) * (y 1 - 1 / 3) ^ 2 := by
    simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    ring
  have hysum : y 0 + y 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hy.1.2
  have hy0 : 0 ≤ y 0 := hy.1.1 0
  have hterm0 : 0 ≤ (5 / 9 : ℝ) * (1 - y 0 - y 1) := by linarith
  have hterm1 : 0 ≤ (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 := by positivity
  have hterm2 : 0 ≤ (2 / 3 : ℝ) * (y 1 - 1 / 3) ^ 2 := by positivity
  have hsq0 : (y 0 - 2 / 3) ^ 2 = 0 := by nlinarith
  have hsq1 : (y 1 - 1 / 3) ^ 2 = 0 := by nlinarith
  have heq0 : y 0 = 2 / 3 := by nlinarith [sq_eq_zero_iff.mp hsq0]
  have heq1 : y 1 = 1 / 3 := by nlinarith [sq_eq_zero_iff.mp hsq1]
  funext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simpa only [Matrix.cons_val_zero] using heq0
  · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using heq1

private theorem sqrt_pow_three {c : ℝ} (hc : 0 ≤ c) : Real.sqrt c ^ 3 = c * Real.sqrt c := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hc]

private theorem sqrt_three_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  have hlo : (173 / 100 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 3 < 174 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hlo, hhi⟩

private theorem sqrt_six_bounds : (244 : ℝ) / 100 < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 := by
  have hlo : (244 / 100 : ℝ) < Real.sqrt 6 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 6 < 245 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hlo, hhi⟩

/-- Unpriced Wardrop equilibrium `x^{WE} = ![√3 - 1, 2 - √3]` in Example 22.1 and its uniqueness
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_isPricedWardrop_unpriced :
    IsPricedWardrop 1 1 twoLinkQuadLatency 0 twoLinkQuadUnpricedFlow ∧
      ∀ y, IsPricedWardrop 1 1 twoLinkQuadLatency 0 y → y = twoLinkQuadUnpricedFlow := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  have heq_lat : twoLinkQuadLatency 0 (Real.sqrt 3 - 1) =
      twoLinkQuadLatency 1 (2 - Real.sqrt 3) := by
    simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    nlinarith [h3sq]
  have hsum : ∑ i : Fin 2, twoLinkQuadUnpricedFlow i = 1 := by
    simp only [Fin.sum_univ_two, twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hw : IsPricedWardrop 1 1 twoLinkQuadLatency 0 twoLinkQuadUnpricedFlow :=
    isPricedWardrop_of_effectiveCost_eq (K := 2 * (2 - Real.sqrt 3) / 3)
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith,
        hsum.le⟩
      (fun k => by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one,
            Pi.zero_apply, add_zero]
        · rw [heq_lat]; simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
        · simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte])
      (by linarith) (fun _ => hsum)
  exact ⟨hw, fun y hy => hy.eq_of_strictMonoOn ex22_1_strictMonoOn hw⟩

/-- Numerical bounds and strict suboptimality of the unpriced Wardrop flow in Example 22.1:
`0.73 < x^{WE}_0 < 0.74`, `0.26 < x^{WE}_1 < 0.27`, `x^S_0 < x^{WE}_0`, and
`S(x^{WE}) < S(x^S) = 67 / 81` ([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_unpriced_bounds :
    (73 : ℝ) / 100 < twoLinkQuadUnpricedFlow 0 ∧ twoLinkQuadUnpricedFlow 0 < 74 / 100 ∧
      (26 : ℝ) / 100 < twoLinkQuadUnpricedFlow 1 ∧ twoLinkQuadUnpricedFlow 1 < 27 / 100 ∧
      (2 : ℝ) / 3 < twoLinkQuadUnpricedFlow 0 ∧
      socialSurplus 1 twoLinkQuadLatency twoLinkQuadUnpricedFlow <
        socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsurp_we : socialSurplus 1 twoLinkQuadLatency twoLinkQuadUnpricedFlow =
      (2 * Real.sqrt 3 - 1) / 3 := by
    simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadUnpricedFlow,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    nlinarith [h3sq, sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 3)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]; linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]; linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
  · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero]; linarith
  · rw [hsurp_we, ex22_1_socialSurplus_opt]
    have hsq_lt : (27 * Real.sqrt 3) ^ 2 < 47 ^ 2 := by nlinarith [h3sq]
    have hlt : 27 * Real.sqrt 3 < 47 := by nlinarith [Real.sqrt_nonneg 3]
    linarith

/-- Monopoly Equilibrium characterization in Example 22.1: `p^{ME} = ![23 / 27, 7 / 9]`,
`x^{ME} = ![2 / 3, 1 / 3]`, zero consumer surplus, and full efficiency `67 / 81`
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_monopoly_properties :
    (∃ p : Fin 2 → ℝ, IsMonopolyEquilibrium 1 1 twoLinkQuadLatency p ![2 / 3, 1 / 3]) ∧
      ∀ p : Fin 2 → ℝ, IsMonopolyEquilibrium 1 1 twoLinkQuadLatency p ![2 / 3, 1 / 3] →
        p 0 = 23 / 27 ∧ p 1 = 7 / 9 ∧
        consumerSurplus 1 twoLinkQuadLatency p ![2 / 3, 1 / 3] = 0 ∧
        monopolyProfit p ![2 / 3, 1 / 3] = 67 / 81 := by
  have hex := (exists_isMonopolyEquilibrium_iff_isSocialOptimum (d := 1) (R := 1) zero_le_one
    ex22_1_smoothConvex.zero_at_zero).mpr ex22_1_isSocialOptimum.1
  have hlat0 : ∀ k, 0 ≤ twoLinkQuadLatency k 0 := fun k => (ex22_1_smoothConvex.zero_at_zero k).ge
  refine ⟨hex, fun p hme => ?_⟩
  have hp0 := hme.price_eq_sub_latency hlat0 (i := 0) (by simp)
  have hp1 := hme.price_eq_sub_latency hlat0 (i := 1) (by simp)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte,
    one_ne_zero] at hp0 hp1
  exact ⟨by rw [hp0]; norm_num, by rw [hp1]; norm_num, hme.consumerSurplus_eq_zero hlat0,
    (hme.monopolyProfit_eq_socialSurplus hlat0).trans ex22_1_socialSurplus_opt⟩

/-- **Duopoly Oligopoly Equilibrium of NRTV Example 22.1** ([OzdaglarSrikant2007], §22.2.1, p. 580):
with each link controlled by an independent provider (`owner = id`), `(twoLinkQuadDuopolyPrice,
twoLinkQuadDuopolyFlow)` is a pure-strategy Oligopoly Equilibrium satisfying Eq. (22.27). -/
theorem ex22_1_duopoly_isOligopolyEquilibrium :
    IsOligopolyEquilibrium 1 1 twoLinkQuadLatency id
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow := by
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  set a : ℝ := (2 * Real.sqrt 6 - 2) / 5
  set b : ℝ := (7 - 2 * Real.sqrt 6) / 5
  set p0 : ℝ := (4 * Real.sqrt 6 + 36) / 75
  set p1 : ℝ := (16 * Real.sqrt 6 - 6) / 75
  have hab : a + b = 1 := by simp only [a, b]; ring
  have ha_quad : 5 * a ^ 2 + 4 * a - 4 = 0 := by simp only [a]; nlinarith [h6sq]
  have hp0_eq : p0 = 2 / 3 * a * (a + 1) := by simp only [p0, a]; nlinarith [h6sq]
  have hp1_eq : p1 = 2 / 3 * b * (a + 1) := by simp only [p1, a, b]; nlinarith [h6sq]
  have ha_pos : 0 < a := by simp only [a]; linarith
  have hb_pos : 0 < b := by simp only [b]; linarith
  have hp0_pos : 0 < p0 := by simp only [p0]; linarith
  have hp1_pos : 0 < p1 := by simp only [p1]; linarith
  have heff_eq : a ^ 2 / 3 + p0 = 2 * b / 3 + p1 := by nlinarith [hab, ha_quad, hp0_eq, hp1_eq]
  have heff_lt : 2 * b / 3 + p1 < 1 := by simp only [b, p1]; linarith
  have hsum : ∑ i : Fin 2, twoLinkQuadDuopolyFlow i = 1 := by
    simpa only [Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hab
  have hw : IsPricedWardrop 1 1 twoLinkQuadLatency
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow :=
    isPricedWardrop_of_effectiveCost_eq (K := 2 * b / 3 + p1)
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadDuopolyFlow, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact ha_pos.le
        · exact hb_pos.le,
        hsum.le⟩
      (fun k => by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadDuopolyFlow, twoLinkQuadDuopolyPrice, Matrix.cons_val_zero,
            Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
        · exact heff_eq
        · rfl)
      heff_lt.le (fun _ => hsum)
  refine ⟨fun i => ?_, hw, fun s p' x' hp'0 hp'other hw' => ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp only [twoLinkQuadDuopolyPrice, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hp0_pos.le
    · exact hp1_pos.le
  · have hsum' : x' 0 + x' 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hw'.1.2
    rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · have hflt : (Finset.univ.filter fun k : Fin 2 => id k = (0 : Fin 2)) = {0} := by decide
      simp only [providerProfit, hflt, Finset.sum_singleton, twoLinkQuadDuopolyPrice,
        twoLinkQuadDuopolyFlow, Matrix.cons_val_zero]
      change p' 0 * x' 0 ≤ p0 * a
      rcases (hw'.1.1 0).eq_or_lt with h0 | hpos0
      · rw [← h0, mul_zero]; exact mul_nonneg hp0_pos.le ha_pos.le
      · have hp'1 : p' 1 = p1 := hp'other 1 (by decide)
        have hward := hw'.2.1 0 1 hpos0
        simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'1] at hward
        have hle_p : p' 0 ≤ 2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3 := by linarith
        have hprof_le : p' 0 * x' 0 ≤ (2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) * x' 0 :=
          mul_le_mul_of_nonneg_right hle_p hpos0.le
        have hcubic : p0 * a - (2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) * x' 0 =
            (x' 0 - a) ^ 2 * (x' 0 + 2 * a + 2) / 3 := by
          have hp0_val : p0 = 2 * (1 - a) / 3 + p1 - a ^ 2 / 3 := by linarith [hab, heff_eq]
          have hlin : p1 = a ^ 2 + 4 * a / 3 - 2 / 3 := by nlinarith [hab, ha_quad, hp1_eq]
          rw [hp0_val, hlin]
          ring
        have hnn : 0 ≤ (x' 0 - a) ^ 2 * (x' 0 + 2 * a + 2) / 3 := by
          have hx0 := hw'.1.1 0
          positivity
        linarith
    · have hflt : (Finset.univ.filter fun k : Fin 2 => id k = (1 : Fin 2)) = {1} := by decide
      simp only [providerProfit, hflt, Finset.sum_singleton, twoLinkQuadDuopolyPrice,
        twoLinkQuadDuopolyFlow, Matrix.cons_val_one]
      change p' 1 * x' 1 ≤ p1 * b
      rcases (hw'.1.1 1).eq_or_lt with h1 | hpos1
      · rw [← h1, mul_zero]; exact mul_nonneg hp1_pos.le hb_pos.le
      · have hp'0 : p' 0 = p0 := hp'other 0 (by decide)
        have hward := hw'.2.1 1 0 hpos1
        simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'0] at hward
        have hx'0_le : x' 0 ^ 2 ≤ (1 - x' 1) ^ 2 :=
          pow_le_pow_left₀ (hw'.1.1 0) (by linarith) 2
        have hle_p : p' 1 ≤ (1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3 := by linarith
        have hprof_le : p' 1 * x' 1 ≤ ((1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) * x' 1 :=
          mul_le_mul_of_nonneg_right hle_p hpos1.le
        have hcubic : p1 * b - ((1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) * x' 1 =
            (x' 1 - b) ^ 2 * (4 - 2 * b - x' 1) / 3 := by
          have hp1_val : p1 = (1 - b) ^ 2 / 3 + p0 - 2 * b / 3 := by
            have h1b : 1 - b = a := by linarith [hab]
            rw [h1b]
            linarith [heff_eq]
          have hlin : p0 = 8 * b / 3 - b ^ 2 - 1 / 3 := by nlinarith [hab, ha_quad, hp0_eq]
          rw [hp1_val, hlin]
          ring
        have hx'1_le1 : x' 1 ≤ 1 := by linarith [hw'.1.1 0]
        have hfac_pos : 0 ≤ 4 - 2 * b - x' 1 := by linarith
        have hnn : 0 ≤ (x' 1 - b) ^ 2 * (4 - 2 * b - x' 1) / 3 := by positivity
        linarith

/-- Duopoly Eq. (22.27) markup identity in Example 22.1 ([OzdaglarSrikant2007], §22.2.1 & §22.2.4,
pp. 580, 583). -/
theorem ex22_1_duopoly_markup (i : Fin 2) :
    twoLinkQuadDuopolyPrice i = twoLinkQuadDuopolyFlow i *
      (twoLinkQuadLatencyDeriv 0 (twoLinkQuadDuopolyFlow 0) +
        twoLinkQuadLatencyDeriv 1 (twoLinkQuadDuopolyFlow 1)) := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ex22_1_duopoly_isOligopolyEquilibrium.price_eq_two_link_markup ex22_1_smoothConvex
    ⟨0, by
      simp only [twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero]
      nlinarith⟩ ?_
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
      Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero] <;>
    nlinarith [h6sq]

/-- Strictly positive consumer surplus at the duopoly equilibrium of Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_consumerSurplus_pos :
    0 < consumerSurplus 1 twoLinkQuadLatency twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := sqrt_pow_three (by norm_num)
  simp only [consumerSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [h6sq, h6cube]

/-- Strict inefficiency of the duopoly equilibrium relative to the social optimum (and monopoly)
in Example 22.1 ([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_surplus_lt_opt :
    socialSurplus 1 twoLinkQuadLatency twoLinkQuadDuopolyFlow <
      socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := sqrt_pow_three (by norm_num)
  rw [ex22_1_socialSurplus_opt]
  simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [h6sq, h6cube]

/-- Numerical interval bounds for the duopoly equilibrium flow and prices of Example 22.1
([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_bounds :
    (57 : ℝ) / 100 < twoLinkQuadDuopolyFlow 0 ∧ twoLinkQuadDuopolyFlow 0 < 59 / 100 ∧
      (41 : ℝ) / 100 < twoLinkQuadDuopolyFlow 1 ∧ twoLinkQuadDuopolyFlow 1 < 43 / 100 ∧
      (60 : ℝ) / 100 < twoLinkQuadDuopolyPrice 0 ∧ twoLinkQuadDuopolyPrice 0 < 62 / 100 ∧
      (43 : ℝ) / 100 < twoLinkQuadDuopolyPrice 1 ∧ twoLinkQuadDuopolyPrice 1 < 45 / 100 := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [twoLinkQuadDuopolyFlow, twoLinkQuadDuopolyPrice, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    linarith

end Example22_1

/-! ### 2. Unbounded elastic inefficiency without concave marginal utility (§22.2.6, p. 585) -/

section ElasticNonConcaveDeriv

/-- Smooth strictly increasing, strictly concave utility `u(x) = 1 - (1 + x)⁻¹ + (1 / 8) log(1 + x)`
on `[0, ∞)` whose marginal utility `u'` is strictly convex rather than concave. -/
@[expose] noncomputable def nonConcaveDerivUtility (x : ℝ) : ℝ :=
  1 - (1 + x)⁻¹ + (1 / 8) * Real.log (1 + x)

/-- Marginal utility `u'(x) = (1 + x)⁻² + (1 / 8) (1 + x)⁻¹` of `nonConcaveDerivUtility`. -/
@[expose] noncomputable def nonConcaveDerivUtilityDeriv (x : ℝ) : ℝ :=
  (1 + x)⁻¹ ^ 2 + (1 / 8) * (1 + x)⁻¹

/-- `nonConcaveDerivUtility` vanishes at `0`. -/
@[simp]
theorem nonConcaveDerivUtility_zero : nonConcaveDerivUtility 0 = 0 := by
  simp [nonConcaveDerivUtility]

/-- Derivative certificate linking `nonConcaveDerivUtility` and `nonConcaveDerivUtilityDeriv` on
`[0, ∞)`. -/
theorem hasDerivAt_nonConcaveDerivUtility {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt nonConcaveDerivUtility (nonConcaveDerivUtilityDeriv x) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hadd : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  have hinv : HasDerivAt (fun y : ℝ => (1 + y)⁻¹) (-(1 / (1 + x) ^ 2)) x := by
    simpa only [neg_div] using hadd.fun_inv h1x
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := hadd.log h1x
  have hcomb : HasDerivAt (fun y : ℝ => 1 - (1 + y)⁻¹ + (1 / 8) * Real.log (1 + y))
      (0 - -(1 / (1 + x) ^ 2) + (1 / 8) * (1 / (1 + x))) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_sub hinv).fun_add (hlog.const_mul (1 / 8))
  have hder : 0 - -(1 / (1 + x) ^ 2) + (1 / 8) * (1 / (1 + x)) =
      nonConcaveDerivUtilityDeriv x := by
    unfold nonConcaveDerivUtilityDeriv
    field_simp [h1x]
    ring
  rw [hder] at hcomb
  exact hcomb

private theorem strictAntiOn_nonConcaveDerivUtilityDeriv :
    StrictAntiOn nonConcaveDerivUtilityDeriv (Set.Ici 0) := by
  intro a ha b hb hab
  have ha1 : 0 < 1 + a := by linarith [Set.mem_Ici.mp ha]
  have hb1 : 0 < 1 + b := by linarith [Set.mem_Ici.mp hb]
  have hinv : (1 + b)⁻¹ < (1 + a)⁻¹ := inv_strictAnti₀ ha1 (by linarith)
  have hinv_pos : 0 < (1 + b)⁻¹ := inv_pos.mpr hb1
  unfold nonConcaveDerivUtilityDeriv
  nlinarith

theorem nonConcaveDerivUtility_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtility := by
  have hcont : ContinuousOn nonConcaveDerivUtility (Set.Ici 0) := fun x hx =>
    (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) hcont ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv,
    (hasDerivAt_nonConcaveDerivUtility hy.le).deriv]
  exact strictAntiOn_nonConcaveDerivUtilityDeriv hx.le hy.le hxy

theorem nonConcaveDerivUtility_strictMonoOn :
    StrictMonoOn nonConcaveDerivUtility (Set.Ici 0) := by
  have hcont : ContinuousOn nonConcaveDerivUtility (Set.Ici 0) := fun x hx =>
    (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun x hx => ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv]
  unfold nonConcaveDerivUtilityDeriv
  have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  positivity

theorem not_concaveOn_nonConcaveDerivUtilityDeriv :
    ¬ ConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtilityDeriv := by
  intro hconc
  have hmid := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, nonConcaveDerivUtilityDeriv] at hmid
  norm_num at hmid

/-- **Unbounded elastic-traffic inefficiency without concave `u'`** ([OzdaglarSrikant2007], §22.2.6,
p. 585): for every `ε > 0`, there exist `δ > 0`, a single-link linear latency `l(x) = δ x`
satisfying `SmoothConvexLatencies`, a pure-strategy elastic Oligopoly Equilibrium `(p, x)`, and an
elastic social optimum `xS` for the smooth strictly increasing, strictly concave utility
`nonConcaveDerivUtility` such that `0 < S_u(xS)` and `S_u(x) < ε * S_u(xS)`. -/
theorem elasticNonConcaveDeriv_efficiency_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (_ : 0 < δ) (p x xS : Fin 1 → ℝ),
      SmoothConvexLatencies (fun (_ : Fin 1) t => δ * t) (fun (_ : Fin 1) _ => δ) ∧
      IsElasticOligopolyEquilibrium nonConcaveDerivUtilityDeriv (fun _ t => δ * t) p x ∧
      IsElasticSocialOptimum nonConcaveDerivUtility (fun _ t => δ * t) xS ∧
      0 < elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) xS ∧
      elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) x <
        ε * elasticSocialSurplus nonConcaveDerivUtility (fun _ t => δ * t) xS := by
  let A : ℝ := 2 / ε + 1
  have hA : 0 < A := by positivity
  let δ : ℝ := min (1 / 8) (Real.exp (-16 * A))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_exp : δ ≤ Real.exp (-16 * A) := min_le_right _ _
  have hlat : SmoothConvexLatencies (fun (_ : Fin 1) t => δ * t) (fun (_ : Fin 1) _ => δ) :=
    { zero_at_zero := fun _ => mul_zero δ
      monotoneOn := fun _ _ _ _ _ hab => mul_le_mul_of_nonneg_left hab hδ_pos.le
      convexOn := fun _ =>
        ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by simp only [smul_eq_mul]; linarith⟩
      hasDerivAt := fun _ t _ => by simpa only [mul_one] using (hasDerivAt_id' t).const_mul δ }
  -- Step 1: maximize monopolist profit `prof(t) = t * (u'(t) - δ t)` on `[0, 9 / 7]`.
  let prof : ℝ → ℝ := fun t => t * (nonConcaveDerivUtilityDeriv t - δ * t)
  have hprof_cont : ContinuousOn prof (Set.Icc 0 (9 / 7)) := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd_cont : ContinuousAt nonConcaveDerivUtilityDeriv t := by
      unfold nonConcaveDerivUtilityDeriv
      fun_prop (disch := assumption)
    exact (continuousAt_id.mul
      (hd_cont.sub (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  obtain ⟨x0, hx0_mem, hx0_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num, by norm_num⟩ hprof_cont
  -- Show `t * u'(t)` is antitone on `[9 / 7, ∞)`, so `x0` is a global maximizer on `[0, ∞)`.
  have hprof0_anti : AntitoneOn (fun t => t * nonConcaveDerivUtilityDeriv t) (Set.Ici (9 / 7)) := by
    have hdiff : ∀ t ∈ Set.Ici (9 / 7 : ℝ), HasDerivAt (fun z => z * nonConcaveDerivUtilityDeriv z)
        ((9 - 7 * t) / (8 * (1 + t) ^ 3)) t := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
      have hadd : HasDerivAt (fun z : ℝ => 1 + z) 1 t := (hasDerivAt_id' t).const_add 1
      have hinv : HasDerivAt (fun z : ℝ => (1 + z)⁻¹) (-(1 / (1 + t) ^ 2)) t := by
        simpa only [neg_div] using hadd.fun_inv h1t
      have hinv2 : HasDerivAt (fun z : ℝ => (1 + z)⁻¹ ^ 2)
          (2 * (1 + t)⁻¹ ^ (2 - 1) * -(1 / (1 + t) ^ 2)) t := hinv.pow 2
      have hu' : HasDerivAt nonConcaveDerivUtilityDeriv
          (2 * (1 + t)⁻¹ ^ (2 - 1) * -(1 / (1 + t) ^ 2) + (1 / 8) * -(1 / (1 + t) ^ 2)) t :=
        hinv2.fun_add (hinv.const_mul (1 / 8))
      have hmul := (hasDerivAt_id' t).fun_mul hu'
      have hder : 1 * nonConcaveDerivUtilityDeriv t +
          t * (2 * (1 + t)⁻¹ ^ (2 - 1) * -(1 / (1 + t) ^ 2) + (1 / 8) * -(1 / (1 + t) ^ 2)) =
          (9 - 7 * t) / (8 * (1 + t) ^ 3) := by
        unfold nonConcaveDerivUtilityDeriv
        rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one]
        field_simp [h1t]
        ring
      rwa [hder] at hmul
    refine antitoneOn_of_deriv_nonpos (convex_Ici (9 / 7))
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hdiff t ht.le).deriv]
    have ht' : (9 / 7 : ℝ) < t := Set.mem_Ioi.mp ht
    have hden : 0 < 8 * (1 + t) ^ 3 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hx0_global : ∀ t : ℝ, 0 ≤ t → prof t ≤ prof x0 := by
    intro t ht
    rcases le_or_gt t (9 / 7) with hle | hgt
    · exact hx0_max ⟨ht, hle⟩
    · have h1 : t * nonConcaveDerivUtilityDeriv t ≤
          (9 / 7 : ℝ) * nonConcaveDerivUtilityDeriv (9 / 7) :=
        hprof0_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt.le
      have h2 : δ * (9 / 7 : ℝ) ^ 2 ≤ δ * t ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hδ_pos.le
      have h3 : prof t ≤ prof (9 / 7) := by dsimp only [prof]; nlinarith
      exact h3.trans (hx0_max ⟨by norm_num, le_rfl⟩)
  have hprof_pos : 0 < prof x0 := by
    have h1 : prof 1 ≤ prof x0 := hx0_max ⟨by norm_num, by norm_num⟩
    have hprof1 : 0 < prof 1 := by
      dsimp only [prof, nonConcaveDerivUtilityDeriv]
      norm_num at hδ_le8 ⊢
      linarith
    linarith
  have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_mem.1 fun hz => by
    rw [← hz] at hprof_pos; simp only [prof, zero_mul, lt_self_iff_false] at hprof_pos
  let p0 : ℝ := nonConcaveDerivUtilityDeriv x0 - δ * x0
  have hp0_pos : 0 < p0 := pos_of_mul_pos_right hprof_pos hx0_pos.le
  have hoe : IsElasticOligopolyEquilibrium nonConcaveDerivUtilityDeriv
      (fun (_ : Fin 1) t => δ * t) (fun _ => p0) (fun _ => x0) := by
    refine ⟨fun _ => hp0_pos.le,
      ⟨fun _ => hx0_pos.le, fun _ _ => by simp only [Fin.sum_univ_one, p0]; ring,
        fun _ => by simp only [Fin.sum_univ_one, p0]; linarith⟩,
      fun i p' x' _ hw' => ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rcases (hw'.1 0).eq_or_lt with hz | hx'pos
    · rw [← hz, mul_zero]; exact mul_nonneg hp0_pos.le hx0_pos.le
    · have heff := hw'.2.1 0 hx'pos
      simp only [Function.update_self, Fin.sum_univ_one] at heff
      have hp'eq : p' = nonConcaveDerivUtilityDeriv (x' 0) - δ * x' 0 := by linarith
      rw [hp'eq]
      have hglob := hx0_global (x' 0) hx'pos.le
      dsimp only [prof] at hglob
      dsimp only [p0]
      linarith
  -- Step 2: construct the elastic social optimum `yS` via IVT on `u'(y) - 2 δ y = 0`.
  let g : ℝ → ℝ := fun y => nonConcaveDerivUtilityDeriv y - 2 * δ * y
  have hg_cont : ContinuousOn g (Set.Icc 0 (2 / δ)) := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hd_cont : ContinuousAt nonConcaveDerivUtilityDeriv t := by
      unfold nonConcaveDerivUtilityDeriv
      fun_prop (disch := assumption)
    exact (hd_cont.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hg0 : 0 ≤ g 0 := by dsimp only [g, nonConcaveDerivUtilityDeriv]; norm_num
  have hg_hi : g (2 / δ) ≤ 0 := by
    have h2δ : (0 : ℝ) ≤ 2 / δ := by positivity
    have hle : nonConcaveDerivUtilityDeriv (2 / δ) ≤ nonConcaveDerivUtilityDeriv 0 :=
      (strictAntiOn_nonConcaveDerivUtilityDeriv.antitoneOn) le_rfl h2δ h2δ
    have h0 : nonConcaveDerivUtilityDeriv 0 = 9 / 8 := by
      unfold nonConcaveDerivUtilityDeriv; norm_num
    have hmul : 2 * δ * (2 / δ) = 4 := by field_simp [hδ_pos.ne']; ring
    dsimp only [g]
    linarith
  obtain ⟨yS, hyS_mem, hyS_eq⟩ := isPreconnected_Icc.intermediate_value₂ (g := fun _ => (0 : ℝ))
    ⟨by positivity, le_rfl⟩ ⟨le_rfl, by positivity⟩ hg_cont continuousOn_const hg_hi hg0
  have hyS_opt : IsElasticSocialOptimum nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => yS) := by
    refine ⟨fun _ => hyS_mem.1, fun y hy => ?_⟩
    simp only [elasticSocialSurplus, Fin.sum_univ_one]
    have hu_tan : nonConcaveDerivUtility (y 0) ≤ nonConcaveDerivUtility yS +
        nonConcaveDerivUtilityDeriv yS * (y 0 - yS) :=
      nonConcaveDerivUtility_strictConcaveOn.concaveOn.le_add_mul_of_hasDerivWithinAt
        (Set.mem_Ici.mpr hyS_mem.1) (Set.mem_Ici.mpr (hy 0))
        (hasDerivAt_nonConcaveDerivUtility hyS_mem.1).hasDerivWithinAt
    have hsq : 0 ≤ δ * (y 0 - yS) ^ 2 := mul_nonneg hδ_pos.le (sq_nonneg _)
    have heq' : nonConcaveDerivUtilityDeriv yS = 2 * δ * yS := by dsimp only [g] at hyS_eq; linarith
    rw [heq'] at hu_tan
    nlinarith
  -- Step 3: compare `S(x0) < 2` with `S(yS) ≥ S(1 / √δ) > 2 / ε`.
  have hSx0_lt : elasticSocialSurplus nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => x0) < 2 := by
    simp only [elasticSocialSurplus, Fin.sum_univ_one]
    have hu_le : nonConcaveDerivUtility x0 ≤ nonConcaveDerivUtility (9 / 7) :=
      nonConcaveDerivUtility_strictMonoOn.monotoneOn hx0_mem.1 (by norm_num) hx0_mem.2
    have hlog_le : Real.log (1 + 9 / 7 : ℝ) ≤ (1 + 9 / 7 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hquad_nn : 0 ≤ δ * x0 * x0 := by positivity
    unfold nonConcaveDerivUtility at hu_le ⊢
    norm_num at hu_le hlog_le
    linarith
  have hSyS_gt : 2 / ε <
      elasticSocialSurplus nonConcaveDerivUtility
        (fun (_ : Fin 1) t => δ * t) (fun _ => yS) := by
    let yTest : ℝ := 1 / Real.sqrt δ
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    have htest_le : elasticSocialSurplus nonConcaveDerivUtility
          (fun (_ : Fin 1) t => δ * t) (fun _ => yTest) ≤
        elasticSocialSurplus nonConcaveDerivUtility
          (fun (_ : Fin 1) t => δ * t) (fun _ => yS) :=
      hyS_opt.2 (fun _ => yTest) fun _ => by positivity
    have hsqrt_le : Real.sqrt δ ≤ Real.exp (-8 * A) := by
      rw [Real.sqrt_le_iff]
      refine ⟨(Real.exp_pos _).le, ?_⟩
      calc δ ≤ Real.exp (-16 * A) := hδ_exp
        _ = Real.exp (-8 * A) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_le_y : Real.exp (8 * A) ≤ yTest := by
      dsimp only [yTest]
      rw [le_div_iff₀ hsqrt_pos]
      calc Real.exp (8 * A) * Real.sqrt δ ≤ Real.exp (8 * A) * Real.exp (-8 * A) :=
            mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hlog_gt : 8 * A < Real.log (1 + yTest) := by
      have h1 : Real.exp (8 * A) < 1 + yTest := by linarith
      calc 8 * A = Real.log (Real.exp (8 * A)) := (Real.log_exp _).symm
        _ < Real.log (1 + yTest) := Real.log_lt_log (Real.exp_pos _) h1
    have hinv_lt : (1 + yTest)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (8 * A)])
    have hquad_eq : δ * yTest * yTest = 1 := by
      dsimp only [yTest]
      have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
      field_simp [hsqrt_pos.ne']
      linarith
    have htest_gt : 2 / ε <
        elasticSocialSurplus nonConcaveDerivUtility
          (fun (_ : Fin 1) t => δ * t) (fun _ => yTest) := by
      simp only [elasticSocialSurplus, Fin.sum_univ_one, nonConcaveDerivUtility]
      rw [hquad_eq]
      dsimp only [A] at hlog_gt
      linarith
    linarith
  have hSyS_pos : 0 < elasticSocialSurplus nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => yS) :=
    lt_trans (by positivity) hSyS_gt
  have hmul_lt : 2 <
      ε * elasticSocialSurplus nonConcaveDerivUtility
        (fun (_ : Fin 1) t => δ * t) (fun _ => yS) := by
    have h1 := mul_lt_mul_of_pos_left hSyS_gt hε
    rwa [mul_div_cancel₀ _ hε.ne'] at h1
  exact ⟨δ, hδ_pos, fun _ => p0, fun _ => x0, fun _ => yS, hlat, hoe, hyS_opt, hSyS_pos,
    hSx0_lt.trans hmul_lt⟩

end ElasticNonConcaveDeriv

/-! ### 3. Parallel-serial unbounded inefficiency when `l_i(0) > 0` (§22.2.6, p. 586) -/

section ParallelSerialPosBase

/-- Serial link index type for the nonzero-base-latency parallel-serial family: `(m + 4)^2`
zero-latency links on path `0` and `1` link on path `1`. -/
abbrev SerialPosBaseLink (m : ℕ) (i : Fin 2) : Type :=
  Fin (if i = 0 then (m + 4) ^ 2 else 1)

instance (m : ℕ) (i : Fin 2) : Nonempty (SerialPosBaseLink m i) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact ⟨⟨0, by positivity⟩⟩
  · exact inferInstance

/-- Latency functions with positive zero-flow latency `l₁(0) = 1 - 3 / (m + 4) > 0` on path `1`
and identically zero latency on path `0` ([OzdaglarSrikant2007], §22.2.6, p. 586). -/
@[expose] noncomputable def serialPosBaseLatency (m : ℕ) (i : Fin 2)
    (_ : SerialPosBaseLink m i) (u : ℝ) : ℝ :=
  if i = 0 then 0 else (1 - 3 / ((m : ℝ) + 4)) + u / ((m : ℝ) + 4)

/-- Equilibrium link prices of the nonzero-base-latency parallel-serial family. -/
@[expose] noncomputable def serialPosBasePrice (m : ℕ) (i : Fin 2)
    (_ : SerialPosBaseLink m i) : ℝ :=
  let k : ℝ := (m : ℝ) + 4
  if i = 0 then (k - 1) / (k * (k ^ 2 + 2)) else (k ^ 2 - k + 3) / (k * (k ^ 2 + 2))

/-- Equilibrium path flows of the nonzero-base-latency parallel-serial family. -/
@[expose] noncomputable def serialPosBaseFlow (m : ℕ) (i : Fin 2) : ℝ :=
  let k : ℝ := (m : ℝ) + 4
  if i = 0 then (k - 1) / (k ^ 2 + 2) else (k ^ 2 - k + 3) / (k ^ 2 + 2)

private theorem serialPosBase_pathLatency_zero (m : ℕ) (u : ℝ) :
    serialPathLatency (serialPosBaseLatency m) 0 u = 0 := by
  simp [serialPathLatency, SerialPosBaseLink, serialPosBaseLatency]

private theorem serialPosBase_pathLatency_one (m : ℕ) (u : ℝ) :
    serialPathLatency (serialPosBaseLatency m) 1 u =
      (1 - 3 / ((m : ℝ) + 4)) + u / ((m : ℝ) + 4) := by
  simp [serialPathLatency, SerialPosBaseLink, serialPosBaseLatency]

private theorem serialPosBase_pathPrice_zero (m : ℕ) :
    serialPathPrice (serialPosBasePrice m) 0 =
      ((m : ℝ) + 4) * (((m : ℝ) + 4) - 1) / (((m : ℝ) + 4) ^ 2 + 2) := by
  have hk : ((m : ℝ) + 4) ≠ 0 := by positivity
  simp only [serialPathPrice, SerialPosBaseLink, ↓reduceIte, serialPosBasePrice,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hk]

private theorem serialPosBase_pathPrice_one (m : ℕ) :
    serialPathPrice (serialPosBasePrice m) 1 =
      (((m : ℝ) + 4) ^ 2 - ((m : ℝ) + 4) + 3) /
        (((m : ℝ) + 4) * (((m : ℝ) + 4) ^ 2 + 2)) := by
  simp [serialPathPrice, SerialPosBaseLink, serialPosBasePrice]

/-- `(serialPosBasePrice m, serialPosBaseFlow m)` is a full-demand strict oligopoly equilibrium
(`IsStrongSerialOligopolyEquilibrium`) for every `m : ℕ` despite `l₁(0) > 0`. -/
theorem serialPosBase_isStrongSerialOligopolyEquilibrium (m : ℕ) :
    IsStrongSerialOligopolyEquilibrium 1 1 (serialPosBaseLatency m)
      (serialPosBasePrice m) (serialPosBaseFlow m) := by
  set k : ℝ := (m : ℝ) + 4
  have hk4 : 4 ≤ k := by dsimp only [k]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  have hsum : ∑ i : Fin 2, serialPosBaseFlow m i = 1 := by
    simp only [Fin.sum_univ_two, serialPosBaseFlow, ↓reduceIte, one_ne_zero]
    field_simp [hk2_pos.ne']
    ring
  have heff0 : serialPathLatency (serialPosBaseLatency m) 0 (serialPosBaseFlow m 0) +
      serialPathPrice (serialPosBasePrice m) 0 = k * (k - 1) / (k ^ 2 + 2) := by
    rw [serialPosBase_pathLatency_zero, serialPosBase_pathPrice_zero, zero_add]
  have heff1 : serialPathLatency (serialPosBaseLatency m) 1 (serialPosBaseFlow m 1) +
      serialPathPrice (serialPosBasePrice m) 1 = k * (k - 1) / (k ^ 2 + 2) := by
    rw [serialPosBase_pathLatency_one, serialPosBase_pathPrice_one]
    simp only [serialPosBaseFlow, one_ne_zero, ↓reduceIte]
    field_simp [hk_pos.ne', hk2_pos.ne']
    ring
  have hc_lt_one : k * (k - 1) / (k ^ 2 + 2) < 1 := by
    rw [div_lt_one hk2_pos]
    nlinarith
  have hw : IsPricedWardrop 1 1 (serialPathLatency (serialPosBaseLatency m))
      (serialPathPrice (serialPosBasePrice m)) (serialPosBaseFlow m) :=
    isPricedWardrop_of_effectiveCost_eq
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp only [serialPosBaseFlow, ↓reduceIte, one_ne_zero]
        · exact div_nonneg (by linarith) hk2_pos.le
        · exact div_nonneg (by nlinarith) hk2_pos.le,
        hsum.le⟩
      (fun a => by rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;> assumption)
      hc_lt_one.le (fun _ => hsum)
  refine ⟨⟨fun i _ => ?_, hw, fun i j p' x' hp' hne hw' => ?_⟩, hsum⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp only [serialPosBasePrice, ↓reduceIte, one_ne_zero]
    · exact div_nonneg (by linarith) (mul_nonneg hk_pos.le hk2_pos.le)
    · exact div_nonneg (by nlinarith) (mul_nonneg hk_pos.le hk2_pos.le)
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hmul_k : k * serialPosBasePrice m 0 j = serialPosBaseFlow m 0 := by
        simp only [serialPosBasePrice, serialPosBaseFlow, ↓reduceIte]
        change k * ((k - 1) / (k * (k ^ 2 + 2))) = (k - 1) / (k ^ 2 + 2)
        field_simp [hk_pos.ne', hk2_pos.ne']
      rw [← hmul_k]
      refine mul_lt_mul_of_linear_demand_bound hk_pos (by
          simp only [serialPosBasePrice, ↓reduceIte]
          exact div_pos (by linarith) (mul_pos hk_pos hk2_pos))
        hp' hne (hw'.1.1 0) fun hx0_pos => ?_
      have hcost0 : serialPathLatency (serialPosBaseLatency m) 0 (x' 0) +
          serialPathPrice (updateSerialPrice (serialPosBasePrice m) 0 j p') 0 =
          p' + (k * (k - 1) / (k ^ 2 + 2) - serialPosBasePrice m 0 j) := by
        rw [serialPosBase_pathLatency_zero, serialPathPrice_updateSerialPrice_self_eq_sub,
          serialPosBase_pathPrice_zero, zero_add]
      have hcost1 : serialPathLatency (serialPosBaseLatency m) 1 (x' 1) +
          serialPathPrice (updateSerialPrice (serialPosBasePrice m) 0 j p') 1 =
          (1 - 3 / k) + x' 1 / k + serialPathPrice (serialPosBasePrice m) 1 := by
        rw [serialPosBase_pathLatency_one,
          serialPathPrice_updateSerialPrice_of_ne _ (by decide)]
      have hsum_le : x' 0 + x' 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hw'.1.2
      have hward := hw'.2.1 0 1 hx0_pos
      rw [hcost0, hcost1] at hward
      have hbound_div : x' 0 / k ≤ 2 * serialPosBasePrice m 0 j - p' := by
        have hstep : (1 - 3 / k) + 1 / k + serialPathPrice (serialPosBasePrice m) 1 -
            k * (k - 1) / (k ^ 2 + 2) = serialPosBasePrice m 0 j := by
          rw [serialPosBase_pathPrice_one]
          simp only [serialPosBasePrice, ↓reduceIte]
          change (1 - 3 / k) + 1 / k + (k ^ 2 - k + 3) / (k * (k ^ 2 + 2)) -
            k * (k - 1) / (k ^ 2 + 2) = (k - 1) / (k * (k ^ 2 + 2))
          field_simp [hk_pos.ne', hk2_pos.ne']
          ring
        have hdiv_le : x' 1 / k ≤ (1 - x' 0) / k :=
          div_le_div_of_nonneg_right (by linarith) hk_pos.le
        have hsplit : (1 - x' 0) / k = 1 / k - x' 0 / k := sub_div 1 (x' 0) k
        linarith
      exact (div_le_iff₀ hk_pos).mp hbound_div |>.trans_eq (mul_comm _ _)
    · have hmul_k : k * serialPosBasePrice m 1 j = serialPosBaseFlow m 1 := by
        simp only [serialPosBasePrice, serialPosBaseFlow, one_ne_zero, ↓reduceIte]
        change k * ((k ^ 2 - k + 3) / (k * (k ^ 2 + 2))) = (k ^ 2 - k + 3) / (k ^ 2 + 2)
        field_simp [hk_pos.ne', hk2_pos.ne']
      rw [← hmul_k]
      refine mul_lt_mul_of_linear_demand_bound hk_pos (by
          simp only [serialPosBasePrice, one_ne_zero, ↓reduceIte]
          exact div_pos (by nlinarith) (mul_pos hk_pos hk2_pos))
        hp' hne (hw'.1.1 1) fun hx1_pos => ?_
      have hcost0 : serialPathLatency (serialPosBaseLatency m) 0 (x' 0) +
          serialPathPrice (updateSerialPrice (serialPosBasePrice m) 1 j p') 0 =
          k * (k - 1) / (k ^ 2 + 2) := by
        rw [serialPosBase_pathLatency_zero,
          serialPathPrice_updateSerialPrice_of_ne _ (by decide), serialPosBase_pathPrice_zero,
          zero_add]
      have hcost1 : serialPathLatency (serialPosBaseLatency m) 1 (x' 1) +
          serialPathPrice (updateSerialPrice (serialPosBasePrice m) 1 j p') 1 =
          (1 - 3 / k) + x' 1 / k + p' := by
        rw [serialPosBase_pathLatency_one, serialPathPrice_updateSerialPrice_self_eq_sub,
          serialPosBase_pathPrice_one]
        simp only [serialPosBasePrice, one_ne_zero, ↓reduceIte, sub_self, add_zero]
        rfl
      have hward := hw'.2.1 1 0 hx1_pos
      rw [hcost0, hcost1] at hward
      have hbound_div : x' 1 / k ≤ 2 * serialPosBasePrice m 1 j - p' := by
        have hid : k * (k - 1) / (k ^ 2 + 2) - (1 - 3 / k) = 2 * serialPosBasePrice m 1 j := by
          simp only [serialPosBasePrice, one_ne_zero, ↓reduceIte]
          change k * (k - 1) / (k ^ 2 + 2) - (1 - 3 / k) =
            2 * ((k ^ 2 - k + 3) / (k * (k ^ 2 + 2)))
          field_simp [hk_pos.ne', hk2_pos.ne']
          ring
        linarith
      exact (div_le_iff₀ hk_pos).mp hbound_div |>.trans_eq (mul_comm _ _)

/-- **Unbounded parallel-serial strict OE inefficiency when `l_i(0) > 0`** ([OzdaglarSrikant2007],
§22.2.6, p. 586; [AcemogluOzdaglar2007JSAC]): for every `ε > 0`, there exists `m : ℕ` such that
the checked full-demand strict oligopoly equilibrium `(serialPosBasePrice m, serialPosBaseFlow m)`
(with positive zero-flow latency `l₁(0) = 1 - 3 / (m + 4) > 0`) has social surplus strictly below
`ε` times the optimal social surplus `1`. -/
theorem serialPosBase_efficiency_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ,
      0 < serialPosBaseLatency m 1 ⟨0, Nat.zero_lt_one⟩ 0 ∧
      IsStrongSerialOligopolyEquilibrium 1 1 (serialPosBaseLatency m)
        (serialPosBasePrice m) (serialPosBaseFlow m) ∧
      IsSocialOptimum 1 1 (serialPathLatency (serialPosBaseLatency m)) serialTightnessOptFlow ∧
      socialSurplus 1 (serialPathLatency (serialPosBaseLatency m)) (serialPosBaseFlow m) <
        ε * socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
          serialTightnessOptFlow := by
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  set k : ℝ := (m : ℝ) + 4
  have hk4 : 4 ≤ k := by dsimp only [k]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by linarith
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  have hbase_pos : 0 < serialPosBaseLatency m 1 ⟨0, Nat.zero_lt_one⟩ 0 := by
    simp only [serialPosBaseLatency, one_ne_zero, ↓reduceIte, zero_div, add_zero]
    rw [sub_pos, div_lt_one hk_pos]
    linarith
  have hopt_val : socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
      serialTightnessOptFlow = 1 := by
    simp [socialSurplus, serialTightnessOptFlow, serialPosBase_pathLatency_zero]
  have hopt : IsSocialOptimum 1 1 (serialPathLatency (serialPosBaseLatency m))
      serialTightnessOptFlow := by
    refine ⟨⟨fun i => by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp [serialTightnessOptFlow], by simp [serialTightnessOptFlow]⟩, fun y hy => ?_⟩
    rw [hopt_val]
    simp only [socialSurplus, Fin.sum_univ_two, serialPosBase_pathLatency_zero,
      serialPosBase_pathLatency_one]
    have hysum : y 0 + y 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hy.2
    have hlat1_nn : 0 ≤ (1 - 3 / k) + y 1 / k := by
      have h1 : 0 ≤ 1 - 3 / k := sub_nonneg.mpr ((div_le_one hk_pos).mpr (by linarith))
      have h2 : 0 ≤ y 1 / k := div_nonneg (hy.1 1) hk_pos.le
      linarith
    nlinarith [hy.1 0, hy.1 1]
  have hsurp_le : socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
      (serialPosBaseFlow m) ≤ 4 / k := by
    simp only [socialSurplus, Fin.sum_univ_two, serialPosBaseFlow, ↓reduceIte, one_ne_zero,
      serialPosBase_pathLatency_zero, serialPosBase_pathLatency_one]
    change (1 - 0) * ((k - 1) / (k ^ 2 + 2)) +
      (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
        ((k ^ 2 - k + 3) / (k ^ 2 + 2)) ≤ 4 / k
    have hx0_le : (k - 1) / (k ^ 2 + 2) ≤ 1 / k := by
      rw [div_le_div_iff₀ hk2_pos hk_pos]
      nlinarith
    have hx1_le1 : (k ^ 2 - k + 3) / (k ^ 2 + 2) ≤ 1 := by
      rw [div_le_one hk2_pos]
      linarith
    have hx1_nn : 0 ≤ (k ^ 2 - k + 3) / (k ^ 2 + 2) := div_nonneg (by nlinarith) hk2_pos.le
    have hterm1_le : (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
        ((k ^ 2 - k + 3) / (k ^ 2 + 2)) ≤ 3 / k := by
      have h1 : 1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k) ≤ 3 / k := by
        have hpos_div : 0 ≤ (k ^ 2 - k + 3) / (k ^ 2 + 2) / k := div_nonneg hx1_nn hk_pos.le
        linarith
      have h3k_nn : 0 ≤ 3 / k := by positivity
      calc (1 - ((1 - 3 / k) + (k ^ 2 - k + 3) / (k ^ 2 + 2) / k)) *
              ((k ^ 2 - k + 3) / (k ^ 2 + 2))
          ≤ (3 / k) * ((k ^ 2 - k + 3) / (k ^ 2 + 2)) := mul_le_mul_of_nonneg_right h1 hx1_nn
        _ ≤ (3 / k) * 1 := mul_le_mul_of_nonneg_left hx1_le1 h3k_nn
        _ = 3 / k := mul_one _
    have hsum_k : 1 / k + 3 / k = 4 / k := by ring
    linarith
  have hlt : 4 / k < ε := by
    rw [div_lt_iff₀ hk_pos]
    have h1 := (div_lt_iff₀ hε).mp hm
    dsimp only [k]
    nlinarith
  refine ⟨m, hbase_pos, serialPosBase_isStrongSerialOligopolyEquilibrium m, hopt, ?_⟩
  rw [hopt_val, mul_one]
  linarith

end ParallelSerialPosBase

end Cslib.GameTheory
