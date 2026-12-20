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
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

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

private theorem ex22_1_strictMonoOn (i : Fin 2) :
    StrictMonoOn (twoLinkQuadLatency i) (Set.Ici 0) := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · intro a ha b _ hab
    simp only [twoLinkQuadLatency, ↓reduceIte]
    nlinarith [Set.mem_Ici.mp ha]
  · intro a _ b _ hab
    simp only [twoLinkQuadLatency, one_ne_zero, ↓reduceIte]
    linarith

theorem ex22_1_smoothConvex :
    SmoothConvexLatencies twoLinkQuadLatency twoLinkQuadLatencyDeriv where
  zero_at_zero i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [twoLinkQuadLatency]
  monotoneOn i := (ex22_1_strictMonoOn i).monotoneOn
  convexOn i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change ConvexOn ℝ (Set.Ici 0) (fun x => x ^ 2 / 3)
      simpa [div_eq_inv_mul] using
        (convexOn_pow (𝕜 := ℝ) 2).smul (by norm_num : (0 : ℝ) ≤ (3 : ℝ)⁻¹)
    · change ConvexOn ℝ (Set.Ici 0) (fun x => 2 * x / 3)
      convert (convexOn_id (convex_Ici (0 : ℝ))).smul (by norm_num : (0 : ℝ) ≤ 2 / 3) using 1
      ext x
      simp only [id_eq, smul_eq_mul]
      ring
  hasDerivAt i x _ := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · change HasDerivAt (fun y => y ^ 2 / 3) (2 * x / 3) x
      convert (hasDerivAt_pow 2 x).div_const 3 using 1
      ring
    · change HasDerivAt (fun y => 2 * y / 3) (2 / 3) x
      convert ((hasDerivAt_id' x).const_mul 2).div_const 3 using 1
      ring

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
    have hkkt (i : Fin 2) : 1 - twoLinkQuadLatency i (![2 / 3, 1 / 3] i) -
        ![2 / 3, 1 / 3] i * twoLinkQuadLatencyDeriv i (![2 / 3, 1 / 3] i) = 5 / 9 := by
      fin_cases i <;> simp [twoLinkQuadLatency, twoLinkQuadLatencyDeriv] <;> norm_num
    rw [ex22_1_smoothConvex.isSocialOptimum_iff_kkt]
    exact ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      5 / 9, by norm_num, by simp [Fin.sum_univ_two]; norm_num,
      fun i => (hkkt i).le, fun i _ => hkkt i⟩
  refine ⟨hopt, fun y hy => ?_⟩
  have hge : (67 : ℝ) / 81 ≤ socialSurplus 1 twoLinkQuadLatency y :=
    ex22_1_socialSurplus_opt ▸ hy.2 ![2 / 3, 1 / 3] hopt.1
  have hid : 67 / 81 - socialSurplus 1 twoLinkQuadLatency y =
      (5 / 9) * (1 - y 0 - y 1) + (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 +
        (2 / 3) * (y 1 - 1 / 3) ^ 2 := by
    simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
    ring
  have hysum : y 0 + y 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hy.1.2
  have hy0 : 0 ≤ y 0 := hy.1.1 0
  have : 0 ≤ (y 0 - 2 / 3) ^ 2 * (y 0 + 4 / 3) / 3 := by positivity
  have heq0 : y 0 = 2 / 3 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y 1 - 1 / 3)]))
  have heq1 : y 1 = 1 / 3 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
  funext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heq0, heq1]

private theorem sqrt_pow_three {c : ℝ} (hc : 0 ≤ c) : Real.sqrt c ^ 3 = c * Real.sqrt c := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hc]

private theorem sqrt_three_bounds : (173 : ℝ) / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private theorem sqrt_six_bounds : (244 : ℝ) / 100 < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Unpriced Wardrop equilibrium `x^{WE} = ![√3 - 1, 2 - √3]` in Example 22.1 and its uniqueness
([OzdaglarSrikant2007], §22.2.1, p. 579). -/
theorem ex22_1_isPricedWardrop_unpriced :
    IsPricedWardrop 1 1 twoLinkQuadLatency 0 twoLinkQuadUnpricedFlow ∧
      ∀ y, IsPricedWardrop 1 1 twoLinkQuadLatency 0 y → y = twoLinkQuadUnpricedFlow := by
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_three_bounds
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
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
        · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Pi.zero_apply, add_zero,
            twoLinkQuadLatency, ↓reduceIte]
          nlinarith [h3sq]
        · simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_one, Matrix.cons_val_zero,
            Pi.zero_apply, add_zero, twoLinkQuadLatency, one_ne_zero, ↓reduceIte])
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
  rw [hsurp_we, ex22_1_socialSurplus_opt]
  simp only [twoLinkQuadUnpricedFlow, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hsq_lt : (27 * Real.sqrt 3) ^ 2 < 47 ^ 2 := by nlinarith [h3sq]
  nlinarith [Real.sqrt_nonneg 3]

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
  exact ⟨by linarith, by linarith, hme.consumerSurplus_eq_zero hlat0,
    (hme.monopolyProfit_eq_socialSurplus hlat0).trans ex22_1_socialSurplus_opt⟩

/-- **Duopoly Oligopoly Equilibrium of NRTV Example 22.1** ([OzdaglarSrikant2007], §22.2.1, p. 580):
with each link controlled by an independent provider (`owner = id`), `(twoLinkQuadDuopolyPrice,
twoLinkQuadDuopolyFlow)` is a pure-strategy Oligopoly Equilibrium satisfying Eq. (22.27). -/
theorem ex22_1_duopoly_isOligopolyEquilibrium :
    IsOligopolyEquilibrium 1 1 twoLinkQuadLatency id
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow := by
  have h6sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  set a : ℝ := (2 * Real.sqrt 6 - 2) / 5 with ha_def
  set b : ℝ := (7 - 2 * Real.sqrt 6) / 5 with hb_def
  set p0 : ℝ := (4 * Real.sqrt 6 + 36) / 75 with hp0_def
  set p1 : ℝ := (16 * Real.sqrt 6 - 6) / 75 with hp1_def
  have hab : a + b = 1 := by linarith
  have ha_quad : 5 * a ^ 2 + 4 * a - 4 = 0 := by nlinarith [h6sq]
  have hp0_eq : p0 = 2 / 3 * a * (a + 1) := by nlinarith [h6sq]
  have hp1_eq : p1 = 2 / 3 * b * (a + 1) := by nlinarith [h6sq]
  have heff_eq : a ^ 2 / 3 + p0 = 2 * b / 3 + p1 := by nlinarith [hab, ha_quad, hp0_eq, hp1_eq]
  have hsum : ∑ i : Fin 2, twoLinkQuadDuopolyFlow i = 1 := by
    simpa only [Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hab
  have hp_nn (i : Fin 2) : 0 ≤ twoLinkQuadDuopolyPrice i := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp only [twoLinkQuadDuopolyPrice, Matrix.cons_val_zero, Matrix.cons_val_one] <;> linarith
  have hw : IsPricedWardrop 1 1 twoLinkQuadLatency
      twoLinkQuadDuopolyPrice twoLinkQuadDuopolyFlow :=
    isPricedWardrop_of_effectiveCost_eq (K := 2 * b / 3 + p1)
      ⟨fun i => by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadDuopolyFlow, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          linarith,
        hsum.le⟩
      (fun k => by
        rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
          simp only [twoLinkQuadDuopolyFlow, twoLinkQuadDuopolyPrice, Matrix.cons_val_zero,
            Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
        · exact heff_eq
        · rfl)
      (by linarith) (fun _ => hsum)
  refine ⟨hp_nn, hw, fun s p' x' _ hp'other hw' => ?_⟩
  have hsum' : x' 0 + x' 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hw'.1.2
  simp only [providerProfit, id_eq, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_singleton]
  rcases (hw'.1.1 s).eq_or_lt with hs0 | hspos
  · rw [← hs0, mul_zero]
    exact mul_nonneg (hp_nn s) (hw.1.1 s)
  · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
    · change p' 0 * x' 0 ≤ p0 * a
      have hward := hw'.2.1 0 1 hspos
      simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'other 1 (by decide),
        twoLinkQuadDuopolyPrice, Matrix.cons_val_one, Matrix.cons_val_zero] at hward
      have hcubic : p0 * a - (2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) * x' 0 =
          (x' 0 - a) ^ 2 * (x' 0 + 2 * a + 2) / 3 := by
        rw [show p0 = 2 * (1 - a) / 3 + p1 - a ^ 2 / 3 by linarith [hab, heff_eq],
          show p1 = a ^ 2 + 4 * a / 3 - 2 / 3 by nlinarith [hab, ha_quad, hp1_eq]]
        ring
      nlinarith [mul_le_mul_of_nonneg_right (by linarith :
        p' 0 ≤ 2 * (1 - x' 0) / 3 + p1 - x' 0 ^ 2 / 3) hspos.le,
        mul_nonneg (sq_nonneg (x' 0 - a)) (show 0 ≤ x' 0 + 2 * a + 2 by linarith)]
    · change p' 1 * x' 1 ≤ p1 * b
      have hward := hw'.2.1 1 0 hspos
      simp only [twoLinkQuadLatency, ↓reduceIte, one_ne_zero, hp'other 0 (by decide),
        twoLinkQuadDuopolyPrice, Matrix.cons_val_zero] at hward
      have hcubic : p1 * b - ((1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) * x' 1 =
          (x' 1 - b) ^ 2 * (4 - 2 * b - x' 1) / 3 := by
        rw [show p1 = (1 - b) ^ 2 / 3 + p0 - 2 * b / 3 by nlinarith [hab, heff_eq],
          show p0 = 8 * b / 3 - b ^ 2 - 1 / 3 by nlinarith [hab, ha_quad, hp0_eq]]
        ring
      nlinarith [mul_le_mul_of_nonneg_right (by
          nlinarith [hw'.1.1 0] : p' 1 ≤ (1 - x' 1) ^ 2 / 3 + p0 - 2 * x' 1 / 3) hspos.le,
        mul_nonneg (sq_nonneg (x' 1 - b)) (show 0 ≤ 4 - 2 * b - x' 1 by linarith [hw'.1.1 0])]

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
  simp only [consumerSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyPrice, twoLinkQuadDuopolyFlow,
    Matrix.cons_val_zero, Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 6)]

/-- Strict inefficiency of the duopoly equilibrium relative to the social optimum (and monopoly)
in Example 22.1 ([OzdaglarSrikant2007], §22.2.1, p. 580). -/
theorem ex22_1_duopoly_surplus_lt_opt :
    socialSurplus 1 twoLinkQuadLatency twoLinkQuadDuopolyFlow <
      socialSurplus 1 twoLinkQuadLatency ![2 / 3, 1 / 3] := by
  obtain ⟨hlo, hhi⟩ := sqrt_six_bounds
  rw [ex22_1_socialSurplus_opt]
  simp only [socialSurplus, Fin.sum_univ_two, twoLinkQuadDuopolyFlow, Matrix.cons_val_zero,
    Matrix.cons_val_one, twoLinkQuadLatency, ↓reduceIte, one_ne_zero]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), sqrt_pow_three (by norm_num : (0 : ℝ) ≤ 6)]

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
  unfold nonConcaveDerivUtility
  convert ((hasDerivAt_const x (1 : ℝ)).fun_sub (hadd.fun_inv h1x)).fun_add
    ((hadd.log h1x).const_mul (1 / 8)) using 1
  unfold nonConcaveDerivUtilityDeriv
  field_simp [h1x]
  ring

private theorem strictAntiOn_nonConcaveDerivUtilityDeriv :
    StrictAntiOn nonConcaveDerivUtilityDeriv (Set.Ici 0) := fun a ha b hb hab => by
  have hinv := inv_strictAnti₀ (by linarith [Set.mem_Ici.mp ha] : 0 < 1 + a)
    (by linarith : 1 + a < 1 + b)
  have : 0 < (1 + b)⁻¹ := inv_pos.mpr (by linarith [Set.mem_Ici.mp hb])
  unfold nonConcaveDerivUtilityDeriv
  nlinarith

theorem nonConcaveDerivUtility_strictConcaveOn :
    StrictConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtility :=
  StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun x hx => (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt)
    fun x hx y hy hxy => by
      rw [interior_Ici] at hx hy
      rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv,
        (hasDerivAt_nonConcaveDerivUtility hy.le).deriv]
      exact strictAntiOn_nonConcaveDerivUtilityDeriv hx.le hy.le hxy

theorem nonConcaveDerivUtility_strictMonoOn :
    StrictMonoOn nonConcaveDerivUtility (Set.Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx => (hasDerivAt_nonConcaveDerivUtility hx).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_nonConcaveDerivUtility hx.le).deriv]
      unfold nonConcaveDerivUtilityDeriv
      have : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
      positivity

theorem not_concaveOn_nonConcaveDerivUtilityDeriv :
    ¬ ConcaveOn ℝ (Set.Ici 0) nonConcaveDerivUtilityDeriv := by
  intro hconc
  have hmid := hconc.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, nonConcaveDerivUtilityDeriv] at hmid
  norm_num at hmid

/-- Monopolist elastic Oligopoly Equilibrium on `[0, 9 / 7]` for `nonConcaveDerivUtility` and
single-link linear latency `δ * t` (`0 < δ ≤ 1 / 8`). -/
private theorem exists_elasticNonConcaveDeriv_oe {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_le8 : δ ≤ 1 / 8) :
    ∃ p0 x0 : ℝ, 0 ≤ x0 ∧ x0 ≤ 9 / 7 ∧
      IsElasticOligopolyEquilibrium nonConcaveDerivUtilityDeriv (fun (_ : Fin 1) t => δ * t)
        (fun _ => p0) (fun _ => x0) := by
  let prof : ℝ → ℝ := fun t => t * (nonConcaveDerivUtilityDeriv t - δ * t)
  have hprof_cont : ContinuousOn prof (Set.Icc 0 (9 / 7)) := by
    unfold prof nonConcaveDerivUtilityDeriv
    fun_prop (disch := intro t ht; linarith [ht.1])
  obtain ⟨x0, hx0_mem, hx0_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num, by norm_num⟩ hprof_cont
  have hx0_global (t : ℝ) (ht : 0 ≤ t) : prof t ≤ prof x0 := by
    rcases le_or_gt t (9 / 7) with hle | hgt
    · exact hx0_max ⟨ht, hle⟩
    · have hgap : 81 / 256 - t * nonConcaveDerivUtilityDeriv t =
          (7 * t - 9) ^ 2 / (256 * (1 + t) ^ 2) := by
        unfold nonConcaveDerivUtilityDeriv
        field_simp [show 1 + t ≠ 0 by positivity]
        ring
      have hcut : (9 / 7 : ℝ) * nonConcaveDerivUtilityDeriv (9 / 7) = 81 / 256 := by
        norm_num [nonConcaveDerivUtilityDeriv]
      have : 0 ≤ (7 * t - 9) ^ 2 / (256 * (1 + t) ^ 2) := by positivity
      have : δ * (9 / 7 : ℝ) ^ 2 ≤ δ * t ^ 2 := by gcongr
      exact (show prof t ≤ prof (9 / 7) by dsimp only [prof]; nlinarith).trans
        (hx0_max ⟨by norm_num, le_rfl⟩)
  have hprof_pos : 0 < prof x0 := lt_of_lt_of_le (b := prof 1) (by
      dsimp only [prof, nonConcaveDerivUtilityDeriv]
      norm_num at hδ_le8 ⊢
      linarith)
    (hx0_max ⟨by norm_num, by norm_num⟩)
  have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_mem.1 fun hz => by
    simp [prof, ← hz] at hprof_pos
  let p0 : ℝ := nonConcaveDerivUtilityDeriv x0 - δ * x0
  have hp0_pos : 0 < p0 := pos_of_mul_pos_right hprof_pos hx0_pos.le
  refine ⟨p0, x0, hx0_mem.1, hx0_mem.2, fun _ => hp0_pos.le,
    ⟨fun _ => hx0_pos.le, fun _ _ => by simp only [Fin.sum_univ_one, p0, add_sub_cancel],
      fun _ => by simp only [Fin.sum_univ_one, p0, add_sub_cancel, le_refl]⟩,
    fun i p' x' _ hw' => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rcases (hw'.1 0).eq_or_lt with hz | hx'pos
  · rw [← hz, mul_zero]
    positivity
  · have heff := hw'.2.1 0 hx'pos
    simp only [Function.update_self, Fin.sum_univ_one] at heff
    have hglob := hx0_global (x' 0) hx'pos.le
    dsimp only [prof, p0] at hglob ⊢
    nlinarith [show p' = nonConcaveDerivUtilityDeriv (x' 0) - δ * x' 0 by linarith]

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
  let δ : ℝ := min (1 / 8) (Real.exp (-16 * A))
  have hδ_pos : 0 < δ := by positivity
  have hlat := SmoothConvexLatencies.linear (Link := Fin 1) (a := fun _ => δ) fun _ => hδ_pos.le
  obtain ⟨p0, x0, hx0_nn, hx0_le, hoe⟩ :=
    exists_elasticNonConcaveDeriv_oe hδ_pos.le (min_le_left _ _)
  let g : ℝ → ℝ := fun y => nonConcaveDerivUtilityDeriv y - 2 * δ * y
  have hg_hi : g (2 / δ) ≤ 0 := by
    have hle := strictAntiOn_nonConcaveDerivUtilityDeriv.antitoneOn le_rfl
      (Set.mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 2 / δ)) (by positivity)
    dsimp only [g]
    nlinarith [mul_div_cancel₀ (2 : ℝ) hδ_pos.ne',
      show nonConcaveDerivUtilityDeriv 0 = 9 / 8 by norm_num [nonConcaveDerivUtilityDeriv]]
  obtain ⟨yS, hyS_mem, hyS_eq⟩ := isPreconnected_Icc.intermediate_value₂ (g := fun _ => (0 : ℝ))
    ⟨by positivity, le_rfl⟩ ⟨le_rfl, by positivity⟩
    (by
      unfold g nonConcaveDerivUtilityDeriv
      fun_prop (disch := intro t ht; linarith [ht.1]))
    continuousOn_const hg_hi (by dsimp only [g, nonConcaveDerivUtilityDeriv]; norm_num)
  have hyS_kkt : nonConcaveDerivUtilityDeriv yS = 2 * δ * yS := sub_eq_zero.mp hyS_eq
  have hyS_opt : IsElasticSocialOptimum nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => yS) :=
    isElasticSocialOptimum_of_concave_kkt nonConcaveDerivUtility_strictConcaveOn.concaveOn
      (fun _ ht => hasDerivAt_nonConcaveDerivUtility ht) hlat (fun _ => hyS_mem.1)
      (fun _ => by simp only [Fin.sum_univ_one]; linarith)
      (fun _ _ => by simp only [Fin.sum_univ_one]; linarith)
  have hSx0_lt : elasticSocialSurplus nonConcaveDerivUtility
      (fun (_ : Fin 1) t => δ * t) (fun _ => x0) < 2 := by
    simp only [elasticSocialSurplus, Fin.sum_univ_one]
    have hu_le := nonConcaveDerivUtility_strictMonoOn.monotoneOn hx0_nn (by norm_num) hx0_le
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 9 / 7)
    have : 0 ≤ δ * x0 * x0 := by positivity
    unfold nonConcaveDerivUtility at hu_le ⊢
    norm_num at hu_le hlog_le
    linarith
  have hSyS_gt : 2 / ε <
      elasticSocialSurplus nonConcaveDerivUtility
        (fun (_ : Fin 1) t => δ * t) (fun _ => yS) := by
    let yTest := Real.exp (8 * A)
    have hlog : 8 * A < Real.log (1 + yTest) := by
      simpa only [yTest, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (lt_one_add yTest)
    have hcost : δ * yTest * yTest ≤ 1 := by
      real_log [min_le_right (1 / 8) (Real.exp (-16 * A)), yTest]
    apply lt_of_lt_of_le ?_ (hyS_opt.2 (fun _ => yTest) fun _ => (Real.exp_pos _).le)
    simp only [elasticSocialSurplus, Fin.sum_univ_one, nonConcaveDerivUtility]
    dsimp only [A] at hlog
    linarith [inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (8 * A)))]
  exact ⟨δ, hδ_pos, fun _ => p0, fun _ => x0, fun _ => yS, hlat, hoe, hyS_opt,
    (div_pos two_pos hε).trans hSyS_gt, hSx0_lt.trans ((div_lt_iff₀' hε).mp hSyS_gt)⟩

end ElasticNonConcaveDeriv

/-! ### 3. Parallel-serial unbounded inefficiency when `l_i(0) > 0` (§22.2.6, p. 586) -/

section ParallelSerialPosBase

/-- Serial link index type for the nonzero-base-latency parallel-serial family: `(m + 4)^2`
zero-latency links on path `0` and `1` link on path `1`. -/
abbrev SerialPosBaseLink (m : ℕ) (i : Fin 2) : Type :=
  Fin (if i = 0 then (m + 4) ^ 2 else 1)

instance (m : ℕ) (i : Fin 2) : Nonempty (SerialPosBaseLink m i) :=
  match i with
  | ⟨0, _⟩ => ⟨⟨0, pow_pos (Nat.succ_pos _) 2⟩⟩
  | ⟨1, _⟩ => ⟨⟨0, Nat.zero_lt_one⟩⟩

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

/-- `(serialPosBasePrice m, serialPosBaseFlow m)` is a full-demand strict oligopoly equilibrium
(`IsStrongSerialOligopolyEquilibrium`) for every `m : ℕ` despite `l₁(0) > 0`. -/
theorem serialPosBase_isStrongSerialOligopolyEquilibrium (m : ℕ) :
    IsStrongSerialOligopolyEquilibrium 1 1 (serialPosBaseLatency m)
      (serialPosBasePrice m) (serialPosBaseFlow m) := by
  set k : ℝ := (m : ℝ) + 4
  have hk4 : 4 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by positivity
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  refine isStrongSerialOligopolyEquilibrium_twoPath_affine (b := 1 - 3 / k) (c := k)
    (cStar := k * (k - 1) / (k ^ 2 + 2)) hk_pos (serialPosBase_pathLatency_zero m)
    (serialPosBase_pathLatency_one m)
    (fun i _ => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp only [serialPosBasePrice, ↓reduceIte, one_ne_zero]
      · have : 0 < k - 1 := by linarith
        positivity
      · have : 0 < k ^ 2 - k + 3 := by nlinarith
        positivity)
    (by
      simp only [serialPosBaseFlow, ↓reduceIte, one_ne_zero]
      field_simp [hk2_pos.ne']
      ring)
    (by
      simp only [serialPathPrice, SerialPosBaseLink, ↓reduceIte, serialPosBasePrice,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      dsimp only [k]
      field_simp [hk_pos.ne', hk2_pos.ne'])
    (by
      simp only [serialPathPrice, SerialPosBaseLink, serialPosBasePrice, serialPosBaseFlow,
        one_ne_zero, ↓reduceIte, Finset.sum_const, Finset.card_fin, one_nsmul]
      field_simp [hk_pos.ne', hk2_pos.ne']
      ring)
    ((div_le_one hk2_pos).mpr (by nlinarith)) fun i _ => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
        simp only [serialPosBasePrice, serialPosBaseFlow, ↓reduceIte, one_ne_zero, k] <;>
        field_simp [hk_pos.ne', hk2_pos.ne']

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
  have hk4 : 4 ≤ k := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hk_pos : 0 < k := by positivity
  have hk2_pos : 0 < k ^ 2 + 2 := by positivity
  have hbase_pos : 0 < serialPosBaseLatency m 1 ⟨0, Nat.zero_lt_one⟩ 0 := by
    simp only [serialPosBaseLatency, one_ne_zero, ↓reduceIte, zero_div, add_zero, sub_pos]
    exact (div_lt_one hk_pos).mpr (by linarith)
  obtain ⟨hopt, hopt_val⟩ := isSocialOptimum_unit_zero
    (latency := serialPathLatency (serialPosBaseLatency m)) (0 : Fin 2)
    (serialPosBase_pathLatency_zero m 1) fun i u hu => by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · rw [serialPosBase_pathLatency_zero]
      · rw [serialPosBase_pathLatency_one]
        linarith [sub_nonneg.mpr ((div_le_one hk_pos).mpr (by linarith : (3 : ℝ) ≤ k)),
          div_nonneg hu hk_pos.le]
  have hsurp_le : socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
      (serialPosBaseFlow m) ≤ 4 / k := by
    simp only [socialSurplus, Fin.sum_univ_two, serialPosBaseFlow, ↓reduceIte, one_ne_zero,
      serialPosBase_pathLatency_zero, serialPosBase_pathLatency_one]
    set x1 : ℝ := (k ^ 2 - k + 3) / (k ^ 2 + 2)
    have hx0 : (k - 1) / (k ^ 2 + 2) ≤ 1 / k := (div_le_div_iff₀ hk2_pos hk_pos).mpr (by nlinarith)
    have hx1_nn : 0 ≤ x1 := div_nonneg (by nlinarith) hk2_pos.le
    have hx1_le : x1 ≤ 1 := (div_le_one hk2_pos).mpr (by linarith)
    nlinarith [div_nonneg hx1_nn hk_pos.le, div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hk_pos.le,
      show 1 / k + 3 / k = 4 / k by ring]
  refine ⟨m, hbase_pos, serialPosBase_isStrongSerialOligopolyEquilibrium m, hopt, ?_⟩
  rw [show socialSurplus 1 (serialPathLatency (serialPosBaseLatency m))
      serialTightnessOptFlow = 1 from hopt_val, mul_one]
  exact hsurp_le.trans_lt ((div_lt_iff₀ hk_pos).mpr (by nlinarith [(div_lt_iff₀ hε).mp hm]))

end ParallelSerialPosBase

end Cslib.GameTheory
