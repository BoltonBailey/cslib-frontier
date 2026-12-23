/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.Replicable.BiasEstimation
import CslibFrontier.Privacy.DifferentialPrivacy.ApproxZeroConcentrated
import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteGaussian
import CslibFrontier.Privacy.DifferentialPrivacy.RandomizedResponse
import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Renyi
import CslibFrontier.Probability.StochasticDomination.Adapted
import CslibFrontier.Probability.StochasticDomination.AdaptedBernoulliTail
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Sequential `PMF` Azuma–Hoeffding and Rényi divergence: checked instances

Concrete checked instances for:
1. `Cslib.Probability.PMF.seqProcess` (`seqProcess_apply`, `seqProcess_mul_exp_le`,
   `seqProcess_ge_le`, `seqProcess_le_le`, `seqProcess_abs_sub_ge_le`) on a stateful adaptive
   random walk over `ℤ` (without `[Fintype ℤ]` or `[MeasurableSpace ℤ]`) whose step distribution
   switches between `{-1, 3}` and `{-2, 2}` depending on the sign of the current cumulative sum,
   plus `seqCount_ge_le` / `seqCount_le_le` and infinite-domain `boundedMean_concentrates`.
2. `Cslib.Probability.renyiMoment` and `Cslib.Probability.PMF.renyiDiv`: exact order-`2` value
   `log (7 / 3)` on Bernoulli `(3 / 4, 1 / 4)` vs `(1 / 4, 3 / 4)` via `renyiDiv_of_ne_top`,
   off-support `⊤` behavior via `renyiDiv_eq_top_iff`, data processing (`renyiDiv_bind_le`,
   `renyiDiv_map_of_injective`), definiteness (`renyiDiv_eq_zero_iff`),
   order monotonicity (`renyiDiv_mono`), pointwise ratio bound (`renyiDiv_le_of_apply_le`),
   adaptive two-stage composition (`renyiDiv_bind_pair_le`), sharp and Markov hockey-stick
   conversions (`hockeyStick_le_of_renyiDiv_le_sharp`, `hockeyStick_le_of_renyiDiv_le_sharp_eps`,
   `hockeyStick_le_of_renyiDiv_le`), order boundary `¬ RenyiDifferentiallyPrivate … 1 ε` on
   `PMF.pure`, and `Cslib.Privacy.RenyiDifferentiallyPrivate` on `randomizedResponseLaw` (for
   general `p ∈ (0, 1)` including `p = 2 / 3`, `p = 1 / 3`, `p = 1 / 2`, predicate composition,
   sharpness below the optimal budget, and endpoint failure at `p = 0, 1`), `randomizedResponse`,
   and `randomizedResponseSurvey`, plus sharp RDP-to-DP conversions
   (`RenyiDifferentiallyPrivate.differentiallyPrivate_sharp`,
   `RenyiDifferentiallyPrivate.differentiallyPrivate_sharp_eps`).
3. `Cslib.Privacy.ZeroConcentratedDP`: boundary checks (`ρ < 0`, `PMF.pure`, `0`-zCDP
   `eq_of_zero`), `const`, `mono`, `mono_adj`, `comp`, `bind`, `map`, `bind_pair`, `prod`,
   `adaptiveComposition`, `pi`, pure-DP to zCDP
   (`DifferentiallyPrivate.zeroConcentratedDP_of_pure`),
   sharp CKS20 conversion (`zcdpDelta`, `zcdpDelta_le`, `zcdpDelta_mono_left`,
   `zcdpDelta_anti_right`, `zcdpDelta_le_exp_sub_one`, `zcdpDelta_le_exp_sq`,
   `differentiallyPrivate_sharp`), loose Bun–Steinke conversion (`differentiallyPrivate`), and
   inverse calibration (`zcdpBudgetOfApproxDP`, `differentiallyPrivate_of_zcdpBudgetOfApproxDP`).
4. `Cslib.Privacy.discreteGaussian` (`Privacy.DifferentialPrivacy.DiscreteGaussian`): exact order-2
   Rényi equality (`renyiDiv_discreteGaussian_int_eq`) and non-integer upper bound
   (`renyiDiv_discreteGaussian_int_le`), 1-D count-query zCDP and sharp `(1, 1 / 4)`-DP
   (`zeroConcentratedDP_addNoise_discreteGaussian`,
   `zeroConcentratedDP_addNoise_discreteGaussian_div`), lattice mechanism
   (`renyiDiv_discreteGaussian_eq`, `zeroConcentratedDP_discreteGaussian`), multivariate `ℤ²`
   isotropic and weighted `ℓ₂` mechanisms (`zeroConcentratedDP_piFintype_discreteGaussian`,
   `zeroConcentratedDP_piFintype_discreteGaussian_isotropic`), dyadic scaled grid `2⁻³ • ℤ`
   (`discreteGaussianGrid`, `discreteGaussianGrid_apply_mul`,
   `discreteGaussianGrid_apply_mul_eq_div`, `renyiDiv_discreteGaussianGrid_le`,
   `zeroConcentratedDP_discreteGaussianGrid`), and sub-Gaussian MGF, zero mean, variance, and
   concrete `< 1` tail bounds (`discreteGaussian_mgf_le`, `discreteGaussian_mean`,
   `discreteGaussian_second_moment_le`, `discreteGaussian_toOuterMeasure_Ici_le`,
   `discreteGaussian_toOuterMeasure_abs_ge_le`,
   `addNoise_discreteGaussian_toOuterMeasure_abs_sub_le`).
5. zCDP group privacy and `Cslib.Privacy.ApproxZeroConcentratedDP`: Rényi triangle-like inequality
   (`renyiDiv_le_mul_renyiDiv_add`), `zcdpDelta_le_exp_sq_div` (`< 1` witness), quadratic
   `(k ^ 2 * ρ)`-zCDP Hamming group privacy (`ZeroConcentratedDP.hammingDist_le`), approximate zCDP
   equivalence with exact zCDP at `δ = 0` (`iff_zeroConcentratedDP_of_zero`) and randomized-event
   conditioning (`iff_exists_joint_filter`), closure (`map`, `prod`, `adaptiveComposition`),
   `(ε, δ)`-DP embedding (`DifferentiallyPrivate.approxZeroConcentratedDP`), DP conversions
   (`differentiallyPrivate_sharp`, `differentiallyPrivate_exp_sq_div`, `differentiallyPrivate`),
   heterogeneous adaptive DP composition (`adaptiveComposition_approxZCDP`), and a transcript-
   dependent 2-round `ApproxZeroConcentratedDP.adaptiveComposition` +
   `differentiallyPrivate_exp_sq_div` witness with nontrivial `δ i > 0` survival failure product
   and total failure slack `< 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ProbAzumaRenyi

open Cslib Cslib.Privacy Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Stateful adaptive walk on `ℤ` (`Probability.Azuma`) -/

private noncomputable def quarterProb : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def threeQuarterProb : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

private noncomputable def asymStep : PMF ℤ :=
  (coin quarterProb).map fun b => if b then 3 else -1

private noncomputable def symStep : PMF ℤ :=
  (coin halfProb).map fun b => if b then 2 else -2

private noncomputable def adaptiveWalkStep (t : ℕ) (h : Fin t → ℤ) : PMF ℤ :=
  if 0 ≤ ∑ j : Fin t, h j then asymStep else symStep

private def walkPos (k : ℕ) (h : Fin k → ℤ) : ℝ :=
  ∑ j : Fin k, (h j : ℝ)

private theorem asymStep_apply (z : ℤ) :
    asymStep z =
      (if z = 3 then (1 / 4 : ℝ≥0∞) else 0) + (if z = -1 then (3 / 4 : ℝ≥0∞) else 0) := by
  rw [asymStep, _root_.PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have h14 : coin quarterProb true = 1 / 4 := by
    rw [coin_apply]; simp only [↓reduceIte, quarterProb]; ennreal_to_real
  have h34 : coin quarterProb false = 3 / 4 := by
    rw [coin_apply]; simp only [Bool.false_eq_true, ↓reduceIte, quarterProb]
    ennreal_to_real; norm_num
  simp only [↓reduceIte, Bool.false_eq_true, h14, h34]

private theorem symStep_apply (z : ℤ) :
    symStep z =
      (if z = 2 then (1 / 2 : ℝ≥0∞) else 0) + (if z = -2 then (1 / 2 : ℝ≥0∞) else 0) := by
  rw [symStep, _root_.PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have h1 : coin halfProb true = 1 / 2 := by
    rw [coin_apply]; simp only [↓reduceIte, halfProb]; ennreal_to_real
  have h2 : coin halfProb false = 1 / 2 := by
    rw [coin_apply]; simp only [Bool.false_eq_true, ↓reduceIte, halfProb]
    ennreal_to_real; norm_num
  simp only [↓reduceIte, Bool.false_eq_true, h1, h2]

private theorem tsum_asymStep_add (c : ℝ) :
    (∑' z : ℤ, (asymStep z).toReal * (c + (z : ℝ))) = c := by
  have hsupp : ∀ z ∉ ({3, -1} : Finset ℤ), (asymStep z).toReal * (c + (z : ℝ)) = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [asymStep_apply, ite_eq_right hz.1, ite_eq_right hz.2, add_zero, ENNReal.toReal_zero,
      zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide : (3 : ℤ) ≠ -1), asymStep_apply,
    asymStep_apply]
  simp only [↓reduceIte, show (3 : ℤ) ≠ -1 by decide, show (-1 : ℤ) ≠ 3 by decide, add_zero,
    zero_add]
  have h14 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
  have h34 : ((3 / 4 : ℝ≥0∞)).toReal = 3 / 4 := by norm_num
  rw [h14, h34]
  push_cast
  ring

private theorem tsum_symStep_add (c : ℝ) :
    (∑' z : ℤ, (symStep z).toReal * (c + (z : ℝ))) = c := by
  have hsupp : ∀ z ∉ ({2, -2} : Finset ℤ), (symStep z).toReal * (c + (z : ℝ)) = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [symStep_apply, ite_eq_right hz.1, ite_eq_right hz.2, add_zero, ENNReal.toReal_zero,
      zero_mul]
  rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide : (2 : ℤ) ≠ -2), symStep_apply, symStep_apply]
  simp only [↓reduceIte, show (2 : ℤ) ≠ -2 by decide, show (-2 : ℤ) ≠ 2 by decide, add_zero,
    zero_add]
  have h12 : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [h12]
  push_cast
  ring

private theorem walkPos_snoc (k : ℕ) (h : Fin k → ℤ) (z : ℤ) :
    walkPos (k + 1) (Fin.snoc h z) = walkPos k h + (z : ℝ) := by
  simp only [walkPos, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private theorem adaptiveWalk_martingale (k : ℕ) (h : Fin k → ℤ) :
    (∑' z : ℤ, ((adaptiveWalkStep k h) z).toReal * walkPos (k + 1) (Fin.snoc h z)) =
      walkPos k h := by
  simp_rw [walkPos_snoc, adaptiveWalkStep]
  split_ifs
  · exact tsum_asymStep_add (walkPos k h)
  · exact tsum_symStep_add (walkPos k h)

private theorem adaptiveWalk_range (k : ℕ) (h : Fin k → ℤ) :
    ∃ a b : ℝ, b - a ≤ 4 ∧
      ∀ z ∈ (adaptiveWalkStep k h).support, walkPos (k + 1) (Fin.snoc h z) ∈ Set.Icc a b := by
  dsimp only [adaptiveWalkStep]
  split_ifs
  · refine ⟨walkPos k h - 1, walkPos k h + 3, by linarith, fun z hz => ?_⟩
    rw [asymStep, _root_.PMF.mem_support_map_iff] at hz
    obtain ⟨b, _, rfl⟩ := hz
    rw [walkPos_snoc]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> push_cast <;>
      linarith
  · refine ⟨walkPos k h - 2, walkPos k h + 2, by linarith, fun z hz => ?_⟩
    rw [symStep, _root_.PMF.mem_support_map_iff] at hz
    obtain ⟨b, _, rfl⟩ := hz
    rw [walkPos_snoc]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> constructor <;> push_cast <;>
      linarith

/- Explicit trajectory masses showing `seqProcess adaptiveWalkStep 2` is genuinely stateful
(`![3, -1]` stays in `asymStep` with mass `(1/4)*(3/4) = 3/16`, whereas `![-1, 2]` switches to
`symStep` at step `1` with mass `(3/4)*(1/2) = 3/8`), together with MGF and Azuma–Hoeffding tail
bounds over `8` adaptive steps on `ℤ`. -/
example :
    seqProcess adaptiveWalkStep 2 ![3, -1] = 3 / 16 ∧
      seqProcess adaptiveWalkStep 2 ![-1, 2] = 3 / 8 ∧
      (∑' h : Fin 8 → ℤ, seqProcess adaptiveWalkStep 8 h *
        ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * walkPos 8 h))) ≤
        ENNReal.ofReal (Real.exp 4) ∧
      ((seqProcess adaptiveWalkStep 8).toOuterMeasure {h | 8 ≤ walkPos 8 h}).toReal ≤
        Real.exp (-1) ∧
      ((seqProcess adaptiveWalkStep 8).toOuterMeasure {h | walkPos 8 h ≤ -8}).toReal ≤
        Real.exp (-1) ∧
      ((seqProcess adaptiveWalkStep 8).toOuterMeasure {h | 8 ≤ |walkPos 8 h|}).toReal ≤
        2 * Real.exp (-1) := by
  have htraj1 : seqProcess adaptiveWalkStep 2 ![3, -1] = 3 / 16 := by
    rw [seqProcess_apply, Fin.prod_univ_two]
    have hp1 : (fun j : Fin 1 => (![3, -1] : Fin 2 → ℤ)
        (Fin.castLT j (lt_trans j.isLt (by decide : 1 < 2)))) = ![3] :=
      funext fun j => by fin_cases j; rfl
    simp only [Fin.val_zero, Fin.val_one, hp1, adaptiveWalkStep, Fin.sum_univ_zero,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl,
      show (0 : ℤ) ≤ 3 by decide, ↓reduceIte, asymStep_apply,
      show (3 : ℤ) ≠ -1 by decide, show (-1 : ℤ) ≠ 3 by decide, add_zero, zero_add]
    ennreal_to_real
    norm_num
  have htraj2 : seqProcess adaptiveWalkStep 2 ![-1, 2] = 3 / 8 := by
    rw [seqProcess_apply, Fin.prod_univ_two]
    have hp2 : (fun j : Fin 1 => (![-1, 2] : Fin 2 → ℤ)
        (Fin.castLT j (lt_trans j.isLt (by decide : 1 < 2)))) = ![-1] :=
      funext fun j => by fin_cases j; rfl
    simp only [Fin.val_zero, Fin.val_one, hp2, adaptiveWalkStep, Fin.sum_univ_zero,
      Fin.sum_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl,
      show ¬(0 : ℤ) ≤ -1 by decide, ↓reduceIte, asymStep_apply, symStep_apply,
      show (-1 : ℤ) ≠ 3 by decide, show (2 : ℤ) ≠ -2 by decide, add_zero, zero_add]
    ennreal_to_real
    norm_num
  have hmgf := seqProcess_mul_exp_le adaptiveWalkStep walkPos (fun _ => 4) 8
    (fun k _ h _ => (adaptiveWalk_martingale k h).le)
    (fun k _ h _ => adaptiveWalk_range k h) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simp only [walkPos, Fin.sum_univ_zero, sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hmgf
  have hV : 0 < ∑ k ∈ Finset.range 8, ((fun _ : ℕ => (4 : ℝ)) k) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  have hge := seqProcess_ge_le adaptiveWalkStep walkPos (fun _ => 4) 8
    (fun k _ h _ => (adaptiveWalk_martingale k h).le)
    (fun k _ h _ => adaptiveWalk_range k h) hV (by norm_num : (0 : ℝ) ≤ 8)
  simp only [walkPos, Fin.sum_univ_zero, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hge
  have hle := seqProcess_le_le adaptiveWalkStep walkPos (fun _ => 4) 8
    (fun k _ h _ => (adaptiveWalk_martingale k h).ge)
    (fun k _ h _ => adaptiveWalk_range k h) hV (by norm_num : (0 : ℝ) ≤ 8)
  simp only [walkPos, Fin.sum_univ_zero, zero_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hle
  have habs := seqProcess_abs_sub_ge_le adaptiveWalkStep walkPos (fun _ => 4) 8
    (fun k _ h _ => adaptiveWalk_martingale k h)
    (fun k _ h _ => adaptiveWalk_range k h) hV (by norm_num : (0 : ℝ) ≤ 8)
  simp only [walkPos, Fin.sum_univ_zero, sub_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at habs
  exact ⟨htraj1, htraj2,
    hmgf.trans_eq (congrArg (ENNReal.ofReal ∘ Real.exp) (by norm_num)),
    hge.trans_eq (congrArg Real.exp (by norm_num)),
    hle.trans_eq (congrArg Real.exp (by norm_num)),
    habs.trans_eq (by congr 2; norm_num)⟩

/- Sequential Azuma event-count tails (`seqCount_ge_le`, `seqCount_le_le`) on `adaptiveWalkStep`
for `{z | 0 < z}`, plus infinite-domain `MachineLearning.Replicable.boundedMean_concentrates` on
`PMF ℤ`. -/
example :
    (((seqProcess adaptiveWalkStep 8).toOuterMeasure
      {h | 6 ≤ (seqCount (fun _ _ => {z : ℤ | 0 < z}) 8 h : ℝ)}).toReal ≤ Real.exp (-1)) ∧
    (((seqProcess adaptiveWalkStep 8).toOuterMeasure
      {h | (seqCount (fun _ _ => {z : ℤ | 0 < z}) 8 h : ℝ) ≤ 0}).toReal ≤ Real.exp (-1)) ∧
    ((iid asymStep 8).toOuterMeasure
      {S : Fin 8 → ℤ |
        (1 / 2 : ℝ) <
          |MachineLearning.Replicable.empiricalMean (fun z : ℤ => if z = 3 then (1 : ℝ) else 0) S -
            (1 / 4 : ℝ)|}).toReal ≤ 2 * Real.exp (-4) := by
  have hpos_asym : (asymStep.toOuterMeasure {z : ℤ | 0 < z}).toReal = 1 / 4 := by
    rw [asymStep, _root_.PMF.toOuterMeasure_map_apply,
      show (fun b : Bool => if b then (3 : ℤ) else -1) ⁻¹' {z : ℤ | 0 < z} = {true} by
        ext b; cases b <;> simp,
      _root_.PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
    simp [quarterProb]
  have hpos_sym : (symStep.toOuterMeasure {z : ℤ | 0 < z}).toReal = 1 / 2 := by
    rw [symStep, _root_.PMF.toOuterMeasure_map_apply,
      show (fun b : Bool => if b then (2 : ℤ) else -2) ⁻¹' {z : ℤ | 0 < z} = {true} by
        ext b; cases b <;> simp,
      _root_.PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
    simp [halfProb]
  have hcount_hi := seqCount_ge_le adaptiveWalkStep (fun _ _ => {z : ℤ | 0 < z})
    (fun _ => (1 / 2 : ℝ)) 8 (by decide) (fun t _ h _ => by
      dsimp only [adaptiveWalkStep]
      split_ifs
      · rw [hpos_asym]; norm_num
      · rw [hpos_sym])
    (by norm_num : (0 : ℝ) ≤ 2)
  have hcount_lo := seqCount_le_le adaptiveWalkStep (fun _ _ => {z : ℤ | 0 < z})
    (fun _ => (1 / 4 : ℝ)) 8 (by decide) (fun t _ h _ => by
      dsimp only [adaptiveWalkStep]
      split_ifs
      · rw [hpos_asym]
      · rw [hpos_sym]; norm_num)
    (by norm_num : (0 : ℝ) ≤ 2)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat,
    show (8 : ℝ) * (1 / 2) + 2 = 6 by norm_num,
    show (8 : ℝ) * (1 / 4) - 2 = 0 by norm_num,
    show -2 * (2 : ℝ) ^ 2 / 8 = -1 by norm_num] at hcount_hi hcount_lo
  have hexp_ind : MachineLearning.Replicable.distExpectation asymStep
      (fun z : ℤ => if z = 3 then (1 : ℝ) else 0) = 1 / 4 := by
    rw [MachineLearning.Replicable.distExpectation, tsum_eq_single (3 : ℤ) fun z hz => by
      simp [hz]]
    simp only [↓reduceIte, mul_one, asymStep_apply, show (3 : ℤ) ≠ -1 by decide, add_zero]
    norm_num
  have hconc := MachineLearning.Replicable.boundedMean_concentrates asymStep
    (fun z : ℤ => if z = 3 then (1 : ℝ) else 0) (a := 0) (b := 1)
    (fun z _ => by split_ifs <;> norm_num) 8 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [hexp_ind] at hconc
  exact ⟨hcount_hi, hcount_lo, hconc.trans_eq (by congr 2; norm_num)⟩

private noncomputable def adaptiveBernoulliStep (t : ℕ) (h : Fin t → Bool) : PMF Bool :=
  if ∃ j : Fin t, h j = true then coin halfProb else coin quarterProb

/- Multiplicative lower-tail inequality (`bernoulli_seqCount_lower_tail`) on a history-dependent
Boolean process whose step success probability upgrades from `1 / 4` to `1 / 2` after the first
success (`p = 1 / 4`, `N = 16`, `μ = 4`, `Δ = 2`, giving `exp (-1 / 2)` vs additive Hoeffding's
`exp (-1 / 4)`). -/
example :
    ((seqProcess adaptiveBernoulliStep 16).toOuterMeasure
      {h | (seqCount (fun _ _ => ({true} : Set Bool)) 16 h : ℝ) ≤ 2}).toReal ≤
      Real.exp (-1 / 2) := by
  have htail := bernoulli_seqCount_lower_tail adaptiveBernoulliStep
    (fun _ _ => ({true} : Set Bool)) (N := 16) (by decide)
    (p := 1 / 4) (Δ := 2) (by norm_num) (by norm_num) (by norm_num) fun t _ h _ => by
      classical
      dsimp only [adaptiveBernoulliStep]
      split_ifs
      · rw [_root_.PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
        norm_num [halfProb]
      · rw [_root_.PMF.toOuterMeasure_apply_singleton, coin_apply_toReal]
        norm_num [quarterProb]
  refine (le_of_eq_of_le ?_ htail).trans_eq (congrArg Real.exp (by norm_num))
  congr 3
  norm_num

/-! ### 2. Rényi divergence & Rényi differential privacy (`Probability.Renyi`, `Privacy.Renyi`) -/

private theorem renyiDiv_bernoulli_exact_and_off_support :
    renyiMoment 2 (coin threeQuarterProb) (coin quarterProb) = 7 / 3 ∧
      renyiDiv 2 (coin threeQuarterProb) (coin quarterProb) =
        ENNReal.ofReal (Real.log (7 / 3)) ∧
      renyiDiv 2 (_root_.PMF.pure true) (_root_.PMF.pure false) = ⊤ := by
  have hmom : renyiMoment 2 (coin threeQuarterProb) (coin quarterProb) = 7 / 3 := by
    rw [renyiMoment, tsum_fintype, Fintype.sum_bool, show (2 : ℝ) - 1 = 1 by norm_num]
    simp only [ENNReal.rpow_one, coin_apply, ↓reduceIte, Bool.false_eq_true, threeQuarterProb,
      quarterProb]
    ennreal_to_real
    norm_num
  have hdiv : renyiDiv 2 (coin threeQuarterProb) (coin quarterProb) =
      ENNReal.ofReal (Real.log (7 / 3)) := by
    have h73 : (7 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    rw [renyiDiv_of_ne_top (hmom.trans_ne h73), hmom]
    have htr : ((7 / 3 : ℝ≥0∞)).toReal = 7 / 3 := by norm_num
    rw [htr, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
  have htop : renyiDiv 2 (_root_.PMF.pure true) (_root_.PMF.pure false) = ⊤ := by
    rw [renyiDiv_eq_top_iff, renyiMoment, tsum_fintype, Fintype.sum_bool,
      show (2 : ℝ) - 1 = 1 by norm_num]
    simp
  exact ⟨hmom, hdiv, htop⟩

example :
    renyiMoment 2 (coin threeQuarterProb) (coin quarterProb) = 7 / 3 ∧
      renyiDiv 2 (coin threeQuarterProb) (coin quarterProb) =
        ENNReal.ofReal (Real.log (7 / 3)) ∧
      renyiDiv 2 (_root_.PMF.pure true) (_root_.PMF.pure false) = ⊤ := by
  exact renyiDiv_bernoulli_exact_and_off_support

example :
    (∀ K : Bool → PMF ℕ,
      renyiDiv 2 ((coin threeQuarterProb).bind K) ((coin quarterProb).bind K) ≤
        ENNReal.ofReal (Real.log (7 / 3))) ∧
    renyiDiv 2 ((coin threeQuarterProb).map fun _ => (0 : ℕ))
        ((coin quarterProb).map fun _ => (0 : ℕ)) = 0 ∧
    renyiDiv 2 ((coin threeQuarterProb).map Option.some) ((coin quarterProb).map Option.some) =
      ENNReal.ofReal (Real.log (7 / 3)) ∧
    renyiDiv 2
        ((coin threeQuarterProb).bind fun b₁ =>
          (if b₁ then coin threeQuarterProb else coin quarterProb).bind fun b₂ =>
            _root_.PMF.pure (b₁, b₂))
        ((coin quarterProb).bind fun b₁ =>
          (if b₁ then coin quarterProb else coin threeQuarterProb).bind fun b₂ =>
            _root_.PMF.pure (b₁, b₂)) ≤
      ENNReal.ofReal (2 * Real.log (7 / 3)) ∧
    hockeyStick (14 / 3) (coin threeQuarterProb) (coin quarterProb) ≤ 1 / 2 := by
  have hbase := renyiDiv_bernoulli_exact_and_off_support.2.1
  have hswap : coin quarterProb = (coin threeQuarterProb).map Bool.not := by
    ext b
    rw [_root_.PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;>
      simp only [coin_apply, quarterProb, threeQuarterProb, Bool.not_true, Bool.not_false,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, add_zero, zero_add] <;>
      ennreal_to_real <;> norm_num
  have hswap2 : coin threeQuarterProb = (coin quarterProb).map Bool.not := by
    rw [hswap, _root_.PMF.map_comp, show Bool.not ∘ Bool.not = id by ext b; simp,
      _root_.PMF.map_id]
  have hrev : renyiDiv 2 (coin quarterProb) (coin threeQuarterProb) =
      ENNReal.ofReal (Real.log (7 / 3)) := by
    calc renyiDiv 2 (coin quarterProb) (coin threeQuarterProb)
        = renyiDiv 2 ((coin threeQuarterProb).map Bool.not) ((coin quarterProb).map Bool.not) := by
          rw [← hswap, ← hswap2]
      _ = renyiDiv 2 (coin threeQuarterProb) (coin quarterProb) :=
          renyiDiv_map_of_injective 2 _ _ (Function.Involutive.injective Bool.not_not)
      _ = ENNReal.ofReal (Real.log (7 / 3)) := hbase
  have hlog_nn : 0 ≤ Real.log (7 / 3) := Real.log_nonneg (by norm_num)
  refine ⟨fun K => (renyiDiv_bind_le one_lt_two _ _ K).trans_eq hbase, ?_, ?_, ?_, ?_⟩
  · change renyiDiv 2 ((coin threeQuarterProb).map (Function.const Bool (0 : ℕ)))
      ((coin quarterProb).map (Function.const Bool (0 : ℕ))) = 0
    rw [_root_.PMF.map_const, _root_.PMF.map_const, renyiDiv_self]
  · exact (renyiDiv_map_of_injective 2 _ _ (Option.some_injective Bool)).trans hbase
  · have hpair := renyiDiv_bind_pair_le one_lt_two (coin threeQuarterProb) (coin quarterProb)
      (K := fun b₁ => if b₁ then coin threeQuarterProb else coin quarterProb)
      (L := fun b₁ => if b₁ then coin quarterProb else coin threeQuarterProb)
      (B := ENNReal.ofReal (Real.log (7 / 3))) fun b₁ _ => by
        cases b₁ <;> simp [hbase, hrev]
    refine hpair.trans_eq ?_
    rw [hbase, ← ENNReal.ofReal_add hlog_nn hlog_nn]
    exact congrArg ENNReal.ofReal (by ring)
  · have hhs := hockeyStick_le_of_renyiDiv_le one_lt_two hlog_nn (by norm_num : (0 : ℝ) < 1 / 2)
      hbase.le
    have hc : ENNReal.ofReal (Real.exp (Real.log (7 / 3) + Real.log (1 / (1 / 2)) / (2 - 1))) =
        (14 / 3 : ℝ≥0∞) := by
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
        Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      ennreal_to_real
      norm_num
    have hd : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by ennreal_to_real
    rwa [hc, hd] at hhs

example :
    hockeyStick (7 / 6) (coin threeQuarterProb) (coin quarterProb) ≤ 1 / 2 ∧
    hockeyStick 1 (coin threeQuarterProb) (coin quarterProb) ≤ 7 / 12 ∧
    renyiDiv 2 (coin threeQuarterProb) (coin quarterProb) ≠ 0 ∧
    renyiDiv (3 / 2) (coin threeQuarterProb) (coin quarterProb) ≤
      ENNReal.ofReal (Real.log (7 / 3)) ∧
    (∀ α : ℝ, 1 < α →
      renyiDiv α (coin threeQuarterProb) (coin quarterProb) ≤ ENNReal.ofReal (Real.log 3)) := by
  have hbase := renyiDiv_bernoulli_exact_and_off_support.2.1
  have hlog_nn : 0 ≤ Real.log (7 / 3) := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsharp := hockeyStick_le_of_renyiDiv_le_sharp_eps one_lt_two hlog_nn
      (by norm_num : (0 : ℝ) < 1 / 2) hbase.le
    have hc :
        ENNReal.ofReal (Real.exp (Real.log (7 / 3) +
          (Real.log (1 / (1 / 2)) + (2 - 1) * Real.log (1 - 1 / 2) - Real.log 2) / (2 - 1))) =
          (7 / 6 : ℝ≥0∞) := by
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_one,
        show Real.log (7 / 3) + (Real.log 2 + Real.log (1 / 2) - Real.log 2) =
          Real.log (7 / 3) + Real.log (1 / 2) by ring,
        Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      ennreal_to_real
      norm_num
    have hd : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by ennreal_to_real
    rwa [hc, hd] at hsharp
  · have hsharp := hockeyStick_le_of_renyiDiv_le_sharp one_lt_two hlog_nn 0 hbase.le
    have hc : ENNReal.ofReal (Real.exp 0) = 1 := by simp
    have hd : ENNReal.ofReal (Real.exp ((2 - 1) * (Real.log (7 / 3) - 0)) / (2 - 1) *
        (1 - 1 / 2) ^ (2 : ℝ)) = (7 / 12 : ℝ≥0∞) := by
      rw [sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_one, Real.exp_log (by norm_num),
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_two]
      ennreal_to_real
      norm_num
    rwa [hc, hd] at hsharp
  · intro h0
    have htrue := congrArg (fun m : PMF Bool => m true)
      ((renyiDiv_eq_zero_iff one_lt_two _ _).mp h0)
    simp only [coin_apply, ↓reduceIte, threeQuarterProb, quarterProb] at htrue
    have hreal := congrArg ENNReal.toReal htrue
    norm_num at hreal
  · exact (renyiDiv_mono (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2) _ _).trans_eq hbase
  · intro α hα
    refine renyiDiv_le_of_apply_le hα fun b => ?_
    rw [Real.exp_log (by norm_num)]
    cases b
    · simp only [coin_apply, Bool.false_eq_true, ↓reduceIte, threeQuarterProb, quarterProb]
      ennreal_to_real
      norm_num
    · simp only [coin_apply, ↓reduceIte, threeQuarterProb, quarterProb]
      ennreal_to_real
      norm_num

/- Boundary checks: `RenyiDifferentiallyPrivate` rejects orders `α ≤ 1` (in particular `α = 1`,
where the finite-order ratio formula on `PMF.pure` would otherwise collapse to `0`), rejects
negative budgets `ε < 0` even on a constant point-mass mechanism (`renyiDiv_self = 0`), and rejects
`PMF.pure` on adjacent distinct inputs at every order `1 < α`. -/
example {α : ℝ} (hα : α ≤ 1) (ε : ℝ) :
    ¬ RenyiDifferentiallyPrivate (fun _ _ : Bool => True) _root_.PMF.pure α ε :=
  fun h => not_lt_of_ge hα h.order

example {α ε : ℝ} (hε : ε < 0) :
    ¬ RenyiDifferentiallyPrivate (fun _ _ : Bool => True)
      (fun _ => _root_.PMF.pure true) α ε :=
  fun h => not_le_of_gt hε h.budget

example (ε : ℝ) :
    ¬ RenyiDifferentiallyPrivate (fun _ _ : Bool => True) _root_.PMF.pure 1 ε ∧
      ∀ α : ℝ, 1 < α →
        ¬ RenyiDifferentiallyPrivate (fun _ _ : Bool => True) _root_.PMF.pure α ε := by
  refine ⟨fun h => lt_irrefl 1 h.order, fun α hα h => ?_⟩
  have hle := h.bound (x := true) (y := false) trivial
  have htop : renyiDiv α (_root_.PMF.pure true) (_root_.PMF.pure false) = ⊤ := by
    rw [renyiDiv_eq_top_iff, renyiMoment, tsum_fintype, Fintype.sum_bool]
    simp [ENNReal.top_rpow_of_pos (sub_pos.mpr hα)]
  rw [htop, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

example (n k : ℕ) :
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) 2 (Real.log (7 / 3)) ∧
    RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) 2
      (Real.log (7 / 3)) ∧
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k) 2
      (k * Real.log (7 / 3)) ∧
    DifferentiallyPrivate (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k)
      (k * Real.log (7 / 3) + Real.log 8) (1 / 8) := by
  have hrdp1 : RenyiDifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) 2 (Real.log (7 / 3)) := by
    have h := renyiDifferentiallyPrivate_randomizedResponse one_lt_two
    refine h.mono (le_of_eq ?_)
    norm_num
  have hrdp_survey : RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) 2
      (Real.log (7 / 3)) := by
    have h := renyiDifferentiallyPrivate_randomizedResponseSurvey n one_lt_two
    refine h.mono (le_of_eq ?_)
    norm_num
  have hlog_nn : 0 ≤ Real.log (7 / 3) := Real.log_nonneg (by norm_num)
  have hrdp_comp : RenyiDifferentiallyPrivate (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k) 2
      (k * Real.log (7 / 3)) := by
    have h := RenyiDifferentiallyPrivate.adaptiveComposition (ε := fun _ => Real.log (7 / 3))
      one_lt_two k (fun _ _ => hlog_nn) (fun _ _ => hrdp1)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  have hdp : DifferentiallyPrivate (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k)
      (k * Real.log (7 / 3) + Real.log 8) (1 / 8) := by
    have h := hrdp_comp.differentiallyPrivate (by norm_num : (0 : ℝ) < 1 / 8)
    have h18 : ENNReal.ofReal (1 / 8 : ℝ) = 1 / 8 := by ennreal_to_real
    rw [h18] at h
    exact h.mono (le_of_eq (by norm_num)) le_rfl
  exact ⟨hrdp1, hrdp_survey, hrdp_comp, hdp⟩

/- Concrete non-`3 / 4` randomized response witnesses (`p = 2 / 3`, `p = 1 / 3`, `p = 1 / 2`),
arbitrary binary predicate composition, tightness below the optimal budget, and endpoint failure
at `p = 0` and `p = 1`. -/
example {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩) 2 (Real.log (3 / 2)) ∧
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨1 / 3, by norm_num, by norm_num⟩) 2 (Real.log (3 / 2)) ∧
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw halfProb) α 0 ∧
    RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin 3 → Bool => randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩ (x 0))
      2 (Real.log (3 / 2)) ∧
    ¬ RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩) 2 0 := by
  have h23 : RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩) 2 (Real.log (3 / 2)) := by
    have h := renyiDifferentiallyPrivate_randomizedResponseLaw
      (p := ⟨2 / 3, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) one_lt_two
    refine h.mono (le_of_eq ?_)
    norm_num
  have h13 : RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨1 / 3, by norm_num, by norm_num⟩) 2 (Real.log (3 / 2)) := by
    have h := renyiDifferentiallyPrivate_randomizedResponseLaw
      (p := ⟨1 / 3, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) one_lt_two
    refine h.mono (le_of_eq ?_)
    norm_num
  have hhalf : RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw halfProb) α 0 := by
    have h := renyiDifferentiallyPrivate_randomizedResponseLaw (p := halfProb)
      (by norm_num [halfProb]) (by norm_num [halfProb]) hα
    refine h.mono (le_of_eq ?_)
    have hsum : ((1 / 2 : ℝ) ^ α) * (1 - 1 / 2 : ℝ) ^ (1 - α) +
        (1 - 1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α) = 1 := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), add_sub_cancel, Real.rpow_one]
      norm_num
    change Real.log ((1 / 2 : ℝ) ^ α * (1 - 1 / 2 : ℝ) ^ (1 - α) +
      (1 - 1 / 2 : ℝ) ^ α * (1 / 2 : ℝ) ^ (1 - α)) / (α - 1) = 0
    rw [hsum, Real.log_one, zero_div]
  have hcomp : RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin 3 → Bool => randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩ (x 0))
      2 (Real.log (3 / 2)) := by
    have h := renyiDifferentiallyPrivate_randomizedResponseLaw_comp HammingAdjacent
      (fun x : Fin 3 → Bool => x 0) (p := ⟨2 / 3, by norm_num, by norm_num⟩)
      (by norm_num) (by norm_num) one_lt_two
    refine h.mono (le_of_eq ?_)
    norm_num
  have hnot0 : ¬ RenyiDifferentiallyPrivate (fun _ _ => True)
      (randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩) 2 0 := by
    rw [renyiDifferentiallyPrivate_randomizedResponseLaw_iff (by norm_num) (by norm_num)]
    rintro ⟨_, hle⟩
    have hval : Real.log ((2 / 3 : ℝ) ^ (2 : ℝ) * (1 - 2 / 3 : ℝ) ^ (1 - (2 : ℝ)) +
        (1 - 2 / 3 : ℝ) ^ (2 : ℝ) * (2 / 3 : ℝ) ^ (1 - (2 : ℝ))) / ((2 : ℝ) - 1) =
        Real.log (3 / 2) := by
      norm_num
    rw [Subtype.coe_mk, hval] at hle
    exact not_lt_of_ge hle (Real.log_pos (by norm_num))
  exact ⟨h23, h13, hhalf, hcomp, hnot0⟩

example {α : ℝ} (hα : 1 < α) (ε : ℝ) :
    ¬ RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw 0) α ε ∧
    ¬ RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw 1) α ε := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := h.bound (x := true) (y := false) trivial
    have htop : renyiDiv α (randomizedResponseLaw 0 true) (randomizedResponseLaw 0 false) = ⊤ := by
      rw [renyiDiv_eq_top_iff, renyiMoment, tsum_fintype, Fintype.sum_bool]
      simp [randomizedResponseLaw_apply, ENNReal.top_rpow_of_pos (sub_pos.mpr hα)]
    rw [htop, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  · have hle := h.bound (x := true) (y := false) trivial
    have htop : renyiDiv α (randomizedResponseLaw 1 true) (randomizedResponseLaw 1 false) = ⊤ := by
      rw [renyiDiv_eq_top_iff, renyiMoment, tsum_fintype, Fintype.sum_bool]
      simp [randomizedResponseLaw_apply, ENNReal.top_rpow_of_pos (sub_pos.mpr hα)]
    rw [htop, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle

/-! ### 3. Sharp RDP-to-DP and `ZeroConcentratedDP` (`Privacy.DifferentialPrivacy`) -/

/- Mechanism-level CKS20 Proposition 12 sharp conversions on `randomizedResponse` (`α = 2`,
budget `log (7 / 3)`): at `ε' = 0` gives non-vacuous slack `7 / 12 < 1`, and at `δ = 1 / 2` gives
`ε = log (7 / 6)` (improving on Mironov's `log (14 / 3)`). -/
example :
    DifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) 0 (7 / 12) ∧
    DifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) (Real.log (7 / 6)) (1 / 2) := by
  have hrdp : RenyiDifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) 2 (Real.log (7 / 3)) :=
    (renyiDifferentiallyPrivate_randomizedResponse one_lt_two).mono (le_of_eq (by norm_num))
  refine ⟨?_, ?_⟩
  · have h := hrdp.differentiallyPrivate_sharp 0
    have hd : ENNReal.ofReal (Real.exp ((2 - 1) * (Real.log (7 / 3) - 0)) / (2 - 1) *
        (1 - 1 / 2) ^ (2 : ℝ)) = (7 / 12 : ℝ≥0∞) := by
      rw [sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_one,
        Real.exp_log (by norm_num), show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_two]
      ennreal_to_real
      norm_num
    rwa [hd] at h
  · have h := hrdp.differentiallyPrivate_sharp_eps (by norm_num : (0 : ℝ) < 1 / 2)
    have heps : Real.log (7 / 3) +
        (Real.log (1 / (1 / 2)) + (2 - 1) * Real.log (1 - 1 / 2) - Real.log 2) / (2 - 1) =
        Real.log (7 / 6) := by
      rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (2 : ℝ) - 1 = 1 by norm_num, one_mul, div_one,
        show Real.log (7 / 3) + (Real.log 2 + Real.log (1 / 2) - Real.log 2) =
          Real.log (7 / 3) + Real.log (1 / 2) by ring,
        ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have hd : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by ennreal_to_real
    rwa [heps, hd] at h

/- Boundary checks for `ZeroConcentratedDP`: rejects negative `ρ` even on constant mechanisms,
rejects `PMF.pure` for all `ρ`, and `0`-zCDP holds for `const` while rejecting biased randomized
response via `eq_of_zero`. -/
example {ρ : ℝ} (hρ : ρ < 0) :
    ¬ ZeroConcentratedDP (fun _ _ : Bool => True) (fun _ => _root_.PMF.pure true) ρ ∧
    ZeroConcentratedDP (fun _ _ : Bool => True) (fun _ => _root_.PMF.pure true) 0 ∧
    (∀ ρ' : ℝ, ¬ ZeroConcentratedDP (fun _ _ : Bool => True) _root_.PMF.pure ρ') ∧
    ¬ ZeroConcentratedDP (fun _ _ => True)
      (randomizedResponseLaw ⟨2 / 3, by norm_num, by norm_num⟩) 0 := by
  refine ⟨fun h => not_le_of_gt hρ h.nonneg, ZeroConcentratedDP.const _, fun ρ' h => ?_, ?_⟩
  · have hle := h.bound (x := true) (y := false) trivial one_lt_two
    have htop : renyiDiv 2 (_root_.PMF.pure true) (_root_.PMF.pure false) = ⊤ := by
      rw [renyiDiv_eq_top_iff, renyiMoment, tsum_fintype, Fintype.sum_bool]
      simp
    rw [htop, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  · intro h0
    have heq := congrArg (fun m : PMF Bool => m true)
      (h0.eq_of_zero (x := true) (y := false) trivial)
    simp only [randomizedResponseLaw_apply, ↓reduceIte] at heq
    have hreal := congrArg ENNReal.toReal heq
    norm_num at hreal

/- Pure-DP to zCDP and closure properties (`mono`, `mono_adj`, `comp`, `bind`, `map`,
`bind_pair`, `prod`, `adaptiveComposition`, `pi`) on `randomizedResponse`. -/
example (n k : ℕ) :
    ZeroConcentratedDP (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) (Real.log 3 ^ 2 / 2) ∧
    ZeroConcentratedDP (fun b₁ b₂ : Bool => b₁ ≠ b₂)
      (fun b => (ProbComp.eval (randomizedResponse b)).bind fun r => _root_.PMF.pure (!r))
      (Real.log 3 ^ 2 / 2 + 1) ∧
    ZeroConcentratedDP (fun _ _ => True)
      (fun b => do
        let r₁ ← ProbComp.eval (randomizedResponse b)
        let r₂ ← ProbComp.eval (randomizedResponse b)
        return (r₁, r₂))
      (Real.log 3 ^ 2 / 2 + Real.log 3 ^ 2 / 2) ∧
    ZeroConcentratedDP (fun _ _ => True)
      (fun b => do
        let r₁ ← ProbComp.eval (randomizedResponse b)
        let r₂ ← ProbComp.eval (randomizedResponse (if r₁ then b else !b))
        return (r₁, r₂))
      (Real.log 3 ^ 2 / 2 + Real.log 3 ^ 2 / 2) ∧
    ZeroConcentratedDP HammingAdjacent
      (fun x : Fin n → Bool => Probability.PMF.pi fun i => ProbComp.eval (randomizedResponse (x i)))
      (Real.log 3 ^ 2 / 2) ∧
    ZeroConcentratedDP (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k)
      (k * (Real.log 3 ^ 2 / 2)) ∧
    ZeroConcentratedDP HammingAdjacent
      (fun x : Fin 3 → Bool => (ProbComp.eval (randomizedResponse (x 0))).map Bool.not)
      (Real.log 3 ^ 2 / 2) := by
  have hpure : DifferentiallyPrivate (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) (Real.log 3) 0 :=
    differentiallyPrivate_randomizedResponse
  have hz : ZeroConcentratedDP (fun _ _ => True)
      (fun b => ProbComp.eval (randomizedResponse b)) (Real.log 3 ^ 2 / 2) :=
    hpure.zeroConcentratedDP_of_pure fun _ _ _ => trivial
  have hnn : 0 ≤ Real.log 3 ^ 2 / 2 := hz.nonneg
  have hbind : ZeroConcentratedDP (fun b₁ b₂ : Bool => b₁ ≠ b₂)
      (fun b => (ProbComp.eval (randomizedResponse b)).bind fun r => _root_.PMF.pure (!r))
      (Real.log 3 ^ 2 / 2 + 1) :=
    ((hz.bind fun r => _root_.PMF.pure (!r)).mono (by linarith)).mono_adj fun _ _ _ => trivial
  have hprod := hz.prod hz
  have hpair := hz.bind_pair hnn fun r₁ =>
    hz.comp (fun b => if r₁ then b else !b) fun _ _ _ => trivial
  have hpi := ZeroConcentratedDP.pi hnn fun (_ : Fin n) => hz
  have hcomp : ZeroConcentratedDP (fun _ _ => True)
      (Privacy.adaptiveComposition
        (fun (_ : List Bool) b => ProbComp.eval (randomizedResponse b)) k)
      (k * (Real.log 3 ^ 2 / 2)) := by
    have h := ZeroConcentratedDP.adaptiveComposition (ρ := fun _ => Real.log 3 ^ 2 / 2)
      k (fun _ _ => hnn) (fun _ _ => hz)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h
  have hmap : ZeroConcentratedDP HammingAdjacent
      (fun x : Fin 3 → Bool => (ProbComp.eval (randomizedResponse (x 0))).map Bool.not)
      (Real.log 3 ^ 2 / 2) :=
    (hz.map Bool.not).comp (fun x : Fin 3 → Bool => x 0) fun _ _ _ => trivial
  exact ⟨hz, hbind, hprod, hpair, hpi, hcomp, hmap⟩

/- Sharp `zcdpDelta` bounds (`zcdpDelta (1 / 2) 1 ≤ 1 / 4 < 1`, monotonicity/antitonicity,
eq. (15) `exp (-1)` bound, and eq. (16) `exp (-1 / 8)` & `ε = ρ` bounds), loose Bun–Steinke
conversion, and exact inverse calibration (`zcdpBudgetOfApproxDP 3 (exp (-1)) = 1`). -/
example {M : Bool → PMF Bool} (h12 : ZeroConcentratedDP (fun _ _ => True) M (1 / 2))
    (h1 : ZeroConcentratedDP (fun _ _ => True) M 1) :
    DifferentiallyPrivate (fun _ _ => True) M 1 (1 / 4) ∧
    zcdpDelta (1 / 2) 1 ≤ ENNReal.ofReal (Real.exp (-1)) ∧
    zcdpDelta (1 / 4) 2 ≤ zcdpDelta (1 / 2) 1 ∧
    zcdpDelta (1 / 2) 1 ≤ ENNReal.ofReal (Real.exp (-1 / 8)) ∧
    zcdpDelta (1 / 2) (1 / 2) ≤ 1 ∧
    (0 : ℝ≥0∞) ≤ zcdpDelta (1 / 2) 1 ∧
    DifferentiallyPrivate (fun _ _ => True) M 3 (ENNReal.ofReal (Real.exp (-1))) ∧
    zcdpBudgetOfApproxDP 3 (Real.exp (-1)) = 1 ∧
    DifferentiallyPrivate (fun _ _ => True) M 3 (ENNReal.ofReal (Real.exp (-1))) := by
  have hsharp : DifferentiallyPrivate (fun _ _ => True) M 1 (1 / 4) := by
    refine (h12.differentiallyPrivate_sharp 1).mono le_rfl ?_
    refine (zcdpDelta_le one_lt_two (1 / 2) 1).trans_eq ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      mul_zero, Real.exp_zero, div_one, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_two]
    ennreal_to_real
    norm_num
  have hexp1 : zcdpDelta (1 / 2) 1 ≤ ENNReal.ofReal (Real.exp (-1)) := by
    refine (zcdpDelta_le_exp_sub_one (1 / 2) 1).trans ((iInf₂_le (2 : ℝ) one_lt_two).trans_eq ?_)
    congr 1
    norm_num
  have hmono : zcdpDelta (1 / 4) 2 ≤ zcdpDelta (1 / 2) 1 :=
    (zcdpDelta_mono_left (by norm_num) 2).trans (zcdpDelta_anti_right (1 / 2) (by norm_num))
  have hsq : zcdpDelta (1 / 2) 1 ≤ ENNReal.ofReal (Real.exp (-1 / 8)) := by
    simpa only [show -((1 - 1 / 2 : ℝ) ^ 2 / (4 * (1 / 2))) = -1 / 8 by norm_num] using
      zcdpDelta_le_exp_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hsq_eq : zcdpDelta (1 / 2) (1 / 2) ≤ 1 := by
    simpa using zcdpDelta_le_exp_sq (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  have hlow : (0 : ℝ≥0∞) ≤ zcdpDelta (1 / 2) 1 := le_zcdpDelta_iff.mpr fun _ _ => zero_le
  have hdp_loose :
      DifferentiallyPrivate (fun _ _ => True) M 3 (ENNReal.ofReal (Real.exp (-1))) := by
    have h := h1.differentiallyPrivate (Real.exp_pos (-1))
    have hlog : Real.log (1 / Real.exp (-1)) = 1 := by
      rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    rw [hlog, mul_one, Real.sqrt_one] at h
    exact h.mono (le_of_eq (by norm_num)) le_rfl
  have hcal : zcdpBudgetOfApproxDP 3 (Real.exp (-1)) = 1 := by
    unfold zcdpBudgetOfApproxDP
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have h4 : Real.sqrt (3 + 1 : ℝ) = 2 := by
      rw [show (3 + 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, Real.sqrt_one]
    norm_num
  have hdp_cal : DifferentiallyPrivate (fun _ _ => True) M 3 (ENNReal.ofReal (Real.exp (-1))) :=
    ZeroConcentratedDP.differentiallyPrivate_of_zcdpBudgetOfApproxDP
      (by norm_num) (Real.exp_pos _) (hcal.symm ▸ h1)
  exact ⟨hsharp, hexp1, hmono, hsq, hsq_eq, hlow, hdp_loose, hcal, hdp_cal⟩

/-! ### 4. Discrete Gaussian zCDP & sub-Gaussian tails (`Privacy.DiscreteGaussian`) -/

/- 1-D discrete Gaussian exact order-2 Rényi equality, non-integer upper bound, count-query
`(1 / 2)`-zCDP, and composed sharp `(1, 1 / 4)`-DP (`1 / 4 < 1`). -/
example :
    renyiDiv 2 (discreteGaussian 1 one_pos 1) (discreteGaussian 1 one_pos 0) = 1 ∧
    renyiDiv (3 / 2) (discreteGaussian 1 one_pos 1) (discreteGaussian 1 one_pos 0) ≤
      ENNReal.ofReal (3 / 4) ∧
    ZeroConcentratedDP (fun _ _ : Bool => True)
      (addNoise (fun b => if b then 1 else 0) (discreteGaussian 1 one_pos 0)) (1 / 2) ∧
    DifferentiallyPrivate (fun _ _ : Bool => True)
      (addNoise (fun b => if b then 1 else 0) (discreteGaussian 1 one_pos 0)) 1 (1 / 4) := by
  have heq : renyiDiv 2 (discreteGaussian 1 one_pos 1) (discreteGaussian 1 one_pos 0) = 1 := by
    have h := renyiDiv_discreteGaussian_int_eq (σ := 1) (α := 2) one_pos one_lt_two
      (μ := 1) (ν := 0) ⟨2, by norm_num⟩
    simpa using h
  have hle : renyiDiv (3 / 2) (discreteGaussian 1 one_pos 1) (discreteGaussian 1 one_pos 0) ≤
      ENNReal.ofReal (3 / 4) := by
    have h := renyiDiv_discreteGaussian_int_le (σ := 1) (α := 3 / 2) one_pos (by norm_num) 1 0
    push_cast at h
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    norm_num
  have hsens : Sensitivity (fun _ _ : Bool => True)
      (fun b => ((if b then (1 : ℤ) else (0 : ℤ) : ℤ) : ℝ)) 1 := by
    intro x y _
    cases x <;> cases y <;> norm_num
  have hz : ZeroConcentratedDP (fun _ _ : Bool => True)
      (addNoise (fun b => if b then 1 else 0) (discreteGaussian 1 one_pos 0)) (1 / 2) := by
    simpa using zeroConcentratedDP_addNoise_discreteGaussian_div (Δ := 1) (ε := 1)
      one_pos one_pos hsens
  have _hz_gen := zeroConcentratedDP_addNoise_discreteGaussian one_pos hsens
  have hdp : DifferentiallyPrivate (fun _ _ : Bool => True)
      (addNoise (fun b => if b then 1 else 0) (discreteGaussian 1 one_pos 0)) 1 (1 / 4) := by
    refine (hz.differentiallyPrivate_sharp 1).mono le_rfl ?_
    refine (zcdpDelta_le one_lt_two (1 / 2) 1).trans_eq ?_
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num,
      mul_zero, Real.exp_zero, div_one, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_two]
    ennreal_to_real
    norm_num
  exact ⟨heq, hle, hz, hdp⟩

/- Lattice, multivariate `ℤ²` (weighted and isotropic `ℓ₂`), and dyadic scaled-grid `2⁻³ • ℤ`
discrete Gaussian zCDP witnesses. -/
example :
    ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => ZLattice.discreteGaussian ZLattice.intLatticeReal 1 one_pos
        (ZLattice.intLatticeRealEquiv (if b then 1 else 0) : ℝ)) Real.pi ∧
    ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (piFintype fun j : Fin 2 =>
        discreteGaussian (if j = 0 then (1 : ℝ) else 2) (by split_ifs <;> norm_num) 0).map
          fun y j => (if b then (if j = 0 then (1 : ℤ) else 2) else 0) + y j) 1 ∧
    ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (piFintype fun _ : Fin 2 => discreteGaussian 1 one_pos 0).map
        fun y j => (if b then (if j = 0 then (1 : ℤ) else 2) else 0) + y j) (5 / 2) ∧
    ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (discreteGaussianGrid (1 / 8) 1 (by norm_num) one_pos 0).map
        ((1 / 8 : ℝ) * ((if b then (4 : ℤ) else (0 : ℤ) : ℤ) : ℝ) + ·)) (1 / 8) := by
  have hlat : ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => ZLattice.discreteGaussian ZLattice.intLatticeReal 1 one_pos
        (ZLattice.intLatticeRealEquiv (if b then 1 else 0) : ℝ)) Real.pi := by
    have h := zeroConcentratedDP_discreteGaussian ZLattice.intLatticeReal
      (Adj := fun _ _ : Bool => True) (s := 1) (Δ := 1)
      (q := fun b : Bool => ZLattice.intLatticeRealEquiv (if b then 1 else 0)) one_pos
      fun x y _ => by cases x <;> cases y <;> simp [ZLattice.coe_intLatticeRealEquiv]
    simpa using h
  have _heq := renyiDiv_discreteGaussian_eq ZLattice.intLatticeReal one_pos one_lt_two
    (μ := ZLattice.intLatticeRealEquiv 1) (ν := ZLattice.intLatticeRealEquiv 0)
    ((ZLattice.mem_intLatticeReal_iff _).mpr ⟨2, by simp [ZLattice.coe_intLatticeRealEquiv]⟩)
  have hwt : ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (piFintype fun j : Fin 2 =>
        discreteGaussian (if j = 0 then (1 : ℝ) else 2) (by split_ifs <;> norm_num) 0).map
          fun y j => (if b then (if j = 0 then (1 : ℤ) else 2) else 0) + y j) 1 := by
    have h := zeroConcentratedDP_piFintype_discreteGaussian
      (Adj := fun _ _ : Bool => True)
      (q := fun b (j : Fin 2) => if b then (if j = 0 then (1 : ℤ) else 2) else 0)
      (σ := fun j : Fin 2 => if j = 0 then (1 : ℝ) else 2) (fun j => by split_ifs <;> norm_num)
      (ε := Real.sqrt 2) fun x y _ => by
        rw [Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
        cases x <;> cases y <;> norm_num
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) / 2 = 1 by norm_num] using h
  have hiso : ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (piFintype fun _ : Fin 2 => discreteGaussian 1 one_pos 0).map
        fun y j => (if b then (if j = 0 then (1 : ℤ) else 2) else 0) + y j) (5 / 2) := by
    have h := zeroConcentratedDP_piFintype_discreteGaussian_isotropic
      (Adj := fun _ _ : Bool => True)
      (q := fun b (j : Fin 2) => if b then (if j = 0 then (1 : ℤ) else 2) else 0)
      (σ := 1) (Δ := Real.sqrt 5) one_pos fun x y _ => by
        rw [Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
        cases x <;> cases y <;> norm_num
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), one_pow, mul_one] using h
  have hgrid : ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => (discreteGaussianGrid (1 / 8) 1 (by norm_num) one_pos 0).map
        ((1 / 8 : ℝ) * ((if b then (4 : ℤ) else (0 : ℤ) : ℤ) : ℝ) + ·)) (1 / 8) := by
    have h := zeroConcentratedDP_discreteGaussianGrid (γ := 1 / 8) (σ := 1) (Δ := 1 / 2)
      (Adj := fun _ _ : Bool => True) (q := fun b : Bool => if b then 4 else 0)
      (by norm_num) one_pos fun x y _ => by cases x <;> cases y <;> norm_num
    simpa only [show (1 / 2 : ℝ) ^ 2 / (2 * 1 ^ 2) = 1 / 8 by norm_num] using h
  have _hgrid_app := discreteGaussianGrid_apply_mul (1 / 8) 1 (by norm_num) one_pos 0 4
  have _hgrid_div := discreteGaussianGrid_apply_mul_eq_div (1 / 8) 1 (by norm_num) one_pos 0 4
  have _hgrid_renyi := renyiDiv_discreteGaussianGrid_le (γ := 1 / 8) (σ := 1) (α := 2)
    (by norm_num) one_pos one_lt_two 4 0
  exact ⟨hlat, hwt, hiso, hgrid⟩

/- Sub-Gaussian MGF, zero mean, variance `≤ σ²`, and non-vacuous `< 1` tail bounds for
`discreteGaussian`. -/
example :
    (∑' z : ℤ, (discreteGaussian 1 one_pos 0 z).toReal * Real.exp (z : ℝ)) ≤ Real.exp (1 / 2) ∧
    (∑' z : ℤ, (discreteGaussian 1 one_pos 0 z).toReal * (z : ℝ)) = 0 ∧
    (∑' z : ℤ, (discreteGaussian 1 one_pos 0 z).toReal * (z : ℝ) ^ 2) ≤ 1 ∧
    (discreteGaussian 1 one_pos 0).toOuterMeasure {z : ℤ | (2 : ℝ) ≤ |(z : ℝ)|} < 1 ∧
    (addNoise (fun b : Bool => if b then 1 else 0)
        (discreteGaussian 1 one_pos 0) true).toOuterMeasure
        {y : ℤ | (2 : ℝ) ≤ |((y - 1 : ℤ) : ℝ)|} < 1 := by
  have hmgf : (∑' z : ℤ, (discreteGaussian 1 one_pos 0 z).toReal * Real.exp (z : ℝ)) ≤
      Real.exp (1 / 2) := by
    simpa using discreteGaussian_mgf_le one_pos 1
  have hmean := discreteGaussian_mean one_pos
  have hvar : (∑' z : ℤ, (discreteGaussian 1 one_pos 0 z).toReal * (z : ℝ) ^ 2) ≤ 1 := by
    simpa using discreteGaussian_second_moment_le one_pos
  have h2e : 2 * Real.exp (-2 : ℝ) < 1 := by
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hlt1 : ENNReal.ofReal (2 * Real.exp (-2 : ℝ)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr h2e
  have htail : (discreteGaussian 1 one_pos 0).toOuterMeasure {z : ℤ | (2 : ℝ) ≤ |(z : ℝ)|} < 1 := by
    have h := discreteGaussian_toOuterMeasure_abs_ge_le (σ := 1) (r := 2) one_pos (by norm_num)
    rw [show -(2 : ℝ) ^ 2 / (2 * 1 ^ 2) = -2 by norm_num] at h
    exact h.trans_lt hlt1
  have hacc :
      (addNoise (fun b : Bool => if b then 1 else 0)
          (discreteGaussian 1 one_pos 0) true).toOuterMeasure
          {y : ℤ | (2 : ℝ) ≤ |((y - 1 : ℤ) : ℝ)|} < 1 := by
    have h := addNoise_discreteGaussian_toOuterMeasure_abs_sub_le
      (fun b : Bool => if b then 1 else 0) (σ := 1) (r := 2) one_pos (by norm_num) true
    simp only [↓reduceIte, show -(2 : ℝ) ^ 2 / (2 * 1 ^ 2) = -2 by norm_num] at h
    exact h.trans_lt hlt1
  have _heq_int := discreteGaussian_eq_discreteGaussianInt 1 one_pos 0
  have _hici := discreteGaussian_toOuterMeasure_Ici_le (σ := 1) (r := 2) one_pos (by norm_num)
  exact ⟨hmgf, hmean, hvar, htail, hacc⟩

/-! ### zCDP group privacy and approximate zCDP -/

/- Rényi triangle-like inequality, `zcdpDelta_le_exp_sq_div` non-vacuous `< 1` witness, and
quadratic `(k ^ 2 * ρ)`-zCDP group privacy for a discrete Gaussian sum on `Fin 3 → Bool`. -/
example :
    (let q : (Fin 3 → Bool) → ℤ := fun x => ∑ i : Fin 3, if x i then 1 else 0
     ZeroConcentratedDP (fun x y => hammingDist x y ≤ 2)
       (addNoise q (discreteGaussian 1 one_pos 0)) 2) ∧
    zcdpDelta (1 / 2) 2 < 1 := by
  let q : (Fin 3 → Bool) → ℤ := fun x => ∑ i : Fin 3, if x i then 1 else 0
  have hsens : Sensitivity HammingAdjacent (fun x => (q x : ℝ)) 1 := by
    intro x y hxy
    by_cases h : x = y
    · simp [h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hdiff : ((q x : ℝ) - q y) =
        ((if x i then (1 : ℝ) else 0) - (if y i then 1 else 0)) := by
      dsimp only [q]
      push_cast
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · intro j _ hji; rw [hxy.eq_of_ne hi hji, sub_self]
      · simp
    rw [hdiff]
    cases x i <;> cases y i <;> norm_num
  have hz1 : ZeroConcentratedDP HammingAdjacent (addNoise q (discreteGaussian 1 one_pos 0))
      (1 / 2) := by
    simpa only [one_pow, mul_one] using zeroConcentratedDP_addNoise_discreteGaussian one_pos hsens
  have hz2 : ZeroConcentratedDP (fun x y => hammingDist x y ≤ 2)
      (addNoise q (discreteGaussian 1 one_pos 0)) 2 := by
    simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 * (1 / 2) = 2 by norm_num] using
      hz1.hammingDist_le 2
  have hdiv : zcdpDelta (1 / 2) 2 ≤ ENNReal.ofReal (Real.exp (-(9 / 8)) / (5 / 2)) := by
    have h := zcdpDelta_le_exp_sq_div (ρ := 1 / 2) (ε := 2) (by norm_num) (by norm_num)
    simpa only [show -((2 - (1 / 2 : ℝ)) ^ 2 / (4 * (1 / 2))) = -(9 / 8) by norm_num,
      show 1 + (2 - (1 / 2 : ℝ)) / (2 * (1 / 2)) = 5 / 2 by norm_num] using h
  have hlt1 : zcdpDelta (1 / 2) 2 < 1 := by
    refine hdiv.trans_lt ?_
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    have hexp : Real.exp (-(9 / 8 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have _htri := Cslib.Probability.PMF.renyiDiv_le_mul_renyiDiv_add (α := 2) (k := 2)
    one_lt_two one_lt_two (discreteGaussian 1 one_pos 0) (discreteGaussian 1 one_pos 2)
    (discreteGaussian 1 one_pos 1)
  have _hirrefl : ZeroConcentratedDP (fun x y : Bool => (if x = y then 0 else 1) ≤ 1)
      (fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ)) (1 / 2) := by
    have hz_ne : ZeroConcentratedDP (fun x y : Bool => x ≠ y)
        (fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ)) (1 / 2) := by
      refine ⟨by norm_num, fun x y _ α hα => ?_⟩
      refine (renyiDiv_discreteGaussian_int_le one_pos hα
        (if x then 1 else 0) (if y then 1 else 0)).trans ?_
      cases x <;> cases y <;> simp
    simpa only [Nat.cast_one, one_pow, one_mul] using
      hz_ne.dist_le (dist := fun x y : Bool => if x = y then 0 else 1)
        (fun x y hxy => if h : x = y then h else by simp [h] at hxy)
        (fun _ x y hxy => if h : x = y then by simp [h] at hxy else ⟨x, by simp, h⟩) 1
  exact ⟨hz2, hlt1⟩

/- Approximate zCDP closure, randomized-event equivalence, `(ε, δ)`-DP embedding, and DP
conversions. -/
example :
    ApproxZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ)) (1 / 2) 0 := by
  have hz_base : ZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ)) (1 / 2) := by
    refine ⟨by norm_num, fun x y _ α hα => ?_⟩
    refine (renyiDiv_discreteGaussian_int_le one_pos hα
      (if x then 1 else 0) (if y then 1 else 0)).trans ?_
    cases x <;> cases y <;> simp
  have ha0 : ApproxZeroConcentratedDP (fun _ _ : Bool => True)
      (fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ)) (1 / 2) 0 :=
    hz_base.approxZeroConcentratedDP (fun _ _ h => h)
  have _hiff0 := (ApproxZeroConcentratedDP.iff_zeroConcentratedDP_of_zero
    (Adj := fun _ _ : Bool => True)
    (M := fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ))
    (ρ := 1 / 2) (fun _ _ h => h)).mp ha0
  have _hiff_jf := (ApproxZeroConcentratedDP.iff_exists_joint_filter
    (Adj := fun _ _ : Bool => True)
    (M := fun b => discreteGaussian 1 one_pos (((if b then (1 : ℤ) else 0) : ℤ) : ℝ))
    (ρ := 1 / 2) (δ := 0) (by norm_num) zero_lt_one).mp ha0
  have _hmap := ha0.map (fun z : ℤ => z + 1)
  have _hprod := ha0.prod ha0
  have _hsharp := ha0.differentiallyPrivate_sharp 2
  have _hexp := ha0.differentiallyPrivate_exp_sq_div (ε := 2) (by norm_num) (by norm_num)
  have _hdp := ha0.differentiallyPrivate (δ' := 1 / 10) (by norm_num)
  have hdp_const : DifferentiallyPrivate (fun _ _ : Bool => True)
      (fun _ : Bool => PMF.pure (0 : ℤ)) 1 (1 / 4) := fun _ _ _ S => by
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp zero_le_one)
    calc (PMF.pure (0 : ℤ)).toOuterMeasure S
        ≤ ENNReal.ofReal (Real.exp 1) * (PMF.pure (0 : ℤ)).toOuterMeasure S :=
          le_mul_of_one_le_left' this
      _ ≤ ENNReal.ofReal (Real.exp 1) * (PMF.pure (0 : ℤ)).toOuterMeasure S + 1 / 4 := le_self_add
  have _hfrom_dp := hdp_const.approxZeroConcentratedDP (fun _ _ h => h)
  have _hhet := DifferentiallyPrivate.adaptiveComposition_approxZCDP
    (Adj := fun _ _ : Bool => True) (M := fun _ _ => PMF.pure (0 : ℤ))
    (ε := fun _ => 1) (δ := fun _ => 1 / 4) (fun _ _ h => h) 2 (fun _ _ => hdp_const)
    (δ' := 1 / 10) (by norm_num)
  exact ha0

/- Transcript-dependent 2-round `ApproxZeroConcentratedDP.adaptiveComposition` +
`differentiallyPrivate_exp_sq_div` witness with nontrivial `δ i > 0` survival failure product and
concrete non-vacuous `< 1` total failure slack. -/
example :
    (let M : List ℤ → Bool → PMF ℤ := fun h b =>
        addNoise (fun x : Bool =>
            if h.headD 0 = 0 then (if x then (1 : ℤ) else 0) else (if x then 0 else 1))
          (discreteGaussian (if h.length = 0 then 2 else 4) (by split_ifs <;> norm_num) 0) b
     DifferentiallyPrivate (fun _ _ : Bool => True)
       (Cslib.Privacy.adaptiveComposition M 2) 2
       (ENNReal.ofReal (7 / 25) + (1 - ENNReal.ofReal (7 / 25)) *
         ENNReal.ofReal (Real.exp (-((2 - (5 / 32 : ℝ)) ^ 2 / (4 * (5 / 32)))) /
           (1 + (2 - (5 / 32 : ℝ)) / (2 * (5 / 32)))))) ∧
    (ENNReal.ofReal (7 / 25) + (1 - ENNReal.ofReal (7 / 25)) *
      ENNReal.ofReal (Real.exp (-((2 - (5 / 32 : ℝ)) ^ 2 / (4 * (5 / 32)))) /
        (1 + (2 - (5 / 32 : ℝ)) / (2 * (5 / 32))))) < 1 := by
  let M : List ℤ → Bool → PMF ℤ := fun h b =>
    addNoise (fun x : Bool =>
        if h.headD 0 = 0 then (if x then (1 : ℤ) else 0) else (if x then 0 else 1))
      (discreteGaussian (if h.length = 0 then 2 else 4) (by split_ifs <;> norm_num) 0) b
  let ρf : ℕ → ℝ := fun i => if i = 0 then 1 / 8 else 1 / 32
  let δf : ℕ → ℝ≥0∞ := fun i => if i = 0 then ENNReal.ofReal (1 / 10) else ENNReal.ofReal (1 / 5)
  have hround : ∀ h : List ℤ, h.length < 2 →
      ApproxZeroConcentratedDP (fun _ _ : Bool => True) (M h) (ρf h.length) (δf h.length) := by
    intro h _
    have hsens : Sensitivity (fun _ _ : Bool => True)
        (fun x : Bool => ((if h.headD 0 = 0 then (if x then (1 : ℤ) else 0)
          else (if x then 0 else 1) : ℤ) : ℝ)) 1 := by
      intro x y _; split_ifs <;> cases x <;> cases y <;> norm_num
    have hz := zeroConcentratedDP_addNoise_discreteGaussian
      (σ := if h.length = 0 then 2 else 4) (by split_ifs <;> norm_num) hsens
    have hρeq : (1 : ℝ) ^ 2 / (2 * (if h.length = 0 then (2 : ℝ) else 4) ^ 2) = ρf h.length := by
      dsimp only [ρf]; split_ifs <;> norm_num
    rw [hρeq] at hz
    exact (hz.approxZeroConcentratedDP (fun _ _ h => h)).mono le_rfl (bot_le)
  have hcomp : ApproxZeroConcentratedDP (fun _ _ : Bool => True)
      (Cslib.Privacy.adaptiveComposition M 2) (5 / 32) (ENNReal.ofReal (7 / 25)) := by
    have hc := ApproxZeroConcentratedDP.adaptiveComposition (δ := δf) 2
      (fun i _ => by dsimp only [ρf]; split_ifs <;> norm_num) hround
    have hsum : ∑ i ∈ Finset.range 2, ρf i = 5 / 32 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ρf]; norm_num
    have hprod : (1 : ℝ≥0∞) - ∏ i ∈ Finset.range 2, (1 - δf i) = ENNReal.ofReal (7 / 25) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, δf, ↓reduceIte,
        Nat.one_ne_zero]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
        ← ENNReal.ofReal_sub _ (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_sub _ (by norm_num)]
      congr 1; norm_num
    rwa [hsum, hprod] at hc
  have hdp2 := hcomp.differentiallyPrivate_exp_sq_div (ε := 2) (by norm_num) (by norm_num)
  refine ⟨hdp2, ?_⟩
  set q : ℝ := Real.exp (-((2 - (5 / 32 : ℝ)) ^ 2 / (4 * (5 / 32)))) /
    (1 + (2 - (5 / 32 : ℝ)) / (2 * (5 / 32)))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    have hexp : Real.exp (-((2 - (5 / 32 : ℝ)) ^ 2 / (4 * (5 / 32)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by norm_num)
    have hden : (2 : ℝ) < 1 + (2 - (5 / 32 : ℝ)) / (2 * (5 / 32)) := by norm_num
    exact (div_lt_one (by linarith)).mpr (by linarith)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  linarith

end CslibFrontierTests.ProbAzumaRenyi
