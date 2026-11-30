/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Reputation.WhitewashingWelfare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Boundary and instance tests for `CslibFrontier.GameTheory.Reputation.WhitewashingWelfare`

Checks non-vacuous witnesses and tight boundaries across:
* finite `k`-period punishment `grimK` (§27.2, p. 681),
* random-matching Reputational-Grim and Personalized-Grim SPNEs (§27.2, Exercise 27.5),
* infinite-horizon whitewashing entry fees and static post-initial exclusion (§27.3–27.3.1),
* dynamic turnover & execution-noise Pay-Your-Dues SPNE (§27.3.1, Exercise 27.4), and
* Friedman–Resnick mixed- and pure-norm social-welfare optimality of Pay-Your-Dues.
-/

public section

namespace CslibFrontierTests.GameTheory.WhitewashingWelfare

open Cslib.GameTheory.Reputation

/-- Finite punishment boundaries: `k = 1` fails even at `δ = 9 / 10`; `k = 2` succeeds at `3 / 4`
(`1 + 27/64 = 91/64 ≤ 96/64 = 3/2`) and fails at `δ = 3 / 5` (`152/125 > 150/125`). -/
theorem test_grimK_boundaries :
    ¬ IsSPNE (9 / 10) (grimK 1) (grimK 1) ∧
    IsSPNE (3 / 4) (grimK 2) (grimK 2) ∧
    ¬ IsSPNE (3 / 5) (grimK 2) (grimK 2) := by
  refine ⟨not_isSPNE_grimK_one (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [isSPNE_grimK_iff (by norm_num) (by norm_num)]; norm_num
  · rw [isSPNE_grimK_iff (by norm_num) (by norm_num)]; norm_num

/-- Random-matching Reputational-Grim (`δ ≥ 1/2`) vs. Personalized-Grim with `N = 9` opponents
(`δ ≥ 9/10`): at `δ = 4/5`, Reputational-Grim is an SPNE whereas Personalized-Grim fails. -/
theorem test_randomMatching_grim_separation :
    repGrimMDP.IsOptimalPolicy (4 / 5) (stationaryPolicy repGrimAct) ∧
    ¬ (persGrimMDP (N := 9) (by omega)).IsOptimalPolicy (4 / 5) (stationaryPolicy persGrimAct) ∧
    (persGrimMDP (N := 9) (by omega)).IsOptimalPolicy (9 / 10) (stationaryPolicy persGrimAct) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isOptimalPolicy_repGrim_iff (by norm_num) (by norm_num)]; norm_num
  · rw [isOptimalPolicy_persGrim_iff (by norm_num) (by norm_num) (by omega)]; norm_num
  · rw [isOptimalPolicy_persGrim_iff (by norm_num) (by norm_num) (by omega)]; norm_num

/-- Infinite-horizon whitewashing entry fee boundaries: `f = 0` fails at `δ = 9/10`, while at
`δ = 2/3` fee `3/2` succeeds and `7/5` fails; at `δ = 1/3`, even `f = 10` fails (`δ < 1/2`). -/
theorem test_entryFee_whitewashing_spne :
    ¬ (entryFeeMDP 0).IsOptimalPolicy (9 / 10) (stationaryPolicy (entryFeeAct (9 / 10) 0)) ∧
    (entryFeeMDP (3 / 2)).IsOptimalPolicy (2 / 3)
      (stationaryPolicy (entryFeeAct (2 / 3) (3 / 2))) ∧
    ¬ (entryFeeMDP (7 / 5)).IsOptimalPolicy (2 / 3)
      (stationaryPolicy (entryFeeAct (2 / 3) (7 / 5))) ∧
    ¬ (entryFeeMDP 10).IsOptimalPolicy (1 / 3)
      (stationaryPolicy (entryFeeAct (1 / 3) 10)) := by
  refine ⟨not_isOptimalPolicy_freeWhitewashGrim (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [isOptimalPolicy_entryFee_iff (by norm_num) (by norm_num)]; norm_num
  · rw [isOptimalPolicy_entryFee_iff (by norm_num) (by norm_num)]; norm_num
  · rw [isOptimalPolicy_entryFee_iff (by norm_num) (by norm_num)]; norm_num

/-- Static-model post-initial exclusion flaw: optimal iff `δ ≥ 1/2`. -/
theorem test_excludePostInitial_spne :
    excludePostInitialMDP.IsOptimalPolicy (1 / 2) (stationaryPolicy excludePostInitialAct) ∧
    ¬ excludePostInitialMDP.IsOptimalPolicy (1 / 3) (stationaryPolicy excludePostInitialAct) := by
  constructor
  · rw [isOptimalPolicy_excludePostInitial_iff (by norm_num) (by norm_num)]
  · rw [isOptimalPolicy_excludePostInitial_iff (by norm_num) (by norm_num)]; norm_num

/-- Dynamic turnover & noise Pay-Your-Dues SPNE boundaries:
* Static noiseless (`q = 0, ε = 0`): `δ = 1/2` holds, `δ = 2/5` fails.
* Turnover + noise (`q = 1/5, ε = 1/10`): threshold is `2 - 1/5 - 1/5 + 1/25 = 41/25`, so
  `δ = 25/41` holds and `δ = 3/5` fails (`3/5 * 41/25 = 123/125 < 1`). -/
theorem test_pydDynamic_spne_boundaries :
    (pydDynamicMDP (q := 0) (ε := 0) le_rfl (by norm_num) le_rfl (by norm_num)).IsOptimalPolicy
      (1 / 2) (stationaryPolicy pydDynamicAct) ∧
    ¬ (pydDynamicMDP (q := 0) (ε := 0) le_rfl (by norm_num) le_rfl (by norm_num)).IsOptimalPolicy
      (2 / 5) (stationaryPolicy pydDynamicAct) ∧
    (pydDynamicMDP (q := 1 / 5) (ε := 1 / 10) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).IsOptimalPolicy
      (25 / 41) (stationaryPolicy pydDynamicAct) ∧
    ¬ (pydDynamicMDP (q := 1 / 5) (ε := 1 / 10) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).IsOptimalPolicy
      (3 / 5) (stationaryPolicy pydDynamicAct) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isOptimalPolicy_pydDynamic_iff (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
      (by norm_num)]
    norm_num
  · rw [isOptimalPolicy_pydDynamic_iff (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
      (by norm_num)]
    norm_num
  · rw [isOptimalPolicy_pydDynamic_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num
  · rw [isOptimalPolicy_pydDynamic_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    norm_num

/-- Friedman–Resnick welfare optimality witness at `q = 1/4, δ = 4/5`:
* `partialPYD` at `r = 1 / ((4/5) * (7/4)) = 5/7` attains exact maximum mixed-norm welfare
  `2 - (3/8) / (7/5) = 97/56`.
* Pure PYD attains `pydSocialWelfare (1/4) 0 = 13/8 = 91/56`, strictly beating the
  newcomer-vs-newcomer defection alternative `(C, D, C, D)` (`5/4 = 70/56`) mentioned in NRTV
  §27.3, p. 682. -/
theorem test_pyd_welfare_optimality_witnesses :
    let r : ℝ := 1 / ((4 / 5 : ℝ) * (2 - 1 / 4))
    have hr₀ : 0 ≤ r := by norm_num [r]
    have hr₁ : r ≤ 1 := by norm_num [r]
    (AnonymousNewcomerNorm.partialPYD hr₀ hr₁).IsWhitewashIC (1 / 4) (4 / 5) ∧
    (AnonymousNewcomerNorm.partialPYD hr₀ hr₁).socialWelfare (1 / 4) = 97 / 56 ∧
    PureAnonymousNewcomerNorm.pyd.toNorm.IsWhitewashIC (1 / 4) (4 / 5) ∧
    PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) = 13 / 8 ∧
    (PureAnonymousNewcomerNorm.mk .cooperate .defect .cooperate .defect).toNorm.socialWelfare
      (1 / 4) < PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) := by
  intro r hr₀ hr₁
  have hpart := AnonymousNewcomerNorm.partialPYD_attains_welfare_bound (q := 1 / 4) (δ := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpydIC : PureAnonymousNewcomerNorm.pyd.toNorm.IsWhitewashIC (1 / 4) (4 / 5) := by
    simp only [AnonymousNewcomerNorm.IsWhitewashIC, PureAnonymousNewcomerNorm.toNorm,
      PureAnonymousNewcomerNorm.pyd, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV, pdWelfare, pdPayoff]
    norm_num
  have hpydW : PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) = 13 / 8 := by
    simp only [AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      PureAnonymousNewcomerNorm.toNorm, PureAnonymousNewcomerNorm.pyd, pdWelfare, pdPayoff]
    norm_num
  let altNorm : PureAnonymousNewcomerNorm := ⟨.cooperate, .defect, .cooperate, .defect⟩
  have haltIC : altNorm.toNorm.IsWhitewashIC (1 / 4) (4 / 5) := by
    simp only [AnonymousNewcomerNorm.IsWhitewashIC, PureAnonymousNewcomerNorm.toNorm, altNorm,
      AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
      AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV, pdWelfare, pdPayoff]
    norm_num
  have halt_bound :=
    altNorm.socialWelfare_le_pyd_and_eq_iff (q := 1 / 4) (δ := 4 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) haltIC
  refine ⟨hpart.1, ?_, hpydIC, hpydW, ?_⟩
  · linarith [hpart.2]
  · have hpyd_eq : PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) =
        pydSocialWelfare (1 / 4) 0 := by
      rw [hpydW]; norm_num [pydSocialWelfare]
    rw [hpyd_eq]
    exact lt_of_le_of_ne halt_bound.1 (mt halt_bound.2.mp fun h => by
      have hnn := congrArg PureAnonymousNewcomerNorm.actNN h
      simp [altNorm, PureAnonymousNewcomerNorm.pyd] at hnn)

/-- Transition-consistent stationary newcomer share witness: at `α = 1/5, ε = 1/2`, the exact
fixed point of `pydDynamicMDP`'s transition dynamics is `q = 1/2` (strictly below
`α + (1 - α) * ε = 3/5`), and at `ε = 0` dynamic PYD optimality matches `purePYD.IsWhitewashIC`
and the value-gap bound. -/
theorem test_stationaryNewcomerShare_and_mdp_bridge :
    stationaryNewcomerShare (1 / 5) (1 / 2) = 1 / 2 ∧
    (pydDynamicMDP (q := 1 / 4) (ε := 0) (by norm_num) (by norm_num) le_rfl
        zero_le_one).IsOptimalPolicy (4 / 5) (stationaryPolicy pydDynamicAct) ∧
    (1 - (4 / 5 : ℝ)) / (4 / 5) ≤
      pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 := by
  have hbal :
      (1 / 2 : ℝ) = 1 / 5 + (1 - 1 / 5) * ((1 / 2) * (1 / 2) + (1 - 1 / 2) ^ 2 * (1 / 2)) := by
    norm_num
  have hq : stationaryNewcomerShare (1 / 5) (1 / 2) = 1 / 2 :=
    (eq_stationaryNewcomerShare_of_balance (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hbal).symm
  have hbridge := isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC (δ := 4 / 5) (q := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hic : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 5) :=
    (AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff (by norm_num)).2 (by norm_num)
  have hgap : (1 - (4 / 5 : ℝ)) / (4 / 5) ≤
      pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 := by
    rw [pydVetValue_sub_pydNewValue]; norm_num
  exact ⟨hq, hbridge.2 ⟨hgap, hic⟩, hgap⟩

end CslibFrontierTests.GameTheory.WhitewashingWelfare
