/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Strategic.Dominance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Informational asymmetries in security: hidden-action deterrence and markets for lemons

Anderson, Moore, Nagaraja, and Ozment ([AndersonMooreNagarajaOzment2007], §25.3, pp. 636–638)
analyze two foundational forms of informational asymmetry in information security:

1. **Hidden-action attacks (§25.3.1, pp. 636–637; [Moore2005]):**
   * An attacker with gain `G` and sanction `P` facing observability probabilities
     `p_low ≤ p_high` partitions into three regimes: always deterred (`G ≤ p_low * P`),
     the **hidden-action attack regime** (`p_low * P < G ≤ p_high * P`), and undeterrable
     (`p_high * P < G`).
   * In a two-player strategic **inspection / auditing game** (`InspectionGameSpec`), when
     `0 < gain < detectProb * sanction` and `0 < auditCost < detectProb * victimLoss`, there is no
     pure Nash equilibrium and the unique mixed Nash equilibrium has attack probability
     `auditCost / (detectProb * victimLoss)` and audit probability `gain / (detectProb * sanction)`
     (both strictly decreasing in `detectProb`), whereas once `detectProb * sanction < gain`,
     attacking becomes a strictly dominant strategy.
   * Under an unobservable-care **deductible contract** (`DeductibleSpec`, p. 637), a deductible
     `d` induces care iff `careCost / (reckProb - safeProb) ≤ d`, eliminating the need for
     observation at the unavoidable expected out-of-pocket cost `safeProb * d > 0` borne even by
     careful agents.

2. **Hidden information — Akerlof's "Market for Lemons" (§25.3.2, p. 638; [Akerlof1970]):**
   * A general finite-type adverse-selection market `LemonsMarket τ` with seller supply, buyer
     valuations, seller reservation prices, and rational-expectation competitive equilibria
     `IsAdverseSelectionEq`.
   * **Two-type sharp phase transition**: whenever pooled average buyer valuation `v_avg` lies
     strictly below high-quality seller reservation `c_H` (with `v_L < v_H`, `c_L < c_H`,
     `0 < w_L`), every adverse-selection equilibrium completely excludes high-quality goods
     (`q 1 = 0`), collapses the price to `≤ v_L`, and incurs strict social-surplus loss
     `w_H * (v_H - c_H)`; conversely, pooling full trade at `p = v_avg` is an equilibrium iff
     `c_H ≤ v_avg`.
   * **General `n`-tier cascading unraveling**: if every prefix tier above `k₀` has prefix average
     buyer valuation strictly below its reservation price, every tier above `k₀` is driven out of
     every adverse-selection equilibrium.
   * **Continuous uniform collapse**: on `[0, qMax]` with seller reservation `θ` and buyer
     valuation `α * θ`, `α < 2` precludes trade at every positive price `p > 0` even when
     `1 < α < 2`, whereas `2 ≤ α` sustains full trade.

## Main definitions

* `Cslib.GameTheory.HiddenActionSpec`, `HiddenActionSpec.expectedAttackPayoff`: attacker
  observability-threshold model (§25.3.1, p. 637).
* `Cslib.GameTheory.InspectionGameSpec`, `InspectionGameSpec.toCostGame`: two-player attacker vs.
  auditor hidden-action inspection game.
* `Cslib.GameTheory.DeductibleSpec`, `DeductibleSpec.agentExpectedCost`: moral-hazard deductible
  contract model (§25.3.1, p. 637).
* `Cslib.GameTheory.LemonsMarket`, `LemonsMarket.avgBuyerVal`, `LemonsMarket.socialSurplus`,
  `LemonsMarket.IsAdverseSelectionEq`, `Cslib.GameTheory.twoTypeLemonsMarket`: finite-type
  adverse-selection market model (§25.3.2, p. 638; [Akerlof1970]).

## Main results

* `Cslib.GameTheory.HiddenActionSpec.threeRegime_classification`: exact three-regime partition of
  hidden-action attack incentives (§25.3.1, p. 637).
* `Cslib.GameTheory.InspectionGameSpec.not_isPureNash`,
  `Cslib.GameTheory.InspectionGameSpec.isMixedNash_iff_unique`,
  `Cslib.GameTheory.InspectionGameSpec.isStrictlyDominant_attack_of_low_detect`: nonexistence of
  pure Nash, unique mixed Nash equilibrium `(a*, q*)`, and dominance collapse under low detection.
* `Cslib.GameTheory.DeductibleSpec.inducesCare_iff`,
  `Cslib.GameTheory.DeductibleSpec.unavoidable_careful_cost`: exact minimal incentive-compatible
  deductible and unavoidable cost borne by careful agents (§25.3.1, p. 637).
* `Cslib.GameTheory.LemonsMarket.fullInfo_socialSurplus_le`: full-trade efficiency benchmark.
* `Cslib.GameTheory.twoType_unraveling_of_pooledVal_lt`,
  `Cslib.GameTheory.twoType_lemonsOnly_eq`,
  `Cslib.GameTheory.twoType_pooling_eq_iff`: sharp two-type Akerlof unraveling and pooling
  threshold (§25.3.2, p. 638; [Akerlof1970]).
* `Cslib.GameTheory.LemonsMarket.multiTier_unraveling_of_prefix_avg_lt`: general `n`-tier
  cascading adverse-selection unraveling.
* `Cslib.GameTheory.continuous_uniform_market_collapse`,
  `Cslib.GameTheory.continuous_uniform_full_trade`: continuous uniform-quality complete shutdown
  for `α < 2` and full trade for `2 ≤ α`.

## References

* [G. A. Akerlof, *The Market for "Lemons": Quality Uncertainty and the Market
  Mechanism*][Akerlof1970]
* [R. Anderson, T. Moore, S. Nagaraja, and A. Ozment, *Incentives and Information
  Security*][AndersonMooreNagarajaOzment2007], §§25.3.1–25.3.2, pp. 636–638
* [T. Moore, *Countering Hidden-Action Attacks on Networked Systems*][Moore2005]
-/

public noncomputable section

open Finset Function

namespace Cslib.GameTheory

/-! ### Part 1: Hidden-action attacks, inspection equilibria, and deductibles (§25.3.1) -/

/-- Parameters of a single-attacker hidden-action deterrence problem
([AndersonMooreNagarajaOzment2007], §25.3.1, p. 637; [Moore2005]): an attacker obtains utility gain
`gain` from deviating and suffers sanction `sanction` if observed, comparing low observability
`lowObsProb` against high observability `highObsProb`. -/
structure HiddenActionSpec where
  /-- Net utility gain `G` from executing the hidden-action attack. -/
  gain : ℝ
  /-- Penalty `P` imposed on the attacker when the attack is observed. -/
  sanction : ℝ
  /-- Probability `p_low` of observation/punishment when actions are likely to remain hidden. -/
  lowObsProb : ℝ
  /-- Probability `p_high` of observation/punishment when actions are likely to be observed. -/
  highObsProb : ℝ

namespace HiddenActionSpec

/-- Expected net attacker payoff `G - p_obs * P` from launching the attack at observability
`p_obs`. -/
@[expose] def expectedAttackPayoff (H : HiddenActionSpec) (p_obs : ℝ) : ℝ :=
  H.gain - p_obs * H.sanction

/-- Attack deterrence threshold for an arbitrary observability probability `p_obs` when
`0 < H.sanction`: the attack is deterred (`expectedAttackPayoff ≤ 0`) iff `G / P ≤ p_obs`. -/
theorem expectedAttackPayoff_nonpos_iff (H : HiddenActionSpec) (hP : 0 < H.sanction) (p_obs : ℝ) :
    H.expectedAttackPayoff p_obs ≤ 0 ↔ H.gain / H.sanction ≤ p_obs := by
  simp only [expectedAttackPayoff, sub_nonpos, div_le_iff₀ hP]

/-- **Three-regime hidden-action classification** ([AndersonMooreNagarajaOzment2007], §25.3.1,
p. 637): for `lowObsProb ≤ highObsProb` and `0 ≤ sanction`:
1. If `gain ≤ lowObsProb * sanction`, attacking is unprofitable under both regimes (no attack).
2. If `lowObsProb * sanction < gain ≤ highObsProb * sanction`, attacking is strictly profitable
   under low observability yet deterred under high observability (the hidden-action attack window).
3. If `highObsProb * sanction < gain`, attacking is strictly profitable even under high
   observability. -/
theorem threeRegime_classification (H : HiddenActionSpec)
    (hObs : H.lowObsProb ≤ H.highObsProb) (hP : 0 ≤ H.sanction) :
    (H.gain ≤ H.lowObsProb * H.sanction →
      H.expectedAttackPayoff H.lowObsProb ≤ 0 ∧ H.expectedAttackPayoff H.highObsProb ≤ 0) ∧
    (H.lowObsProb * H.sanction < H.gain ∧ H.gain ≤ H.highObsProb * H.sanction →
      0 < H.expectedAttackPayoff H.lowObsProb ∧ H.expectedAttackPayoff H.highObsProb ≤ 0) ∧
    (H.highObsProb * H.sanction < H.gain →
      0 < H.expectedAttackPayoff H.lowObsProb ∧ 0 < H.expectedAttackPayoff H.highObsProb) := by
  have hmono : H.lowObsProb * H.sanction ≤ H.highObsProb * H.sanction :=
    mul_le_mul_of_nonneg_right hObs hP
  simp only [expectedAttackPayoff]
  exact ⟨fun h => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun h => ⟨by linarith, by linarith⟩⟩

end HiddenActionSpec

/-- Two-player **hidden-action inspection / auditing game** (original strategic formalization of
the observability/punishment trade-off in [AndersonMooreNagarajaOzment2007], §25.3.1, pp. 636–637):
player `0` (attacker) chooses whether to attack (`true`) or act honestly (`false`), while player
`1` (defender) chooses whether to audit/monitor (`true`) at cost `auditCost` or skip monitoring
(`false`). Auditing detects an attack with probability `detectProb`, imposing `sanction` on the
attacker and preventing fraction `detectProb` of the defender's `victimLoss`. -/
structure InspectionGameSpec where
  /-- Attacker gain `G` from a successful attack. -/
  gain : ℝ
  /-- Sanction `P` suffered by the attacker if caught by an audit. -/
  sanction : ℝ
  /-- Loss `L` suffered by the defender from an undetected attack. -/
  victimLoss : ℝ
  /-- Cost `c` paid by the defender to run an audit/monitoring check. -/
  auditCost : ℝ
  /-- Probability `p` that an active audit detects an attack. -/
  detectProb : ℝ

namespace InspectionGameSpec

/-- Strategic `CostGame (Fin 2) (fun _ => Bool)` induced by `I` (`0` = attacker, `1` = defender;
attacker minimizes negated expected payoff, defender minimizes expected loss plus audit cost). -/
@[expose] def toCostGame (I : InspectionGameSpec) : CostGame (Fin 2) (fun _ => Bool) where
  cost i s :=
    match i with
    | ⟨0, _⟩ =>
      if s 0 then (if s 1 then I.detectProb * I.sanction - I.gain else -I.gain) else 0
    | ⟨1, _⟩ =>
      (if s 1 then I.auditCost else 0) +
        if s 0 then (if s 1 then (1 - I.detectProb) * I.victimLoss else I.victimLoss) else 0

/-- **Low-observability dominance collapse**: whenever `detectProb * sanction < gain` (and
`0 < gain`), attacking (`true`) is a strictly dominant strategy for the attacker (`0`). -/
theorem isStrictlyDominant_attack_of_low_detect (I : InspectionGameSpec)
    (hG : 0 < I.gain) (hLow : I.detectProb * I.sanction < I.gain) :
    I.toCostGame.IsStrictlyDominantStrategy 0 true := by
  intro s b hb
  have hbf : b = false := Bool.eq_false_iff.mpr hb
  subst hbf
  simp only [toCostGame, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    ↓reduceIte, Bool.false_eq_true]
  cases s 1 <;> simp <;> linarith

/-- **Nonexistence of pure Nash equilibria** in the interior inspection regime: when
`0 < gain < detectProb * sanction` and `0 < auditCost < detectProb * victimLoss`, no pure strategy
profile is a Nash equilibrium of `I.toCostGame`. -/
theorem not_isPureNash (I : InspectionGameSpec)
    (hG : 0 < I.gain) (hDetA : I.gain < I.detectProb * I.sanction)
    (hC : 0 < I.auditCost) (hDetD : I.auditCost < I.detectProb * I.victimLoss)
    (s : Fin 2 → Bool) : ¬ I.toCostGame.IsPureNash s := by
  intro hN
  cases h0 : s 0 <;> cases h1 : s 1
  · have h := hN 0 true
    simp only [toCostGame, h0, h1, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, Bool.false_eq_true] at h
    linarith
  · have h := hN 1 false
    simp only [toCostGame, h0, h1, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      ↓reduceIte, Bool.false_eq_true] at h
    linarith
  · have h := hN 1 true
    simp only [toCostGame, h0, h1, update_self, update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      ↓reduceIte, Bool.false_eq_true] at h
    linarith
  · have h := hN 0 false
    simp only [toCostGame, h0, h1, update_self, ↓reduceIte, Bool.false_eq_true] at h
    linarith

private theorem sum_fin2_bool (F : (Fin 2 → Bool) → ℝ) :
    (∑ s : Fin 2 → Bool, F s) =
      F ![false, false] + F ![false, true] + F ![true, false] + F ![true, true] := by
  have heq : (∑ s : Fin 2 → Bool, F s) =
      ∑ u : Bool × Bool, F ![u.1, u.2] :=
    (Fintype.sum_equiv (finTwoArrowEquiv Bool).symm (fun u : Bool × Bool => F ![u.1, u.2]) F
      fun _ => rfl).symm
  rw [heq, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

private theorem inspection_deviationCost_eval (I : InspectionGameSpec) (m : Fin 2 → Bool → ℝ)
    (hm : ∀ i, IsMixedStrategy (m i)) :
    I.toCostGame.deviationCost m 0 false = 0 ∧
    I.toCostGame.deviationCost m 0 true = m 1 true * (I.detectProb * I.sanction) - I.gain ∧
    I.toCostGame.deviationCost m 1 false = m 0 true * I.victimLoss ∧
    I.toCostGame.deviationCost m 1 true =
      I.auditCost + m 0 true * (1 - I.detectProb) * I.victimLoss := by
  have h0f : m 0 false = 1 - m 0 true := by
    have := (hm 0).sum_eq_one; simp only [Fintype.sum_bool] at this; linarith
  have h1f : m 1 false = 1 - m 1 true := by
    have := (hm 1).sum_eq_one; simp only [Fintype.sum_bool] at this; linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [CostGame.deviationCost_def, sum_fin2_bool]
    simp only [productWeight_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      toCostGame, update_self, update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      update_of_ne (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte, Bool.false_eq_true, h0f, h1f]
    ring

private theorem isMixedStrategy_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMixedStrategy (fun b : Bool => if b then p else 1 - p) :=
  isMixedStrategy_iff.2
    ⟨fun b => by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith,
      by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring⟩

/-- **Unique mixed Nash equilibrium of the inspection game**: in the interior regime
`0 < gain < detectProb * sanction` and `0 < auditCost < detectProb * victimLoss`, the unique mixed
Nash equilibrium mixes attack with probability `a* = auditCost / (detectProb * victimLoss) ∈ (0, 1)`
and audit with probability `q* = gain / (detectProb * sanction) ∈ (0, 1)`. -/
theorem isMixedNash_iff_unique (I : InspectionGameSpec)
    (hG : 0 < I.gain) (hDetA : I.gain < I.detectProb * I.sanction)
    (hC : 0 < I.auditCost) (hDetD : I.auditCost < I.detectProb * I.victimLoss)
    (mix : Fin 2 → Bool → ℝ) :
    I.toCostGame.IsMixedNash mix ↔
      mix 0 = (fun b => if b then I.auditCost / (I.detectProb * I.victimLoss)
        else 1 - I.auditCost / (I.detectProb * I.victimLoss)) ∧
      mix 1 = (fun b => if b then I.gain / (I.detectProb * I.sanction)
        else 1 - I.gain / (I.detectProb * I.sanction)) := by
  set aStar : ℝ := I.auditCost / (I.detectProb * I.victimLoss)
  set qStar : ℝ := I.gain / (I.detectProb * I.sanction)
  have hpP : 0 < I.detectProb * I.sanction := hG.trans hDetA
  have hpL : 0 < I.detectProb * I.victimLoss := hC.trans hDetD
  have ha0 : 0 < aStar := div_pos hC hpL
  have ha1 : aStar < 1 := (div_lt_one hpL).mpr hDetD
  have hq0 : 0 < qStar := div_pos hG hpP
  have hq1 : qStar < 1 := (div_lt_one hpP).mpr hDetA
  constructor
  · intro hM
    obtain ⟨hA0, hA1, hD0, hD1⟩ := I.inspection_deviationCost_eval mix hM.1
    have h0sum : mix 0 false + mix 0 true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using (hM.1 0).sum_eq_one
    have h1sum : mix 1 false + mix 1 true = 1 := by
      simpa only [Fintype.sum_bool, add_comm] using (hM.1 1).sum_eq_one
    have hexp0 : I.toCostGame.expectedCost mix 0 =
        mix 0 true * (mix 1 true * (I.detectProb * I.sanction) - I.gain) := by
      rw [← I.toCostGame.sum_mul_deviationCost_eq_expectedCost mix (hM.1 0).sum_eq_one,
        Fintype.sum_bool, hA0, hA1]
      ring
    have hexp1 : I.toCostGame.expectedCost mix 1 =
        mix 1 false * (mix 0 true * I.victimLoss) +
          mix 1 true * (I.auditCost + mix 0 true * (1 - I.detectProb) * I.victimLoss) := by
      rw [← I.toCostGame.sum_mul_deviationCost_eq_expectedCost mix (hM.1 1).sum_eq_one,
        Fintype.sum_bool, hD0, hD1]
      ring
    have h0_le_f := hM.2 0 false; rw [hexp0, hA0] at h0_le_f
    have h0_le_t := hM.2 0 true; rw [hexp0, hA1] at h0_le_t
    have h1_le_f := hM.2 1 false; rw [hexp1, hD0] at h1_le_f
    have h1_le_t := hM.2 1 true; rw [hexp1, hD1] at h1_le_t
    have hm00 := (hM.1 0).nonneg false
    have hm01 := (hM.1 0).nonneg true
    have hm10 := (hM.1 1).nonneg false
    have hm11 := (hM.1 1).nonneg true
    have hd0_ge : mix 0 false * (I.gain - mix 1 true * (I.detectProb * I.sanction)) ≤ 0 := by
      have : mix 0 true * (mix 1 true * (I.detectProb * I.sanction) - I.gain) -
          (mix 1 true * (I.detectProb * I.sanction) - I.gain) =
          mix 0 false * (I.gain - mix 1 true * (I.detectProb * I.sanction)) := by
        rw [show mix 0 false = 1 - mix 0 true by linarith]; ring
      linarith
    have hd1_le : mix 1 true * (I.auditCost - mix 0 true * (I.detectProb * I.victimLoss)) ≤ 0 := by
      have : mix 1 false * (mix 0 true * I.victimLoss) +
          mix 1 true * (I.auditCost + mix 0 true * (1 - I.detectProb) * I.victimLoss) -
          mix 0 true * I.victimLoss =
          mix 1 true * (I.auditCost - mix 0 true * (I.detectProb * I.victimLoss)) := by
        rw [show mix 1 false = 1 - mix 1 true by linarith]; ring
      linarith
    have hd1_ge : mix 1 false * (mix 0 true * (I.detectProb * I.victimLoss) - I.auditCost) ≤ 0 := by
      have : mix 1 false * (mix 0 true * I.victimLoss) +
          mix 1 true * (I.auditCost + mix 0 true * (1 - I.detectProb) * I.victimLoss) -
          (I.auditCost + mix 0 true * (1 - I.detectProb) * I.victimLoss) =
          mix 1 false * (mix 0 true * (I.detectProb * I.victimLoss) - I.auditCost) := by
        rw [show mix 1 false = 1 - mix 1 true by linarith]; ring
      linarith
    have ha_eq : mix 0 true = aStar := by
      have hmul : mix 0 true * (I.detectProb * I.victimLoss) = I.auditCost := by
        rcases eq_or_lt_of_le hm11 with h1z | h1pos
        · exfalso
          have h1z' : mix 1 true = 0 := h1z.symm
          have h1f1 : mix 1 false = 1 := by linarith
          rw [h1z', zero_mul, sub_zero] at hd0_ge
          have hm00_eq : mix 0 false = 0 :=
            le_antisymm (nonpos_of_mul_nonpos_left hd0_ge hG) hm00
          have h01 : mix 0 true = 1 := by linarith
          rw [h1f1, one_mul, h01, one_mul] at hd1_ge
          linarith
        · rcases eq_or_lt_of_le hm10 with h0z | h0pos
          · exfalso
            have h11 : mix 1 true = 1 := by linarith
            rw [h11, one_mul] at h0_le_f hd1_le
            have hm01_eq : mix 0 true = 0 :=
              le_antisymm (nonpos_of_mul_nonpos_left h0_le_f (sub_pos.mpr hDetA)) hm01
            rw [hm01_eq, zero_mul, sub_zero] at hd1_le
            linarith
          · have h1 : I.auditCost - mix 0 true * (I.detectProb * I.victimLoss) ≤ 0 :=
              nonpos_of_mul_nonpos_right hd1_le h1pos
            have h2 : mix 0 true * (I.detectProb * I.victimLoss) - I.auditCost ≤ 0 :=
              nonpos_of_mul_nonpos_right hd1_ge h0pos
            linarith
      dsimp only [aStar]
      rw [← hmul, mul_div_cancel_right₀ _ hpL.ne']
    have hq_eq : mix 1 true = qStar := by
      have hmul : mix 1 true * (I.detectProb * I.sanction) = I.gain := by
        have hm01_pos : 0 < mix 0 true := ha_eq ▸ ha0
        have hm00_pos : 0 < mix 0 false := by linarith [ha_eq ▸ ha1]
        have h1 : mix 1 true * (I.detectProb * I.sanction) - I.gain ≤ 0 :=
          nonpos_of_mul_nonpos_right h0_le_f hm01_pos
        have h2 : I.gain - mix 1 true * (I.detectProb * I.sanction) ≤ 0 :=
          nonpos_of_mul_nonpos_right hd0_ge hm00_pos
        linarith
      dsimp only [qStar]
      rw [← hmul, mul_div_cancel_right₀ _ hpP.ne']
    refine ⟨funext fun b => ?_, funext fun b => ?_⟩
    · cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    · cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
  · rintro ⟨hm0, hm1⟩
    have hwf : ∀ i, IsMixedStrategy (mix i) := fun i => by
      fin_cases i
      · exact hm0.symm ▸ isMixedStrategy_bernoulli ha0.le ha1.le
      · exact hm1.symm ▸ isMixedStrategy_bernoulli hq0.le hq1.le
    obtain ⟨hA0, hA1, hD0, hD1⟩ := I.inspection_deviationCost_eval mix hwf
    have hq_mul : mix 1 true * (I.detectProb * I.sanction) = I.gain := by
      simp only [hm1, ↓reduceIte, qStar]
      exact div_mul_cancel₀ _ hpP.ne'
    have ha_mul : mix 0 true * (I.detectProb * I.victimLoss) = I.auditCost := by
      simp only [hm0, ↓reduceIte, aStar]
      exact div_mul_cancel₀ _ hpL.ne'
    have hD_eq : I.auditCost + mix 0 true * (1 - I.detectProb) * I.victimLoss =
        mix 0 true * I.victimLoss := by
      linarith [show mix 0 true * (1 - I.detectProb) * I.victimLoss =
        mix 0 true * I.victimLoss - mix 0 true * (I.detectProb * I.victimLoss) by ring]
    refine ⟨hwf, fun i b => ?_⟩
    rw [← I.toCostGame.sum_mul_deviationCost_eq_expectedCost mix (hwf i).sum_eq_one,
      Fintype.sum_bool]
    fin_cases i
    · cases b <;> simp only [Fin.zero_eta, hA0, hA1, hq_mul] <;> linarith
    · have hsum1 : mix 1 false + mix 1 true = 1 := by
        simpa only [Fintype.sum_bool, add_comm] using (hwf 1).sum_eq_one
      cases b <;> simp only [Fin.mk_one, hD0, hD1, hD_eq] <;>
        rw [← add_mul, add_comm (mix 1 true), hsum1, one_mul]

end InspectionGameSpec

/-- Parameters of a hidden-action **deductible contract** ([AndersonMooreNagarajaOzment2007],
§25.3.1, p. 637): taking care costs effort `careCost` and lowers the accident probability from
`reckProb` to `safeProb`, facing total accident loss `loss`. Under deductible `d ∈ [0, loss]`,
the insured pays `d` whenever an accident occurs (eliminating the need to observe care). -/
structure DeductibleSpec where
  /-- Unobservable effort cost `e` of taking care. -/
  careCost : ℝ
  /-- Accident probability `q_safe` when taking care. -/
  safeProb : ℝ
  /-- Accident probability `q_reck` when acting recklessly. -/
  reckProb : ℝ
  /-- Maximum insurable accident loss `L`. -/
  loss : ℝ

namespace DeductibleSpec

/-- Expected non-premium cost of the insured agent under deductible `d`:
`careCost + safeProb * d` if taking care (`true`), or `reckProb * d` if reckless (`false`). -/
@[expose] def agentExpectedCost (D : DeductibleSpec) (d : ℝ) (care : Bool) : ℝ :=
  if care then D.careCost + D.safeProb * d else D.reckProb * d

/-- **Minimal incentive-compatible deductible** ([AndersonMooreNagarajaOzment2007], §25.3.1,
p. 637): for `safeProb < reckProb`, deductible `d` induces care iff
`careCost / (reckProb - safeProb) ≤ d`. -/
theorem inducesCare_iff (D : DeductibleSpec) (hProb : D.safeProb < D.reckProb) (d : ℝ) :
    D.agentExpectedCost d true ≤ D.agentExpectedCost d false ↔
      D.careCost / (D.reckProb - D.safeProb) ≤ d := by
  simp only [agentExpectedCost, ↓reduceIte, Bool.false_eq_true,
    div_le_iff₀ (sub_pos.mpr hProb)]
  constructor <;> intro h <;> linarith

/-- **Feasibility and unavoidable cost borne by careful agents**
([AndersonMooreNagarajaOzment2007], §25.3.1, p. 637):
1. A feasible deductible `d ≤ loss` inducing care exists iff
   `careCost ≤ (reckProb - safeProb) * loss`.
2. When `0 ≤ safeProb`, under *every* deductible `d` inducing care, even a careful agent incurs
   expected out-of-pocket claim payment at least `safeProb * (careCost / (reckProb - safeProb))`.
-/
theorem unavoidable_careful_cost (D : DeductibleSpec) (hProb : D.safeProb < D.reckProb) :
    ((∃ d ≤ D.loss, D.agentExpectedCost d true ≤ D.agentExpectedCost d false) ↔
      D.careCost ≤ (D.reckProb - D.safeProb) * D.loss) ∧
    (0 ≤ D.safeProb → ∀ d, D.agentExpectedCost d true ≤ D.agentExpectedCost d false →
      D.safeProb * (D.careCost / (D.reckProb - D.safeProb)) ≤ D.safeProb * d) := by
  refine ⟨⟨?_, ?_⟩, fun hq d hd =>
    mul_le_mul_of_nonneg_left ((D.inducesCare_iff hProb d).mp hd) hq⟩
  · rintro ⟨d, hdl, hd⟩
    have hge := (D.inducesCare_iff hProb d).mp hd
    have hle : D.careCost / (D.reckProb - D.safeProb) ≤ D.loss := hge.trans hdl
    have h := (div_le_iff₀ (sub_pos.mpr hProb)).mp hle
    linarith
  · intro hfeas
    refine ⟨D.careCost / (D.reckProb - D.safeProb),
      (div_le_iff₀ (sub_pos.mpr hProb)).mpr (by linarith),
      (D.inducesCare_iff hProb _).mpr le_rfl⟩

end DeductibleSpec

/-! ### Part 2: Hidden information and Akerlof's "Market for Lemons" (§25.3.2) -/

/-- A finite-type **adverse-selection market** ([Akerlof1970]; [AndersonMooreNagarajaOzment2007],
§25.3.2, p. 638): sellers of quality type `t : τ` have total supply `supply t`, seller reservation
price `sellerRes t`, and buyers value type `t` at `buyerVal t` without being able to observe `t`
before purchase. -/
structure LemonsMarket (τ : Type*) where
  /-- Available supply (mass or count) `w_t` of sellers holding quality type `t`. -/
  supply : τ → ℝ
  /-- Buyers' valuation `v_t` for a good of quality type `t`. -/
  buyerVal : τ → ℝ
  /-- Sellers' reservation value `c_t` for a good of quality type `t`. -/
  sellerRes : τ → ℝ

namespace LemonsMarket

variable {τ : Type*} [Fintype τ] (M : LemonsMarket τ)

/-- Conditional average buyer valuation `(∑ t, q t * buyerVal t) / (∑ t, q t)` of traded goods. -/
@[expose] def avgBuyerVal (q : τ → ℝ) : ℝ :=
  (∑ t, q t * M.buyerVal t) / ∑ t, q t

/-- Realized social gains from trade `∑ t, q t * (buyerVal t - sellerRes t)`. -/
@[expose] def socialSurplus (q : τ → ℝ) : ℝ :=
  ∑ t, q t * (M.buyerVal t - M.sellerRes t)

/-- A posted market price `p` and traded quantities `q : τ → ℝ` form an **adverse-selection
equilibrium** under hidden quality if every type sells feasibly (`0 ≤ q t ≤ supply t`), types with
`sellerRes t < p` sell their entire supply, types with `p < sellerRes t` do not sell, and whenever
positive trade occurs (`0 < ∑ t, q t`), the market price does not exceed `avgBuyerVal q`. -/
structure IsAdverseSelectionEq (p : ℝ) (q : τ → ℝ) : Prop where
  /-- Traded quantity of each type is nonnegative. -/
  nonneg : ∀ t, 0 ≤ q t
  /-- Traded quantity of each type does not exceed available supply. -/
  le_supply : ∀ t, q t ≤ M.supply t
  /-- Every type strictly below market price sells its entire supply. -/
  sellerFull : ∀ t, M.sellerRes t < p → q t = M.supply t
  /-- Every type strictly above market price withdraws from the market. -/
  sellerZero : ∀ t, p < M.sellerRes t → q t = 0
  /-- Buyers are rational under hidden quality: positive trade requires `p ≤ avgBuyerVal q`. -/
  buyerRat : 0 < ∑ t, q t → p ≤ M.avgBuyerVal q

/-- **Full-information efficiency benchmark**: when `sellerRes t ≤ buyerVal t` for every type `t`,
trading full supply `q = M.supply` maximizes `socialSurplus` over all feasible allocations. -/
theorem fullInfo_socialSurplus_le (hGains : ∀ t, M.sellerRes t ≤ M.buyerVal t)
    {q : τ → ℝ} (hq : ∀ t, q t ≤ M.supply t) :
    M.socialSurplus q ≤ M.socialSurplus M.supply :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (hq t) (sub_nonneg.mpr (hGains t))

/-- Helper: replacing the highest-valued active tier's partial quantity `q k` by full supply `s k`
weakly increases the weighted average buyer valuation. -/
private theorem weightedAvg_le_fullTop {A W v q s : ℝ}
    (hqs : q ≤ s) (hWq : 0 < W + q) (hAv : A ≤ W * v) :
    (A + q * v) / (W + q) ≤ (A + s * v) / (W + s) := by
  have hWs : 0 < W + s := by linarith
  rw [div_le_div_iff₀ hWq hWs]
  have hident : (A + s * v) * (W + q) - (A + q * v) * (W + s) = (s - q) * (W * v - A) := by ring
  nlinarith [mul_nonneg (sub_nonneg.mpr hqs) (sub_nonneg.mpr hAv)]

/-- **General `n`-tier cascading adverse-selection unraveling**: on ordered quality tiers
`Fin (n + 1)` with positive supplies `0 < supply k`, nondecreasing buyer valuations
`Monotone buyerVal`, and strictly increasing seller reservations `StrictMono sellerRes`, suppose
every tier `k > k₀` has prefix average buyer valuation (over all tiers `j ≤ k`) strictly below
`sellerRes k`. Then in *every* adverse-selection equilibrium `(p, q)`, all tiers `k > k₀` are
completely driven out of the market (`q k = 0`). -/
theorem multiTier_unraveling_of_prefix_avg_lt {n : ℕ} (M : LemonsMarket (Fin (n + 1)))
    (hSup : ∀ k, 0 < M.supply k) (hVal : Monotone M.buyerVal) (hRes : StrictMono M.sellerRes)
    (k₀ : Fin (n + 1))
    (hUnravel : ∀ k : Fin (n + 1), k₀ < k →
      (∑ j ∈ univ.filter (· ≤ k), M.supply j * M.buyerVal j) /
        (∑ j ∈ univ.filter (· ≤ k), M.supply j) < M.sellerRes k)
    {p : ℝ} {q : Fin (n + 1) → ℝ} (hEq : M.IsAdverseSelectionEq p q) :
    ∀ k, k₀ < k → q k = 0 := by
  by_contra h
  push Not at h
  set active := univ.filter fun k : Fin (n + 1) => 0 < q k
  have hne : active.Nonempty := by
    obtain ⟨k, _, hqk⟩ := h
    exact ⟨k, mem_filter.mpr ⟨mem_univ k, lt_of_le_of_ne (hEq.nonneg k) (Ne.symm hqk)⟩⟩
  set kStar := active.max' hne
  have hkStar_mem : kStar ∈ active := max'_mem active hne
  have hqkStar_pos : 0 < q kStar := (mem_filter.mp hkStar_mem).2
  have hk0_lt : k₀ < kStar := by
    obtain ⟨k, hk, hqk⟩ := h
    have hk_mem : k ∈ active :=
      mem_filter.mpr ⟨mem_univ k, lt_of_le_of_ne (hEq.nonneg k) (Ne.symm hqk)⟩
    exact hk.trans_le (le_max' active k hk_mem)
  have hres_le_p : M.sellerRes kStar ≤ p := by
    by_contra hlt
    exact hqkStar_pos.ne' (hEq.sellerZero kStar (lt_of_not_ge hlt))
  have hlt_full : ∀ j : Fin (n + 1), j < kStar → q j = M.supply j := fun j hj =>
    hEq.sellerFull j ((hRes hj).trans_le hres_le_p)
  have hgt_zero : ∀ j : Fin (n + 1), kStar < j → q j = 0 := fun j hj => by
    by_contra hnz
    have hj_mem : j ∈ active :=
      mem_filter.mpr ⟨mem_univ j, lt_of_le_of_ne (hEq.nonneg j) (Ne.symm hnz)⟩
    exact hj.not_ge (le_max' active j hj_mem)
  -- Split sums into `j < kStar`, `j = kStar`, and `j > kStar`.
  set below := univ.filter (· < kStar)
  have hsplit_le : univ.filter (· ≤ kStar) = insert kStar below := by
    ext j
    simp only [below, mem_filter, mem_univ, true_and, mem_insert, le_iff_eq_or_lt]
  have hkStar_not_below : kStar ∉ below := by simp [below]
  have htot_eq : ∑ j, q j = (∑ j ∈ below, M.supply j) + q kStar := by
    rw [← sum_filter_add_sum_filter_not univ (· ≤ kStar)]
    have hrest : ∑ j ∈ univ.filter (fun x => ¬ x ≤ kStar), q j = 0 :=
      sum_eq_zero fun j hj => hgt_zero j (lt_of_not_ge (mem_filter.mp hj).2)
    rw [hrest, add_zero, hsplit_le, sum_insert hkStar_not_below, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => hlt_full j (mem_filter.mp hj).2
  have hval_eq : ∑ j, q j * M.buyerVal j =
      (∑ j ∈ below, M.supply j * M.buyerVal j) + q kStar * M.buyerVal kStar := by
    rw [← sum_filter_add_sum_filter_not univ (· ≤ kStar)]
    have hrest : ∑ j ∈ univ.filter (fun x => ¬ x ≤ kStar), q j * M.buyerVal j = 0 :=
      sum_eq_zero fun j hj => by rw [hgt_zero j (lt_of_not_ge (mem_filter.mp hj).2), zero_mul]
    rw [hrest, add_zero, hsplit_le, sum_insert hkStar_not_below, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hlt_full j (mem_filter.mp hj).2]
  have hW_nn : 0 ≤ ∑ j ∈ below, M.supply j := sum_nonneg fun j _ => (hSup j).le
  have htot_pos : 0 < ∑ j, q j := by linarith
  have hAv : ∑ j ∈ below, M.supply j * M.buyerVal j ≤
      (∑ j ∈ below, M.supply j) * M.buyerVal kStar := by
    rw [sum_mul]
    exact sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hVal (mem_filter.mp hj).2.le) (hSup j).le
  have havg_le := weightedAvg_le_fullTop (hEq.le_supply kStar) (by linarith) hAv
  have hpref_den : ∑ j ∈ univ.filter (· ≤ kStar), M.supply j =
      (∑ j ∈ below, M.supply j) + M.supply kStar := by
    rw [hsplit_le, sum_insert hkStar_not_below, add_comm]
  have hpref_num : ∑ j ∈ univ.filter (· ≤ kStar), M.supply j * M.buyerVal j =
      (∑ j ∈ below, M.supply j * M.buyerVal j) + M.supply kStar * M.buyerVal kStar := by
    rw [hsplit_le, sum_insert hkStar_not_below, add_comm]
  have hp_le : p ≤ M.avgBuyerVal q := hEq.buyerRat htot_pos
  rw [avgBuyerVal, hval_eq, htot_eq] at hp_le
  have hstrict := hUnravel kStar hk0_lt
  rw [hpref_num, hpref_den] at hstrict
  linarith

end LemonsMarket

/-- Canonical two-type **Akerlof Market for Lemons** (`0` = low quality / lemon, `1` = high
quality / secure product; [Akerlof1970]; [AndersonMooreNagarajaOzment2007], §25.3.2, p. 638). -/
@[expose] def twoTypeLemonsMarket (w_L w_H v_L v_H c_L c_H : ℝ) : LemonsMarket (Fin 2) where
  supply := ![w_L, w_H]
  buyerVal := ![v_L, v_H]
  sellerRes := ![c_L, c_H]

/-- **Akerlof two-type unraveling theorem** ([Akerlof1970]; [AndersonMooreNagarajaOzment2007],
§25.3.2, p. 638): when pooled average buyer valuation `(w_L * v_L + w_H * v_H) / (w_L + w_H)` is
strictly below high-quality seller reservation `c_H` (with `0 < w_L`, `v_L < v_H`, `c_L < c_H`),
in *every* adverse-selection equilibrium `(p, q)`:
1. High-quality goods are completely excluded (`q 1 = 0`).
2. Whenever any trade occurs, the market price collapses to at most `v_L` (`p ≤ v_L`).
3. If `c_L ≤ v_L`, equilibrium social surplus is at least `w_H * (v_H - c_H)` below
   full-information social surplus. -/
theorem twoType_unraveling_of_pooledVal_lt {w_L w_H v_L v_H c_L c_H : ℝ}
    (hwL : 0 < w_L) (hv : v_L < v_H) (hc : c_L < c_H)
    (hPool : (w_L * v_L + w_H * v_H) / (w_L + w_H) < c_H)
    {p : ℝ} {q : Fin 2 → ℝ}
    (hEq : (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).IsAdverseSelectionEq p q) :
    q 1 = 0 ∧
    (0 < ∑ t, q t → p ≤ v_L) ∧
    (c_L ≤ v_L →
      (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).socialSurplus q + w_H * (v_H - c_H) ≤
        (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).socialSurplus ![w_L, w_H]) := by
  set M := twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H
  have hq1_zero : q 1 = 0 := by
    by_contra hq1_ne
    have hq1_pos : 0 < q 1 := lt_of_le_of_ne (hEq.nonneg 1) (Ne.symm hq1_ne)
    have hcH_le_p : c_H ≤ p := by
      by_contra hlt
      exact hq1_pos.ne' (hEq.sellerZero 1 (lt_of_not_ge hlt))
    have hq0_eq : q 0 = w_L := hEq.sellerFull 0 (hc.trans_le hcH_le_p)
    have htot_eq : ∑ t, q t = w_L + q 1 := by
      simp [Fin.sum_univ_two, hq0_eq]
    have htot_pos : 0 < ∑ t, q t := by linarith
    have hp_le : p ≤ M.avgBuyerVal q := hEq.buyerRat htot_pos
    have havg_eq : M.avgBuyerVal q = (w_L * v_L + q 1 * v_H) / (w_L + q 1) := by
      simp [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, M, twoTypeLemonsMarket, hq0_eq]
    have havg_le_pool : (w_L * v_L + q 1 * v_H) / (w_L + q 1) ≤
        (w_L * v_L + w_H * v_H) / (w_L + w_H) :=
      LemonsMarket.weightedAvg_le_fullTop (hEq.le_supply 1) (by linarith)
        (mul_le_mul_of_nonneg_left hv.le hwL.le)
    rw [havg_eq] at hp_le
    linarith
  have hp_collapse : 0 < ∑ t, q t → p ≤ v_L := fun htot => by
    have hp_le := hEq.buyerRat htot
    have htot_eq : ∑ t, q t = q 0 := by
      simp [Fin.sum_univ_two, hq1_zero]
    have hq0_pos : 0 < q 0 := htot_eq ▸ htot
    have havg_eq : M.avgBuyerVal q = v_L := by
      simp only [LemonsMarket.avgBuyerVal, htot_eq, Fin.sum_univ_two, hq1_zero, zero_mul, add_zero,
        M, twoTypeLemonsMarket, Matrix.cons_val_zero]
      exact mul_div_cancel_left₀ v_L hq0_pos.ne'
    exact havg_eq ▸ hp_le
  have hsurplus : c_L ≤ v_L → M.socialSurplus q + w_H * (v_H - c_H) ≤
      M.socialSurplus ![w_L, w_H] := fun hcL => by
    simp only [LemonsMarket.socialSurplus, Fin.sum_univ_two, hq1_zero, zero_mul, add_zero, M,
      twoTypeLemonsMarket, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hq0_le : q 0 ≤ w_L := hEq.le_supply 0
    nlinarith [mul_le_mul_of_nonneg_right hq0_le (sub_nonneg.mpr hcL)]
  exact ⟨hq1_zero, hp_collapse, hsurplus⟩

/-- **Lemons-only positive-trade equilibrium** ([Akerlof1970]; [AndersonMooreNagarajaOzment2007],
§25.3.2, p. 638): when `c_L ≤ v_L < c_H`, trading only lemons at price `p = v_L` forms an
adverse-selection equilibrium with exact buyer break-even `avgBuyerVal = v_L`. -/
theorem twoType_lemonsOnly_eq {w_L w_H v_L v_H c_L c_H : ℝ}
    (hwL : 0 < w_L) (hwH : 0 ≤ w_H) (hcL : c_L ≤ v_L) (hSep : v_L < c_H) :
    (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).IsAdverseSelectionEq v_L ![w_L, 0] ∧
    (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).avgBuyerVal ![w_L, 0] = v_L := by
  have havg : (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).avgBuyerVal ![w_L, 0] = v_L := by
    simp only [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, twoTypeLemonsMarket,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
    exact mul_div_cancel_left₀ v_L hwL.ne'
  refine ⟨⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun _ => havg.ge⟩, havg⟩
  · fin_cases t
    · exact hwL.le
    · exact le_rfl
  · fin_cases t
    · exact le_rfl
    · exact hwH
  · fin_cases t
    · exact fun _ => rfl
    · exact fun hlt => (hlt.not_ge hSep.le).elim
  · fin_cases t
    · exact fun hlt => (hlt.not_ge hcL).elim
    · exact fun _ => rfl

/-- **Sharp two-type pooling threshold**: with `0 < w_L`, `0 < w_H`, and `c_L ≤ c_H`, full-trade
pooling at the pooled average buyer valuation `p = (w_L * v_L + w_H * v_H) / (w_L + w_H)` is an
adverse-selection equilibrium if and only if `c_H ≤ (w_L * v_L + w_H * v_H) / (w_L + w_H)`. -/
theorem twoType_pooling_eq_iff {w_L w_H v_L v_H c_L c_H : ℝ}
    (hwL : 0 < w_L) (hwH : 0 < w_H) (hc : c_L ≤ c_H) :
    (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).IsAdverseSelectionEq
      ((w_L * v_L + w_H * v_H) / (w_L + w_H)) ![w_L, w_H] ↔
      c_H ≤ (w_L * v_L + w_H * v_H) / (w_L + w_H) := by
  set pPool := (w_L * v_L + w_H * v_H) / (w_L + w_H)
  have havg : (twoTypeLemonsMarket w_L w_H v_L v_H c_L c_H).avgBuyerVal ![w_L, w_H] = pPool := by
    simp [LemonsMarket.avgBuyerVal, Fin.sum_univ_two, twoTypeLemonsMarket, pPool]
  constructor
  · intro hEq
    by_contra hlt
    exact hwH.ne' (hEq.sellerZero 1 (lt_of_not_ge hlt))
  · intro hle
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun _ => havg.ge⟩
    · fin_cases t
      · exact hwL.le
      · exact hwH.le
    · fin_cases t <;> exact le_rfl
    · fin_cases t <;> exact fun _ => rfl
    · fin_cases t
      · exact fun hlt => (hlt.not_ge (hc.trans hle)).elim
      · exact fun hlt => (hlt.not_ge hle).elim

/-- **Continuous uniform Akerlof complete market collapse** (standard continuous formulation after
[Akerlof1970]): when seller quality `θ` is uniform on `[0, qMax]` (`0 ≤ qMax`), seller reservation
equals `θ`, and buyer valuation equals `α * θ`, the conditional expected buyer valuation at any
positive price `p > 0` is `α * (min p qMax / 2)`. Whenever `α < 2`, no positive price `p > 0`
satisfies buyer rationality `p ≤ α * (min p qMax / 2)` (complete market shutdown despite strictly
positive gains from trade `(α - 1) * θ > 0` whenever `1 < α < 2`). -/
theorem continuous_uniform_market_collapse {qMax α : ℝ} (hq : 0 ≤ qMax) (hα : α < 2)
    {p : ℝ} (hp : 0 < p) :
    α * (min p qMax / 2) < p := by
  have hmin0 : 0 ≤ min p qMax := le_min hp.le hq
  have hmin_le : min p qMax ≤ p := min_le_left p qMax
  rcases le_or_gt α 0 with hα0 | hα0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hα0 (div_nonneg hmin0 zero_le_two)]
  · have hle : α * (min p qMax / 2) ≤ α * (p / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmin_le zero_le_two) hα0.le
    nlinarith

/-- **Continuous uniform full-trade threshold**: when `2 ≤ α` and `0 < qMax`, the price
`p = α * qMax / 2` satisfies both `qMax ≤ p` (every seller participates) and buyer rationality
`p ≤ α * (min p qMax / 2)`. -/
theorem continuous_uniform_full_trade {qMax α : ℝ} (hq : 0 < qMax) (hα : 2 ≤ α) :
    let p := α * qMax / 2
    qMax ≤ p ∧ p = α * (min p qMax / 2) := by
  intro p
  have hge : qMax ≤ p := by dsimp only [p]; nlinarith
  refine ⟨hge, ?_⟩
  rw [min_eq_right hge]
  dsimp only [p]
  ring

end Cslib.GameTheory
