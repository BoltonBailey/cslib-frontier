/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Reputation.RankingSystems
import CslibFrontier.GameTheory.Reputation.SequentialPeerPrediction
import CslibFrontier.GameTheory.Reputation.WhitewashingWelfare

/-!
# Boundary and counterexample tests for reputation, whitewashing, and sequential peer prediction

* Substochastic PageRank single-entry unsaturated increase vs. row-sum-1 saturation boundary.
* Whitewashing Pay-Your-Dues welfare optimality (`altNorm` vs. `pyd`), stationary newcomer share,
  discount-factor boundaries (`δ = 0`, `δ = -1`, `δ = 4 / 7` vs. `1 / 2`), ordinary-`import`
  unfolding of `WhitewashingWelfare` MDPs/`mdpContPayoff`/policies, `excludePostInitialMDP`
  field/payoff checks, and slack vs. binding `socialWelfare_eq_bound_iff` witnesses.
* Sequential peer prediction: static misreport gain vs. history-conditioned restoration on `Fin 3`
  and ex-post budget-balanced sequential transfer on `Fin 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.RankingSystems

open Cslib.GameTheory.Reputation

private noncomputable def halfEdge : TrustGraph (Fin 2) where
  weight i j := if i = 0 ∧ j = 1 then 1 / 2 else 0
  weight_nonneg _ _ := by split_ifs <;> norm_num
  weight_diag i := by fin_cases i <;> simp

/-- A client of the single-entry step with a strict entry increase on an unsaturated row. -/
example {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 ∧
      substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
        substochPageRank ε (TrustGraph.empty (Fin 2)) 1 ∧
      substochPageRank ε halfEdge 0 ≤ substochPageRank ε halfEdge 1 := by
  have hG : (TrustGraph.empty (Fin 2)).IsSubstochastic := fun u => by simp [TrustGraph.empty]
  have hG' : halfEdge.IsSubstochastic := fun u => by
    fin_cases u <;> norm_num [halfEdge, Fin.sum_univ_two]
  have hlt : (TrustGraph.empty (Fin 2)).weight 0 1 < halfEdge.weight 0 1 := by
    norm_num [TrustGraph.empty, halfEdge]
  have htie : substochPageRank ε (TrustGraph.empty (Fin 2)) 0 =
      substochPageRank ε (TrustGraph.empty (Fin 2)) 1 := by
    rw [substochPageRank_fixedPoint hε₀ hε₁ hG, substochPageRank_fixedPoint hε₀ hε₁ hG 1]
    simp [TrustGraph.empty]
  have hother : ∀ x y, (x, y) ≠ (0, 1) →
      halfEdge.weight x y = (TrustGraph.empty (Fin 2)).weight x y := by
    intro x y hxy
    simp_all [halfEdge, TrustGraph.empty]
  exact ⟨hlt, htie,
    (substochPageRank_rank_le_of_single_entry_le hε₀ hε₁ hG hG' hlt.le hother 0).2 htie.le⟩

/-- Boundary of the single-entry step: a row already summing to `1` cannot strictly increase. -/
example {V : Type} [Fintype V] [DecidableEq V] {G G' : TrustGraph V} {u v : V}
    (hrow : ∑ w, G.weight u w = 1) (hG' : G'.IsSubstochastic)
    (hother : ∀ x y, (x, y) ≠ (u, v) → G'.weight x y = G.weight x y) :
    G'.weight u v ≤ G.weight u v := by
  have h := hG' u
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h hrow
  have : ∑ x ∈ Finset.univ.erase v, G'.weight u x = ∑ x ∈ Finset.univ.erase v, G.weight u x :=
    Finset.sum_congr rfl fun x hx => hother u x fun e =>
      (Finset.mem_erase.1 hx).1 (Prod.mk.inj e).2
  linarith

/-! ### Whitewashing welfare optimality and discount-factor boundaries -/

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
    (by norm_num) (by norm_num) (by norm_num)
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
      (by norm_num) (by norm_num) (by norm_num) haltIC
  refine ⟨hpart.1, ?_, hpydIC, hpydW, ?_⟩
  · linarith [hpart.2]
  · have hpyd_eq : PureAnonymousNewcomerNorm.pyd.toNorm.socialWelfare (1 / 4) =
        pydSocialWelfare (1 / 4) 0 := by
      rw [hpydW]; norm_num [pydSocialWelfare]
    rw [hpyd_eq]
    exact lt_of_le_of_ne halt_bound.1 (mt halt_bound.2.mp fun h => by
      have hnn := congrArg PureAnonymousNewcomerNorm.actNN h
      simp [altNorm, PureAnonymousNewcomerNorm.pyd] at hnn)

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
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hgap : (1 - (4 / 5 : ℝ)) / (4 / 5) ≤
      pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 := by
    rw [pydVetValue_sub_pydNewValue]; norm_num
  exact ⟨hq, hbridge.2 ⟨hgap, hic⟩, hgap⟩

theorem test_isWhitewashIC_discount_boundaries :
    let revNorm : PureAnonymousNewcomerNorm := ⟨.cooperate, .cooperate, .defect, .cooperate⟩
    (∀ q : ℝ, ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC q 0) ∧
    (∀ q : ℝ, ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC q (-1)) ∧
    1 ≤ (-1 : ℝ) * (revNorm.toNorm.vetStagePayoff (1 / 4) -
      revNorm.toNorm.newStagePayoff (1 / 4)) ∧
    ¬ revNorm.toNorm.IsWhitewashIC (1 / 4) (-1) ∧
    AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 7) ∧
    ¬ AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (1 / 2) := by
  intro revNorm
  refine ⟨fun q h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    fun q h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    by
      simp only [revNorm, PureAnonymousNewcomerNorm.toNorm,
        AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
        AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV,
        pdWelfare, pdPayoff]
      norm_num,
    fun h => by norm_num [AnonymousNewcomerNorm.IsWhitewashIC] at h,
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff]
  norm_num

/-! ### Ordinary-`import` unfolding checks for MDPs, exclusion payoff, and bound equality -/

example :
    grimKState 2 [⟨.defect, .cooperate⟩] = 2 ∧
    grimK 2 [⟨.defect, .cooperate⟩] = .defect ∧
    stationaryPolicy excludePostInitialAct [] true () = ⟨.cooperate, false⟩ ∧
    repGrimMDP.stagePayoff true () .cooperate = 1 ∧
    (persGrimMDP (N := 2) (by decide)).partnerDist true = 1 / 2 ∧
    (entryFeeMDP 1).stagePayoff .entering () ⟨.cooperate, false⟩ = 0 ∧
    entryFeeAct (1 / 2) 4 .bad = (fun () => ⟨.defect, false⟩) ∧
    excludePostInitialMDP.stagePayoff false () ⟨.defect, false⟩ = 0 ∧
    excludePostInitialMDP.nextDist true () ⟨.defect, true⟩ false = 1 ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] true =
      discountedPayoff (2 / 3) (fun t =>
        excludePostInitialMDP.expectedStagePayoff
          (stationaryPolicy excludePostInitialAct) t [] true) ∧
    (pydDynamicMDP (q := 0) (ε := 0) le_rfl zero_le_one le_rfl zero_le_one).expectedStagePayoff
      (stationaryPolicy pydDynamicAct) 0 [] .newcomer = -1 ∧
    pydVetValue (4 / 5) (1 / 4) 0 - pydNewValue (4 / 5) (1 / 4) 0 = 7 / 20 := by
  refine ⟨by decide, by decide, rfl, rfl, by norm_num [persGrimMDP],
    by simp [entryFeeMDP, pdPayoff], ?_, by simp [excludePostInitialMDP, pdPayoff],
    by simp [excludePostInitialMDP], rfl, ?_, by norm_num [pydVetValue, pydNewValue]⟩
  · funext ()
    norm_num [entryFeeAct]
  · simp [pydDynamicMDP, StationaryMDP.expectedStagePayoff, stationaryPolicy, pydDynamicAct]

/-- Boundary witnesses for `pydContValue`, `pydAction`, and `pyd_strict_incentive_of_gt_half`:
at `δ = 3 / 4`, a `badVeteran` defects against a `goodVeteran` and whitewashes at end-of-round for
continuation value `3 / 8` (matching `δ * pydNewValue δ 0 0`), making non-whitewashed defection by
a `goodVeteran` yield `25 / 32`, whitewashed defection yield `7 / 8`, and honest cooperation yield
`1`, with `25 / 32 < 7 / 8 < 1`; at `δ = 1 / 4`, staying `.badVeteran` gives `0`. -/
example :
    let devFalse : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .defect (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .defect false)
    let devTrue : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .defect (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .defect true)
    let coop : ℝ :=
      (1 - (3 / 4 : ℝ)) * pdPayoff .cooperate (pydAction .goodVeteran .goodVeteran) +
        (3 / 4) * pydContValue (3 / 4)
          (pydNextStanding .goodVeteran .goodVeteran .cooperate false)
    pydAction .badVeteran .goodVeteran = .defect ∧
    pydContValue (3 / 4) .badVeteran = 3 / 8 ∧
    pydContValue (3 / 4) .badVeteran = (3 / 4 : ℝ) * pydNewValue (3 / 4) 0 0 ∧
    pydContValue (1 / 4) .badVeteran = 0 ∧
    devFalse = 25 / 32 ∧
    devTrue = 7 / 8 ∧
    coop = 1 ∧
    devFalse < devTrue ∧
    devTrue < coop := by
  intro devFalse devTrue coop
  have hfalse : devFalse = 25 / 32 := by
    norm_num [devFalse, pydAction, pydNextStanding, pydContValue, pdPayoff]
  have htrue : devTrue = 7 / 8 := by
    norm_num [devTrue, pydAction, pydNextStanding, pydContValue, pdPayoff]
  have hcoop : coop = 1 := by
    norm_num [coop, pydAction, pydNextStanding, pydContValue, pdPayoff]
  refine ⟨rfl, by norm_num [pydContValue], by norm_num [pydContValue, pydNewValue],
    by norm_num [pydContValue], hfalse, htrue, hcoop, by linarith,
    pyd_strict_incentive_of_gt_half (by norm_num) (by norm_num) .goodVeteran .goodVeteran rfl true⟩

example :
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] true =
      1 ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct) [] false =
      0 ∧
    excludePostInitialMDP.mdpContPayoff (2 / 3) (fun _ _ _ => ⟨.defect, true⟩) [] true ≤
      excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
        [] true ∧
    (∀ a : WhitewashAction,
      (1 - (2 / 3 : ℝ)) * excludePostInitialMDP.stagePayoff true () a +
        (2 / 3) * ∑ s' : Bool,
          excludePostInitialMDP.nextDist true () a s' *
            excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
              [(true, ())] s' ≤
      (1 - (2 / 3 : ℝ)) *
          excludePostInitialMDP.stagePayoff true ()
            (stationaryPolicy excludePostInitialAct [] true ()) +
        (2 / 3) * ∑ s' : Bool,
          excludePostInitialMDP.nextDist true ()
            (stationaryPolicy excludePostInitialAct [] true ()) s' *
            excludePostInitialMDP.mdpContPayoff (2 / 3) (stationaryPolicy excludePostInitialAct)
              [(true, ())] s') := by
  have hExclOpt :
      excludePostInitialMDP.IsOptimalPolicy (2 / 3) (stationaryPolicy excludePostInitialAct) :=
    (isOptimalPolicy_excludePostInitial_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hExclDev :
      excludePostInitialMDP.NoOneShotDevMDP (2 / 3) (stationaryPolicy excludePostInitialAct) :=
    (excludePostInitialMDP.isOptimalPolicy_iff_noOneShotDev (by norm_num) (by norm_num) _).mp
      hExclOpt
  dsimp only [StationaryMDP.IsOptimalPolicy] at hExclOpt
  dsimp only [StationaryMDP.NoOneShotDevMDP] at hExclDev
  exact ⟨(mdpContPayoff_excludePostInitial (by norm_num) (by norm_num) [] true).trans
      (ite_eq_left rfl),
    (mdpContPayoff_excludePostInitial (by norm_num) (by norm_num) [] false).trans
      (ite_eq_right Bool.false_ne_true),
    hExclOpt [] true _,
    fun a => hExclDev [] true () a (by simp [excludePostInitialMDP])⟩

example :
    AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) ≠
      2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 5)) ∧
    AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) =
      2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 7)) := by
  have hicSlack : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 5) :=
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hBoundNe :
      AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) ≠
        2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 5)) := by
    intro heq
    have hEq := (AnonymousNewcomerNorm.purePYD.socialWelfare_eq_bound_iff
      (by norm_num) (by norm_num) hicSlack).mp heq
    simp only [AnonymousNewcomerNorm.purePYD, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV] at hEq
    norm_num at hEq
  have hicBind : AnonymousNewcomerNorm.purePYD.IsWhitewashIC (1 / 4) (4 / 7) :=
    AnonymousNewcomerNorm.purePYD_isWhitewashIC_iff.2 ⟨by norm_num, by norm_num⟩
  have hBoundEq :
      AnonymousNewcomerNorm.purePYD.socialWelfare (1 / 4) =
        2 - 2 * (1 / 4) * (1 - 1 / 4) / ((2 - 1 / 4) * (4 / 7)) := by
    refine (AnonymousNewcomerNorm.purePYD.socialWelfare_eq_bound_iff
      (by norm_num) (by norm_num) hicBind).mpr ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [AnonymousNewcomerNorm.purePYD, AnonymousNewcomerNorm.vetStagePayoff,
      AnonymousNewcomerNorm.newStagePayoff, AnonymousNewcomerNorm.vetPayoffNV,
      AnonymousNewcomerNorm.newPayoffNV]
    norm_num
  exact ⟨hBoundNe, hBoundEq⟩

/-! ### Sequential peer prediction misreport vs. history-conditioned restoration -/

section SequentialPeerPrediction

open Cslib.GameTheory.PredictionMarket Finset

example :
    let r : Fin 3 → Fin 3 := fun k => k + 1
    let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
    let h : Fin 3 → Fin 2 := ![0, 1, 0]
    asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer (asymmetricBinaryModel.logPeerTransfer r 1 0)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 1 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.scoringPeerTransfer (quadraticScore (Fin 2)) r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) {0} 1 1 h 0 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (logScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.sequentialScoringTransfer (quadraticScore (Fin 2)) obs r)
        (PeerPredictionModel.truthfulStrategy (Fin 3)) (obs 1) 1 1 h 1 := by
  let r : Fin 3 → Fin 3 := fun k => k + 1
  let obs : Fin 3 → Finset (Fin 3) := fun k => if k = 1 then {0} else ∅
  let h : Fin 3 → Fin 2 := ![0, 1, 0]
  have hj : h 0 = 0 := rfl
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs 1) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs 1) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact asymmetricBinaryModel_log_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) zero_lt_one 0 h hj
  · exact asymmetricBinaryModel_quadratic_misreport_strict_gain (r := r) (i := 1) (j := 0)
      (by decide) (by decide) (by decide) h hj
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      isStrictlyProperOn_openProbSimplex_logScore (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)
  · exact asymmetricBinaryModel.truthful_isStrictBestResponse_sequentialScoringTransfer
      (isStrictlyProper_quadraticScore.mono hsub) (by simp [obs]) (by decide) (by simp [obs])
      h hrel_upd 1 0 (by decide)

example :
    let r : Fin 4 → Fin 4 := fun k => k + 1
    let obs : Fin 4 → Finset (Fin 4) := fun k => if k = 1 ∨ k = 2 then {0} else ∅
    let b : Fin 4 ≃ Fin 4 := Equiv.addRight 2
    let h : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    (∀ x : Fin 4 → Fin 2,
      ∑ i : Fin 4,
        asymmetricBinaryModel.balancedSequentialScoringTransfer
          (quadraticScore (Fin 2)) obs r b x i = 0) ∧
    asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 1) 1 1 h 0 <
      asymmetricBinaryModel.sequentialInterimTransfer
        (asymmetricBinaryModel.balancedSequentialScoringTransfer (quadraticScore (Fin 2)) obs r b)
        (PeerPredictionModel.truthfulStrategy (Fin 4)) (obs 1) 1 1 h 1 := by
  let r : Fin 4 → Fin 4 := fun k => k + 1
  let obs : Fin 4 → Finset (Fin 4) := fun k => if k = 1 ∨ k = 2 then {0} else ∅
  let b : Fin 4 ≃ Fin 4 := Equiv.addRight 2
  let h : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  have hsub : openProbSimplex (Fin 2) ⊆ probSimplex (Fin 2) := fun _ hp => hp.1
  have hrel_upd : (asymmetricBinaryModel.updateByObs (obs 1) h).StochasticallyRelevant :=
    asymmetricBinaryModel.updateByObs_stochasticallyRelevant_of_fin2
      asymmetricBinaryModel_stochasticallyRelevant (obs 1) h
  refine ⟨fun x =>
      asymmetricBinaryModel.sum_balancedSequentialScoringTransfer_eq_zero _ _ _ _ x, ?_⟩
  exact asymmetricBinaryModel.truthful_isStrictBestResponse_balancedSequentialScoringTransfer
    (isStrictlyProper_quadraticScore.mono hsub)
    (by simp [obs]) (by decide) (by simp [obs])
    (by decide) (by decide) (by simp [obs])
    h hrel_upd 1 0 (by decide)

end SequentialPeerPrediction

end CslibFrontierTests.GameTheory.RankingSystems
