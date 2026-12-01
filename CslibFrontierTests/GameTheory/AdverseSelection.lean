/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

public import CslibFrontier.GameTheory.Security.AdverseSelection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked instances and boundary witnesses for hidden action and adverse selection

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Security.AdverseSelection`:

1. **Hidden-action three-regime deterrence (§25.3.1, p. 637):** attacker with `gain = 40`,
   `sanction = 100`, `lowObsProb = 1/5`, `highObsProb = 4/5` lies strictly in the hidden-action
   attack window (`20 < 40 ≤ 80`) with deterrence threshold `p_obs ≥ 2/5`.
2. **Two-player inspection game mixed Nash equilibrium & low-detection dominance collapse:**
   `gain = 40, sanction = 100, victimLoss = 200, auditCost = 20, detectProb = 4/5` has no pure
   Nash equilibrium and unique mixed Nash equilibrium `(a* = 1/8, q* = 1/2)`; lowering `detectProb`
   to `1/5` makes attacking a strictly dominant strategy.
3. **Moral-hazard deductible contract (§25.3.1, p. 637):** `careCost = 30`, `safeProb = 1/10`,
   `reckProb = 4/10`, `loss = 200` yields minimal incentive-compatible deductible `d* = 100 ≤ 200`
   and unavoidable careful-agent expected out-of-pocket cost `≥ 10`.
4. **NRTV §25.3.2 (p. 638) 50-good ($2,000) / 50-lemon ($1,000) Akerlof market:**
   * With `c_L = 1000, c_H = 1800` (`pooledVal = 1500 < 1800`), every adverse-selection
     equilibrium completely excludes good cars (`q 1 = 0`), collapses price to `≤ 1000`, and loses
     at least `50 * 200 = 10000` in social surplus; `(p = 1000, q = ![50, 0])` is an exact
     equilibrium.
   * Lowering `c_H` to `1500` crosses the sharp pooling threshold (`twoType_pooling_eq_iff`),
     sustaining full trade at `p = 1500`.
5. **3-tier cascading unraveling (`Fin 3`) & continuous uniform collapse (`α = 3/2` vs `α = 2`):**
   * Non-vacuous check of `multiTier_unraveling_of_prefix_avg_lt` eliminating tiers `1` and `2`,
     and continuous uniform shutdown at `α = 3/2` vs. full trade at `α = 2`.
-/

public section

namespace CslibFrontierTests.GameTheory.AdverseSelection

open Cslib.GameTheory Finset

/-! ### 1. Hidden-action deterrence, inspection game, and deductibles (§25.3.1) -/

theorem hiddenAction_window_checked :
    let H : HiddenActionSpec :=
      { gain := 40, sanction := 100, lowObsProb := 1 / 5, highObsProb := 4 / 5 }
    0 < H.expectedAttackPayoff H.lowObsProb ∧
    H.expectedAttackPayoff H.highObsProb ≤ 0 ∧
    (∀ p_obs, H.expectedAttackPayoff p_obs ≤ 0 ↔ 2 / 5 ≤ p_obs) := by
  intro H
  have h3 := (H.threeRegime_classification (by norm_num [H]) (by norm_num [H])).2.1
    ⟨by norm_num [H], by norm_num [H]⟩
  refine ⟨h3.1, h3.2, fun p_obs => ?_⟩
  rw [H.expectedAttackPayoff_nonpos_iff (by norm_num [H])]
  norm_num [H]

theorem inspectionGame_mixed_and_collapse_checked :
    let I_high : InspectionGameSpec :=
      { gain := 40, sanction := 100, victimLoss := 200, auditCost := 20, detectProb := 4 / 5 }
    let I_low : InspectionGameSpec :=
      { gain := 40, sanction := 100, victimLoss := 200, auditCost := 20, detectProb := 1 / 5 }
    let mixStar : Fin 2 → Bool → ℝ :=
      ![fun b => if b then 1 / 8 else 7 / 8, fun b => if b then 1 / 2 else 1 / 2]
    (∀ s, ¬ I_high.toCostGame.IsPureNash s) ∧
    I_high.toCostGame.IsMixedNash mixStar ∧
    (∀ m, I_high.toCostGame.IsMixedNash m → m = mixStar) ∧
    I_low.toCostGame.IsStrictlyDominantStrategy 0 true := by
  intro I_high I_low mixStar
  have hNoPure := I_high.not_isPureNash (by norm_num [I_high]) (by norm_num [I_high])
    (by norm_num [I_high]) (by norm_num [I_high])
  have hIff := I_high.isMixedNash_iff_unique (by norm_num [I_high]) (by norm_num [I_high])
    (by norm_num [I_high]) (by norm_num [I_high])
  have hA : I_high.auditCost / (I_high.detectProb * I_high.victimLoss) = 1 / 8 := by
    norm_num [I_high]
  have hQ : I_high.gain / (I_high.detectProb * I_high.sanction) = 1 / 2 := by
    norm_num [I_high]
  have hMix : I_high.toCostGame.IsMixedNash mixStar := by
    rw [hIff, hA, hQ]
    refine ⟨funext fun b => ?_, funext fun b => ?_⟩ <;> cases b <;> norm_num [mixStar]
  have hUniq : ∀ m, I_high.toCostGame.IsMixedNash m → m = mixStar := by
    intro m hm
    obtain ⟨hm0, hm1⟩ := (hIff m).mp hm
    rw [hA] at hm0
    rw [hQ] at hm1
    funext i b
    fin_cases i
    · change m 0 b = mixStar 0 b; rw [hm0]; cases b <;> norm_num [mixStar]
    · change m 1 b = mixStar 1 b; rw [hm1]; cases b <;> norm_num [mixStar]
  have hDom := I_low.isStrictlyDominant_attack_of_low_detect (by norm_num [I_low])
    (by norm_num [I_low])
  exact ⟨hNoPure, hMix, hUniq, hDom⟩

theorem deductible_contract_checked :
    let D : DeductibleSpec :=
      { careCost := 30, safeProb := 1 / 10, reckProb := 4 / 10, loss := 200 }
    (∃ d ≤ D.loss, D.agentExpectedCost d true ≤ D.agentExpectedCost d false) ∧
    (∀ d, D.agentExpectedCost d true ≤ D.agentExpectedCost d false →
      100 ≤ d ∧ 10 ≤ D.safeProb * d) := by
  intro D
  obtain ⟨hFeas, hCost⟩ := D.unavoidable_careful_cost (by norm_num [D])
  refine ⟨hFeas.mpr (by norm_num [D]), fun d hd => ?_⟩
  have hd100 : 100 ≤ d := by
    have h := (D.inducesCare_iff (by norm_num [D]) d).mp hd
    norm_num [D] at h
    exact h
  have hc10 : 10 ≤ D.safeProb * d := by
    have h := hCost (by norm_num [D]) d hd
    norm_num [D] at h ⊢
    exact h
  exact ⟨hd100, hc10⟩

/-! ### 2. NRTV §25.3.2 (p. 638) 50-good / 50-lemon Akerlof market -/

/-- Exact 50-good ($2,000) / 50-lemon ($1,000) market of [AndersonMooreNagarajaOzment2007],
§25.3.2, p. 638, with seller reservations `c_L = 1000` and `c_H = 1800` (`1500 < 1800 < 2000`):
every adverse-selection equilibrium excludes good cars (`q 1 = 0`), collapses price to `≤ 1000`,
and loses at least `10000` in social surplus; `(p = 1000, q = ![50, 0])` is an exact equilibrium,
while lowering `c_H` to `1500` restores full-trade pooling at `p = 1500`. -/
theorem nrtv_50_50_lemons_checked :
    let M := twoTypeLemonsMarket 50 50 1000 2000 1000 1800
    (∀ p q, M.IsAdverseSelectionEq p q →
      q 1 = 0 ∧ (0 < ∑ t, q t → p ≤ 1000) ∧
        M.socialSurplus q + 10000 ≤ M.socialSurplus ![50, 50]) ∧
    M.IsAdverseSelectionEq 1000 ![50, 0] ∧
    (twoTypeLemonsMarket 50 50 1000 2000 1000 1500).IsAdverseSelectionEq 1500 ![50, 50] ∧
    ¬ M.IsAdverseSelectionEq 1500 ![50, 50] := by
  intro M
  have hUnravel : ∀ p q, M.IsAdverseSelectionEq p q →
      q 1 = 0 ∧ (0 < ∑ t, q t → p ≤ 1000) ∧
        M.socialSurplus q + 10000 ≤ M.socialSurplus ![50, 50] := fun p q hEq => by
    obtain ⟨hq1, hp, hsurp⟩ := twoType_unraveling_of_pooledVal_lt
      (w_L := 50) (w_H := 50) (v_L := 1000) (v_H := 2000) (c_L := 1000) (c_H := 1800)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hEq
    refine ⟨hq1, hp, ?_⟩
    have hs := hsurp le_rfl
    norm_num at hs
    exact hs
  have hLemEq : M.IsAdverseSelectionEq 1000 ![50, 0] :=
    (twoType_lemonsOnly_eq (w_L := 50) (w_H := 50) (v_L := 1000) (v_H := 2000)
      (c_L := 1000) (c_H := 1800) (by norm_num) (by norm_num) le_rfl (by norm_num)).1
  have hPoolOk : (twoTypeLemonsMarket 50 50 1000 2000 1000 1500).IsAdverseSelectionEq
      1500 ![50, 50] := by
    have h := (twoType_pooling_eq_iff (w_L := 50) (w_H := 50) (v_L := 1000) (v_H := 2000)
      (c_L := 1000) (c_H := 1500) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h
    exact h
  have hPoolFail : ¬ M.IsAdverseSelectionEq 1500 ![50, 50] := by
    intro hEq
    have h := (hUnravel 1500 ![50, 50] hEq).1
    norm_num at h
  exact ⟨hUnravel, hLemEq, hPoolOk, hPoolFail⟩

/-! ### 3. Three-tier cascading unraveling and continuous uniform collapse -/

/-- Three-tier market (`supply = ![10, 10, 10]`, `buyerVal = ![10, 20, 30]`,
`sellerRes = ![8, 16, 25]`): prefix averages are `15 < 16` at tier `1` and `20 < 25` at tier `2`,
so every adverse-selection equilibrium eliminates both tiers `1` and `2`. -/
theorem threeTier_cascading_unraveling_checked :
    let M : LemonsMarket (Fin 3) :=
      { supply := ![10, 10, 10], buyerVal := ![10, 20, 30], sellerRes := ![8, 16, 25] }
    ∀ p q, M.IsAdverseSelectionEq p q → q 1 = 0 ∧ q 2 = 0 := by
  intro M p q hEq
  have hAll := M.multiTier_unraveling_of_prefix_avg_lt
    (fun k => by fin_cases k <;> norm_num [M])
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [M])
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [M])
    (k₀ := 0) (fun k hk => by
      fin_cases k
      · simp at hk
      · dsimp only
        have hfilt : (univ.filter (· ≤ (1 : Fin 3))) = {0, 1} := by decide
        change (∑ j ∈ univ.filter (· ≤ (1 : Fin 3)), M.supply j * M.buyerVal j) /
            (∑ j ∈ univ.filter (· ≤ (1 : Fin 3)), M.supply j) < M.sellerRes 1
        rw [hfilt, sum_pair (by decide), sum_pair (by decide)]
        norm_num [M]
      · dsimp only
        have hfilt : (univ.filter (· ≤ (2 : Fin 3))) = univ := by decide
        change (∑ j ∈ univ.filter (· ≤ (2 : Fin 3)), M.supply j * M.buyerVal j) /
            (∑ j ∈ univ.filter (· ≤ (2 : Fin 3)), M.supply j) < M.sellerRes 2
        rw [hfilt, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num [M])
    hEq
  exact ⟨hAll 1 (by decide), hAll 2 (by decide)⟩

/-- Continuous uniform Akerlof threshold check: `α = 3/2 < 2` collapses every positive price on
`[0, 100]`, whereas `α = 2` sustains full trade at `p = 100`. -/
theorem continuous_uniform_threshold_checked :
    (∀ p : ℝ, 0 < p → (3 / 2 : ℝ) * (min p 100 / 2) < p) ∧
    ((100 : ℝ) ≤ 2 * 100 / 2 ∧ (2 * 100 / 2 : ℝ) = 2 * (min (2 * 100 / 2) 100 / 2)) :=
  ⟨fun _ hp => continuous_uniform_market_collapse (qMax := 100) (α := 3 / 2)
    (by norm_num) (by norm_num) hp,
   continuous_uniform_full_trade (qMax := 100) (α := 2) (by norm_num) le_rfl⟩

end CslibFrontierTests.GameTheory.AdverseSelection
