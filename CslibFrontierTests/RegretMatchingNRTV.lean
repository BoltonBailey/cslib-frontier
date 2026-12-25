/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Strategic.RegretMatching
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hart–Mas-Colell regret-matching and NRTV Ch. 4 equilibrium bridges: checked witnesses

Non-vacuous checked witnesses for `CslibFrontier.MachineLearning.OnlineLearning.RegretMatching` and
`CslibFrontier.GameTheory.Strategic.RegretMatching`:

1. **Concrete orthant projection, expected vs. point-mass internal regret, and regret-matching
   iterate**:
   - Verifies `metricProjection_nonposOrthant` on `![2, -3, 1]` (`= ![0, -3, 0]`, squared residual
     norm `5`), contrasts `pairInternalRegret` on `Fin 2` for a point-mass strategy versus the
     uniform mixed strategy, and evaluates round `0` and round `1` of `regretMatchingProb` on
     `![1, 0, 1]`.
2. **Rock–Paper–Scissors (`rps`)**:
   - Deterministic 6-round non-tie cycle `rpsCycle` whose `empiricalDist` has **zero external
     regret** (`IsCoarseCorrelatedEquilibrium` holds), exact average pairwise internal regret
     `1 / 6`, and exact average swap regret `1 / 2 = 3 * (1 / 6)` (tightness of NRTV Exercise 4.1,
     separating `0`-CCE from `0`-CE).
   - Anytime horizon-free convergence of `rps.extRegretMatchingDist` (`2 * √(3 / T)`-CCE) and
     `rps.intRegretMatchingDist` (`2 * √(2 / T)` pairwise `ε`-CE and `2 * √(6 / T)` swap `ε`-CE)
     for every `T > 0`.
3. **Traffic-Light and Chicken (`traffic`, `chicken`, [HartMasColell2000] §2, p. 1129)**:
   - 2-round `trafficCycle` realizes `trafficLight` as `empiricalDist` with zero swap regret.
   - Aumann's `chicken` game (`(6,6)`, `(7,2)`, `(2,7)`, `(0,0)` in negated cost form): the 3-round
     correlated cycle `chickenCycle` (`(C, C)`, `(D, C)`, `(C, D)`) has **zero swap regret**, making
     `empiricalDist chickenCycle 3` an exact correlated equilibrium with social cost `-10`, whereas
     every mixed Nash equilibrium of `chicken` has expected social cost at least `-28 / 3 > -10`
     (witnessing that `empiricalDist chickenCycle 3` lies strictly outside the convex hull of Nash
     equilibrium distributions), plus anytime `intRegretMatchingDynamics` convergence on `chicken`.
4. **Elimination of `ε`-dominated actions (NRTV Theorem 4.13)**:
   - Checks `pd.IsEpsStrictlyDominated 1 i false` (bridged to `IsEpsStrictlyDominatedMixed`) in
     Prisoner's Dilemma and instantiates
     `timeAverage_dist_weight_isEpsStrictlyDominatedMixed_set_le` and
     `intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.RegretMatchingNRTV

open Finset Function Real Cslib
open Cslib.MachineLearning.OnlineLearning.Experts
open Cslib.GameTheory Cslib.GameTheory.CostGame

private def rpsCostZ (i : Fin 2) (s : Fin 2 → Fin 3) : ℤ :=
  if s i = s (i + 1) + 1 then -1 else if s (i + 1) = s i + 1 then 1 else 0

private def rps : CostGame (Fin 2) (fun _ => Fin 3) := ⟨fun i s => (rpsCostZ i s : ℝ)⟩

private def trafficCostZ (i : Fin 2) (s : Fin 2 → Bool) : ℤ :=
  match s 0, s 1 with
  | false, false => 0
  | false, true => if i = 0 then 0 else -1
  | true, false => if i = 0 then -1 else 0
  | true, true => 5

private def traffic : CostGame (Fin 2) (fun _ => Bool) := ⟨fun i s => (trafficCostZ i s : ℝ)⟩

private def pd : CostGame (Fin 2) (fun _ => Bool) where
  cost i s := match s i, s (i + 1) with
    | false, false => -3 | false, true => 0 | true, false => -5 | true, true => -1

private theorem sum_range_six_cast (f : ℕ → ℤ) :
    (∑ t ∈ range 6, (f t : ℝ)) = ((f 0 + f 1 + f 2 + f 3 + f 4 + f 5 : ℤ) : ℝ) := by
  simp only [sum_range_succ, sum_range_zero, zero_add, Int.cast_add]

private theorem rps_sum6_eq (f : ℕ → ℤ) {k : ℤ}
    (hk : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = k) :
    (∑ t ∈ range 6, (f t : ℝ)) = (k : ℝ) := by
  rw [sum_range_six_cast, hk]

/-! ### 1. Concrete orthant projection and regret-matching iterate -/

example :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, -3, 1]
    metricProjection (nonposOrthant (Fin 3)) y = WithLp.toLp 2 ![0, -3, 0] ∧
      ‖y - metricProjection (nonposOrthant (Fin 3)) y‖ ^ 2 = 5 := by
  refine ⟨?_, ?_⟩
  · rw [metricProjection_nonposOrthant]
    ext ⟨i, hi⟩
    match i, hi with | 0, _ | 1, _ | 2, _ => norm_num
  · rw [norm_sub_metricProjection_nonposOrthant_sq, Fin.sum_univ_three]
    norm_num

example :
    let ℓ : ℕ → Fin 3 → ℝ := fun _ => ![1, 0, 1]
    regretMatchingProb ℓ 0 = ![1 / 3, 1 / 3, 1 / 3] ∧
      regretMatchingProb ℓ 1 = ![0, 1, 0] := by
  intro ℓ
  have h0 : regretMatchingProb ℓ 0 = ![1 / 3, 1 / 3, 1 / 3] := by
    funext ⟨i, hi⟩
    rw [regretMatchingProb_zero]
    match i, hi with | 0, _ | 1, _ | 2, _ => norm_num
  refine ⟨h0, ?_⟩
  rw [regretMatchingProb_eq]
  have hext : (fun a : Fin 3 => max 0 (externalRegretOf (regretMatchingProb ℓ) ℓ 1 a)) =
      ![0, 2 / 3, 0] := by
    funext ⟨a, ha⟩
    rw [externalRegretOf, sum_range_one, h0, Fin.sum_univ_three]
    match a, ha with | 0, _ | 1, _ | 2, _ => norm_num [ℓ]
  rw [hext]
  funext ⟨a, ha⟩
  unfold regretMatchingStep
  rw [Fin.sum_univ_three]
  match a, ha with | 0, _ | 1, _ | 2, _ => norm_num

-- Point-mass vs. uniform mixed strategy on `Fin 2`: `pairInternalRegret` recovers the indicator
-- loss difference `ℓ 0 0 - ℓ 0 1 = 1` on a point mass (`![1, 0]`), and weights it by `p 0 j = 1/2`
-- (conditional expectation, `1/2` and `-1/2`) on the uniform mix (`![1/2, 1/2]`).
example :
    let ℓ : ℕ → Fin 2 → ℝ := fun _ => ![1, 0]
    let pPure : ℕ → Fin 2 → ℝ := fun _ => ![1, 0]
    let pUnif : ℕ → Fin 2 → ℝ := fun _ => ![1 / 2, 1 / 2]
    pairInternalRegret pPure ℓ 1 0 1 = 1 ∧
      pairInternalRegret pPure ℓ 1 1 0 = 0 ∧
      pairInternalRegret pUnif ℓ 1 0 1 = 1 / 2 ∧
      pairInternalRegret pUnif ℓ 1 1 0 = -1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [pairInternalRegret, sum_range_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

/-! ### 2. Rock–Paper–Scissors: deterministic empirical cycle and anytime regret-matching -/

private def rpsCycle (t : ℕ) : Fin 2 → Fin 3 :=
  match t % 6 with
  | 0 => ![0, 1] | 1 => ![1, 2] | 2 => ![2, 0] | 3 => ![1, 0] | 4 => ![2, 1] | _ => ![0, 2]

example :
    rps.IsCoarseCorrelatedEquilibrium (empiricalDist rpsCycle 6 (by decide)) ∧
      rps.IsApproxInternalCorrelatedEquilibrium (fun _ => 1 / 6)
        (empiricalDist rpsCycle 6 (by decide)) ∧
      ¬ rps.IsApproxInternalCorrelatedEquilibrium (fun _ => 1 / 12)
        (empiricalDist rpsCycle 6 (by decide)) ∧
      rps.IsApproxCorrelatedEquilibrium (fun _ => 1 / 2)
        (empiricalDist rpsCycle 6 (by decide)) ∧
      ¬ rps.IsApproxCorrelatedEquilibrium (fun _ => 1 / 3)
        (empiricalDist rpsCycle 6 (by decide)) ∧
      ¬ rps.IsCorrelatedEquilibrium (empiricalDist rpsCycle 6 (by decide)) := by
  have hcce : rps.IsCoarseCorrelatedEquilibrium (empiricalDist rpsCycle 6 (by decide)) := by
    rw [empiricalDist_isCoarseCorrelatedEquilibrium_iff]
    intro i a
    simp only [rps, sum_range_six_cast]
    exact (Int.cast_le (R := ℝ)).mpr ((by decide : ∀ (i : Fin 2) (a : Fin 3),
      let f t := rpsCostZ i (rpsCycle t)
      let g t := rpsCostZ i (update (rpsCycle t) i a)
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 ≤ g 0 + g 1 + g 2 + g 3 + g 4 + g 5) i a)
  have hint : rps.IsApproxInternalCorrelatedEquilibrium (fun _ => 1 / 6)
      (empiricalDist rpsCycle 6 (by decide)) := by
    rw [empiricalDist_isApproxInternalCorrelatedEquilibrium_iff]
    intro i a b
    have hR : (∑ t ∈ range 6, if rpsCycle t i = a then
        rps.cost i (rpsCycle t) - rps.cost i (update (rpsCycle t) i b) else 0) ≤ 1 := by
      have hcast := sum_range_six_cast (fun t => if rpsCycle t i = a then
        rpsCostZ i (rpsCycle t) - rpsCostZ i (update (rpsCycle t) i b) else 0)
      simp only [rps, apply_ite (Int.cast : ℤ → ℝ), Int.cast_sub, Int.cast_zero] at hcast ⊢
      rw [hcast]
      simpa only [Int.cast_one] using (Int.cast_le (R := ℝ)).mpr ((by decide :
        ∀ (i : Fin 2) (a b : Fin 3),
          let f t := if rpsCycle t i = a then
            rpsCostZ i (rpsCycle t) - rpsCostZ i (update (rpsCycle t) i b) else 0
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 ≤ 1) i a b)
    linarith only [hR]
  have hnot_int : ¬ rps.IsApproxInternalCorrelatedEquilibrium (fun _ => 1 / 12)
      (empiricalDist rpsCycle 6 (by decide)) := by
    rw [empiricalDist_isApproxInternalCorrelatedEquilibrium_iff]
    intro h
    have h0 := h 0 0 2
    have h1 := rps_sum6_eq (fun t => if rpsCycle t 0 = 0 then
      rpsCostZ 0 (rpsCycle t) - rpsCostZ 0 (update (rpsCycle t) 0 2) else 0) (k := 1) (by decide)
    simp only [rps, apply_ite (Int.cast : ℤ → ℝ), Int.cast_sub, Int.cast_zero, Int.cast_one]
      at h1 h0
    linarith only [h0, h1]
  have hswap_val : ∑ t ∈ range 6,
      (rps.cost 0 (rpsCycle t) - rps.cost 0 (update (rpsCycle t) 0 (rpsCycle t 0 + 2))) = 3 := by
    have h3 := rps_sum6_eq (fun t =>
      rpsCostZ 0 (rpsCycle t) - rpsCostZ 0 (update (rpsCycle t) 0 (rpsCycle t 0 + 2)))
      (k := 3) (by decide)
    simpa only [rps, Int.cast_sub, Int.cast_ofNat] using h3
  refine ⟨hcce, hint, hnot_int, ?_, ?_, ?_⟩
  · convert hint.isApproxCorrelatedEquilibrium using 1
    ext
    norm_num
  · rw [empiricalDist_isApproxCorrelatedEquilibrium_iff]
    intro h
    have h0 := h 0 (fun a => a + 2)
    linarith only [h0, hswap_val]
  · rw [empiricalDist_isCorrelatedEquilibrium_iff]
    intro h
    have h0 := h 0 (fun a => a + 2)
    rw [sum_sub_distrib] at hswap_val
    linarith only [h0, hswap_val]

example {T : ℕ} (hT : 0 < T) :
    rps.IsApproxCoarseCorrelatedEquilibrium
      (fun _ => 2 * √(3 / (T : ℝ)))
      (timeAverage rps.extRegretMatchingDist T hT) ∧
    rps.IsApproxInternalCorrelatedEquilibrium
      (fun _ => 2 * √(2 / (T : ℝ)))
      (timeAverage rps.intRegretMatchingDist T hT) ∧
    rps.IsApproxCorrelatedEquilibrium
      (fun _ => 2 * √(6 / (T : ℝ)))
      (timeAverage rps.intRegretMatchingDist T hT) := by
  have hc : ∀ (i : Fin 2) (s : Fin 2 → Fin 3), |rps.cost i s| ≤ 1 := fun i s => by
    dsimp only [rps, rpsCostZ]
    split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa using rps.extRegretMatching_isApproxCoarseCorrelatedEquilibrium zero_le_one hc hT
  · simpa using rps.intRegretMatching_isApproxInternalCorrelatedEquilibrium zero_le_one hc hT
  · convert rps.intRegretMatching_isApproxCorrelatedEquilibrium zero_le_one hc hT using 1
    ext
    norm_num

/-! ### 3. Traffic-Light and Chicken: empirical correlated equilibria outside the Nash hull -/

private def trafficCycle (t : ℕ) : Fin 2 → Bool :=
  if t % 2 = 0 then ![true, false] else ![false, true]

example : traffic.IsCorrelatedEquilibrium (empiricalDist trafficCycle 2 (by decide)) := by
  rw [empiricalDist_isCorrelatedEquilibrium_iff]
  intro i δ
  rw [show δ = fun b => cond b (δ true) (δ false) from funext fun b => by cases b <;> rfl]
  simpa only [traffic, sum_range_succ, sum_range_zero, zero_add, Int.cast_add] using
    (Int.cast_le (R := ℝ)).mpr ((by decide : ∀ (i : Fin 2) (bT bF : Bool),
      trafficCostZ i (trafficCycle 0) + trafficCostZ i (trafficCycle 1) ≤
        trafficCostZ i (update (trafficCycle 0) i (cond (trafficCycle 0 i) bT bF)) +
          trafficCostZ i (update (trafficCycle 1) i (cond (trafficCycle 1 i) bT bF)))
      i (δ true) (δ false))

private def chickenCostZ (i : Fin 2) (s : Fin 2 → Bool) : ℤ :=
  match s i, s (i + 1) with
  | false, false => -6 | true, false => -7 | false, true => -2 | true, true => 0

private def chicken : CostGame (Fin 2) (fun _ => Bool) := ⟨fun i s => (chickenCostZ i s : ℝ)⟩

private def chickenCycle (t : ℕ) : Fin 2 → Bool :=
  match t % 3 with | 0 => ![false, false] | 1 => ![true, false] | _ => ![false, true]

example :
    chicken.IsCorrelatedEquilibrium (empiricalDist chickenCycle 3 (by decide)) ∧
      (empiricalDist chickenCycle 3 (by decide)).weights.sum
        (fun s w => w * chicken.socialCost s) = -10 := by
  refine ⟨?_, ?_⟩
  · rw [empiricalDist_isCorrelatedEquilibrium_iff]
    intro i δ
    rw [show δ = fun b => cond b (δ true) (δ false) from funext fun b => by cases b <;> rfl]
    simpa only [chicken, sum_range_succ, sum_range_zero, zero_add, Int.cast_add] using
      (Int.cast_le (R := ℝ)).mpr ((by decide : ∀ (i : Fin 2) (bT bF : Bool),
        let f (t : ℕ) := chickenCostZ i (chickenCycle t)
        let g (t : ℕ) := chickenCostZ i (update (chickenCycle t) i (cond (chickenCycle t i) bT bF))
        f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2) i (δ true) (δ false))
  · rw [empiricalDist_sum]
    have hR : (∑ t ∈ range 3, chicken.socialCost (chickenCycle t)) = -30 := by
      simp only [CostGame.socialCost, Fin.sum_univ_two, chicken, chickenCycle, chickenCostZ,
        sum_range_succ, sum_range_zero, zero_add]
      norm_num
    rw [hR]
    norm_num

private theorem chicken_devCost {p : Fin 2 → Bool → ℝ} (hsum : ∀ i, p i true + p i false = 1)
    (i : Fin 2) (a : Bool) : chicken.deviationCost p i a =
      cond a (-7 * p (i + 1) false) (-6 * p (i + 1) false - 2 * p (i + 1) true) := by
  rw [deviationCost_def, ← (piFinTwoEquiv fun _ => Bool).symm.sum_comp, Fintype.sum_prod_type]
  have hs := hsum i
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> cases a
  all_goals
    simp only [Fintype.sum_bool, piFinTwoEquiv_symm_apply, productWeight_def, Fin.prod_univ_two,
      Fin.cons_zero, Fin.cons_one, chicken, chickenCostZ, Fin.reduceAdd, update_self,
      update_of_ne hne, update_of_ne hne.symm, Int.cast_neg, Int.cast_ofNat, Int.cast_zero,
      Bool.cond_true, Bool.cond_false]
    rw [eq_sub_of_add_eq hs]
    ring

example {p : Fin 2 → Bool → ℝ} (hp : chicken.IsMixedNash p) :
    (-28 / 3 : ℝ) ≤
      (productDist (fun i => (hp.1 i).nonneg) (fun i => (hp.1 i).sum_eq_one)).weights.sum
        (fun s w => w * chicken.socialCost s) := by
  rw [productDist_sum]
  have hp_sum (i : Fin 2) : p i true + p i false = 1 := by simpa using (hp.1 i).sum_eq_one
  have hdev := chicken_devCost hp_sum
  have hexp (i : Fin 2) : chicken.expectedCost p i =
      p i true * (-7 * p (i + 1) false) +
        p i false * (-6 * p (i + 1) false - 2 * p (i + 1) true) := by
    rw [← chicken.sum_mul_deviationCost_eq_expectedCost p (hp.1 i).sum_eq_one, Fintype.sum_bool,
      hdev i true, hdev i false]
    rfl
  rw [show ∑ s, productWeight p s * chicken.socialCost s =
      chicken.expectedCost p 0 + chicken.expectedCost p 1 by
    simp only [CostGame.socialCost, Fin.sum_univ_two, mul_add, sum_add_distrib, expectedCost_def]]
  rcases ((hp.1 0).nonneg true).eq_or_lt with h0T0 | h0T_pos
  · have h1 := hp.2 1 true
    rw [hexp 1, hdev 1 true] at h1
    simp only [Bool.cond_true, Fin.reduceAdd, ← h0T0,
      show p 0 false = 1 by linarith only [hp_sum 0, h0T0]] at h1
    have h1F : p 1 false = 0 := by linarith only [h1, hp_sum 1, (hp.1 1).nonneg false]
    rw [hexp 0, hexp 1]
    simp only [Fin.reduceAdd, ← h0T0, h1F, show p 0 false = 1 by linarith only [hp_sum 0, h0T0],
      show p 1 true = 1 by linarith only [hp_sum 1, h1F]]
    norm_num
  · rcases ((hp.1 0).nonneg false).eq_or_lt with h0F0 | h0F_pos
    · have h1 := hp.2 1 false
      rw [hexp 1, hdev 1 false] at h1
      simp only [Bool.cond_false, Fin.reduceAdd, ← h0F0,
        show p 0 true = 1 by linarith only [hp_sum 0, h0F0]] at h1
      have h1T : p 1 true = 0 := by linarith only [h1, hp_sum 1, (hp.1 1).nonneg true]
      rw [hexp 0, hexp 1]
      simp only [Fin.reduceAdd, ← h0F0, h1T, show p 0 true = 1 by linarith only [hp_sum 0, h0F0],
        show p 1 false = 1 by linarith only [hp_sum 1, h1T]]
      norm_num
    · have h0 := (hp.deviationCost_eq_of_pos 0 h0T_pos).trans
        (hp.deviationCost_eq_of_pos 0 h0F_pos).symm
      rw [hdev 0 true, hdev 0 false] at h0
      simp only [Bool.cond_true, Bool.cond_false, Fin.reduceAdd] at h0
      have h1T : p 1 true = 1 / 3 := by linarith only [h0, hp_sum 1]
      have h1F : p 1 false = 2 / 3 := by linarith only [hp_sum 1, h1T]
      have h1 := (hp.deviationCost_eq_of_pos 1 (by linarith only [h1T])).trans
        (hp.deviationCost_eq_of_pos 1 (by linarith only [h1F])).symm
      rw [hdev 1 true, hdev 1 false] at h1
      simp only [Bool.cond_true, Bool.cond_false, Fin.reduceAdd] at h1
      rw [hexp 0, hexp 1]
      simp only [Fin.reduceAdd, h1T, h1F, show p 0 true = 1 / 3 by linarith only [h1, hp_sum 0],
        show p 0 false = 2 / 3 by linarith only [h1, hp_sum 0]]
      norm_num

example {T : ℕ} (hT : 0 < T) :
    chicken.IsApproxCorrelatedEquilibrium
      (fun _ => 14 * √(2 / (T : ℝ)))
      (timeAverage chicken.intRegretMatchingDist T hT) := by
  have hc : ∀ (i : Fin 2) (s : Fin 2 → Bool), |chicken.cost i s| ≤ 7 := fun i s => by
    dsimp only [chicken, chickenCostZ]
    cases s i <;> cases s (i + 1) <;> norm_num
  convert chicken.intRegretMatching_isApproxCorrelatedEquilibrium
    (M := 7) (by norm_num) hc hT using 1
  ext
  simp only [Fintype.card_bool]
  norm_num

/-! ### 4. Elimination of `ε`-dominated strategies (NRTV Theorem 4.13) -/

example (i : Fin 2) {σ : ℕ → Convexity.StdSimplex ℝ (Fin 2 → Bool)} {T : ℕ} (hT : 0 < T) {R : ℝ}
    (hR : ∀ δ : Bool → Bool,
      ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * pd.cost i s) ≤
        ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * pd.cost i (update s i (δ (s i)))) + R) :
    pd.IsEpsStrictlyDominated 1 i false ∧
      pd.IsEpsStrictlyDominatedMixed 1 i false ∧
      (∑ t ∈ range T,
          (σ t).weights.sum (fun s w => w * if s i ∈ ({false} : Finset Bool) then 1 else 0)) /
        T ≤ R / T := by
  have hdom : pd.IsEpsStrictlyDominated 1 i false := ⟨true, fun s => by
    have hne : i + 1 ≠ i := (by decide : ∀ j : Fin 2, j + 1 ≠ j) i
    dsimp only [pd]
    rw [update_self, update_self, update_of_ne hne, update_of_ne hne]
    cases s (i + 1) <;> norm_num⟩
  have hmix : pd.IsEpsStrictlyDominatedMixed 1 i false := hdom.isEpsStrictlyDominatedMixed
  refine ⟨hdom, hmix, ?_⟩
  simpa only [one_mul] using pd.timeAverage_dist_weight_isEpsStrictlyDominatedMixed_set_le
    hT zero_lt_one hR {false} (fun a ha => by rw [mem_singleton.mp ha]; exact hmix)

example (i : Fin 2) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ range T, pd.intRegretMatchingDynamics t i false) / (T : ℝ) ≤
      10 * √(2 / (T : ℝ)) := by
  have hc : ∀ (j : Fin 2) (s : Fin 2 → Bool), |pd.cost j s| ≤ 5 := fun j s => by
    dsimp only [pd]
    cases s j <;> cases s (j + 1) <;> norm_num
  have hdom : pd.IsEpsStrictlyDominated 1 i false := ⟨true, fun s => by
    have hne : i + 1 ≠ i := (by decide : ∀ j : Fin 2, j + 1 ≠ j) i
    dsimp only [pd]
    rw [update_self, update_self, update_of_ne hne, update_of_ne hne]
    cases s (i + 1) <;> norm_num⟩
  have hbd := pd.intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le
    (M := 5) (by norm_num) hc hT zero_lt_one {false}
    (fun a ha => by rw [mem_singleton.mp ha]; exact hdom.isEpsStrictlyDominatedMixed)
  simpa only [sum_singleton, Fintype.card_bool, div_one] using hbd.trans_eq (by norm_num)

end CslibFrontierTests.RegretMatchingNRTV
