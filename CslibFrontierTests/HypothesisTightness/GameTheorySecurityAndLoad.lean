/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.LoadBalancing.MixedNash
public import CslibFrontier.GameTheory.LoadBalancing.PurePoA
public import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
public import CslibFrontier.GameTheory.Security.Interdependent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hypothesis-Tightness Counterexamples: Interdependent Security, Load Balancing, and Scoring Rules

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of
flagship game-theoretic theorems in `Interdependent`, `MixedNash`, `PurePoA`, and `ScoringRules`
(while keeping all remaining hypotheses intact) makes the conclusion strictly `False`.

## Mapping from flagship theorems to counterexamples

* `Cslib.GameTheory.InterdependentSecuritySpec.exists_isPureNash`:
  * Drop `hp : ∀ i, 0 ≤ G.directProb i`: `ids_exists_isPureNash_drop_directProb_nonneg` (`Fin 2`).
  * Drop `hL : ∀ i, 0 ≤ G.loss i`: `ids_exists_isPureNash_drop_loss_nonneg` (`Fin 2`).
  * Drop `h0 : ∀ j i, 0 ≤ G.contagion j i`:
    `ids_exists_isPureNash_drop_contagion_nonneg` (`Fin 2`).
  * Drop `h1 : ∀ j i, G.contagion j i ≤ 1`:
    `ids_exists_isPureNash_drop_contagion_le_one` (`Fin 3`).
* `Cslib.GameTheory.InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto`:
  * Drop `hp1 : ∀ i, G.directProb i ≤ 1`: `ids_coexistence_pareto_drop_directProb_le_one` (`Fin 2`).
  * Drop `hL : ∀ i, 0 ≤ G.loss i`: `ids_coexistence_pareto_drop_loss_nonneg` (`Fin 2`).
  * Drop `h0 : ∀ j i, 0 ≤ G.contagion j i`:
    `ids_coexistence_pareto_drop_contagion_nonneg` (`Fin 2`).
  * Drop `h1 : ∀ j i, G.contagion j i ≤ 1`:
    `ids_coexistence_pareto_drop_contagion_le_one` (`Fin 3`).
* `Cslib.GameTheory.InterdependentSecuritySpec.isSmooth_toCostGame`:
  * Drop `hp1 : ∀ i, G.directProb i ≤ 1`: `ids_isSmooth_drop_directProb_le_one` (`Fin 2`).
  * Drop `hL : ∀ i, 0 ≤ G.loss i`: `ids_isSmooth_drop_loss_nonneg` (`Fin 2`).
  * Drop `hc : ∀ i, 0 ≤ G.investCost i`: `ids_isSmooth_drop_investCost_nonneg` (`Fin 1`).
  * Drop `h0 : ∀ j i, 0 ≤ G.contagion j i`: `ids_isSmooth_drop_contagion_nonneg` (`Fin 2`).
  * Drop `h1 : ∀ j i, G.contagion j i ≤ 1`: `ids_isSmooth_drop_contagion_le_one` (`Fin 3`).
  * Drop `hμ0 : 0 ≤ μ`: `ids_isSmooth_drop_mu_nonneg` (`Fin 1`).
  * Drop `hExt`: `ids_isSmooth_drop_ext_bound` (`Fin 2`).
* `Cslib.GameTheory.LoadBalancingGame.eq_of_isTotallyMixedNash`:
  * Drop `hw : ∀ i, 0 < G.weight i`: `loadBalancing_totallyMixed_drop_weight_pos`
    (`Fin 2`, `Fin 2`).
  * Drop `IsTotallyMixedNash` (relaxing to `IsMixedNash`):
    `loadBalancing_totallyMixed_drop_isTotallyMixed` (`kpTwoUnit`).
* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`:
  * Drop `hId : G.IsIdentical`: `loadBalancing_smallJob_drop_isIdentical` (`Fin 4`, `Fin 2`).
  * Drop `hA : G.toCostGame.IsPureNash A`: `loadBalancing_smallJob_drop_isPureNash` (`kpTwoUnit`).
  * Drop `hB : 0 ≤ B`: `loadBalancing_smallJob_drop_B_nonneg` (`Empty`, `Fin 2`).
  * Drop `hw : ∀ i, G.weight i ≤ B`:
    `loadBalancing_smallJob_drop_weight_le` (`finnHorowitzTight 2`).
* `Cslib.GameTheory.PredictionMarket.logScore_expectedScore_lt`:
  * Drop `hq : IsMixedStrategy q`: `logScore_drop_isMixedStrategy_q` (`Bool`).
  * Drop `hp : IsMixedStrategy p`: `logScore_drop_isMixedStrategy_p` (`Unit`).
  * Drop `hsupp : ∀ ω, 0 < q ω → 0 < p ω`: `logScore_drop_support` (`Bool`).
  * Drop `hpq : p ≠ q`: `logScore_drop_ne` (`Unit`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset

/-! ### 1. Interdependent Security Games -/

section InterdependentSecurity

open Cslib.GameTheory

private lemma ids_noPureNash_fin2 (G : InterdependentSecuritySpec (Fin 2))
    (h0F : G.criticalCost 0 ![false, false] < G.investCost 0)
    (h0T : G.investCost 0 < G.criticalCost 0 ![false, true])
    (h1F : G.investCost 1 < G.criticalCost 1 ![false, false])
    (h1T : G.criticalCost 1 ![true, false] < G.investCost 1) :
    ¬ ∃ s, G.toCostGame.IsPureNash s := by
  rintro ⟨s, hs⟩
  rw [G.isPureNash_toCostGame_iff] at hs
  have hcc0 : ∀ b : Bool, G.criticalCost 0 s = G.criticalCost 0 ![b, s 1] := fun b => by
    have hupd : Function.update s 0 b = ![b, s 1] := by
      ext i; fin_cases i <;> simp
    rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.criticalCost,
      ← hupd, G.noContagionProb_update_self]
  have hcc1 : ∀ b : Bool, G.criticalCost 1 s = G.criticalCost 1 ![s 0, b] := fun b => by
    have hupd : Function.update s 1 b = ![s 0, b] := by
      ext i; fin_cases i <;> simp
    rw [InterdependentSecuritySpec.criticalCost, InterdependentSecuritySpec.criticalCost,
      ← hupd, G.noContagionProb_update_self]
  cases hs0 : s 0 <;> cases hs1 : s 1
  · have h := (hs 1).2 hs1
    rw [hcc1 false, hs0] at h
    linarith
  · have h := (hs 0).2 hs0
    rw [hcc0 false, hs1] at h
    linarith
  · have h := (hs 0).1 hs0
    rw [hcc0 false, hs1] at h
    linarith
  · have h := (hs 1).1 hs1
    rw [hcc1 false, hs0] at h
    linarith

private lemma noContagionProb_fin2 (G : InterdependentSecuritySpec (Fin 2)) (i : Fin 2)
    (s : Fin 2 → Bool) :
    G.noContagionProb i s = if !s (1 - i) then 1 - G.contagion (1 - i) i else 1 := by
  unfold InterdependentSecuritySpec.noContagionProb
  rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero _) with rfl | rfl
  · have he : (univ.erase (0 : Fin 2)) = {1} := by decide
    have h10 : (1 : Fin 2) - 0 = 1 := rfl
    rw [he, filter_singleton, h10]
    split_ifs <;> simp
  · have he : (univ.erase (1 : Fin 2)) = {0} := by decide
    have h11 : (1 : Fin 2) - 1 = 0 := rfl
    rw [he, filter_singleton, h11]
    split_ifs <;> simp

/-- Necessity of `hp : ∀ i, 0 ≤ G.directProb i` in `InterdependentSecuritySpec.exists_isPureNash`:
a 2-agent matching-pennies instance with `directProb 1 = -1` has no pure Nash equilibrium. -/
theorem ids_exists_isPureNash_drop_directProb_nonneg :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ i, 0 ≤ G.directProb i) ∧ ¬ ∃ s, G.toCostGame.IsPureNash s := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := ![1, -1]
      loss := ![1, 1]
      investCost := ![3 / 4, -3 / 4]
      contagion := ![![0, 1 / 2], ![1 / 2, 0]] }
  refine ⟨G, fun i => by fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun h => by have := h 1; norm_num [G] at this, ids_noPureNash_fin2 G ?_ ?_ ?_ ?_⟩ <;>
    (simp only [InterdependentSecuritySpec.criticalCost, noContagionProb_fin2, G]; norm_num)

/-- Necessity of `hL : ∀ i, 0 ≤ G.loss i` in `InterdependentSecuritySpec.exists_isPureNash`:
a 2-agent matching-pennies instance with `loss 1 = -1` has no pure Nash equilibrium. -/
theorem ids_exists_isPureNash_drop_loss_nonneg :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ i, 0 ≤ G.loss i) ∧ ¬ ∃ s, G.toCostGame.IsPureNash s := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := ![1, 1]
      loss := ![1, -1]
      investCost := ![3 / 4, -3 / 4]
      contagion := ![![0, 1 / 2], ![1 / 2, 0]] }
  refine ⟨G, fun i => by fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun h => by have := h 1; norm_num [G] at this, ids_noPureNash_fin2 G ?_ ?_ ?_ ?_⟩ <;>
    (simp only [InterdependentSecuritySpec.criticalCost, noContagionProb_fin2, G]; norm_num)

/-- Necessity of `h0 : ∀ j i, 0 ≤ G.contagion j i` in
`InterdependentSecuritySpec.exists_isPureNash`: setting `contagion 0 1 = -1` reverses player `1`'s
strategic complementarity and eliminates all pure Nash equilibria. -/
theorem ids_exists_isPureNash_drop_contagion_nonneg :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ j i, 0 ≤ G.contagion j i) ∧ ¬ ∃ s, G.toCostGame.IsPureNash s := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := ![1, 1]
      loss := ![1, 1]
      investCost := ![3 / 4, 3 / 2]
      contagion := ![![0, -1], ![1 / 2, 0]] }
  refine ⟨G, fun i => by fin_cases i <;> norm_num [G],
    fun i => by fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun h => by have := h 0 1; norm_num [G] at this, ids_noPureNash_fin2 G ?_ ?_ ?_ ?_⟩ <;>
    (simp only [InterdependentSecuritySpec.criticalCost, noContagionProb_fin2, G]; norm_num)

/-- Necessity of `h1 : ∀ j i, G.contagion j i ≤ 1` in
`InterdependentSecuritySpec.exists_isPureNash`: on `Fin 3`, an always-unprotected third player
with `contagion 2 1 = 2` multiplies player `1`'s survival factor by `-1`, turning the remaining
two players into matching pennies with no pure Nash equilibrium. -/
theorem ids_exists_isPureNash_drop_contagion_le_one :
    ∃ G : InterdependentSecuritySpec (Fin 3),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧
      ¬ (∀ j i, G.contagion j i ≤ 1) ∧ ¬ ∃ s, G.toCostGame.IsPureNash s := by
  let G : InterdependentSecuritySpec (Fin 3) :=
    { directProb := ![1, 1, 1]
      loss := ![1, 1, 1]
      investCost := ![3 / 4, -3 / 4, 2]
      contagion := ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 2, 0]] }
  refine ⟨G, fun i => by fin_cases i <;> norm_num [G],
    fun i => by fin_cases i <;> norm_num [G],
    fun j i => by fin_cases j <;> fin_cases i <;> norm_num [G],
    fun h => by have := h 2 1; norm_num [G] at this, ?_⟩
  rintro ⟨s, hs⟩
  rw [G.isPureNash_toCostGame_iff] at hs
  have hnc : ∀ i : Fin 3, G.noContagionProb i s =
      ∏ j ∈ univ.erase i, if !s j then 1 - G.contagion j i else 1 := fun i => by
    rw [InterdependentSecuritySpec.noContagionProb, prod_filter]
  have he2 : (univ.erase (2 : Fin 3)) = {0, 1} := by decide
  have he0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have he1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have hcc2 : G.criticalCost 2 s = 1 := by
    rw [InterdependentSecuritySpec.criticalCost, hnc 2, he2, prod_pair (by decide)]
    cases s 0 <;> cases s 1 <;> norm_num [G]
  have hs2 : s 2 = false := by
    cases h2 : s 2
    · rfl
    · have := (hs 2).1 h2
      rw [hcc2] at this
      norm_num [G] at this
  have hcc0 : G.criticalCost 0 s = if s 1 then 1 else 1 / 2 := by
    rw [InterdependentSecuritySpec.criticalCost, hnc 0, he0, prod_pair (by decide)]
    cases s 1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hs2, G]
      norm_num
    · simp only [↓reduceIte, Bool.not_true, Bool.not_false, hs2, G]
      norm_num
  have hcc1 : G.criticalCost 1 s = if s 0 then -1 else -1 / 2 := by
    rw [InterdependentSecuritySpec.criticalCost, hnc 1, he1, prod_pair (by decide)]
    cases s 0 <;> simp [G, hs2] <;> norm_num
  cases h0 : s 0 <;> cases h1 : s 1
  · have h := (hs 1).2 h1
    rw [hcc1, h0] at h
    norm_num [G] at h
  · have h := (hs 0).2 h0
    rw [hcc0, h1] at h
    norm_num [G] at h
  · have h := (hs 0).1 h0
    rw [hcc0, h1] at h
    norm_num [G] at h
  · have h := (hs 1).1 h1
    rw [hcc1, h0] at h
    norm_num [G] at h

private lemma noContagionProb_allFalse_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : InterdependentSecuritySpec ι) (r : ℝ) (hr : ∀ j i, j ≠ i → G.contagion j i = r) (i : ι) :
    G.noContagionProb i (fun _ => false) = (1 - r) ^ (Fintype.card ι - 1) := by
  unfold InterdependentSecuritySpec.noContagionProb
  rw [filter_true_of_mem (fun _ _ => by simp)]
  calc ∏ j ∈ univ.erase i, (1 - G.contagion j i)
      = ∏ _j ∈ univ.erase i, (1 - r) :=
        prod_congr rfl fun j hj => by rw [hr j i (ne_of_mem_erase hj)]
    _ = (1 - r) ^ (Fintype.card ι - 1) := by
        rw [prod_const, card_erase_of_mem (mem_univ i), card_univ]

/-- Necessity of `hp1 : ∀ i, G.directProb i ≤ 1` in
`InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto`: with `directProb = 2`,
`fun _ => true` is a pure Nash equilibrium with cost `2 > 3 / 2 = cost (fun _ => false)`. -/
theorem ids_coexistence_pareto_drop_directProb_le_one :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ i, G.directProb i ≤ 1) ∧ G.toCostGame.IsPureNash (fun _ => true) ∧
      G.toCostGame.cost 0 (fun _ => false) < G.toCostGame.cost 0 (fun _ => true) := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 2, loss := fun _ => 1, investCost := fun _ => 2,
      contagion := fun _ _ => 1 / 2 }
  refine ⟨G, fun _ => zero_le_one, fun _ _ => by norm_num [G], fun _ _ => by norm_num [G],
    fun h => by linarith [h 0], G.isPureNash_allTrue_iff.mpr fun _ => by norm_num [G], ?_⟩
  simp only [InterdependentSecuritySpec.toCostGame, Bool.false_eq_true, ↓reduceIte,
    InterdependentSecuritySpec.contagionProb, InterdependentSecuritySpec.noContagionProb_allTrue,
    noContagionProb_allFalse_const G (1 / 2) (fun _ _ _ => rfl)]
  norm_num [G]

/-- Necessity of `hL : ∀ i, 0 ≤ G.loss i` in
`InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto`: with `loss = -1`,
`fun _ => true` is a pure Nash equilibrium with cost `0 > -1 / 2 = cost (fun _ => false)`. -/
theorem ids_coexistence_pareto_drop_loss_nonneg :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, G.directProb i ≤ 1) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ i, 0 ≤ G.loss i) ∧ G.toCostGame.IsPureNash (fun _ => true) ∧
      G.toCostGame.cost 0 (fun _ => false) < G.toCostGame.cost 0 (fun _ => true) := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 0, loss := fun _ => -1, investCost := fun _ => 0,
      contagion := fun _ _ => 1 / 2 }
  refine ⟨G, fun _ => by norm_num [G], fun _ _ => by norm_num [G], fun _ _ => by norm_num [G],
    fun h => by linarith [h 0], G.isPureNash_allTrue_iff.mpr fun _ => by norm_num [G], ?_⟩
  simp only [InterdependentSecuritySpec.toCostGame, Bool.false_eq_true, ↓reduceIte,
    InterdependentSecuritySpec.contagionProb, InterdependentSecuritySpec.noContagionProb_allTrue,
    noContagionProb_allFalse_const G (1 / 2) (fun _ _ _ => rfl)]
  norm_num [G]

/-- Necessity of `h0 : ∀ j i, 0 ≤ G.contagion j i` in
`InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto`: with `contagion = -1`,
`fun _ => true` is a pure Nash equilibrium with cost `0 > -1 = cost (fun _ => false)`. -/
theorem ids_coexistence_pareto_drop_contagion_nonneg :
    ∃ G : InterdependentSecuritySpec (Fin 2),
      (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      ¬ (∀ j i, 0 ≤ G.contagion j i) ∧ G.toCostGame.IsPureNash (fun _ => true) ∧
      G.toCostGame.cost 0 (fun _ => false) < G.toCostGame.cost 0 (fun _ => true) := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 0, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun _ _ => -1 }
  refine ⟨G, fun _ => by norm_num [G], fun _ => zero_le_one, fun _ _ => by norm_num [G],
    fun h => by linarith [h 0 1], G.isPureNash_allTrue_iff.mpr fun _ => by norm_num [G], ?_⟩
  simp only [InterdependentSecuritySpec.toCostGame, Bool.false_eq_true, ↓reduceIte,
    InterdependentSecuritySpec.contagionProb, InterdependentSecuritySpec.noContagionProb_allTrue,
    noContagionProb_allFalse_const G (-1) (fun _ _ _ => rfl)]
  norm_num [G]

/-- Necessity of `h1 : ∀ j i, G.contagion j i ≤ 1` in
`InterdependentSecuritySpec.coexistence_pureNash_iff_and_pareto`: on `Fin 3` with `contagion = 3`,
`(1 - 3)^2 = 4` makes `contagionProb = -3`, so `fun _ => false` has cost `-3 < 0`. -/
theorem ids_coexistence_pareto_drop_contagion_le_one :
    ∃ G : InterdependentSecuritySpec (Fin 3),
      (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧
      ¬ (∀ j i, G.contagion j i ≤ 1) ∧ G.toCostGame.IsPureNash (fun _ => true) ∧
      G.toCostGame.cost 0 (fun _ => false) < G.toCostGame.cost 0 (fun _ => true) := by
  let G : InterdependentSecuritySpec (Fin 3) :=
    { directProb := fun _ => 0, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun _ _ => 3 }
  refine ⟨G, fun _ => by norm_num [G], fun _ => zero_le_one, fun _ _ => by norm_num [G],
    fun h => by linarith [h 0 1], G.isPureNash_allTrue_iff.mpr fun _ => by norm_num [G], ?_⟩
  simp only [InterdependentSecuritySpec.toCostGame, Bool.false_eq_true, ↓reduceIte,
    InterdependentSecuritySpec.contagionProb, InterdependentSecuritySpec.noContagionProb_allTrue,
    noContagionProb_allFalse_const G 3 (fun _ _ _ => rfl)]
  norm_num [G]

private lemma sum_erase_offDiag_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r L : ℝ) (j : ι) :
    ∑ i ∈ univ.erase j, (if j = i then (0 : ℝ) else r) * L =
      ((Fintype.card ι - 1 : ℕ) : ℝ) * (r * L) := by
  calc ∑ i ∈ univ.erase j, (if j = i then (0 : ℝ) else r) * L
      = ∑ _i ∈ univ.erase j, (r * L) :=
        sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi).symm]
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (r * L) := by
        rw [sum_const, card_erase_of_mem (mem_univ j), card_univ, nsmul_eq_mul]

/-- Necessity of `hp1 : ∀ i, G.directProb i ≤ 1` in
`InterdependentSecuritySpec.isSmooth_toCostGame`: with `directProb = 2`, `μ = 1 / 2`, and
`contagion = 1`, `IsSmooth 1 (1 / 2)` fails at `s = all false`, `s' = all true`. -/
theorem ids_isSmooth_drop_directProb_le_one :
    ∃ (G : InterdependentSecuritySpec (Fin 2)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, 0 ≤ G.loss i) ∧ (∀ i, 0 ≤ G.investCost i) ∧
      (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧ 0 ≤ μ ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (∀ i, G.directProb i ≤ 1) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 2, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun j i => if j = i then 0 else 1 }
  refine ⟨G, 1 / 2, fun _ => by norm_num [G], fun _ => zero_le_one, fun _ => le_rfl,
    fun j i => by dsimp only [G]; split_ifs <;> norm_num,
    fun j i => by dsimp only [G]; split_ifs <;> norm_num,
    by norm_num, fun j => ?_, fun h => by linarith [h 0], fun hsm => ?_⟩
  · dsimp only [G]
    rw [sum_erase_offDiag_const]
    norm_num
  · have h := hsm (fun _ => false) (fun _ => true)
    have hnc : ∀ i : Fin 2, G.noContagionProb i (fun _ => false) = 0 := fun i => by
      simpa using noContagionProb_allFalse_const G 1 (fun j k hjk => ite_eq_right hjk) i
    simp only [CostGame.socialCost, Fin.sum_univ_two, InterdependentSecuritySpec.toCostGame,
      Function.update_self, ↓reduceIte, Bool.false_eq_true,
      InterdependentSecuritySpec.contagionProb,
      InterdependentSecuritySpec.noContagionProb_update_self,
      InterdependentSecuritySpec.noContagionProb_allTrue, hnc] at h
    norm_num [G] at h

/-- Necessity of `hL : ∀ i, 0 ≤ G.loss i` in `InterdependentSecuritySpec.isSmooth_toCostGame`:
with `loss = -1`, `directProb = 1`, `contagion = 1`, `μ = 1`, `IsSmooth 1 1` fails at
`s = s' = all false`. -/
theorem ids_isSmooth_drop_loss_nonneg :
    ∃ (G : InterdependentSecuritySpec (Fin 2)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.investCost i) ∧
      (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧ 0 ≤ μ ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (∀ i, 0 ≤ G.loss i) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 1, loss := fun _ => -1, investCost := fun _ => 0,
      contagion := fun j i => if j = i then 0 else 1 }
  refine ⟨G, 1, fun _ => zero_le_one, fun _ => le_rfl, fun _ => le_rfl,
    fun j i => by dsimp only [G]; split_ifs <;> norm_num,
    fun j i => by dsimp only [G]; split_ifs <;> norm_num,
    zero_le_one, fun j => ?_, fun h => by linarith [h 0], fun hsm => ?_⟩
  · dsimp only [G]
    rw [sum_erase_offDiag_const]
    norm_num
  · have h := hsm (fun _ => false) (fun _ => false)
    simp only [CostGame.socialCost, Fin.sum_univ_two, InterdependentSecuritySpec.toCostGame,
      Function.update_self, Bool.false_eq_true, ↓reduceIte] at h
    norm_num [G] at h

/-- Necessity of `hc : ∀ i, 0 ≤ G.investCost i` in `InterdependentSecuritySpec.isSmooth_toCostGame`:
on `Fin 1` with `investCost = -1` and `μ = 1`, `IsSmooth 1 1` fails at `s = s' = all true`. -/
theorem ids_isSmooth_drop_investCost_nonneg :
    ∃ (G : InterdependentSecuritySpec (Fin 1)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧
      (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧ 0 ≤ μ ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (∀ i, 0 ≤ G.investCost i) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 1) :=
    { directProb := fun _ => 0, loss := fun _ => 0, investCost := fun _ => -1,
      contagion := fun _ _ => 0 }
  refine ⟨G, 1, fun _ => le_rfl, fun _ => zero_le_one, fun _ => le_rfl,
    fun _ _ => le_rfl, fun _ _ => zero_le_one, zero_le_one,
    fun j => by simp [G], fun h => by linarith [h 0], fun hsm => ?_⟩
  have h := hsm (fun _ => true) (fun _ => true)
  simp only [CostGame.socialCost, Fin.sum_univ_one, InterdependentSecuritySpec.toCostGame,
    Function.update_self, ↓reduceIte] at h
  norm_num [G] at h

/-- Necessity of `h0 : ∀ j i, 0 ≤ G.contagion j i` in
`InterdependentSecuritySpec.isSmooth_toCostGame`: on `Fin 2` with `contagion = -1` and `μ = 0`,
`IsSmooth 1 0` fails at `s = all true`, `s' = all false`. -/
theorem ids_isSmooth_drop_contagion_nonneg :
    ∃ (G : InterdependentSecuritySpec (Fin 2)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧
      (∀ i, 0 ≤ G.investCost i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧ 0 ≤ μ ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (∀ j i, 0 ≤ G.contagion j i) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 0, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun j i => if j = i then 0 else -1 }
  refine ⟨G, 0, fun _ => le_rfl, fun _ => zero_le_one, fun _ => zero_le_one,
    fun _ => le_rfl, fun j i => by dsimp only [G]; split_ifs <;> norm_num, le_rfl,
    fun j => ?_, fun h => by
      have h01 := h 0 1
      norm_num [G] at h01, fun hsm => ?_⟩
  · dsimp only [G]
    rw [sum_erase_offDiag_const]
    norm_num
  · have h := hsm (fun _ => true) (fun _ => false)
    have hnc : ∀ i : Fin 2, G.noContagionProb i (fun _ => false) = 2 := fun i => by
      rw [noContagionProb_allFalse_const G (-1) (fun j k hjk => ite_eq_right hjk) i]
      norm_num
    simp only [CostGame.socialCost, Fin.sum_univ_two, InterdependentSecuritySpec.toCostGame,
      Function.update_self, Bool.false_eq_true, ↓reduceIte,
      InterdependentSecuritySpec.contagionProb,
      InterdependentSecuritySpec.noContagionProb_update_self,
      InterdependentSecuritySpec.noContagionProb_allTrue, hnc] at h
    norm_num [G] at h

/-- Necessity of `h1 : ∀ j i, G.contagion j i ≤ 1` in
`InterdependentSecuritySpec.isSmooth_toCostGame`: on `Fin 3` with off-diagonal `contagion = 3`,
`directProb = 1 / 2`, and `μ = 12`, `IsSmooth 1 12` fails at `s = all true`, `s' = all false`. -/
theorem ids_isSmooth_drop_contagion_le_one :
    ∃ (G : InterdependentSecuritySpec (Fin 3)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧
      (∀ i, 0 ≤ G.investCost i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ 0 ≤ μ ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (∀ j i, G.contagion j i ≤ 1) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 3) :=
    { directProb := fun _ => 1 / 2, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun j i => if j = i then 0 else 3 }
  refine ⟨G, 12, fun _ => by norm_num [G], fun _ => by norm_num [G], fun _ => zero_le_one,
    fun _ => le_rfl, fun j i => by dsimp only [G]; split_ifs <;> norm_num, by norm_num,
    fun j => ?_, fun h => by
      have h01 := h 0 1
      norm_num [G] at h01, fun hsm => ?_⟩
  · dsimp only [G]
    rw [sum_erase_offDiag_const]
    norm_num
  · have h := hsm (fun _ => true) (fun _ => false)
    have hnc : ∀ i : Fin 3, G.noContagionProb i (fun _ => false) = 4 := fun i => by
      rw [noContagionProb_allFalse_const G 3 (fun j k hjk => ite_eq_right hjk) i]
      norm_num
    simp only [CostGame.socialCost, Fin.sum_univ_three, InterdependentSecuritySpec.toCostGame,
      Function.update_self, Bool.false_eq_true, ↓reduceIte,
      InterdependentSecuritySpec.contagionProb,
      InterdependentSecuritySpec.noContagionProb_update_self,
      InterdependentSecuritySpec.noContagionProb_allTrue, hnc] at h
    norm_num [G] at h

/-- Necessity of `hμ0 : 0 ≤ μ` in `InterdependentSecuritySpec.isSmooth_toCostGame`: on `Fin 1`
with `investCost = 1` and `μ = -1`, `IsSmooth 1 (-1)` fails at `s = s' = all true`. -/
theorem ids_isSmooth_drop_mu_nonneg :
    ∃ (G : InterdependentSecuritySpec (Fin 1)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧
      (∀ i, 0 ≤ G.investCost i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ (0 ≤ μ) ∧ ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 1) :=
    { directProb := fun _ => 0, loss := fun _ => 0, investCost := fun _ => 1,
      contagion := fun _ _ => 0 }
  refine ⟨G, -1, fun _ => le_rfl, fun _ => zero_le_one, fun _ => le_rfl,
    fun _ => zero_le_one, fun _ _ => le_rfl, fun _ _ => zero_le_one,
    fun j => by simp [G], by norm_num, fun hsm => ?_⟩
  have h := hsm (fun _ => true) (fun _ => true)
  simp only [CostGame.socialCost, Fin.sum_univ_one, InterdependentSecuritySpec.toCostGame,
    Function.update_self, ↓reduceIte] at h
  norm_num [G] at h

/-- Necessity of `hExt` in `InterdependentSecuritySpec.isSmooth_toCostGame`: on `Fin 2` with
`directProb = 0`, `contagion = 1`, and `μ = 0`, `IsSmooth 1 0` fails at `s = all false`,
`s' = all true`. -/
theorem ids_isSmooth_drop_ext_bound :
    ∃ (G : InterdependentSecuritySpec (Fin 2)) (μ : ℝ),
      (∀ i, 0 ≤ G.directProb i) ∧ (∀ i, G.directProb i ≤ 1) ∧ (∀ i, 0 ≤ G.loss i) ∧
      (∀ i, 0 ≤ G.investCost i) ∧ (∀ j i, 0 ≤ G.contagion j i) ∧ (∀ j i, G.contagion j i ≤ 1) ∧
      0 ≤ μ ∧
      ¬ (∀ j, ∑ i ∈ univ.erase j, G.contagion j i * G.loss i ≤ μ * (G.directProb j * G.loss j)) ∧
      ¬ G.toCostGame.IsSmooth 1 μ := by
  let G : InterdependentSecuritySpec (Fin 2) :=
    { directProb := fun _ => 0, loss := fun _ => 1, investCost := fun _ => 0,
      contagion := fun j i => if j = i then 0 else 1 }
  refine ⟨G, 0, fun _ => le_rfl, fun _ => zero_le_one, fun _ => zero_le_one,
    fun _ => le_rfl, fun j i => by dsimp [G]; split_ifs <;> norm_num,
    fun j i => by dsimp [G]; split_ifs <;> norm_num, le_rfl, fun hExt => ?_, fun hsm => ?_⟩
  · have h0 := hExt 0
    have he : (univ.erase (0 : Fin 2)) = {1} := by decide
    rw [he, sum_singleton] at h0
    norm_num [G] at h0
  · have h := hsm (fun _ => false) (fun _ => true)
    have hnc : ∀ i : Fin 2, G.noContagionProb i (fun _ => false) = 0 := fun i => by
      simpa using noContagionProb_allFalse_const G 1 (fun j k hjk => ite_eq_right hjk) i
    simp only [CostGame.socialCost, Fin.sum_univ_two, InterdependentSecuritySpec.toCostGame,
      Function.update_self, ↓reduceIte, Bool.false_eq_true,
      InterdependentSecuritySpec.contagionProb,
      InterdependentSecuritySpec.noContagionProb_update_self,
      InterdependentSecuritySpec.noContagionProb_allTrue, hnc] at h
    norm_num [G] at h

end InterdependentSecurity

/-! ### 2. Load Balancing: Totally Mixed Uniqueness and Small-Job Pure PoA -/

section LoadBalancing

open Cslib.GameTheory Cslib.GameTheory.LoadBalancingGame

/-- Necessity of `hw : ∀ i, 0 < G.weight i` in `LoadBalancingGame.eq_of_isTotallyMixedNash`: with
two zero-weight jobs on two identical machines (`|ι| = 2 ≠ 1`), every totally mixed profile is a
totally mixed Nash equilibrium, yielding distinct equilibria `1 / 2` and `![1 / 3, 2 / 3]`. -/
theorem loadBalancing_totallyMixed_drop_weight_pos :
    ∃ (G : LoadBalancingGame (Fin 2) (Fin 2)) (p q : Fin 2 → Fin 2 → ℝ),
      Fintype.card (Fin 2) ≠ 1 ∧
      G.toCostGame.IsTotallyMixedNash p ∧ G.toCostGame.IsTotallyMixedNash q ∧
      ¬ (∀ i, 0 < G.weight i) ∧ p ≠ q := by
  let G : LoadBalancingGame (Fin 2) (Fin 2) :=
    LoadBalancingGame.identical (fun _ => 0) (fun _ => le_rfl)
  let p : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
  let q : Fin 2 → Fin 2 → ℝ := fun _ => ![1 / 3, 2 / 3]
  have hp1 : ∀ k : Fin 2, ∑ m : Fin 2, p k m = 1 := fun _ => by simp [p]
  have hq1 : ∀ k : Fin 2, ∑ m : Fin 2, q k m = 1 := fun _ => by simp [q, Fin.sum_univ_two]; norm_num
  refine ⟨G, p, q, by decide,
    G.toCostGame.isTotallyMixedNash_iff.mpr ⟨fun _ _ => by norm_num [p], hp1, fun i a b => by
      rw [G.deviationCost_toCostGame hp1, G.deviationCost_toCostGame hp1]
      simp [expectedLoad, G, identical]⟩,
    G.toCostGame.isTotallyMixedNash_iff.mpr ⟨fun _ j => by fin_cases j <;> norm_num [q], hq1,
      fun i a b => by
        rw [G.deviationCost_toCostGame hq1, G.deviationCost_toCostGame hq1]
        simp [expectedLoad, G, identical]⟩,
    fun h => by have := h 0; norm_num [G, identical] at this,
    fun heq => by have := congrFun (congrFun heq 0) 0; norm_num [p, q] at this⟩

/-- Necessity of `IsTotallyMixedNash` (cannot be relaxed to `IsMixedNash`) in
`LoadBalancingGame.eq_of_isTotallyMixedNash`: on `kpTwoUnit` (`weight = 1 > 0`, `|ι| = 2 ≠ 1`),
the uniform profile is totally mixed Nash while the pure equilibrium `Pi.single i 1` is a distinct
mixed Nash equilibrium. -/
theorem loadBalancing_totallyMixed_drop_isTotallyMixed :
    ∃ (p q : Fin 2 → Fin 2 → ℝ),
      (∀ i, 0 < kpTwoUnit.weight i) ∧ Fintype.card (Fin 2) ≠ 1 ∧
      kpTwoUnit.toCostGame.IsTotallyMixedNash p ∧ kpTwoUnit.toCostGame.IsMixedNash q ∧
      ¬ kpTwoUnit.toCostGame.IsTotallyMixedNash q ∧ p ≠ q := by
  let p : Fin 2 → Fin 2 → ℝ := kpTwoUnitUniform
  let q : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
  have hp_tm : kpTwoUnit.toCostGame.IsTotallyMixedNash p := by
    have h : p = fun _ _ => (1 : ℝ) / Fintype.card (Fin 2) := by ext; simp [p, kpTwoUnitUniform]
    rw [h]
    exact (isIdentical_identical (ι := Fin 2) (M := Fin 2) (fun _ => 1)
      (fun _ => zero_le_one)).isTotallyMixedNash_uniform
  have hq_m : kpTwoUnit.toCostGame.IsMixedNash q := by
    rw [kpTwoUnit.isMixedNash_iff]
    refine ⟨fun i => isMixedStrategy_iff.mpr
        ⟨fun j => by dsimp [q]; by_cases h : j = i <;> simp [h], by simp [q]⟩,
      fun i j hj k => ?_⟩
    have hji : j = i := by
      by_contra hne
      simp [q, Pi.single_eq_of_ne hne] at hj
    subst hji
    fin_cases j <;> fin_cases k <;>
      simp [expectedLoad, q, kpTwoUnit, identical]
  refine ⟨p, q, fun _ => zero_lt_one, by decide, hp_tm, hq_m,
    fun h => by have := h.2 0 1; simp [q] at this,
    fun heq => by
      have := congrFun (congrFun heq 0) 0
      simp only [p, kpTwoUnitUniform, q, Pi.single_eq_same] at this
      norm_num at this⟩

/-- Necessity of `hId : G.IsIdentical` in
`LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`: on 4 jobs of weights
`![2, 2, 1, 1]` and 2 speed-`1 / 2` machines, the pure Nash assignment `![0, 0, 1, 1]` has makespan
`8 > 7 = 6 + (1 - 1 / 2) * 2`. -/
theorem loadBalancing_smallJob_drop_isIdentical :
    ∃ (G : LoadBalancingGame (Fin 4) (Fin 2)) (A : Fin 4 → Fin 2) (B : ℝ),
      G.toCostGame.IsPureNash A ∧ 0 ≤ B ∧ (∀ i, G.weight i ≤ B) ∧ ¬ G.IsIdentical ∧
      G.optMakespan + (1 - 1 / (Fintype.card (Fin 2) : ℝ)) * B < G.makespan A := by
  let G : LoadBalancingGame (Fin 4) (Fin 2) :=
    { weight := ![2, 2, 1, 1]
      speed := ![1 / 2, 1 / 2]
      weight_nonneg := fun i => by fin_cases i <;> norm_num
      speed_pos := fun j => by fin_cases j <;> norm_num }
  let A : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  have hloadA0 : G.load A 0 = 8 := by
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_four]
    norm_num [G, A]
  have hloadA1 : G.load A 1 = 4 := by
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_four]
    norm_num [G, A]
  have hNE : G.toCostGame.IsPureNash A := by
    rw [G.isPureNash_iff]
    intro i k hk
    fin_cases i <;> fin_cases k
    · exact absurd rfl hk
    · change G.load A 0 ≤ G.load A 1 + G.weight 0 / G.speed 1
      rw [hloadA0, hloadA1]
      norm_num [G]
    · exact absurd rfl hk
    · change G.load A 0 ≤ G.load A 1 + G.weight 1 / G.speed 1
      rw [hloadA0, hloadA1]
      norm_num [G]
    · change G.load A 1 ≤ G.load A 0 + G.weight 2 / G.speed 0
      rw [hloadA0, hloadA1]
      norm_num [G]
    · exact absurd rfl hk
    · change G.load A 1 ≤ G.load A 0 + G.weight 3 / G.speed 0
      rw [hloadA0, hloadA1]
      norm_num [G]
    · exact absurd rfl hk
  have hopt_le : G.optMakespan ≤ 6 := by
    let Aopt : Fin 4 → Fin 2 := ![0, 1, 0, 1]
    refine (G.optMakespan_le Aopt).trans ((G.makespan_le_iff Aopt).mpr fun j => ?_)
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_four]
    fin_cases j <;> norm_num [G, Aopt]
  have hms_ge : 8 ≤ G.makespan A := hloadA0 ▸ G.load_le_makespan A 0
  refine ⟨G, A, 2, hNE, by norm_num, fun i => by fin_cases i <;> norm_num [G],
    fun hId => by have := hId 0; norm_num [G] at this, ?_⟩
  rw [Fintype.card_fin]
  linarith

/-- Necessity of `hA : G.toCostGame.IsPureNash A` in
`LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`: on `kpTwoUnit` with
`B = 1`, placing both jobs on machine `0` gives makespan `2 > 3 / 2 = 1 + (1 - 1 / 2) * 1`. -/
theorem loadBalancing_smallJob_drop_isPureNash :
    ∃ (A : Fin 2 → Fin 2) (B : ℝ),
      kpTwoUnit.IsIdentical ∧ 0 ≤ B ∧ (∀ i, kpTwoUnit.weight i ≤ B) ∧
      ¬ kpTwoUnit.toCostGame.IsPureNash A ∧
      kpTwoUnit.optMakespan + (1 - 1 / (Fintype.card (Fin 2) : ℝ)) * B <
        kpTwoUnit.makespan A := by
  let A : Fin 2 → Fin 2 := fun _ => 0
  have hload0 : kpTwoUnit.load A 0 = 2 := by
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_two]
    norm_num [kpTwoUnit, identical, A]
  have hload1 : kpTwoUnit.load A 1 = 0 := by
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_two]
    norm_num [kpTwoUnit, identical, A]
  refine ⟨A, 1, fun _ => rfl, zero_le_one, fun _ => le_rfl, fun hNE => ?_, ?_⟩
  · have h := (kpTwoUnit.isPureNash_iff A).mp hNE 0 1 (by decide)
    change kpTwoUnit.load A 0 ≤ kpTwoUnit.load A 1 + kpTwoUnit.weight 0 / kpTwoUnit.speed 1 at h
    rw [hload0, hload1] at h
    norm_num [kpTwoUnit, identical] at h
  · have hms : 2 ≤ kpTwoUnit.makespan A := hload0 ▸ kpTwoUnit.load_le_makespan A 0
    rw [optMakespan_kpTwoUnit, Fintype.card_fin]
    linarith

/-- Necessity of `hB : 0 ≤ B` in
`LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`: when `ι = Empty` on
`Fin 2` identical machines and `B = -1`, `∀ i, G.weight i ≤ B` holds vacuously while
`0 + (1 - 1 / 2) * (-1) = -1 / 2 < 0 = makespan`. -/
theorem loadBalancing_smallJob_drop_B_nonneg :
    ∃ (G : LoadBalancingGame Empty (Fin 2)) (A : Empty → Fin 2) (B : ℝ),
      G.IsIdentical ∧ G.toCostGame.IsPureNash A ∧ (∀ i, G.weight i ≤ B) ∧ ¬ (0 ≤ B) ∧
      G.optMakespan + (1 - 1 / (Fintype.card (Fin 2) : ℝ)) * B < G.makespan A := by
  let G : LoadBalancingGame Empty (Fin 2) :=
    LoadBalancingGame.identical Empty.elim (fun i => i.elim)
  let A : Empty → Fin 2 := Empty.elim
  have hload : ∀ (A' : Empty → Fin 2) (j : Fin 2), G.load A' j = 0 := fun A' j => by
    simp [LoadBalancingGame.load_eq_sum_div, G, identical]
  have hms : G.makespan A = 0 := le_antisymm
    ((G.makespan_le_iff A).mpr fun j => (hload A j).le) (G.makespan_nonneg A)
  have hopt : G.optMakespan = 0 := le_antisymm ((G.optMakespan_le A).trans hms.le)
    G.optMakespan_nonneg
  refine ⟨G, A, -1, fun _ => rfl, (G.isPureNash_iff A).mpr fun i => i.elim,
    fun i => i.elim, by norm_num, ?_⟩
  rw [hms, hopt, Fintype.card_fin]
  norm_num

/-- Necessity of `hw : ∀ i, G.weight i ≤ B` in
`LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`: on `finnHorowitzTight 2`
with `B = 0`, `finnHorowitzTightNE 2` has makespan `4 > 3 = optMakespan + (1 - 1 / 2) * 0`. -/
theorem loadBalancing_smallJob_drop_weight_le :
    ∃ (B : ℝ),
      (finnHorowitzTight 2).IsIdentical ∧
      (finnHorowitzTight 2).toCostGame.IsPureNash (finnHorowitzTightNE 2) ∧
      0 ≤ B ∧ ¬ (∀ i, (finnHorowitzTight 2).weight i ≤ B) ∧
      (finnHorowitzTight 2).optMakespan + (1 - 1 / (Fintype.card (Fin 2) : ℝ)) * B <
        (finnHorowitzTight 2).makespan (finnHorowitzTightNE 2) := by
  refine ⟨0, fun _ => rfl, isPureNash_finnHorowitzTightNE 2, le_rfl, fun h => ?_, ?_⟩
  · have h0 := h (false, 0)
    norm_num [finnHorowitzTight, identical] at h0
  · rw [optMakespan_finnHorowitzTight 2, makespan_finnHorowitzTightNE 2, Fintype.card_fin]
    norm_num

end LoadBalancing

/-! ### 3. Prediction Market Logarithmic Scoring Rule -/

section ScoringRules

open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

/-- Necessity of `hq : IsMixedStrategy q` in `logScore_expectedScore_lt`: on `Bool` with `q = 0`
and `p = 1 / 2`, both expected log-scores are `0`, refuting strict inequality. -/
theorem logScore_drop_isMixedStrategy_q :
    ∃ (q p : Bool → ℝ),
      IsMixedStrategy p ∧ (∀ ω, 0 < q ω → 0 < p ω) ∧ p ≠ q ∧ ¬ IsMixedStrategy q ∧
      ¬ ((logScore Bool).expectedScore q p < (logScore Bool).expectedScore q q) := by
  let q : Bool → ℝ := fun _ => 0
  let p : Bool → ℝ := fun _ => 1 / 2
  refine ⟨q, p, isMixedStrategy_iff.mpr ⟨fun _ => by norm_num [p], by simp [p]⟩,
    fun _ _ => by norm_num [p],
    fun h => by have := congrFun h true; norm_num [p, q] at this,
    fun hq => by have := hq.sum_eq_one; simp [q] at this, ?_⟩
  simp [ScoringRule.expectedScore_apply, q]

/-- Necessity of `hp : IsMixedStrategy p` in `logScore_expectedScore_lt`: on `Unit` with `q = 1`
and `p = 2`, reporting `p` gives expected score `log 2 > 0 = log 1`. -/
theorem logScore_drop_isMixedStrategy_p :
    ∃ (q p : Unit → ℝ),
      IsMixedStrategy q ∧ (∀ ω, 0 < q ω → 0 < p ω) ∧ p ≠ q ∧ ¬ IsMixedStrategy p ∧
      ¬ ((logScore Unit).expectedScore q p < (logScore Unit).expectedScore q q) := by
  let q : Unit → ℝ := fun _ => 1
  let p : Unit → ℝ := fun _ => 2
  refine ⟨q, p, isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp [q]⟩,
    fun _ _ => by norm_num [p],
    fun h => by have := congrFun h (); norm_num [p, q] at this,
    fun hp => by have := hp.sum_eq_one; simp [p] at this, ?_⟩
  simp only [ScoringRule.expectedScore_apply, logScore_score, Fintype.sum_unique, q, p, one_mul,
    Real.log_one, not_lt]
  exact Real.log_nonneg (by norm_num)

/-- Necessity of `hsupp : ∀ ω, 0 < q ω → 0 < p ω` in `logScore_expectedScore_lt`: because
`Real.log 0 = 0`, on `Bool` with `q = 1 / 2` and `p = fun b => if b then 1 else 0`, reporting `p`
scores `0 > log (1 / 2) = expectedScore q q`. -/
theorem logScore_drop_support :
    ∃ (q p : Bool → ℝ),
      IsMixedStrategy q ∧ IsMixedStrategy p ∧ p ≠ q ∧ ¬ (∀ ω, 0 < q ω → 0 < p ω) ∧
      ¬ ((logScore Bool).expectedScore q p < (logScore Bool).expectedScore q q) := by
  let q : Bool → ℝ := fun _ => 1 / 2
  let p : Bool → ℝ := fun b => if b then 1 else 0
  refine ⟨q, p,
    isMixedStrategy_iff.mpr ⟨fun _ => by norm_num [q], by simp [q]⟩,
    isMixedStrategy_iff.mpr ⟨fun b => by cases b <;> norm_num [p], by simp [p]⟩,
    fun h => by have := congrFun h true; norm_num [p, q] at this,
    fun hsupp => by have := hsupp false (by norm_num [q]); norm_num [p] at this, ?_⟩
  simp only [ScoringRule.expectedScore_apply, logScore_score, Fintype.sum_bool, q, p, ↓reduceIte,
    Bool.false_eq_true, Real.log_one, Real.log_zero, mul_zero, add_zero, not_lt]
  have hlog : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

/-- Necessity of `hpq : p ≠ q` in `logScore_expectedScore_lt`: on `Unit` with `p = q = 1`, both
scores equal `0`, refuting strict inequality. -/
theorem logScore_drop_ne :
    ∃ (q p : Unit → ℝ),
      IsMixedStrategy q ∧ IsMixedStrategy p ∧ (∀ ω, 0 < q ω → 0 < p ω) ∧ ¬ (p ≠ q) ∧
      ¬ ((logScore Unit).expectedScore q p < (logScore Unit).expectedScore q q) := by
  let q : Unit → ℝ := fun _ => 1
  refine ⟨q, q, isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp [q]⟩,
    isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp [q]⟩,
    fun _ _ => zero_lt_one, not_not.mpr rfl, lt_irrefl _⟩

end ScoringRules

end CslibFrontierTests.HypothesisTightness
