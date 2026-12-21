/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Evolutionary.Basic
public import CslibFrontier.GameTheory.Graphical.TreeNash
public import CslibFrontier.GameTheory.Strategic.Potential
public import CslibFrontier.GameTheory.Strategic.RegretMatching

/-!
# Hypothesis-Tightness: Stability, Regret Matching, Evolutionary, and Graphical Games

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of
flagship game-theoretic theorems in `Strategic/Stability`, `Strategic/RegretMatching`,
`Evolutionary/Basic`, and `Graphical/TreeNash` (while keeping all remaining hypotheses intact)
makes the conclusion strictly `False`.

## Mapping from flagship theorems to counterexamples

* `Cslib.GameTheory.CostGame.IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`:
  * Drop `[Finite (∀ i, S i)]`: `stability_drop_finite` (`Fin 1 → ℕ`, unbounded cost descent).
  * Drop `[Nonempty (∀ i, S i)]`: `stability_drop_nonempty` (`Fin 1 → Empty`).
  * Drop `h : G.IsGeneralizedOrdinalPotential Φ`: `stability_drop_potential` (matching pennies).
  * Drop `hA : 0 ≤ A`: `stability_drop_A_nonneg` (`A = -1`, `B = 1`).
  * Drop `hlow : ∀ s, G.socialCost s ≤ A * Φ s`: `stability_drop_lower_bound`.
  * Drop `hup : ∀ s, Φ s ≤ B * G.socialCost s`: `stability_drop_upper_bound`.
* `Cslib.GameTheory.CostGame`:
  * `intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`:
    * Drop `hc : ∀ j s, |G.cost j s| ≤ M`: `intRegret_dominated_drop_cost_bound`.
    * Drop `hε : 0 < ε`: `intRegret_dominated_drop_eps_pos`.
    * Drop `hD : ∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a`:
      `intRegret_dominated_drop_dominated`.
  * `timeAverage_isApproxCorrelatedEquilibrium`:
    * Drop `hR` (swap-regret bound): `timeAverage_ce_drop_swap_regret`.
  * `timeAverage_isApproxCoarseCorrelatedEquilibrium`:
    * Drop `hR` (external-regret bound): `timeAverage_cce_drop_ext_regret`.
* `Cslib.GameTheory.BimatrixGame`:
  * `isESS_hawkDove_iff_of_lt`:
    * Drop `hV : 0 < V` (keeping `C < V`): `hawkDove_lt_drop_V_pos` (`V = -2`, `C = -4`).
    * Drop `hCV : C < V` (keeping `0 < V`): `hawkDove_lt_drop_C_lt_V` (`V = 1`, `C = 2`).
  * `isESS_hawkDove_iff_of_le`:
    * Drop `hVC : V ≤ C` (keeping `0 < V`): `hawkDove_le_drop_V_le_C` (`V = 2`, `C = 1`).
* `Cslib.GameTheory.GraphicalGame.exists_approxTreeNashOutput_of_isMixedNash`:
  * Drop `hε : 0 < ε`: `approxTreeNash_drop_eps_pos`.
  * Drop upper payoff bound `M.localPayoff i u ≤ 1`: `approxTreeNash_drop_payoff_le_one`.
  * Drop lower payoff bound `0 ≤ M.localPayoff i u`: `approxTreeNash_drop_payoff_nonneg`.
  * Drop `hdeg : ∀ i, M.graph.degree i ≤ d`: `approxTreeNash_drop_degree_le`.
  * Drop `hp : M.toCostGame.IsMixedNash p`: `approxTreeNash_drop_isMixedNash`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset

/-! ### 1. Potential Function Method (`Strategic/Stability.lean`) -/

section Stability

open Cslib.GameTheory Cslib.GameTheory.CostGame

/-- Necessity of `[Finite (∀ i, S i)]` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: a 1-player game over `ℕ` with cost
`-(s 0)` has an exact potential equal to `socialCost` (`A = B = 1`) yet admits no pure Nash
equilibrium. -/
theorem stability_drop_finite :
    ∃ (G : CostGame (Fin 1) (fun _ => ℕ)) (Φ : (Fin 1 → ℕ) → ℝ) (A B : ℝ),
      Nonempty (Fin 1 → ℕ) ∧ G.IsGeneralizedOrdinalPotential Φ ∧ 0 ≤ A ∧
      (∀ s, G.socialCost s ≤ A * Φ s) ∧ (∀ s, Φ s ≤ B * G.socialCost s) ∧
      ¬ Finite (Fin 1 → ℕ) ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  let G : CostGame (Fin 1) (fun _ => ℕ) := { cost := fun _ s => -(s 0 : ℝ) }
  let Φ : (Fin 1 → ℕ) → ℝ := fun s => -(s 0 : ℝ)
  have hpot : G.IsGeneralizedOrdinalPotential Φ := fun s i a hlt => by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact hlt
  have hsc : ∀ s, G.socialCost s = Φ s := fun s => by
    simp [CostGame.socialCost, G, Φ]
  refine ⟨G, Φ, 1, 1, ⟨fun _ => 0⟩, hpot, zero_le_one,
    fun s => by rw [hsc s, one_mul], fun s => by rw [hsc s, one_mul],
    fun hfin => by
      have : Finite ℕ := Finite.of_injective (fun n (_ : Fin 1) => n)
        (fun _ _ h => congrFun h 0)
      exact not_finite ℕ, ?_⟩
  rintro ⟨s, hs, -⟩
  have h0 := hs 0 (s 0 + 1)
  simp only [G, Function.update_self, Nat.cast_add, Nat.cast_one] at h0
  linarith

/-- Necessity of `[Nonempty (∀ i, S i)]` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: when the strategy space is empty,
all hypotheses hold vacuously yet no profile exists. -/
theorem stability_drop_nonempty :
    ∃ (G : CostGame (Fin 1) (fun _ => Empty)) (Φ : (Fin 1 → Empty) → ℝ) (A B : ℝ),
      Finite (Fin 1 → Empty) ∧ G.IsGeneralizedOrdinalPotential Φ ∧ 0 ≤ A ∧
      (∀ s, G.socialCost s ≤ A * Φ s) ∧ (∀ s, Φ s ≤ B * G.socialCost s) ∧
      ¬ Nonempty (Fin 1 → Empty) ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' :=
  ⟨{ cost := fun _ s => (s 0).elim }, fun s => (s 0).elim, 1, 1, inferInstance,
    fun s _ _ => (s 0).elim, zero_le_one, fun s => (s 0).elim, fun s => (s 0).elim,
    fun ⟨s⟩ => (s 0).elim, fun ⟨s, _⟩ => (s 0).elim⟩

private lemma unitConstCost_no_bound {Φ : (Fin 1 → Unit) → ℝ} {A B : ℝ} (hAB : A * B < 1) :
    let G : CostGame (Fin 1) (fun _ => Unit) := { cost := fun _ _ => 1 }
    G.IsGeneralizedOrdinalPotential Φ ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  refine ⟨fun _ _ _ h => absurd h (lt_irrefl 1), ?_⟩
  rintro ⟨s, -, hle⟩
  have h0 := hle s
  simp only [CostGame.socialCost, Fin.sum_univ_one] at h0
  linarith

/-- Necessity of `h : G.IsGeneralizedOrdinalPotential Φ` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: matching pennies has constant
social cost `1 = Φ` (`A = B = 1`), yet admits no pure Nash equilibrium. -/
theorem stability_drop_potential :
    ∃ (G : CostGame (Fin 2) (fun _ => Bool)) (Φ : (Fin 2 → Bool) → ℝ) (A B : ℝ),
      0 ≤ A ∧ (∀ s, G.socialCost s ≤ A * Φ s) ∧ (∀ s, Φ s ≤ B * G.socialCost s) ∧
      ¬ G.IsGeneralizedOrdinalPotential Φ ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  let G : CostGame (Fin 2) (fun _ => Bool) :=
    { cost := fun i s => match i with
        | 0 => if s 0 = s 1 then 0 else 1
        | 1 => if s 0 = s 1 then 1 else 0 }
  let Φ : (Fin 2 → Bool) → ℝ := fun _ => 1
  have hsc : ∀ s, G.socialCost s = 1 := fun s => by
    simp only [CostGame.socialCost, Fin.sum_univ_two, G]
    by_cases h : s 0 = s 1 <;> simp [h]
  refine ⟨G, Φ, 1, 1, zero_le_one,
    fun s => by
      rw [hsc s]
      norm_num [Φ],
    fun s => by
      rw [hsc s]
      norm_num [Φ],
    fun hpot => by
      have hlt : G.cost 1 (Function.update ![false, false] 1 true) < G.cost 1 ![false, false] := by
        simp [G]
      exact lt_irrefl (1 : ℝ) (hpot ![false, false] 1 true hlt), ?_⟩
  rintro ⟨s, hs, -⟩
  have h0 := hs 0 (s 1)
  have h1 := hs 1 (!s 0)
  cases hs0 : s 0 <;> cases hs1 : s 1 <;>
    simp only [G, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hs0, hs1, Bool.not_false,
      Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at h0 h1 <;> linarith

/-- Necessity of `hA : 0 ≤ A` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: on a 1-player constant-cost-`1`
game with `Φ = -1`, `A = -1`, `B = 1`, `socialCost = 1 ≤ (-1) * (-1)` and `-1 ≤ 1 * 1`, yet
`1 ≤ (-1) * 1 * 1 = -1` fails. -/
theorem stability_drop_A_nonneg :
    ∃ (G : CostGame (Fin 1) (fun _ => Unit)) (Φ : (Fin 1 → Unit) → ℝ) (A B : ℝ),
      G.IsGeneralizedOrdinalPotential Φ ∧ (∀ s, G.socialCost s ≤ A * Φ s) ∧
      (∀ s, Φ s ≤ B * G.socialCost s) ∧ ¬ (0 ≤ A) ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  obtain ⟨hpot, hno⟩ := unitConstCost_no_bound (Φ := fun _ => -1) (A := -1) (B := 1) (by norm_num)
  exact ⟨{ cost := fun _ _ => 1 }, fun _ => -1, -1, 1, hpot,
    fun _ => by norm_num [CostGame.socialCost],
    fun _ => by norm_num [CostGame.socialCost], by norm_num, hno⟩

/-- Necessity of `hlow : ∀ s, G.socialCost s ≤ A * Φ s` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: with `cost = 1`, `Φ = 0`, `A = 1`,
`B = 0`, `Φ ≤ 0 * socialCost` holds yet `1 ≤ 0` fails. -/
theorem stability_drop_lower_bound :
    ∃ (G : CostGame (Fin 1) (fun _ => Unit)) (Φ : (Fin 1 → Unit) → ℝ) (A B : ℝ),
      G.IsGeneralizedOrdinalPotential Φ ∧ 0 ≤ A ∧ (∀ s, Φ s ≤ B * G.socialCost s) ∧
      ¬ (∀ s, G.socialCost s ≤ A * Φ s) ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  obtain ⟨hpot, hno⟩ := unitConstCost_no_bound (Φ := fun _ => 0) (A := 1) (B := 0) (by norm_num)
  refine ⟨{ cost := fun _ _ => 1 }, fun _ => 0, 1, 0, hpot, zero_le_one,
    fun _ => by norm_num [CostGame.socialCost], ?_, hno⟩
  intro h
  have h0 := h (fun _ => ())
  norm_num [CostGame.socialCost] at h0

/-- Necessity of `hup : ∀ s, Φ s ≤ B * G.socialCost s` in
`IsGeneralizedOrdinalPotential.exists_isPureNash_socialCost_le`: with `cost = 1`, `Φ = 1`, `A = 1`,
`B = 0`, `socialCost ≤ 1 * Φ` holds yet `1 ≤ 0` fails. -/
theorem stability_drop_upper_bound :
    ∃ (G : CostGame (Fin 1) (fun _ => Unit)) (Φ : (Fin 1 → Unit) → ℝ) (A B : ℝ),
      G.IsGeneralizedOrdinalPotential Φ ∧ 0 ≤ A ∧ (∀ s, G.socialCost s ≤ A * Φ s) ∧
      ¬ (∀ s, Φ s ≤ B * G.socialCost s) ∧
      ¬ ∃ s, G.IsPureNash s ∧ ∀ s', G.socialCost s ≤ A * B * G.socialCost s' := by
  obtain ⟨hpot, hno⟩ := unitConstCost_no_bound (Φ := fun _ => 1) (A := 1) (B := 0) (by norm_num)
  refine ⟨{ cost := fun _ _ => 1 }, fun _ => 1, 1, 0, hpot, zero_le_one,
    fun _ => by norm_num [CostGame.socialCost], ?_, hno⟩
  intro h
  have h0 := h (fun _ => ())
  norm_num [CostGame.socialCost] at h0

end Stability

/-! ### 2. Regret Matching (`Strategic/RegretMatching.lean`) -/

section RegretMatching

open Cslib.GameTheory Cslib.GameTheory.CostGame Cslib.MachineLearning.OnlineLearning.Experts

private noncomputable def roundZeroIntDist : Bool → ℝ :=
  internalRegretMatchingProb (fun _ (_ : Bool) => (0 : ℝ)) 0

private lemma intRegretMatchingDynamics_zero_eq (G : CostGame (Fin 1) (fun _ => Bool)) :
    G.intRegretMatchingDynamics 0 0 = roundZeroIntDist :=
  (G.intRegretMatchingDynamics_eq_internalRegretMatchingProb 0 0).trans
    (internalRegretMatchingProb_congr fun _ hs => absurd hs (Nat.not_lt_zero _))

private lemma exists_roundZeroIntDist_pos : ∃ a : Bool, 0 < roundZeroIntDist a := by
  have hsum : roundZeroIntDist true + roundZeroIntDist false = 1 := by
    dsimp only [roundZeroIntDist]
    simpa only [Fintype.sum_bool] using
      sum_internalRegretMatchingProb (fun _ (_ : Bool) => (0 : ℝ)) 0
  by_contra hall
  push Not at hall
  linarith [hall true, hall false]

private lemma costGame_dom_action (a_bad : Bool) (ε : ℝ) (hε : ε ≤ 1) :
    let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ s => if s 0 = a_bad then 1 else 0 }
    G.IsEpsStrictlyDominatedMixed ε 0 a_bad := by
  intro G
  let q : Bool → ℝ := Pi.single (!a_bad) (1 : ℝ)
  refine ⟨q, isMixedStrategy_single (!a_bad), fun s => ?_⟩
  have hsum : ∑ b : Bool, q b * G.cost 0 (Function.update s 0 b) =
      G.cost 0 (Function.update s 0 (!a_bad)) := by
    rw [Fintype.sum_bool]
    cases a_bad <;> simp [q]
  rw [hsum]
  cases a_bad <;> simp only [G, Function.update_self, Bool.not_false, Bool.not_true,
    Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- Necessity of `hc : ∀ j s, |G.cost j s| ≤ M` in
`intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`: at `T = 1` with `M = 0` and
`ε = 1`, placing cost `1` on an action `a_bad` with positive round-0 probability gives weight
`roundZeroIntDist a_bad > 0 = RHS`. -/
theorem intRegret_dominated_drop_cost_bound :
    ∃ (G : CostGame (Fin 1) (fun _ => Bool)) (M : ℝ) (T : ℕ) (i : Fin 1) (ε : ℝ)
      (D : Finset Bool),
      0 ≤ M ∧ 0 < T ∧ 0 < ε ∧ (∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a) ∧
      ¬ (∀ j s, |G.cost j s| ≤ M) ∧
      ¬ ((∑ t ∈ range T, ∑ a ∈ D, G.intRegretMatchingDynamics t i a) / (T : ℝ) ≤
        2 * M * √(Fintype.card Bool * (Fintype.card Bool - 1 : ℕ) / T) / ε) := by
  obtain ⟨a_bad, hpos⟩ := exists_roundZeroIntDist_pos
  let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ s => if s 0 = a_bad then 1 else 0 }
  refine ⟨G, 0, 1, 0, 1, {a_bad}, le_rfl, Nat.one_pos, zero_lt_one,
    fun a ha => by rw [mem_singleton.mp ha]; exact costGame_dom_action a_bad 1 le_rfl,
    fun hc => by
      have h0 := hc 0 (fun _ => a_bad)
      simp only [G, ↓reduceIte, abs_one] at h0
      linarith, ?_⟩
  simp only [range_one, sum_singleton, Nat.cast_one, div_one, zero_mul, mul_zero]
  rw [intRegretMatchingDynamics_zero_eq G]
  linarith

/-- Necessity of `hε : 0 < ε` in `intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`:
at `T = 1`, `M = 1`, `ε = -1`, the dominated action `a_bad` is `(-1)`-strictly dominated yet
`RHS = -2 * √2 < 0 < roundZeroIntDist a_bad`. -/
theorem intRegret_dominated_drop_eps_pos :
    ∃ (G : CostGame (Fin 1) (fun _ => Bool)) (M : ℝ) (T : ℕ) (i : Fin 1) (ε : ℝ)
      (D : Finset Bool),
      0 ≤ M ∧ (∀ j s, |G.cost j s| ≤ M) ∧ 0 < T ∧
      (∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a) ∧ ¬ (0 < ε) ∧
      ¬ ((∑ t ∈ range T, ∑ a ∈ D, G.intRegretMatchingDynamics t i a) / (T : ℝ) ≤
        2 * M * √(Fintype.card Bool * (Fintype.card Bool - 1 : ℕ) / T) / ε) := by
  obtain ⟨a_bad, hpos⟩ := exists_roundZeroIntDist_pos
  let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ s => if s 0 = a_bad then 1 else 0 }
  refine ⟨G, 1, 1, 0, -1, {a_bad}, zero_le_one,
    fun j s => by dsimp only [G]; split_ifs <;> norm_num,
    Nat.one_pos,
    fun a ha => by rw [mem_singleton.mp ha]; exact costGame_dom_action a_bad (-1) (by norm_num),
    by norm_num, ?_⟩
  simp only [range_one, sum_singleton, Nat.cast_one, div_one, div_neg]
  rw [intRegretMatchingDynamics_zero_eq G]
  have hsq : 0 ≤ Real.sqrt (Fintype.card Bool * (Fintype.card Bool - 1 : ℕ)) := Real.sqrt_nonneg _
  linarith

/-- Necessity of `hD : ∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a` in
`intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`: on the zero-cost game (`M = 0`),
`D = Finset.univ` is not `1`-strictly dominated and has total mass `1 > 0 = RHS`. -/
theorem intRegret_dominated_drop_dominated :
    ∃ (G : CostGame (Fin 1) (fun _ => Bool)) (M : ℝ) (T : ℕ) (i : Fin 1) (ε : ℝ)
      (D : Finset Bool),
      0 ≤ M ∧ (∀ j s, |G.cost j s| ≤ M) ∧ 0 < T ∧ 0 < ε ∧
      ¬ (∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a) ∧
      ¬ ((∑ t ∈ range T, ∑ a ∈ D, G.intRegretMatchingDynamics t i a) / (T : ℝ) ≤
        2 * M * √(Fintype.card Bool * (Fintype.card Bool - 1 : ℕ) / T) / ε) := by
  let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ _ => 0 }
  refine ⟨G, 0, 1, 0, 1, Finset.univ, le_rfl, fun _ _ => by simp [G], Nat.one_pos, zero_lt_one,
    fun hD => by
      obtain ⟨q, -, hq⟩ := hD false (mem_univ false)
      have h0 := hq (fun _ => false)
      simp only [G, mul_zero, sum_const_zero, zero_add] at h0
      linarith, ?_⟩
  simp only [range_one, sum_singleton, G.sum_intRegretMatchingDynamics 0 0, Nat.cast_one, div_one,
    zero_mul, mul_zero]
  norm_num

/-- Necessity of the cumulative swap-regret bound `hR` in
`timeAverage_isApproxCorrelatedEquilibrium`: playing the high-cost action `false` for `T = 1`
round has swap regret `1 > 0` and fails to be a `0`-correlated equilibrium. -/
theorem timeAverage_ce_drop_swap_regret :
    ∃ (G : CostGame (Fin 1) (fun _ => Bool))
      (σ : ℕ → Convexity.StdSimplex ℝ (Fin 1 → Bool)) (T : ℕ) (hT : 0 < T) (R : Fin 1 → ℝ),
      ¬ (∀ i (δ : Bool → Bool),
          ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i s) ≤
            ∑ t ∈ range T,
              (σ t).weights.sum (fun s w => w * G.cost i (Function.update s i (δ (s i)))) +
              R i) ∧
      ¬ G.IsApproxCorrelatedEquilibrium (fun i => R i / T) (timeAverage σ T hT) := by
  let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ s => if s 0 then 0 else 1 }
  let σ : ℕ → Convexity.StdSimplex ℝ (Fin 1 → Bool) :=
    fun _ => Convexity.StdSimplex.single (fun _ => false)
  refine ⟨G, σ, 1, Nat.one_pos, 0,
    fun hR => by
      have h0 := hR 0 (fun _ => true)
      simp only [range_one, sum_singleton, σ, Convexity.StdSimplex.weights_single,
        Finsupp.sum_single_index, zero_mul, one_mul, Pi.zero_apply, add_zero, G,
        Function.update_self, ↓reduceIte, Bool.false_eq_true] at h0
      linarith,
    fun hce => by
      have h0 := hce 0 (fun _ => true)
      simp only [timeAverage_sum, range_one, sum_singleton, σ,
        Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul, one_mul,
        Pi.zero_apply, add_zero, Nat.cast_one, div_one, G, Function.update_self,
        ↓reduceIte, Bool.false_eq_true] at h0
      linarith⟩

/-- Necessity of the cumulative external-regret bound `hR` in
`timeAverage_isApproxCoarseCorrelatedEquilibrium`: playing the high-cost action `false` for
`T = 1` round has external regret `1 > 0` and fails to be a `0`-coarse correlated equilibrium. -/
theorem timeAverage_cce_drop_ext_regret :
    ∃ (G : CostGame (Fin 1) (fun _ => Bool))
      (σ : ℕ → Convexity.StdSimplex ℝ (Fin 1 → Bool)) (T : ℕ) (hT : 0 < T) (R : Fin 1 → ℝ),
      ¬ (∀ i (a : Bool),
          ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i s) ≤
            ∑ t ∈ range T,
              (σ t).weights.sum (fun s w => w * G.cost i (Function.update s i a)) + R i) ∧
      ¬ G.IsApproxCoarseCorrelatedEquilibrium (fun i => R i / T) (timeAverage σ T hT) := by
  let G : CostGame (Fin 1) (fun _ => Bool) := { cost := fun _ s => if s 0 then 0 else 1 }
  let σ : ℕ → Convexity.StdSimplex ℝ (Fin 1 → Bool) :=
    fun _ => Convexity.StdSimplex.single (fun _ => false)
  refine ⟨G, σ, 1, Nat.one_pos, 0,
    fun hR => by
      have h0 := hR 0 true
      simp only [range_one, sum_singleton, σ, Convexity.StdSimplex.weights_single,
        Finsupp.sum_single_index, zero_mul, one_mul, Pi.zero_apply, add_zero, G,
        Function.update_self, ↓reduceIte, Bool.false_eq_true] at h0
      linarith,
    fun hcce => by
      have h0 := hcce 0 true
      simp only [timeAverage_sum, range_one, sum_singleton, σ,
        Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul, one_mul,
        Pi.zero_apply, add_zero, Nat.cast_one, div_one, G, Function.update_self,
        ↓reduceIte, Bool.false_eq_true] at h0
      linarith⟩

end RegretMatching

/-! ### 3. Evolutionary Games: Hawks and Doves (`Evolutionary/Basic.lean`) -/

section Evolutionary

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame

/-- Necessity of `hV : 0 < V` in `isESS_hawkDove_iff_of_lt` (keeping `C < V`): at `V = -2`,
`C = -4` (`-4 < -2`), pure Dove `![0, 1]` is an ESS distinct from pure Hawk `![1, 0]`. -/
theorem hawkDove_lt_drop_V_pos :
    ∃ (V C : ℝ) (s : Fin 2 → ℝ),
      C < V ∧ ¬ (0 < V) ∧ ¬ ((hawkDove V C).IsESS s ↔ s = ![1, 0]) := by
  refine ⟨-2, -4, ![0, 1], by norm_num, by norm_num, fun hiff => ?_⟩
  have hess : (hawkDove (-2) (-4)).IsESS ![0, 1] := by
    rw [isESS_fin_two_iff]
    refine ⟨isMixedStrategy_iff.mpr ⟨fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]⟩, Or.inr (Or.inl ⟨rfl, Or.inl ?_⟩)⟩
    norm_num [hawkDove_A]
  have heq := hiff.mp hess
  have h0 := congrFun heq 0
  norm_num at h0

/-- Necessity of `hCV : C < V` in `isESS_hawkDove_iff_of_lt` (keeping `0 < V`): at `V = 1`,
`C = 2`, the unique ESS is `![1 / 2, 1 / 2]`, so pure Hawk `![1, 0]` is not an ESS. -/
theorem hawkDove_lt_drop_C_lt_V :
    ∃ (V C : ℝ) (s : Fin 2 → ℝ),
      0 < V ∧ ¬ (C < V) ∧ ¬ ((hawkDove V C).IsESS s ↔ s = ![1, 0]) := by
  refine ⟨1, 2, ![1, 0], zero_lt_one, by norm_num, fun hiff => ?_⟩
  have hess : (hawkDove 1 2).IsESS ![1, 0] := hiff.mpr rfl
  have heq := (isESS_hawkDove_iff_of_le (V := 1) (C := 2) zero_lt_one (by norm_num)).mp hess
  have h0 := congrFun heq 0
  norm_num at h0

/-- Necessity of `hVC : V ≤ C` in `isESS_hawkDove_iff_of_le` (keeping `0 < V`): at `V = 2`,
`C = 1`, pure Hawk `![1, 0]` is an ESS yet `![1, 0] ≠ ![2 / 1, 1 - 2 / 1]`. -/
theorem hawkDove_le_drop_V_le_C :
    ∃ (V C : ℝ) (s : Fin 2 → ℝ),
      0 < V ∧ ¬ (V ≤ C) ∧ ¬ ((hawkDove V C).IsESS s ↔ s = ![V / C, 1 - V / C]) := by
  refine ⟨2, 1, ![1, 0], by norm_num, by norm_num, fun hiff => ?_⟩
  have hess : (hawkDove 2 1).IsESS ![1, 0] :=
    (isESS_hawkDove_iff_of_lt (V := 2) (C := 1) (by norm_num) (by norm_num)).mpr rfl
  have heq := hiff.mp hess
  have h0 := congrFun heq 0
  norm_num at h0

end Evolutionary

/-! ### 4. Discretized Approximate TreeNash (`Graphical/TreeNash.lean`) -/

section Graphical

open Cslib.GameTheory

private lemma bot_fin1_isTree : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  refine ⟨⟨fun u v => ⟨SimpleGraph.Walk.copy SimpleGraph.Walk.nil rfl
    (Subsingleton.elim u v)⟩⟩, fun u p hp => ?_⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact False.elim hadj

private lemma top_fin2_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := ⟨fun u v => by
    by_cases huv : u = v
    · subst huv; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩⟩
  refine ⟨hconn, fun u p hp => ?_⟩
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hcard := hp.support_nodup.length_le_card
  have : p.support.tail.length = p.length := by simp
  have hle : p.support.tail.length ≤ Fintype.card (Fin 2) := hp.support_nodup.length_le_card
  rw [this, Fintype.card_fin] at hle
  omega

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ => false) + f (fun _ => true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => funext fun i => by rw [Subsingleton.elim i 0] }
  rw [← Equiv.sum_comp e f, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  ring

private lemma sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

/-- Scaled 2-player Matching Pennies on the 2-vertex tree `⊤ : SimpleGraph (Fin 2)`:
player `0` gets `hi` for matching and `lo` for mismatching; player `1` gets `hi` for mismatching
and `lo` for matching. -/
private def scaledMPGame (lo hi : ℝ) : GraphicalGame (Fin 2) (fun _ => Bool) where
  graph := ⊤
  localPayoff i u :=
    match i with
    | 0 => if u ⟨0, Or.inl rfl⟩ == u ⟨1, Or.inr (by decide)⟩ then hi else lo
    | 1 => if u ⟨1, Or.inl rfl⟩ != u ⟨0, Or.inr (by decide)⟩ then hi else lo

private lemma scaledMPGame_uniform_isMixedNash (lo hi : ℝ) :
    (scaledMPGame lo hi).toCostGame.IsMixedNash (fun _ _ => 1 / 2) := by
  refine ⟨fun _ => isMixedStrategy_iff.mpr ⟨fun _ => by norm_num, by simp⟩, fun i a => ?_⟩
  simp only [GraphicalGame.toCostGame_expectedCost, GraphicalGame.toCostGame_deviationCost,
    GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def,
    sum_fin2_bool, productWeight_def, Fin.prod_univ_two]
  fin_cases i <;> cases a <;>
    simp [scaledMPGame, GraphicalGame.payoff_eq_localPayoff, Function.update] <;> linarith

private lemma scaledMPGame_no_grid1_approxNash {lo hi ε : ℝ} (hgap : ε < hi - lo)
    {q : Fin 2 → Bool → ℝ} (hgrid : ∀ i, q i ∈ GraphicalGame.binaryTauGrid 1)
    (happrox : (scaledMPGame lo hi).IsApproxNash ε q) : False := by
  have hpure : ∀ i : Fin 2, ∃ b : Bool, q i = Pi.single b 1 := fun i => by
    obtain ⟨hmix, k, hk1, hk⟩ := hgrid i
    have hsum : q i true + q i false = 1 := by
      simpa only [Fintype.sum_bool] using hmix.sum_eq_one
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · norm_num at hk
      refine ⟨true, funext fun b => ?_⟩
      cases b
      · simp only [Pi.single_apply, Bool.false_eq_true, ↓reduceIte]
        exact hk
      · simp only [Pi.single_apply, ↓reduceIte]
        linarith
    · norm_num at hk
      refine ⟨false, funext fun b => ?_⟩
      cases b
      · simp only [Pi.single_apply, ↓reduceIte]
        exact hk
      · simp only [Pi.single_apply, Bool.true_eq_false, ↓reduceIte]
        linarith
  obtain ⟨b0, hb0⟩ := hpure 0
  obtain ⟨b1, hb1⟩ := hpure 1
  have hdev0 := happrox.2 0 b1
  have hdev1 := happrox.2 1 (!b0)
  simp only [GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def,
    sum_fin2_bool, productWeight_def, Fin.prod_univ_two, hb0, hb1] at hdev0 hdev1
  cases b0 <;> cases b1 <;>
    simp [scaledMPGame, GraphicalGame.payoff_eq_localPayoff, Function.update] at hdev0 hdev1 <;>
    linarith

/-- Necessity of `hε : 0 < ε` in `exists_approxTreeNashOutput_of_isMixedNash`: at `ε = -1` on the
1-vertex zero-payoff tree game, no profile can be `(-1)`-approximate Nash (`0 ≤ 0 - 1` fails). -/
theorem approxTreeNash_drop_eps_pos :
    ∃ (M : GraphicalGame (Fin 1) (fun _ => Bool)) (_ : DecidableRel M.graph.Adj)
      (_ : M.graph.IsTree) (_ : Fin 1) (d : ℕ) (ε : ℝ) (p : Fin 1 → Bool → ℝ),
      (∀ i u, 0 ≤ M.localPayoff i u ∧ M.localPayoff i u ≤ 1) ∧
      (∀ i, M.graph.degree i ≤ d) ∧ M.toCostGame.IsMixedNash p ∧ ¬ (0 < ε) ∧
      ¬ ∃ q : Fin 1 → Bool → ℝ, M.IsApproxNash ε q := by
  let M : GraphicalGame (Fin 1) (fun _ => Bool) := { graph := ⊥, localPayoff := fun _ _ => 0 }
  refine ⟨M, inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj),
    bot_fin1_isTree, 0, 0, -1, fun _ => Pi.single true 1,
    fun _ _ => ⟨le_rfl, zero_le_one⟩, fun i => by fin_cases i; simp [M],
    ⟨fun _ => isMixedStrategy_single true, fun i a => by
      simp [GraphicalGame.toCostGame_expectedCost, GraphicalGame.toCostGame_deviationCost,
        GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def, M]⟩,
    by norm_num, ?_⟩
  rintro ⟨q, -, hbr⟩
  have h0 := hbr 0 true
  simp only [GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def,
    GraphicalGame.payoff_eq_localPayoff, M, mul_zero, sum_const_zero] at h0
  linarith

/-- Necessity of the upper payoff bound `M.localPayoff i u ≤ 1` in
`exists_approxTreeNashOutput_of_isMixedNash`: on `[0, 10]`-scaled Matching Pennies (`d = 1`,
`ε = 1`, `m = 1`), `binaryTauGrid 1` contains only pure profiles, none of which is `1`-Nash. -/
theorem approxTreeNash_drop_payoff_le_one :
    ∃ (M : GraphicalGame (Fin 2) (fun _ => Bool)) (_ : DecidableRel M.graph.Adj)
      (hT : M.graph.IsTree) (r : Fin 2) (d : ℕ) (ε : ℝ) (p : Fin 2 → Bool → ℝ),
      0 < ε ∧ (∀ i u, 0 ≤ M.localPayoff i u) ∧ (∀ i, M.graph.degree i ≤ d) ∧
      M.toCostGame.IsMixedNash p ∧ ¬ (∀ i u, M.localPayoff i u ≤ 1) ∧
      let m := max 1 ⌈(d : ℝ) / ε⌉₊
      ¬ ∃ q : Fin 2 → Bool → ℝ,
        M.IsApproxTreeNashOutput hT r m ε q ∧ M.IsApproxNash ε q ∧
        ∀ i, ∑ b : Bool, |p i b - q i b| ≤ 1 / (m : ℝ) := by
  refine ⟨scaledMPGame 0 10, inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj),
    top_fin2_isTree, 0, 1, 1, fun _ _ => 1 / 2, zero_lt_one,
    fun i u => by fin_cases i <;> (dsimp only [scaledMPGame]; split_ifs <;> norm_num),
    fun i => by fin_cases i <;> decide,
    scaledMPGame_uniform_isMixedNash 0 10,
    fun h => by
      have h0 := h 0 (fun _ => true)
      simp only [scaledMPGame, beq_self_eq_true, ↓reduceIte] at h0
      linarith, ?_⟩
  intro m
  have hm : m = 1 := by
    dsimp only [m]
    rw [Nat.cast_one, div_one, Nat.ceil_one, max_self]
  rintro ⟨q, hout, happrox, -⟩
  have hgrid := (GraphicalGame.isTreePassOutput_iff_isApproxNash.mp hout).1
  rw [hm] at hgrid
  exact scaledMPGame_no_grid1_approxNash (by norm_num) hgrid happrox

/-- Necessity of the lower payoff bound `0 ≤ M.localPayoff i u` in
`exists_approxTreeNashOutput_of_isMixedNash`: on `[-9, 1]`-scaled Matching Pennies (`d = 1`,
`ε = 1`, `m = 1`), all payoffs are `≤ 1` yet no pure profile on `binaryTauGrid 1` is `1`-Nash. -/
theorem approxTreeNash_drop_payoff_nonneg :
    ∃ (M : GraphicalGame (Fin 2) (fun _ => Bool)) (_ : DecidableRel M.graph.Adj)
      (hT : M.graph.IsTree) (r : Fin 2) (d : ℕ) (ε : ℝ) (p : Fin 2 → Bool → ℝ),
      0 < ε ∧ (∀ i u, M.localPayoff i u ≤ 1) ∧ (∀ i, M.graph.degree i ≤ d) ∧
      M.toCostGame.IsMixedNash p ∧ ¬ (∀ i u, 0 ≤ M.localPayoff i u) ∧
      let m := max 1 ⌈(d : ℝ) / ε⌉₊
      ¬ ∃ q : Fin 2 → Bool → ℝ,
        M.IsApproxTreeNashOutput hT r m ε q ∧ M.IsApproxNash ε q ∧
        ∀ i, ∑ b : Bool, |p i b - q i b| ≤ 1 / (m : ℝ) := by
  refine ⟨scaledMPGame (-9) 1, inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj),
    top_fin2_isTree, 0, 1, 1, fun _ _ => 1 / 2, zero_lt_one,
    fun i u => by fin_cases i <;> (dsimp only [scaledMPGame]; split_ifs <;> norm_num),
    fun i => by fin_cases i <;> decide,
    scaledMPGame_uniform_isMixedNash (-9) 1,
    fun h => by
      have h0 := h 1 (fun _ => true)
      simp only [scaledMPGame, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h0
      linarith, ?_⟩
  intro m
  have hm : m = 1 := by
    dsimp only [m]
    rw [Nat.cast_one, div_one, Nat.ceil_one, max_self]
  rintro ⟨q, hout, happrox, -⟩
  have hgrid := (GraphicalGame.isTreePassOutput_iff_isApproxNash.mp hout).1
  rw [hm] at hgrid
  exact scaledMPGame_no_grid1_approxNash (by norm_num) hgrid happrox

/-- Necessity of `hdeg : ∀ i, M.graph.degree i ≤ d` in
`exists_approxTreeNashOutput_of_isMixedNash`: on `[0, 1]` Matching Pennies (`degree = 1`) with
underestimated `d = 0` and `ε = 1 / 2`, `m = 1` forces pure strategies, none of which is
`(1 / 2)`-Nash. -/
theorem approxTreeNash_drop_degree_le :
    ∃ (M : GraphicalGame (Fin 2) (fun _ => Bool)) (_ : DecidableRel M.graph.Adj)
      (hT : M.graph.IsTree) (r : Fin 2) (d : ℕ) (ε : ℝ) (p : Fin 2 → Bool → ℝ),
      0 < ε ∧ (∀ i u, 0 ≤ M.localPayoff i u ∧ M.localPayoff i u ≤ 1) ∧
      M.toCostGame.IsMixedNash p ∧ ¬ (∀ i, M.graph.degree i ≤ d) ∧
      let m := max 1 ⌈(d : ℝ) / ε⌉₊
      ¬ ∃ q : Fin 2 → Bool → ℝ,
        M.IsApproxTreeNashOutput hT r m ε q ∧ M.IsApproxNash ε q ∧
        ∀ i, ∑ b : Bool, |p i b - q i b| ≤ 1 / (m : ℝ) := by
  refine ⟨scaledMPGame 0 1, inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj),
    top_fin2_isTree, 0, 0, 1 / 2, fun _ _ => 1 / 2, by norm_num,
    fun i u => by fin_cases i <;> (dsimp only [scaledMPGame]; split_ifs <;> norm_num),
    scaledMPGame_uniform_isMixedNash 0 1,
    fun h => by have h0 := h 0; revert h0; decide, ?_⟩
  intro m
  have hm : m = 1 := by
    dsimp only [m]
    rw [Nat.cast_zero, zero_div, Nat.ceil_zero]
    rfl
  rintro ⟨q, hout, happrox, -⟩
  have hgrid := (GraphicalGame.isTreePassOutput_iff_isApproxNash.mp hout).1
  rw [hm] at hgrid
  exact scaledMPGame_no_grid1_approxNash (by norm_num) hgrid happrox

/-- Necessity of `hp : M.toCostGame.IsMixedNash p` in
`exists_approxTreeNashOutput_of_isMixedNash`: on a 1-player game paying `1` for `true` and `0` for
`false` (`d = 0`, `ε = 1 / 4`, `m = 1`), any `(1 / 4)`-Nash equilibrium `q` has `q 0 true ≥ 3 / 4`,
so its `L₁` distance to the non-Nash pure profile `p 0 = Pi.single false 1` is at least
`3 / 2 > 1 = 1 / m`. -/
theorem approxTreeNash_drop_isMixedNash :
    ∃ (M : GraphicalGame (Fin 1) (fun _ => Bool)) (_ : DecidableRel M.graph.Adj)
      (hT : M.graph.IsTree) (r : Fin 1) (d : ℕ) (ε : ℝ) (p : Fin 1 → Bool → ℝ),
      0 < ε ∧ (∀ i u, 0 ≤ M.localPayoff i u ∧ M.localPayoff i u ≤ 1) ∧
      (∀ i, M.graph.degree i ≤ d) ∧ ¬ M.toCostGame.IsMixedNash p ∧
      let m := max 1 ⌈(d : ℝ) / ε⌉₊
      ¬ ∃ q : Fin 1 → Bool → ℝ,
        M.IsApproxTreeNashOutput hT r m ε q ∧ M.IsApproxNash ε q ∧
        ∀ i, ∑ b : Bool, |p i b - q i b| ≤ 1 / (m : ℝ) := by
  let M : GraphicalGame (Fin 1) (fun _ => Bool) :=
    { graph := ⊥, localPayoff := fun i u => if u ⟨i, Or.inl rfl⟩ then 1 else 0 }
  let p : Fin 1 → Bool → ℝ := fun _ => Pi.single false 1
  refine ⟨M, inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj),
    bot_fin1_isTree, 0, 0, 1 / 4, p, by norm_num,
    fun _ u => by dsimp only [M]; split_ifs <;> norm_num,
    fun i => by fin_cases i; simp [M],
    fun hp => by
      have h0 := hp.2 0 true
      simp only [GraphicalGame.toCostGame_expectedCost, GraphicalGame.toCostGame_deviationCost,
        GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def,
        sum_fin1_bool, productWeight_def, Fin.prod_univ_one,
        GraphicalGame.payoff_eq_localPayoff, M, p, Function.update_self, Pi.single_apply] at h0
      norm_num at h0, ?_⟩
  intro m
  have hm : m = 1 := by
    dsimp only [m]
    rw [Nat.cast_zero, zero_div, Nat.ceil_zero]
    rfl
  rintro ⟨q, -, happrox, hl1⟩
  have hmix := happrox.1 0
  have hsum : q 0 true + q 0 false = 1 := by simpa only [Fintype.sum_bool] using hmix.sum_eq_one
  have hbr := happrox.2 0 true
  simp only [GraphicalGame.expectedPayoff_def, GraphicalGame.deviationPayoff_def,
    sum_fin1_bool, productWeight_def, Fin.prod_univ_one,
    GraphicalGame.payoff_eq_localPayoff, M, Function.update_self, ↓reduceIte,
    Bool.false_eq_true, mul_one, mul_zero] at hbr
  have hdist := hl1 0
  rw [hm, Nat.cast_one, div_one, Fintype.sum_bool] at hdist
  simp only [p, Pi.single_apply, Bool.true_eq_false, ↓reduceIte, zero_sub, abs_neg] at hdist
  have hq0 : 0 ≤ q 0 true := (isMixedStrategy_iff.mp hmix).1 true
  have hq1 : 0 ≤ 1 - q 0 false := by linarith [hq0]
  rw [abs_of_nonneg hq0, abs_of_nonneg hq1] at hdist
  linarith

end Graphical

end CslibFrontierTests.HypothesisTightness
