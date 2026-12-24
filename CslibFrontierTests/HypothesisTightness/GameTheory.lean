/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Contract.CombinatorialAgency
public import CslibFrontier.GameTheory.NetworkFormation.FairConnection
public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypothesis-Tightness Counterexamples: Algorithmic Game Theory

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship theorems in:

* `CslibFrontier.GameTheory.NetworkFormation.FairConnection`
* `CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism`
* `CslibFrontier.GameTheory.Contract.CombinatorialAgency`

strictly breaks the conclusion while keeping every remaining hypothesis intact.

## Mapping from flagship theorems to counterexamples

* `FairConnectionGame` (`socialCost_le_potential`, `potential_le_harmonic_mul_socialCost`,
  `exists_isPureNash_socialCost_le_harmonic_mul`, `socialCost_le_card_mul_of_isPureNash`):
  * Drop `hc : ∀ e, 0 ≤ G.edgeCost e`:
    `fairConnection_drop_edgeCost_nonneg_potential_and_bounds` (2 players, 1 negative-cost arc)
    breaks `socialCost_le_potential`, `exists_isPureNash_socialCost_le_harmonic_mul`, and
    `socialCost_le_card_mul_of_isPureNash`;
    `fairConnection_drop_edgeCost_nonneg_harmonic_upper` (2 players, 2 parallel arcs) breaks
    `potential_le_harmonic_mul_socialCost`.
  * Drop `hs : G.toCostGame.IsPureNash s`: `fairConnection_drop_isPureNash` (1 player, 2 parallel
    positive-cost arcs).
  * Note: dropping `hconn : G.TerminalsConnected` is already tested via `reverseArcGame` in
    `CslibFrontierTests/NetworkFormationNRTV.lean` and is omitted here.
* `KellyGame.IsNashEquilibrium.three_fourths_welfare_le`:
  * Drop `hU0 : ∀ i, 0 ≤ G.utility i 0`: `kelly_drop_utility_zero_nonneg` (`U_i(x) = x - 1`).
  * Drop `hne : G.IsNashEquilibrium w`: `kelly_drop_isNashEquilibrium` (2-user `twoTierLinearGame`).
  * Drop `hx : G.IsFeasibleAllocation x`: `kelly_drop_isFeasibleAllocation`
    (`twoToOneLinearGame 2`).
  * Note: dropping `hU : ∀ i, IsAdmissibleUtility (G.utility i)` is already tested via
    `nonConcaveGame` in `CslibFrontierTests/KellyResourceAllocationNRTV.lean` and is omitted here.
* `CombinatorialAgency` (`isStrongEquilibrium_optContract`, `optPayment_le_of_limitedLiability`):
  * Drop `ht : IsStrictlyMonotone t`: `optContract_strongEquilibrium_drop_isStrictlyMonotone`
    (2 agents, `[0, 1]`-valued technology with positive marginal contributions at `a`).
  * Drop `hc : ∀ i, 0 ≤ c i`: `optContract_strongEquilibrium_drop_cost_nonneg`
    (1 agent, `c = -1`).
  * Note: dropping `hc : ∀ i, 0 < c i` in `isStrongNash_optContract` is already tested in
    `CslibFrontierTests/GameTheory/CombinatorialAgency.lean` and is omitted here.
  * Drop each of `ha`, `ht0`, `ht1`, `hp`, `hq`, `hnash` in `optPayment_le_of_limitedLiability`:
    `optPayment_limitedLiability_drop_marginalContrib_pos`,
    `optPayment_limitedLiability_drop_prob_nonneg`,
    `optPayment_limitedLiability_drop_prob_le_one`,
    `optPayment_limitedLiability_drop_p_nonneg`,
    `optPayment_limitedLiability_drop_q_nonneg`, and
    `optPayment_limitedLiability_drop_nash` (all 1-agent `Unit` witnesses).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Cslib.GameTheory Cslib.GameTheory.Contract

/-! ### Fair connection games (`FairConnection.lean`) -/

/-- Necessity of `hc : ∀ e, 0 ≤ G.edgeCost e` in `FairConnectionGame.socialCost_le_potential`,
`exists_isPureNash_socialCost_le_harmonic_mul`, and `socialCost_le_card_mul_of_isPureNash`: on a
2-player single-arc network with `edgeCost () = -1`, the unique strategy profile `s` is a pure Nash
equilibrium with `socialCost s = -1`, yet `potential s = -3/2 < -1`,
`H_2 * socialCost s = -3/2 < -1`, and `2 * socialCost s = -2 < -1`. -/
theorem fairConnection_drop_edgeCost_nonneg_potential_and_bounds :
    ∃ (G : FairConnectionGame (Fin 2) Bool Unit) (s : ∀ i, G.Path i),
      G.TerminalsConnected ∧ G.toCostGame.IsPureNash s ∧ ¬ (∀ e, 0 ≤ G.edgeCost e) ∧
      ¬ (G.toCostGame.socialCost s ≤ G.potential s) ∧
      ¬ (∃ t, G.toCostGame.IsPureNash t ∧
          ∀ t', G.toCostGame.socialCost t ≤
            harmonic (Fintype.card (Fin 2)) * G.toCostGame.socialCost t') ∧
      ¬ (G.toCostGame.socialCost s ≤ Fintype.card (Fin 2) * G.toCostGame.socialCost s) := by
  let G : FairConnectionGame (Fin 2) Bool Unit :=
    { src := fun _ => false
      tgt := fun _ => true
      edgeCost := fun _ => -1
      source := fun _ => false
      sink := fun _ => true }
  have hp_uniq : ∀ (i : Fin 2) (p : G.Path i), p.val = [()] := fun i p => by
    cases h : p.val with
    | nil =>
      have := p.property.2.2.2.1 h
      simp only [G] at this
      exact nomatch this
    | cons a l =>
      cases a
      cases l with
      | nil => rfl
      | cons b _ =>
        cases b
        have hnd := p.nodup
        rw [FairConnectionGame.Path.arcs, h, List.nodup_cons] at hnd
        exact absurd List.mem_cons_self hnd.1
  have hp_path : Cslib.Multidigraph.IsDipath G.src G.tgt false true [()] := by decide
  let s : ∀ i : Fin 2, G.Path i := fun _ => ⟨[()], hp_path⟩
  have hprof_eq : ∀ t : ∀ i : Fin 2, G.Path i, t = s := fun t =>
    funext fun i => Subtype.ext (hp_uniq i (t i))
  have hsc : G.toCostGame.socialCost s = -1 := by
    rw [G.socialCost_eq_sum_formedEdges]
    have hfe : G.formedEdges s = {()} := by
      unfold FairConnectionGame.formedEdges FairConnectionGame.pathEdges
        FairConnectionGame.Path.arcs
      dsimp only [s]
      decide
    rw [hfe, Finset.sum_singleton]
  have hpot : G.potential s = -3 / 2 := by
    rw [G.potential_eq, Fintype.sum_unique]
    have hload : G.edgeLoad s () = 2 := by
      unfold FairConnectionGame.edgeLoad FairConnectionGame.pathEdges FairConnectionGame.Path.arcs
      simp only [s, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert_self,
        Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    rw [hload]
    simp only [G, harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, inv_one, Rat.cast_add,
      Rat.cast_one, Rat.cast_inv]
    norm_num
  have hH2 : (harmonic (Fintype.card (Fin 2)) : ℝ) = 3 / 2 := by
    simp only [Fintype.card_fin, harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, inv_one,
      Rat.cast_add, Rat.cast_one, Rat.cast_inv]
    norm_num
  refine ⟨G, s, fun _ => ⟨[()], hp_path⟩,
    fun i p => by rw [hprof_eq (Function.update s i p)],
    fun hc => by linarith [hc ()], ?_, ?_, ?_⟩
  · rw [hsc, hpot]
    norm_num
  · rintro ⟨t, -, hle⟩
    have ht := hle t
    rw [hprof_eq t, hsc, hH2] at ht
    norm_num at ht
  · rw [hsc, Fintype.card_fin]
    norm_num

/-- Necessity of `hc : ∀ e, 0 ≤ G.edgeCost e` in
`FairConnectionGame.potential_le_harmonic_mul_socialCost`: on 2 players with parallel arcs of costs
`-1` and `0`, putting one player on each arc gives `potential s = -1 > -3/2 = H_2 * socialCost s`.
-/
theorem fairConnection_drop_edgeCost_nonneg_harmonic_upper :
    ∃ (G : FairConnectionGame (Fin 2) Bool Bool) (s : ∀ i, G.Path i),
      G.TerminalsConnected ∧ ¬ (∀ e, 0 ≤ G.edgeCost e) ∧
      ¬ (G.potential s ≤ harmonic (Fintype.card (Fin 2)) * G.toCostGame.socialCost s) := by
  let G : FairConnectionGame (Fin 2) Bool Bool :=
    { src := fun _ => false
      tgt := fun _ => true
      edgeCost := fun e => if e then 0 else -1
      source := fun _ => false
      sink := fun _ => true }
  have hpF : Cslib.Multidigraph.IsDipath G.src G.tgt false true [false] := by decide
  have hpT : Cslib.Multidigraph.IsDipath G.src G.tgt false true [true] := by decide
  let s : ∀ i : Fin 2, G.Path i := fun i =>
    if i = 0 then ⟨[false], hpF⟩ else ⟨[true], hpT⟩
  have hsc : G.toCostGame.socialCost s = -1 := by
    rw [G.socialCost_eq_sum_formedEdges]
    have hfe : G.formedEdges s = {false, true} := by
      unfold FairConnectionGame.formedEdges FairConnectionGame.pathEdges
        FairConnectionGame.Path.arcs
      have hval : ∀ i : Fin 2, (s i).val = if i = 0 then [false] else [true] := fun i => by
        dsimp only [s]
        split_ifs <;> rfl
      simp only [hval]
      decide
    rw [hfe, Finset.sum_pair (by decide : false ≠ true)]
    simp only [G, Bool.false_eq_true, ↓reduceIte, add_zero]
  have hpot : G.potential s = -1 := by
    rw [G.potential_eq, Fintype.sum_bool]
    have hval : ∀ i : Fin 2, (s i).val = if i = 0 then [false] else [true] := fun i => by
      dsimp only [s]
      split_ifs <;> rfl
    have hlT : G.edgeLoad s true = 1 := by
      unfold FairConnectionGame.edgeLoad FairConnectionGame.pathEdges FairConnectionGame.Path.arcs
      simp only [hval]
      decide
    have hlF : G.edgeLoad s false = 1 := by
      unfold FairConnectionGame.edgeLoad FairConnectionGame.pathEdges FairConnectionGame.Path.arcs
      simp only [hval]
      decide
    rw [hlT, hlF]
    simp only [G, ↓reduceIte, Bool.false_eq_true, harmonic_succ, harmonic_zero, zero_add,
      Nat.cast_one, inv_one, Rat.cast_one, mul_one]
  have hH2 : (harmonic (Fintype.card (Fin 2)) : ℝ) = 3 / 2 := by
    simp only [Fintype.card_fin, harmonic_succ, harmonic_zero, zero_add, Nat.cast_one, inv_one,
      Rat.cast_add, Rat.cast_one, Rat.cast_inv]
    norm_num
  refine ⟨G, s, fun _ => ⟨[false], hpF⟩, fun hc => by
    have h0 := hc false
    simp only [G, Bool.false_eq_true, ↓reduceIte] at h0
    linarith, ?_⟩
  rw [hpot, hsc, hH2]
  norm_num

/-- Necessity of `hs : G.toCostGame.IsPureNash s` in
`FairConnectionGame.socialCost_le_card_mul_of_isPureNash`: for 1 player choosing between parallel
positive-cost arcs of costs `1` and `3`, the non-Nash profile `s` on the cost-`3` arc violates
`socialCost s ≤ 1 * socialCost s' = 1`. -/
theorem fairConnection_drop_isPureNash :
    ∃ (G : FairConnectionGame Unit Bool Bool) (s s' : ∀ i, G.Path i),
      (∀ e, 0 ≤ G.edgeCost e) ∧ G.TerminalsConnected ∧ ¬ G.toCostGame.IsPureNash s ∧
      ¬ (G.toCostGame.socialCost s ≤ Fintype.card Unit * G.toCostGame.socialCost s') := by
  let G : FairConnectionGame Unit Bool Bool :=
    { src := fun _ => false
      tgt := fun _ => true
      edgeCost := fun e => if e then 3 else 1
      source := fun _ => false
      sink := fun _ => true }
  have hpF : Cslib.Multidigraph.IsDipath G.src G.tgt false true [false] := by decide
  have hpT : Cslib.Multidigraph.IsDipath G.src G.tgt false true [true] := by decide
  let s : ∀ _ : Unit, G.Path () := fun _ => ⟨[true], hpT⟩
  let s' : ∀ _ : Unit, G.Path () := fun _ => ⟨[false], hpF⟩
  have hsc : G.toCostGame.socialCost s = 3 := by
    rw [G.socialCost_eq_sum_formedEdges]
    have hfe : G.formedEdges s = {true} := by
      unfold FairConnectionGame.formedEdges FairConnectionGame.pathEdges
        FairConnectionGame.Path.arcs
      dsimp only [s]
      decide
    rw [hfe, Finset.sum_singleton]
    rfl
  have hsc' : G.toCostGame.socialCost s' = 1 := by
    rw [G.socialCost_eq_sum_formedEdges]
    have hfe : G.formedEdges s' = {false} := by
      unfold FairConnectionGame.formedEdges FairConnectionGame.pathEdges
        FairConnectionGame.Path.arcs
      dsimp only [s']
      decide
    rw [hfe, Finset.sum_singleton]
    rfl
  refine ⟨G, s, s', fun e => by cases e <;> norm_num [G], fun _ => ⟨[false], hpF⟩, ?_, ?_⟩
  · intro hnash
    have hle := hnash () (s' ())
    have hupd : Function.update s () (s' ()) = s' := funext fun () => rfl
    rw [hupd] at hle
    have hc1 : G.toCostGame.cost () s = 3 := by
      simpa only [CostGame.socialCost, Fintype.sum_unique] using hsc
    have hc2 : G.toCostGame.cost () s' = 1 := by
      simpa only [CostGame.socialCost, Fintype.sum_unique] using hsc'
    linarith
  · rw [hsc, hsc', Fintype.card_unique]
    norm_num

/-! ### Kelly proportional allocation mechanism (`KellyMechanism.lean`) -/

/-- Necessity of `hU0 : ∀ i, 0 ≤ G.utility i 0` in
`KellyGame.IsNashEquilibrium.three_fourths_welfare_le`: shifting the 2-user linear utility down to
`U_i(x) = x - 1` keeps `0 < C`, `IsAdmissibleUtility`, and symmetric Nash equilibrium
`w = (1/4, 1/4)`, yet gives `welfare (allocation w) = -1 < -3/4 = 3/4 * welfare (1/2, 1/2)`. -/
theorem kelly_drop_utility_zero_nonneg :
    ∃ (G : KellyGame (Fin 2)) (w x : Fin 2 → ℝ),
      0 < G.capacity ∧ (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      G.IsNashEquilibrium w ∧ G.IsFeasibleAllocation x ∧
      ¬ (∀ i, 0 ≤ G.utility i 0) ∧
      ¬ (3 / 4 * G.welfare x ≤ G.welfare (G.allocation w)) := by
  let G : KellyGame (Fin 2) := { capacity := 1, utility := fun _ x => x - 1 }
  let w : Fin 2 → ℝ := fun _ => 1 / 4
  let x : Fin 2 → ℝ := fun _ => 1 / 2
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (G.utility i) := fun _ =>
    { concaveOn := ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ hab => by
        simp only [G, smul_eq_mul]
        nlinarith⟩
      strictMonoOn := fun _ _ _ _ hlt => by
        simp only [G]
        linarith
      differentiableOn := (differentiable_id.sub (differentiable_const 1)).differentiableOn }
  have hne : G.IsNashEquilibrium w := by
    refine ⟨zero_lt_one, fun _ => by norm_num [w], fun i t ht => ?_⟩
    have hden : 0 < t + 1 / 4 := by linarith
    have hsum_upd : ∑ j : Fin 2, Function.update w i t j = t + 1 / 4 := by
      fin_cases i
      · simp only [Fin.sum_univ_two, Function.update_self, Function.update_of_ne, Fin.isValue,
          Fin.zero_eta, ne_eq, one_ne_zero, not_false_eq_true, w]
      · simp only [Fin.sum_univ_two, Function.update_self, Function.update_of_ne, Fin.isValue,
          Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, w]
        ring
    have hsum_w : ∑ j : Fin 2, w j = 1 / 2 := by
      simp only [Fin.sum_univ_two, w]
      norm_num
    simp only [KellyGame.payoff, KellyGame.allocation, G, Function.update_self, hsum_upd, hsum_w,
      one_mul]
    rw [show w i = 1 / 4 from rfl]
    have hdiv : 0 ≤ (t - 1 / 4) ^ 2 / (t + 1 / 4) := div_nonneg (sq_nonneg _) hden.le
    have hid : (1 / 4 : ℝ) / (1 / 2) - 1 - 1 / 4 - (t / (t + 1 / 4) - 1 - t) =
        (t - 1 / 4) ^ 2 / (t + 1 / 4) := by
      field_simp [hden.ne']
      ring
    linarith
  refine ⟨G, w, x, zero_lt_one, hU, hne,
    ⟨fun _ => by norm_num [x], by
      simp only [Fin.sum_univ_two, x, G]
      norm_num⟩,
    fun h0 => by linarith [h0 0], ?_⟩
  have hwx : G.welfare x = -1 := by
    simp only [KellyGame.welfare, Fin.sum_univ_two, G, x]
    norm_num
  have hww : G.welfare (G.allocation w) = -1 := by
    simp only [KellyGame.welfare, KellyGame.allocation, Fin.sum_univ_two, G, w]
    norm_num
  rw [hwx, hww]
  norm_num

/-- Necessity of `hne : G.IsNashEquilibrium w` in
`KellyGame.IsNashEquilibrium.three_fourths_welfare_le`: on the 2-user linear game
`twoTierLinearGame 0 10 1`, the non-Nash bid `w = (0, 1)` allocates everything to the low-value user
for welfare `1`, while `x = (1, 0)` achieves welfare `10 > 4/3`. -/
theorem kelly_drop_isNashEquilibrium :
    ∃ (G : KellyGame (Fin 2)) (w x : Fin 2 → ℝ),
      0 < G.capacity ∧ (∀ i, IsAdmissibleUtility (G.utility i)) ∧ (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsFeasibleAllocation x ∧ ¬ G.IsNashEquilibrium w ∧
      ¬ (3 / 4 * G.welfare x ≤ G.welfare (G.allocation w)) := by
  let G : KellyGame (Fin 2) := KellyGame.twoTierLinearGame (0 : Fin 2) 10 1
  let w : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  refine ⟨G, w, x, zero_lt_one, KellyGame.twoTierLinearGame_admissible 0 (by norm_num) zero_lt_one,
    fun i => by simp only [G, KellyGame.twoTierLinearGame, mul_zero, le_refl],
    ⟨fun i => by fin_cases i <;> norm_num [x],
      by
        simp only [Fin.sum_univ_two, x, G, KellyGame.twoTierLinearGame]
        norm_num⟩,
    ?_, ?_⟩
  · intro hne
    have hdev := hne.best_response 0 1 zero_le_one
    simp only [KellyGame.payoff, KellyGame.allocation, G, KellyGame.twoTierLinearGame,
      Fin.sum_univ_two, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      w] at hdev
    norm_num at hdev
  · have hwx : G.welfare x = 10 := by
      simp only [KellyGame.welfare, Fin.sum_univ_two, G, KellyGame.twoTierLinearGame, x]
      norm_num
    have hww : G.welfare (G.allocation w) = 1 := by
      simp only [KellyGame.welfare, KellyGame.allocation, Fin.sum_univ_two, G,
        KellyGame.twoTierLinearGame, w]
      norm_num
    rw [hwx, hww]
    norm_num

/-- Necessity of `hx : G.IsFeasibleAllocation x` in
`KellyGame.IsNashEquilibrium.three_fourths_welfare_le`: on `twoToOneLinearGame 2`, the Nash
equilibrium `twoToOneLinearBid 2` achieves welfare `5/3`, whereas the infeasible allocation
`x _ = 10` has welfare `30`, violating `3/4 * 30 ≤ 5/3`. -/
theorem kelly_drop_isFeasibleAllocation :
    ∃ (G : KellyGame (Fin 2)) (w x : Fin 2 → ℝ),
      0 < G.capacity ∧ (∀ i, IsAdmissibleUtility (G.utility i)) ∧ (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsNashEquilibrium w ∧ ¬ G.IsFeasibleAllocation x ∧
      ¬ (3 / 4 * G.welfare x ≤ G.welfare (G.allocation w)) := by
  obtain ⟨hU, hne, -, -, -, -, -, hw_ne⟩ :=
    KellyGame.twoToOneLinearGame_spec (n := 2) (by decide)
  let G := KellyGame.twoToOneLinearGame 2
  let x : Fin 2 → ℝ := fun _ => 10
  refine ⟨G, KellyGame.twoToOneLinearBid 2, x, zero_lt_one, hU,
    fun i => by fin_cases i <;> simp only [G, KellyGame.twoToOneLinearGame] <;> norm_num,
    hne, fun hx => by
      have := hx.2
      simp only [Fin.sum_univ_two, x, G, KellyGame.twoToOneLinearGame] at this
      norm_num at this, ?_⟩
  have hwx : G.welfare x = 30 := by
    simp only [KellyGame.welfare, Fin.sum_univ_two, G, KellyGame.twoToOneLinearGame, x]
    norm_num
  rw [hwx, hw_ne]
  norm_num

/-! ### Combinatorial agency (`CombinatorialAgency.lean`) -/

/-- Necessity of `ht : IsStrictlyMonotone t` in `isStrongEquilibrium_optContract`: on 2 agents with
`c = 1`, `a = (true, true)`, and `[0, 1]`-valued technology `t(T,T) = 1/2`, `t(T,F) = t(F,T) = 1/4`,
`t(F,F) = 1`, marginal contributions at `a` are strictly positive (`1/4`), yet the grand coalition
strictly lowers every agent's cost from `-1` to `-4` by jointly shirking. -/
theorem optContract_strongEquilibrium_drop_isStrictlyMonotone :
    ∃ (t : (Fin 2 → Bool) → ℝ) (c : Fin 2 → ℝ) (a : Fin 2 → Bool) (p : Fin 2 → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, 0 < marginalContrib t i a) ∧ ¬ IsStrictlyMonotone t ∧
      optContract t c a = some p ∧
      ¬ (contractCostGame t c p).IsStrongEquilibrium a := by
  let t : (Fin 2 → Bool) → ℝ := fun s =>
    if s 0 && s 1 then 1 / 2 else if s 0 || s 1 then 1 / 4 else 1
  let c : Fin 2 → ℝ := fun _ => 1
  let a : Fin 2 → Bool := fun _ => true
  have hΔ : ∀ i : Fin 2, marginalContrib t i a = 1 / 4 := fun i => by
    fin_cases i <;>
      simp only [marginalContrib_eq, t, a, Function.update_self, Function.update_of_ne,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false, ↓reduceIte,
        Bool.false_eq_true] <;>
      norm_num
  let p : Fin 2 → ℝ := fun i => if a i then c i / marginalContrib t i a else 0
  refine ⟨t, c, a, p, fun _ => zero_le_one, fun i => by
    rw [hΔ i]
    norm_num, ?_, optContract_eq_some (fun i _ => Or.inr (by rw [hΔ i]; norm_num)), ?_⟩
  · intro hst
    have hlt := hst (a := fun _ => false) (b := a) (fun _ h => nomatch h)
      (fun h => by
        have := congrFun h 0
        exact nomatch this)
    simp only [t, a, Bool.false_and, Bool.false_or, Bool.true_and, ↓reduceIte,
      Bool.false_eq_true] at hlt
    norm_num at hlt
  · intro hse
    have hdev : (contractCostGame t c p).IsStrictlyBeneficialDeviation a
        Finset.univ (fun _ => false) := by
      refine ⟨Finset.univ_nonempty, fun i _ => ?_⟩
      have hpw : (Finset.univ : Finset (Fin 2)).piecewise (fun _ => false) a = fun _ => false :=
        funext fun j => by simp only [Finset.piecewise, Finset.mem_univ, ↓reduceIte]
      rw [hpw, contractCostGame_cost, contractCostGame_cost]
      simp only [p, a, c, t, hΔ i, ↓reduceIte, Bool.false_eq_true, Bool.false_and, Bool.false_or,
        Bool.true_and]
      norm_num
    exact hse Finset.univ (fun _ => false) hdev

/-- Necessity of `hc : ∀ i, 0 ≤ c i` in `isStrongEquilibrium_optContract`: for 1 agent with strictly
monotone `t`, negative effort cost `c () = -1`, and `a () = false`, exerting effort strictly lowers
the agent's cost from `0` to `-1`. -/
theorem optContract_strongEquilibrium_drop_cost_nonneg :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p : Unit → ℝ),
      IsStrictlyMonotone t ∧ ¬ (∀ i, 0 ≤ c i) ∧
      optContract t c a = some p ∧
      ¬ (contractCostGame t c p).IsStrongEquilibrium a := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 1 else 0
  let c : Unit → ℝ := fun _ => -1
  let a : Unit → Bool := fun _ => false
  have ht : IsStrictlyMonotone t := by
    intro s₁ s₂ hle hne
    cases h1 : s₁ () <;> cases h2 : s₂ ()
    · exact absurd (funext fun () => h1.trans h2.symm) hne
    · simp only [t, h1, h2, Bool.false_eq_true, ↓reduceIte]
      norm_num
    · exact absurd (hle () h1) (by
        rw [h2]
        decide)
    · exact absurd (funext fun () => h1.trans h2.symm) hne
  refine ⟨t, c, a, fun _ => 0, ht, fun hc => by linarith [hc ()], optContract_false t c,
    fun hse => hse Finset.univ (fun _ => true) ?_⟩
  refine ⟨Finset.univ_nonempty, fun i _ => ?_⟩
  cases i
  have hpw : (Finset.univ : Finset Unit).piecewise (fun _ => true) a = fun _ => true :=
    funext fun () => rfl
  rw [hpw, contractCostGame_cost, contractCostGame_cost]
  simp only [a, c, t, ↓reduceIte, Bool.false_eq_true]
  norm_num

/-- Necessity of `ha : IsNashImplementable t c a` in `optPayment_le_of_limitedLiability`:
with decreasing `t` (`t T = 1/2`, `t F = 1`, `Δ = -1/2 ≤ 0`), `a = T`, `c = 1`, and
`(p, q) = (0, 2)`, all other hypotheses hold while `¬ IsNashImplementable t c a` and
`optPayment t c a = none`, refuting
`∃ pay, optPayment t c a = some pay ∧ pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i`. -/
theorem optPayment_limitedLiability_drop_marginalContrib_pos :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ),
      0 ≤ t a ∧ t a ≤ 1 ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      ¬ IsNashImplementable t c a ∧
      ¬ ∃ pay, optPayment t c a = some pay ∧
        pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 1 / 2 else 1
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => true
  have hΔ : marginalContrib t () a = -1 / 2 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hnone : optContract t c a = none :=
    (optContract_eq_none_iff t c a).mpr ⟨(), rfl, one_ne_zero, by linarith⟩
  have hpay_none : optPayment t c a = none := by
    simp only [optPayment_eq, hnone, Option.map_none]
  refine ⟨t, c, a, fun _ => 0, fun _ => 2, by norm_num [t, a], by norm_num [t, a],
    fun _ => le_rfl, fun _ => by norm_num,
    fun () b => by
      cases b <;> simp only [t, a, c, Function.update_self, ↓reduceIte,
        Bool.false_eq_true] <;> norm_num,
    fun h => by
      rcases h () rfl with hc0 | hpos
      · norm_num [c] at hc0
      · linarith,
    fun ⟨_, hpay, _⟩ => by simp only [hpay_none, reduceCtorEq] at hpay⟩

/-- Necessity of `ht0 : 0 ≤ t a` in `optPayment_le_of_limitedLiability`: with `t T = -1`, `t F = -2`
(`Δ = 1 > 0`, `t a ≤ 1`), `a = T`, `c = 1`, `p = 2`, `q = 0`, all other hypotheses hold while
`optPayment = some (-1)` with `-1 > -2`. -/
theorem optPayment_limitedLiability_drop_prob_nonneg :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ) (pay : ℝ),
      (∀ i, 0 < marginalContrib t i a) ∧ t a ≤ 1 ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      ¬ (0 ≤ t a) ∧
      optPayment t c a = some pay ∧
      ¬ (pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i) := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then -1 else -2
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => true
  have hΔ : marginalContrib t () a = 1 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpay : optPayment t c a = some (-1) := by
    rw [optPayment_eq_some (fun () _ => Or.inr (by rw [hΔ]; norm_num))]
    simp only [Fintype.sum_unique, a, c, t, hΔ, ↓reduceIte]
    norm_num
  refine ⟨t, c, a, fun _ => 2, fun _ => 0, -1, fun () => by
      rw [hΔ]
      norm_num,
    by norm_num [t, a],
    fun _ => by norm_num, fun _ => le_rfl,
    fun () b => by cases b <;> simp only [t, a, c, Function.update_self, ↓reduceIte,
      Bool.false_eq_true] <;> norm_num,
    by norm_num [t, a], hpay, ?_⟩
  simp only [t, a, Fintype.sum_unique, ↓reduceIte]
  norm_num

/-- Necessity of `ht1 : t a ≤ 1` in `optPayment_le_of_limitedLiability`: with `t F = 2`, `t T = 3`
(`Δ = 1 > 0`, `0 ≤ t a`), `a = F`, `c = 1`, `p = 0`, `q = 1`, all other hypotheses hold while
`optPayment = some 0` with `0 > -1`. -/
theorem optPayment_limitedLiability_drop_prob_le_one :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ) (pay : ℝ),
      (∀ i, 0 < marginalContrib t i a) ∧ 0 ≤ t a ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      ¬ (t a ≤ 1) ∧
      optPayment t c a = some pay ∧
      ¬ (pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i) := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 3 else 2
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => false
  have hΔ : marginalContrib t () a = 1 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨t, c, a, fun _ => 0, fun _ => 1, 0, fun () => by
      rw [hΔ]
      norm_num,
    by norm_num [t, a],
    fun _ => le_rfl, fun _ => zero_le_one,
    fun () b => by cases b <;> simp only [t, a, c, Function.update_self, ↓reduceIte,
      Bool.false_eq_true] <;> norm_num,
    by norm_num [t, a], optPayment_false t c, ?_⟩
  simp only [t, a, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- Necessity of `hp : ∀ i, 0 ≤ p i` in `optPayment_le_of_limitedLiability`: with `t F = 1/2`,
`t T = 1`, `a = F`, `c = 1`, and negative success payment `p = -1`, `q = 0`, all other hypotheses
hold while `optPayment = some 0` with `0 > -1/2`. -/
theorem optPayment_limitedLiability_drop_p_nonneg :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ) (pay : ℝ),
      (∀ i, 0 < marginalContrib t i a) ∧ 0 ≤ t a ∧ t a ≤ 1 ∧ (∀ i, 0 ≤ q i) ∧
      (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      ¬ (∀ i, 0 ≤ p i) ∧
      optPayment t c a = some pay ∧
      ¬ (pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i) := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 1 else 1 / 2
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => false
  have hΔ : marginalContrib t () a = 1 / 2 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  refine ⟨t, c, a, fun _ => -1, fun _ => 0, 0, fun () => by
      rw [hΔ]
      norm_num,
    by norm_num [t, a],
    by norm_num [t, a], fun _ => le_rfl,
    fun () b => by cases b <;> simp only [t, a, c, Function.update_self, ↓reduceIte,
      Bool.false_eq_true] <;> norm_num,
    fun hp => by linarith [hp ()], optPayment_false t c, ?_⟩
  simp only [t, a, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-- Necessity of `hq : ∀ i, 0 ≤ q i` in `optPayment_le_of_limitedLiability`: fining the agent on
failure (`q = -2`, `p = 0`) implements `a = T` under `t T = 1/2, t F = 0, c = 1` with expected
payment `-1 < 1` (`optPayment = some 1`). -/
theorem optPayment_limitedLiability_drop_q_nonneg :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ) (pay : ℝ),
      (∀ i, 0 < marginalContrib t i a) ∧ 0 ≤ t a ∧ t a ≤ 1 ∧ (∀ i, 0 ≤ p i) ∧
      (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      ¬ (∀ i, 0 ≤ q i) ∧
      optPayment t c a = some pay ∧
      ¬ (pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i) := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 1 / 2 else 0
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => true
  have hΔ : marginalContrib t () a = 1 / 2 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpay : optPayment t c a = some 1 := by
    rw [optPayment_eq_some (fun () _ => Or.inr (by rw [hΔ]; norm_num))]
    simp only [Fintype.sum_unique, a, c, t, hΔ, ↓reduceIte]
    norm_num
  refine ⟨t, c, a, fun _ => 0, fun _ => -2, 1, fun () => by
      rw [hΔ]
      norm_num,
    by norm_num [t, a],
    by norm_num [t, a], fun _ => le_rfl,
    fun () b => by cases b <;> simp only [t, a, c, Function.update_self, ↓reduceIte,
      Bool.false_eq_true] <;> norm_num,
    fun hq => by linarith [hq ()], hpay, ?_⟩
  simp only [t, a, Fintype.sum_unique, ↓reduceIte]
  norm_num

/-- Necessity of the Nash-implementation constraint `hnash` in `optPayment_le_of_limitedLiability`:
with `t T = 1, t F = 0, a = T, c = 1`, the zero contract `(0, 0)` violates Nash implementation and
has expected payment `0 < 1` (`optPayment = some 1`). -/
theorem optPayment_limitedLiability_drop_nash :
    ∃ (t : (Unit → Bool) → ℝ) (c : Unit → ℝ) (a : Unit → Bool) (p q : Unit → ℝ) (pay : ℝ),
      (∀ i, 0 < marginalContrib t i a) ∧ 0 ≤ t a ∧ t a ≤ 1 ∧ (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ q i) ∧
      ¬ (∀ i b, (if a i then c i else 0) - (p i * t a + q i * (1 - t a)) ≤
        (if b then c i else 0) -
          (p i * t (Function.update a i b) + q i * (1 - t (Function.update a i b)))) ∧
      optPayment t c a = some pay ∧
      ¬ (pay ≤ t a * ∑ i, p i + (1 - t a) * ∑ i, q i) := by
  let t : (Unit → Bool) → ℝ := fun s => if s () then 1 else 0
  let c : Unit → ℝ := fun _ => 1
  let a : Unit → Bool := fun _ => true
  have hΔ : marginalContrib t () a = 1 := by
    simp only [marginalContrib_eq, t, Function.update_self, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpay : optPayment t c a = some 1 := by
    rw [optPayment_eq_some (fun () _ => Or.inr (by rw [hΔ]; norm_num))]
    simp only [Fintype.sum_unique, a, c, t, hΔ, ↓reduceIte]
    norm_num
  refine ⟨t, c, a, fun _ => 0, fun _ => 0, 1, fun () => by
      rw [hΔ]
      norm_num,
    by norm_num [t, a],
    by norm_num [t, a], fun _ => le_rfl, fun _ => le_rfl, ?_, hpay, ?_⟩
  · intro hnash
    have hdev := hnash () false
    simp only [a, c, zero_mul, add_zero, sub_zero, ↓reduceIte, Bool.false_eq_true] at hdev
    norm_num at hdev
  · simp only [t, a, Fintype.sum_unique, ↓reduceIte]
    norm_num

end CslibFrontierTests.HypothesisTightness
