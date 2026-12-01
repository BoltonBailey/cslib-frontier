/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.GameTheory.Congestion.CapacityAugmentation
import CslibFrontier.GameTheory.Congestion.Queueing
import CslibFrontier.GameTheory.Congestion.Stability
import CslibFrontier.GameTheory.Congestion.StrongNash
import CslibFrontierTests.GameTheory.Congestion

/-!
# Congestion game PoA, PoS, Braess, queueing delays, and strong Nash tests

Checked concrete witnesses for:
* Braess's paradox (`braessInitial` vs `braessAugmented`, cost `3 / 2 → 2`, ratio `4 / 3`).
* Roughgarden (2003) M/M/1 and M/G/1 queueing delay bounds (`mm1Bound`, `mg1Bound`), M/D/1 vs M/M/1
  comparison, edgewise Pigou attainment, union-of-paths tightness, and the `x = u` boundary.
* Sharp `1 + 1 / √3 < 2` price of stability for unweighted affine congestion games and the
  two-player `4 / 3` lower-bound witness.
* Fair cost-sharing strong equilibria: non-existence in Figure 4 (`noStrongNashGame`), existence on
  asymmetric parallel links (`exists_isStrongEquilibrium_fairCostSharing_singleton`), and
  separation of `IsStrongNash` from `IsStrongEquilibrium` on asymmetric parallel links
  (`parallelNoStrongNashGame`).
-/

namespace CslibFrontierTests.CongestionPoAPoS

open Cslib.GameTheory Cslib.GameTheory.NonatomicCongestionGame Cslib.GameTheory.CongestionGame

/-! ### Braess's paradox -/

/-- In the initial Wheatstone network, `![1 / 2, 1 / 2]` is both the unique Wardrop equilibrium
(with common path latency `3 / 2` and total cost `3 / 2`) and socially optimal; adding the
zero-latency cross edge shifts the unique Wardrop equilibrium to `![0, 0, 1]` with latency `2` and
total cost `2 = (4 / 3) * (3 / 2)`. -/
example :
    braessInitial.IsWardrop ![1 / 2, 1 / 2] ∧
      braessInitial.pathLatency ![1 / 2, 1 / 2] 0 = 3 / 2 ∧
      braessInitial.cost ![1 / 2, 1 / 2] = 3 / 2 ∧
      braessInitial.IsOptimal ![1 / 2, 1 / 2] ∧
      braessAugmented.IsWardrop ![0, 0, 1] ∧
      braessAugmented.pathLatency ![0, 0, 1] 2 = 2 ∧
      braessAugmented.cost ![0, 0, 1] = 2 ∧
      braessAugmented.cost ![0, 0, 1] = 4 / 3 * braessInitial.cost ![1 / 2, 1 / 2] := by
  have hw₁ : braessInitial.IsWardrop ![1 / 2, 1 / 2] := braessInitial_isWardrop_iff.2 rfl
  have hw₂ : braessAugmented.IsWardrop ![0, 0, 1] := braessAugmented_isWardrop_iff.2 rfl
  have hopt₁ : braessInitial.IsOptimal ![1 / 2, 1 / 2] := by
    refine ⟨hw₁.1, fun g hg => ?_⟩
    rw [braessInitial_cost, braessInitial_cost]
    have hsum : g 0 + g 1 = 1 := by
      have h := hg.2 ()
      simpa [braessInitial, Fin.sum_univ_two] using h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (g 0 - 1 / 2), sq_nonneg (g 1 - 1 / 2)]
  refine ⟨hw₁, ?_, ?_, hopt₁, hw₂, ?_, ?_, braess_paradox hw₁ hw₂⟩
  · rw [braessInitial_pathLatency]; norm_num
  · rw [braessInitial_cost]; norm_num
  · obtain ⟨_, _, h2⟩ := braessAugmented_pathLatency ![0, 0, 1]
    rw [h2]; norm_num
  · rw [braessAugmented_cost]; norm_num

/-! ### Roughgarden (2003) M/M/1 and M/G/1 queueing delay PoA bounds -/

/-- At capacity `u = 4` and demand `r = 3`, the M/M/1 bound is `3 / 2`, matching `mg1Bound` at
`σ = 1 / 4`, while deterministic service (`σ = 0`, M/D/1) gives the strictly smaller bound
`15 / 11 < 3 / 2`. -/
example :
    mm1Bound 4 3 = 3 / 2 ∧
      mg1Bound 4 (1 / 4) 3 = 3 / 2 ∧
      mg1Bound 4 0 3 = 15 / 11 ∧
      mg1Bound 4 0 3 < mm1Bound 4 3 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmm1 : mm1Bound 4 3 = 3 / 2 := by
    unfold mm1Bound
    rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num, hsqrt4]
    norm_num
  have hmg1_exp : mg1Bound 4 (1 / 4) 3 = 3 / 2 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, mg1Bound_inv_eq_mm1Bound (by norm_num), hmm1]
  have hmd1 : mg1Bound 4 0 3 = 15 / 11 := by
    unfold mg1Bound
    rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num,
      show (4 : ℝ) * (4 - 3) = 4 by norm_num, hsqrt4]
    norm_num
  exact ⟨hmm1, hmg1_exp, hmd1, by linarith⟩

/-- Edgewise Pigou attainment at `u = 4`, `x = 3`, `y* = 4 - √(4 * 1) = 2`: both sides equal `3`. -/
example :
    (3 : ℝ) * mm1Latency 4 3 =
      mm1Bound 4 3 * (2 * mm1Latency 4 2 + (3 - 2) * mm1Latency 4 3) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold mm1Latency mm1Bound
  rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num, hsqrt4]
  norm_num

/-- Union-of-paths tightness witnesses for M/M/1 (`14 / 10 < 3 / 2`) and M/D/1
(`4 / 3 < 15 / 11`). -/
example :
    (∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mm1Latency 4) (mm1Latency 4) 3).IsWardrop f ∧
      (unionOfPaths q n p (mm1Latency 4) (mm1Latency 4) 3).IsFeasible g ∧
      0 < (unionOfPaths q n p (mm1Latency 4) (mm1Latency 4) 3).cost g ∧
      (14 / 10 : ℝ) * (unionOfPaths q n p (mm1Latency 4) (mm1Latency 4) 3).cost g <
        (unionOfPaths q n p (mm1Latency 4) (mm1Latency 4) 3).cost f) ∧
    (∃ (q n p : ℕ) (f g : Fin (n + 1) → ℝ),
      (unionOfPaths q n p (mg1Latency 4 0) (mg1Latency 4 0) 3).IsWardrop f ∧
      (unionOfPaths q n p (mg1Latency 4 0) (mg1Latency 4 0) 3).IsFeasible g ∧
      0 < (unionOfPaths q n p (mg1Latency 4 0) (mg1Latency 4 0) 3).cost g ∧
      (4 / 3 : ℝ) * (unionOfPaths q n p (mg1Latency 4 0) (mg1Latency 4 0) 3).cost g <
        (unionOfPaths q n p (mg1Latency 4 0) (mg1Latency 4 0) 3).cost f) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨exists_mm1_lt_cost (by norm_num) (by norm_num) ?_,
    exists_mg1_lt_cost (by norm_num) (by norm_num) ?_⟩
  · unfold mm1Bound
    rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num, hsqrt4]
    norm_num
  · unfold mg1Bound
    rw [show (4 : ℝ) / (4 - 3) = 4 by norm_num,
      show (4 : ℝ) * (4 - 3) = 4 by norm_num, hsqrt4]
    norm_num

/-- Capacity-boundary witness at `x = u`: Lean's real division yields `mm1Latency 4 4 = 0` whereas
`mg1Latency 4 (1 / 4) 4 = 1 / 4`, illustrating why `x ≠ u` / `edgeFlow < u` is required. -/
example : mm1Latency 4 4 = 0 ∧ mg1Latency 4 (1 / 4) 4 = 1 / 4 := by
  unfold mm1Latency mg1Latency
  norm_num

/-! ### Tight `1 + 1 / √3 < 2` price of stability of affine congestion games -/

/-- `1 + 1 / √3` is strictly less than `8 / 5` (and hence strictly less than `2`). -/
example : 1 + 1 / Real.sqrt 3 < 8 / 5 ∧ (8 / 5 : ℝ) < 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hgt : (5 / 3 : ℝ) < Real.sqrt 3 := by nlinarith
  have hinv : 1 / Real.sqrt 3 < 3 / 5 := by
    rw [div_lt_iff₀ hpos]
    linarith
  exact ⟨by linarith, by norm_num⟩

/-- Instantiating the `1 + 1 / √3` price-of-stability bound on `twoLinks`. -/
example :
    ∃ s, CslibFrontierTests.GameTheory.Congestion.twoLinks.toCostGame.IsPureNash s ∧
      ∀ s', CslibFrontierTests.GameTheory.Congestion.twoLinks.toCostGame.socialCost s ≤
        (1 + 1 / Real.sqrt 3) *
          CslibFrontierTests.GameTheory.Congestion.twoLinks.toCostGame.socialCost s' :=
  CslibFrontierTests.GameTheory.Congestion.twoLinks
    |>.exists_isPureNash_socialCost_le_one_add_inv_sqrt_three_mul
      CslibFrontierTests.GameTheory.Congestion.twoLinks_hasAffineLatencies

/-- Two-player affine price-of-stability lower bound witness at `r = 5 / 4 < 4 / 3`. -/
example :
    ∃ (C : CongestionGame (Fin 2) (fun _ => Bool) (Fin 2)) (s_star : Fin 2 → Bool),
      C.HasAffineLatencies ∧ 0 < C.toCostGame.socialCost s_star ∧
        ∀ s, C.toCostGame.IsPureNash s →
          5 / 4 * C.toCostGame.socialCost s_star < C.toCostGame.socialCost s :=
  exists_forall_isPureNash_affine_four_thirds_lt (by norm_num)

/-! ### Fair cost-sharing strong Nash equilibria -/

/-- Roughgarden CS364A Lecture #15, Figure 4 (`noStrongNashGame`): `(false, false)` is the unique
pure Nash equilibrium, and unfolding via `noStrongNashGame_def` yields a nonnegative fair
cost-sharing game admitting neither a strong equilibrium nor a strong Nash equilibrium. -/
example :
    let G := fairCostSharing noStrongNashResources noStrongNashCost
    noStrongNashGame.toCostGame.IsPureNash (fun _ => false) ∧
      (∀ e, 0 ≤ noStrongNashCost e) ∧
      (∀ s, ¬ G.toCostGame.IsStrongEquilibrium s) ∧
      (∀ s, ¬ G.toCostGame.IsStrongNash s) :=
  ⟨(isPureNash_noStrongNashGame_iff _).2 rfl,
    noStrongNashCost_nonneg,
    fun s => noStrongNashGame_def ▸ not_isStrongEquilibrium_noStrongNashGame s,
    fun s => noStrongNashGame_def ▸ not_isStrongNash_noStrongNashGame s⟩

/-- Asymmetric parallel-link existence (`exists_isStrongEquilibrium_fairCostSharing_singleton`)
instantiated on `parallelNoStrongNashGame` via `parallelNoStrongNashGame_def`, together with its
explicit strong equilibrium and lack of a strong Nash equilibrium. -/
example :
    (∃ s, parallelNoStrongNashGame.toCostGame.IsStrongEquilibrium s) ∧
      parallelNoStrongNashGame.toCostGame.IsStrongEquilibrium (fun _ => false) ∧
      ∀ s, ¬ parallelNoStrongNashGame.toCostGame.IsStrongNash s :=
  ⟨by
    rw [parallelNoStrongNashGame_def]
    exact exists_isStrongEquilibrium_fairCostSharing_singleton
      (link := parallelNoStrongNashLink) (fun _ => by norm_num),
    isStrongEquilibrium_parallelNoStrongNashGame _,
    not_isStrongNash_parallelNoStrongNashGame⟩

end CslibFrontierTests.CongestionPoAPoS
