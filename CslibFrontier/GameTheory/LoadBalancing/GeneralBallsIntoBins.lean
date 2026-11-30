/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins
public import CslibFrontier.GameTheory.LoadBalancing.MixedPoA
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General `(n, m)` balls-into-bins expected maximum occupancy

This module formalizes the full two-sided general `(n, m)` balls-into-bins expected maximum
occupancy theorem ([Vocking2007], §20.4.1, Proposition 20.11, p. 530): when `n ≥ 1` balls are
placed independently and uniformly at random into `m ≥ 2` bins, the expected maximum occupancy is
`Θ(log m / log (1 + (m / n) * log m))` (and equals `n` when `m = 1`).

## Proof overview

We model `n` unit balls in `m` bins directly as `unitBallsGame n m` (the identical-machine
load-balancing game with `n` unit-weight jobs and `m` machines) under `uniformBallsProfile n m`
(`p i j = 1 / m`), so `expectedMaxOccupancy n m` coincides definitionally with
`(unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)` and agrees with
`(unitIdenticalGame m).expectedMakespan (uniformMixedProfile m)` at `n = m`.

1. **Upper bound** (`expectedMaxOccupancy_le`): setting
   `T = 6 * log m / log (1 + (m / n) * log m)` and applying the weighted Chernoff tail
   `LoadBalancingGame.prob_subset_load_ge_le_exp` to each bin at thresholds `(r + 1) * T` gives
   `Pr[L_j ≥ (r + 1) * T] ≤ (1 / m ^ 2) ^ (r + 1)` via the universal inequality
   `√(1 + x) * log (1 + x) ≤ 2 * x < (6 / e) * x` for all `x > 0`. Union-bounding over `m ≥ 2`
   bins and summing the resulting `(1 / 2) ^ (r + 1)` geometric tail yields
   `expectedMaxOccupancy n m ≤ 2 * T = 12 * log m / log (1 + (m / n) * log m)` for every `n ≥ 1`
   and `m ≥ 2`.
2. **Lower bound** (`expectedMaxOccupancy_ge`): writing `x = (m / n) * log m` and
   `L = log m / log (1 + x)`:
   * for `x ≤ 256`, concavity of `log` on `[1, 257]` gives `(1 / 47) * L ≤ n / m ≤ E[max L_j]`;
   * for `L ≤ 16`, the trivial lower bound `1 ≤ E[max L_j]` gives `(1 / 16) * L ≤ E[max L_j]`;
   * for `x > 256` and `L > 16`, taking `d = ⌊L / 8⌋₊` gives `2 * n ≤ d * m`, `2 * d ≤ n`, and
     `m * Pr[L_j = d] ≥ 1`, so `ballsIntoBins_tail_ge_half_of_one_le` yields
     `E[max L_j] ≥ d / 2 ≥ (1 / 32) * L`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.unitBallsGame`: `n` unit-weight jobs on `m` identical
  machines.
* `Cslib.GameTheory.LoadBalancingGame.uniformBallsProfile`: the uniform mixed strategy `1 / m` for
  `n` jobs on `m` machines.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy`: expected maximum bin occupancy when
  `n` balls are thrown independently and uniformly into `m` bins.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_one`: exact occupancy `n` for `m = 1`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_le` ([Vocking2007], §20.4.1,
  Proposition 20.11, p. 530): uniform upper bound `≤ 12 * log m / log (1 + (m / n) * log m)` for
  all `n ≥ 1` and `m ≥ 2`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMaxOccupancy_ge` ([Vocking2007], §20.4.1,
  Proposition 20.11, p. 530): uniform lower bound `≥ (1 / 47) * log m / log (1 + (m / n) * log m)`
  for all `n ≥ 1` and `m ≥ 2`.

## References

* [Vocking2007], §20.4.1, Proposition 20.11, p. 530.
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

/-- `n` unit-weight jobs on `m` identical machines (general `(n, m)` balls-into-bins instance;
[Vocking2007], §20.4.1, Proposition 20.11, p. 530). -/
def unitBallsGame (n m : ℕ) : LoadBalancingGame (Fin n) (Fin m) :=
  LoadBalancingGame.identical (fun _ => 1) (fun _ => zero_le_one)

@[simp] theorem unitBallsGame_weight (n m : ℕ) (i : Fin n) :
    (unitBallsGame n m).weight i = 1 := by
  simp [unitBallsGame, identical]

@[simp] theorem unitBallsGame_speed (n m : ℕ) (j : Fin m) :
    (unitBallsGame n m).speed j = 1 := by
  simp [unitBallsGame, identical]

theorem isIdentical_unitBallsGame (n m : ℕ) : (unitBallsGame n m).IsIdentical :=
  unitBallsGame_speed n m

/-- The uniform mixed strategy profile `p i j = 1 / m` for `n` jobs on `m` machines. -/
noncomputable def uniformBallsProfile (n m : ℕ) : Fin n → Fin m → ℝ :=
  fun _ _ => 1 / (m : ℝ)

@[simp] theorem uniformBallsProfile_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    uniformBallsProfile n m i j = 1 / (m : ℝ) := by
  simp [uniformBallsProfile]

/-- The expected maximum occupancy when `n` balls are placed independently and uniformly at random
into `m` bins ([Vocking2007], §20.4.1, Proposition 20.11, p. 530). -/
noncomputable def expectedMaxOccupancy (n m : ℕ) [NeZero m] : ℝ :=
  (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)

theorem expectedMaxOccupancy_def (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m = (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m) := by
  rw [expectedMaxOccupancy]

theorem isMixedStrategy_uniformBallsProfile (n m : ℕ) [NeZero m] (i : Fin n) :
    IsMixedStrategy (uniformBallsProfile n m i) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine isMixedStrategy_iff.mpr ⟨fun _ => by simp only [uniformBallsProfile]; positivity, ?_⟩
  simp only [uniformBallsProfile, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem productWeight_uniformBallsProfile (n m : ℕ) (A : Fin n → Fin m) :
    productWeight (uniformBallsProfile n m) A = (1 / (m : ℝ)) ^ n := by
  rw [productWeight_def]
  simp only [uniformBallsProfile, prod_const, card_univ, Fintype.card_fin]

theorem load_unitBallsGame_eq_card (n m : ℕ) (A : Fin n → Fin m) (j : Fin m) :
    (unitBallsGame n m).load A j = (#(univ.filter fun i : Fin n => A i = j) : ℝ) := by
  rw [LoadBalancingGame.load_eq_sum_div]
  simp only [unitBallsGame, identical, div_one, sum_const, nsmul_eq_mul, mul_one]

/-- Explicit balls-into-bins sum formula for `expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_eq_sum (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m =
      ∑ A : Fin n → Fin m,
        (1 / (m : ℝ)) ^ n *
          (univ.sup' univ_nonempty fun j : Fin m =>
            (#(univ.filter fun i : Fin n => A i = j) : ℝ)) := by
  rw [expectedMaxOccupancy, expectedMakespan]
  refine sum_congr rfl fun A _ => ?_
  rw [productWeight_uniformBallsProfile]
  congr 1
  rw [makespan, UnrelatedLoadBalancingGame.makespan_def]
  congr 1
  funext j
  exact load_unitBallsGame_eq_card n m A j

/-- For `n = m`, `expectedMaxOccupancy m m` coincides with the uniform mixed equilibrium makespan
of `unitIdenticalGame m`. -/
theorem expectedMaxOccupancy_self (m : ℕ) [NeZero m] :
    expectedMaxOccupancy m m = (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  rw [expectedMaxOccupancy, expectedMakespan, expectedMakespan]
  refine sum_congr rfl fun A _ => congrArg₂ (· * ·) ?_ ?_
  · rw [productWeight_def, productWeight_def]
    simp only [uniformBallsProfile_apply, uniformMixedProfile_apply]
  · rw [makespan, makespan, UnrelatedLoadBalancingGame.makespan_def,
      UnrelatedLoadBalancingGame.makespan_def]
    congr 1
    funext j
    change (unitBallsGame m m).load A j = (unitIdenticalGame m).load A j
    simp only [LoadBalancingGame.load_eq_sum_div, unitBallsGame_weight, unitBallsGame_speed,
      unitIdenticalGame_weight, unitIdenticalGame_speed]

/-- Exact expected maximum occupancy for a single bin (`m = 1`): all `n` balls land in bin `0`. -/
theorem expectedMaxOccupancy_one (n : ℕ) : expectedMaxOccupancy n 1 = (n : ℝ) := by
  rw [expectedMaxOccupancy_eq_sum]
  have hterm : ∀ A : Fin n → Fin 1,
      (1 / (1 : ℝ)) ^ n *
          (univ.sup' univ_nonempty fun j : Fin 1 =>
            (#(univ.filter fun i : Fin n => A i = j) : ℝ)) = (n : ℝ) := fun A => by
    have hfilt (j : Fin 1) : (univ.filter fun i : Fin n => A i = j) = univ :=
      filter_eq_self.mpr fun i _ => Subsingleton.elim (A i) j
    have hsup : (univ.sup' univ_nonempty fun j : Fin 1 =>
        (#(univ.filter fun i : Fin n => A i = j) : ℝ)) = (n : ℝ) := by
      refine le_antisymm (sup'_le _ _ fun j _ => by rw [hfilt j, card_univ, Fintype.card_fin]) ?_
      calc (n : ℝ) = (#(univ.filter fun i : Fin n => A i = 0) : ℝ) := by
            rw [hfilt 0, card_univ, Fintype.card_fin]
        _ ≤ _ := le_sup' (fun j : Fin 1 => (#(univ.filter fun i : Fin n => A i = j) : ℝ))
            (mem_univ 0)
    rw [hsup]
    simp
  simp only [Nat.cast_one, hterm, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, one_pow,
    nsmul_eq_mul, one_mul]

/-- Pigeonhole lower bound: for any `n` balls and `m ≥ 1` bins, `n / m ≤ expectedMaxOccupancy n m`.
-/
theorem div_le_expectedMaxOccupancy (n m : ℕ) [NeZero m] :
    (n : ℝ) / (m : ℝ) ≤ expectedMaxOccupancy n m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hms : ∀ A : Fin n → Fin m, (n : ℝ) / (m : ℝ) ≤ (unitBallsGame n m).makespan A := fun A => by
    have hvol := (unitBallsGame n m).sum_weight_le_sum_speed_mul_makespan A
    simp only [unitBallsGame_weight, unitBallsGame_speed, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hvol
    exact (div_le_iff₀ hm_pos).mpr (by linarith)
  calc (n : ℝ) / (m : ℝ)
      = ∑ A : Fin n → Fin m, productWeight (uniformBallsProfile n m) A * ((n : ℝ) / (m : ℝ)) := by
        rw [← sum_mul,
          sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n m i).sum_eq_one,
          one_mul]
    _ ≤ (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m) := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hms A) ?_
        rw [productWeight_uniformBallsProfile]
        positivity

/-- For `n ≥ 1` balls and `m ≥ 1` bins, every assignment has maximum occupancy at least `1`. -/
theorem one_le_expectedMaxOccupancy {n m : ℕ} [NeZero m] (hn : 1 ≤ n) :
    1 ≤ expectedMaxOccupancy n m := by
  have hms : ∀ A : Fin n → Fin m, 1 ≤ (unitBallsGame n m).makespan A := fun A => by
    have h := (unitBallsGame n m).weight_div_speed_le_makespan A ⟨0, hn⟩
    simpa only [unitBallsGame_weight, unitBallsGame_speed, div_one] using h
  calc (1 : ℝ)
      = ∑ A : Fin n → Fin m, productWeight (uniformBallsProfile n m) A * 1 := by
        simp [sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n m i).sum_eq_one]
    _ ≤ (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m) := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hms A) ?_
        rw [productWeight_uniformBallsProfile]
        positivity

section UpperBound

/-- Key universal inequality behind the general balls-into-bins upper bound: for every `x > 0`,
`√(1 + x) * log (1 + x) ≤ 2 * x`, and hence
`(1 / 2) * log (1 + x) ≤ log ((6 / e) * x / log (1 + x))`. -/
private theorem half_log_one_add_le_log_ratio {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) / 2 ≤ Real.log ((6 / Real.exp 1) * x / Real.log (1 + x)) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set u : ℝ := √(1 + x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr h1x_pos
  have hu_sq : u * u = 1 + x := Real.mul_self_sqrt h1x_pos.le
  have hu_ge1 : 1 ≤ u := Real.one_le_sqrt.mpr (by linarith)
  -- `log (1 + x) = 2 * log u ≤ 2 * (u - 1)`, so `u * log (1 + x) ≤ 2 * (u^2 - 1) = 2 * x`.
  have hlog_u : Real.log (1 + x) = 2 * Real.log u := by
    rw [Real.log_sqrt h1x_pos.le]
    ring
  have hlog_le : Real.log (1 + x) ≤ 2 * (u - 1) := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hu_mul_le : u * Real.log (1 + x) ≤ 2 * x := by
    have h1 : u * Real.log (1 + x) ≤ u * (2 * (u - 1)) :=
      mul_le_mul_of_nonneg_left hlog_le hu_pos.le
    have h2 : u * (2 * (u - 1)) ≤ 2 * (u * u - 1) := by nlinarith
    linarith
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2_le_6e : (2 : ℝ) ≤ 6 / Real.exp 1 := (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have hu_le_ratio : u ≤ (6 / Real.exp 1) * x / Real.log (1 + x) :=
    (le_div_iff₀ hlog_pos).mpr (hu_mul_le.trans (by nlinarith))
  calc Real.log (1 + x) / 2 = Real.log u := (Real.log_sqrt h1x_pos.le).symm
    _ ≤ Real.log ((6 / Real.exp 1) * x / Real.log (1 + x)) :=
        Real.log_le_log hu_pos hu_le_ratio

/-- **General `(n, m)` balls-into-bins expected maximum occupancy upper bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`expectedMaxOccupancy n m ≤ 12 * (log m / log (1 + (m / n) * log m))`. -/
theorem expectedMaxOccupancy_le {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    expectedMaxOccupancy n m ≤
      12 * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_pos hm_pos
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set T : ℝ := 6 * (Real.log (m : ℝ) / Real.log (1 + x))
  have hT_pos : 0 < T := by positivity
  -- Verify `μ ≤ T`, since `log (1 + x) ≤ x = log m / μ` implies `μ ≤ log m / log (1 + x)`.
  have hlog_le_x : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
  have hμ_le_T : μ ≤ T := by
    have hμ_le_L : μ ≤ Real.log (m : ℝ) / Real.log (1 + x) := by
      rw [le_div_iff₀ hlogx_pos]
      calc μ * Real.log (1 + x) ≤ μ * x := mul_le_mul_of_nonneg_left hlog_le_x hμ_pos.le
        _ = Real.log (m : ℝ) := by simp only [μ, x]; field_simp [hm_pos.ne', hn_pos.ne']
    linarith
  -- Step 1: Single-bin Chernoff tail at `t_r = (r + 1) * T` is at most `(1 / m ^ 2) ^ (r + 1)`.
  have htail_j : ∀ (r : ℕ) (j : Fin m),
      (∑ A : Fin n → Fin m,
          if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0) ≤
        (1 / (m : ℝ) ^ 2) ^ (r + 1) := by
    intro r j
    set tr : ℝ := ((r + 1 : ℕ) : ℝ) * T
    have hr1_ge1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
    have htr_ge_T : T ≤ tr := le_mul_of_one_le_left hT_pos.le hr1_ge1
    have htr_ge_μ : μ ≤ tr := hμ_le_T.trans htr_ge_T
    have hmean : ∑ i : Fin n, uniformBallsProfile n m i j *
        ((unitBallsGame n m).weight i / (unitBallsGame n m).speed j) ≤ μ := by
      simp only [uniformBallsProfile, unitBallsGame_weight, unitBallsGame_speed, div_one, mul_one,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
      field_simp [hm_pos.ne']
      rfl
    have hch := (unitBallsGame n m).prob_subset_load_ge_le_exp
      (isMixedStrategy_uniformBallsProfile n m) j univ (z := 1) (μ := μ) (t := tr)
      zero_lt_one hμ_pos htr_ge_μ
      (fun _ _ _ => by simp only [unitBallsGame_weight, unitBallsGame_speed, div_one, le_rfl])
      hmean
    have hload : ∀ A : Fin n → Fin m,
        (∑ i ∈ (univ : Finset (Fin n)) with A i = j,
          (unitBallsGame n m).weight i / (unitBallsGame n m).speed j) =
        (unitBallsGame n m).load A j := fun _ => rfl
    simp only [hload, div_one] at hch
    -- Bound the Chernoff exponent by `-((r + 1) * (2 * log m))`.
    have hT_div_eμ : T / (Real.exp 1 * μ) = (6 / Real.exp 1) * x / Real.log (1 + x) := by
      simp only [T, μ, x]
      field_simp [hm_pos.ne', hn_pos.ne', hlogx_pos.ne', (Real.exp_pos 1).ne']
    have hlog_tr_ge : Real.log (1 + x) / 2 ≤ Real.log (tr / μ) - 1 := by
      have h1 : Real.log (T / (Real.exp 1 * μ)) = Real.log (T / μ) - 1 := by
        rw [Real.log_div hT_pos.ne' (by positivity), Real.log_mul (Real.exp_pos 1).ne' hμ_pos.ne',
          Real.log_exp, Real.log_div hT_pos.ne' hμ_pos.ne']
        ring
      have h2 : Real.log (T / μ) ≤ Real.log (tr / μ) :=
        Real.log_le_log (div_pos hT_pos hμ_pos) (div_le_div_of_nonneg_right htr_ge_T hμ_pos.le)
      have h3 := half_log_one_add_le_log_ratio hx_pos
      rw [← hT_div_eμ, h1] at h3
      linarith
    have hexp_le :
        tr - μ - tr * Real.log (tr / μ) ≤ -(((r + 1 : ℕ) : ℝ) * (2 * Real.log (m : ℝ))) := by
      have hprod : ((r + 1 : ℕ) : ℝ) * (3 * Real.log (m : ℝ)) ≤ tr * (Real.log (tr / μ) - 1) := by
        calc ((r + 1 : ℕ) : ℝ) * (3 * Real.log (m : ℝ))
            = tr * (Real.log (1 + x) / 2) := by
              simp only [tr, T]
              field_simp [hlogx_pos.ne']
              ring
          _ ≤ tr * (Real.log (tr / μ) - 1) :=
              mul_le_mul_of_nonneg_left hlog_tr_ge (by positivity)
      have h2le3 : ((r + 1 : ℕ) : ℝ) * (2 * Real.log (m : ℝ)) ≤
          ((r + 1 : ℕ) : ℝ) * (3 * Real.log (m : ℝ)) := by nlinarith
      linarith
    calc (∑ A : Fin n → Fin m, if tr ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0)
        ≤ Real.exp (tr - μ - tr * Real.log (tr / μ)) := hch
      _ ≤ Real.exp (-(((r + 1 : ℕ) : ℝ) * (2 * Real.log (m : ℝ)))) := Real.exp_le_exp.mpr hexp_le
      _ = (1 / (m : ℝ) ^ 2) ^ (r + 1) := by
          rw [show -(((r + 1 : ℕ) : ℝ) * (2 * Real.log (m : ℝ))) =
              ((r + 1 : ℕ) : ℝ) * (-(2 * Real.log (m : ℝ))) by ring, Real.exp_natCast_mul]
          congr 1
          rw [Real.exp_neg,
            show (2 : ℝ) * Real.log (m : ℝ) = ((2 : ℕ) : ℝ) * Real.log (m : ℝ) by norm_num,
            Real.exp_natCast_mul, Real.exp_log hm_pos, one_div]
  -- Step 2: Union bound over `m ≥ 2` bins gives `Pr[makespan ≥ (r + 1) * T] ≤ (1 / 2) ^ (r + 1)`.
  have htail_max : ∀ r : ℕ,
      (∑ A : Fin n → Fin m,
          if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).makespan A then
            productWeight (uniformBallsProfile n m) A else 0) ≤
        (1 / 2 : ℝ) ^ (r + 1) := by
    intro r
    set tr : ℝ := ((r + 1 : ℕ) : ℝ) * T
    have hpt : ∀ A : Fin n → Fin m,
        (if tr ≤ (unitBallsGame n m).makespan A then
            productWeight (uniformBallsProfile n m) A else 0) ≤
          ∑ j : Fin m, if tr ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0 := fun A => by
      have hw_nn : 0 ≤ productWeight (uniformBallsProfile n m) A := by
        rw [productWeight_uniformBallsProfile]; positivity
      split_ifs with hms
      · obtain ⟨jstar, hjstar⟩ := (unitBallsGame n m).exists_load_eq_makespan A
        refine (single_le_sum (f := fun j =>
            if tr ≤ (unitBallsGame n m).load A j then
              productWeight (uniformBallsProfile n m) A else 0)
          (fun j _ => by split_ifs <;> linarith) (mem_univ jstar)).trans' ?_
        rw [ite_eq_left (hjstar.symm ▸ hms)]
      · exact sum_nonneg fun j _ => by split_ifs <;> linarith
    calc (∑ A : Fin n → Fin m, if tr ≤ (unitBallsGame n m).makespan A then
            productWeight (uniformBallsProfile n m) A else 0)
        ≤ ∑ A : Fin n → Fin m, ∑ j : Fin m, if tr ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0 := sum_le_sum fun A _ => hpt A
      _ = ∑ j : Fin m, ∑ A : Fin n → Fin m, if tr ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0 := sum_comm
      _ ≤ ∑ _j : Fin m, (1 / (m : ℝ) ^ 2) ^ (r + 1) := sum_le_sum fun j _ => htail_j r j
      _ = (m : ℝ) * (1 / (m : ℝ) ^ 2) ^ (r + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (1 / 2 : ℝ) ^ (r + 1) := by
          rw [pow_succ' _ r, pow_succ' _ r, ← mul_assoc,
            show (m : ℝ) * (1 / (m : ℝ) ^ 2) = 1 / (m : ℝ) by field_simp [hm_pos.ne']]
          have h1 : 1 / (m : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le zero_lt_two hm_ge2
          have h2 : 1 / (m : ℝ) ^ 2 ≤ 1 / 2 :=
            one_div_le_one_div_of_le zero_lt_two (by nlinarith)
          gcongr
  -- Step 3: Sum the finite tail decomposition to get `expectedMaxOccupancy n m ≤ 2 * T`.
  set S : ℕ := ⌊(n : ℝ) / T⌋₊ + 1
  have hms_le_S : ∀ A : Fin n → Fin m, (unitBallsGame n m).makespan A ≤ ((S + 1 : ℕ) : ℝ) * T := by
    intro A
    have hms_le_n : (unitBallsGame n m).makespan A ≤ (n : ℝ) :=
      ((unitBallsGame n m).makespan_le_iff A).mpr fun j => by
        rw [load_unitBallsGame_eq_card]
        exact_mod_cast (card_le_univ _).trans (by simp)
    have hlt : (n : ℝ) < ((⌊(n : ℝ) / T⌋₊ : ℝ) + 1) * T :=
      (div_lt_iff₀ hT_pos).mp (Nat.lt_floor_add_one _)
    have hS : ((⌊(n : ℝ) / T⌋₊ : ℝ) + 1) ≤ ((S + 1 : ℕ) : ℝ) := by
      simp only [S]; push_cast; linarith
    nlinarith
  have hpt_exp : ∀ A : Fin n → Fin m,
      productWeight (uniformBallsProfile n m) A * (unitBallsGame n m).makespan A ≤
        productWeight (uniformBallsProfile n m) A * T +
          T * ∑ r ∈ range S,
            if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).makespan A then
              productWeight (uniformBallsProfile n m) A else 0 := fun A => by
    have hw_nn : 0 ≤ productWeight (uniformBallsProfile n m) A := by
      rw [productWeight_uniformBallsProfile]; positivity
    have h := mul_le_mul_of_nonneg_left (le_layer_cake_sum hT_pos (hms_le_S A)) hw_nn
    rw [mul_add, mul_left_comm (productWeight (uniformBallsProfile n m) A) T, mul_sum] at h
    simpa only [mul_boole] using h
  have hp1 : ∀ i : Fin n, ∑ j : Fin m, uniformBallsProfile n m i j = 1 :=
    fun i => (isMixedStrategy_uniformBallsProfile n m i).sum_eq_one
  calc expectedMaxOccupancy n m
      = ∑ A : Fin n → Fin m,
          productWeight (uniformBallsProfile n m) A * (unitBallsGame n m).makespan A := rfl
    _ ≤ ∑ A : Fin n → Fin m,
          (productWeight (uniformBallsProfile n m) A * T +
            T * ∑ r ∈ range S,
              if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).makespan A then
                productWeight (uniformBallsProfile n m) A else 0) :=
        sum_le_sum fun A _ => hpt_exp A
    _ = (∑ A : Fin n → Fin m, productWeight (uniformBallsProfile n m) A) * T +
          T * ∑ r ∈ range S, ∑ A : Fin n → Fin m,
            if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).makespan A then
              productWeight (uniformBallsProfile n m) A else 0 := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_comm]
    _ ≤ 1 * T + T * ∑ r ∈ range S, (1 / 2 : ℝ) ^ (r + 1) := by
        rw [sum_productWeight hp1]
        gcongr with r _
        exact htail_max r
    _ ≤ 1 * T + T * 1 := by
        gcongr
        exact sum_half_pow_succ_le_one S
    _ = 12 * (Real.log (m : ℝ) / Real.log (1 + x)) := by simp only [T]; ring

end UpperBound

section LowerBound

/-- Concavity lower bound on `[0, 256]`: for `0 < x ≤ 256`, `(1 / 47) * x ≤ log (1 + x)`. -/
private theorem inv_47_mul_le_log_one_add {x : ℝ} (hx : 0 < x) (hx256 : x ≤ 256) :
    (1 / 47 : ℝ) * x ≤ Real.log (1 + x) := by
  have ht_nn : 0 ≤ x / 256 := by positivity
  have ht_le1 : x / 256 ≤ 1 := (div_le_one (by norm_num)).mpr hx256
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 257))
    (sub_nonneg.mpr ht_le1) ht_nn (sub_add_cancel 1 (x / 256))
  have hcomb : (1 - x / 256) * 1 + (x / 256) * 257 = 1 + x := by ring
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, zero_add] at hconc
  have hlog257 : (256 / 47 : ℝ) ≤ Real.log 257 := by
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hle : Real.log (256 : ℝ) ≤ Real.log 257 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  calc (1 / 47 : ℝ) * x = (x / 256) * (256 / 47) := by ring
    _ ≤ (x / 256) * Real.log 257 := mul_le_mul_of_nonneg_left hlog257 ht_nn
    _ ≤ Real.log (1 + x) := hconc

/-- For `x > 256`, `32 * log (1 + x) ≤ x`. -/
private theorem mul_log_one_add_le_of_gt_256 {x : ℝ} (hx : 256 < x) :
    32 * Real.log (1 + x) ≤ x := by
  have hlog257_lt : Real.log (257 : ℝ) < 5.56 := by
    have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hratio : Real.log (257 / 256 : ℝ) ≤ 257 / 256 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have hsplit : Real.log (257 : ℝ) = Real.log (256 : ℝ) + Real.log (257 / 256 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith [Real.log_two_lt_d9]
  have hsplit : Real.log (1 + x) = Real.log 257 + Real.log ((1 + x) / 257) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hle : Real.log ((1 + x) / 257) ≤ (1 + x) / 257 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  linarith

/-- Lower bound on `m * Pr[binLoad A j = d]` in the nontrivial intermediate regime `x > 256`,
`L > 16`, with `d = ⌊L / 8⌋₊`. -/
private theorem one_le_expected_count_general {n m d : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hd_pos : 1 ≤ d) (h2d : 2 * d ≤ n) (hd_le_L : (d : ℝ) ≤ Real.log (m : ℝ) /
      (8 * Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))))
    (hx256 : 256 < (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)) :
    1 ≤ (m : ℝ) * (((n.choose d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - d)) / (m : ℝ) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m - 1)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  have hμ_pos : 0 < μ := div_pos hn_pos hm_pos
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hlogx_gt1 : 1 < Real.log (1 + x) := by
    have h1 : Real.exp 1 < 1 + x := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (1 + x) := Real.log_lt_log (Real.exp_pos 1) h1
  -- Rewrite the exact probability using `(n)_d / n^d`, `(μ / d)^d`, and `((m - 1) / m)^(n - d)`.
  have hdesc_ge : (1 / 2 : ℝ) ^ d ≤ (n.descFactorial d : ℝ) / (n : ℝ) ^ d :=
    half_pow_le_descFactorial_div_pow hn h2d
  have hchoose_eq : (n.choose d : ℝ) = (n.descFactorial d : ℝ) / (d.factorial : ℝ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n d).symm
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hm_split : (m : ℝ) ^ n = (m : ℝ) ^ d * (m : ℝ) ^ (n - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : d ≤ n)]
  have hrew :
      ((n.choose d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - d)) / (m : ℝ) ^ n =
        ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * ((μ ^ d) / (d.factorial : ℝ)) *
          (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d) := by
    rw [hchoose_eq, hm_split, div_pow]
    simp only [div_pow]
    field_simp [hm_pos.ne', hn_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]
  have hlower :
      (m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d)) ≤
        (m : ℝ) * (((n.choose d : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - d)) / (m : ℝ) ^ n) := by
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    have hmid : (μ / (2 * (d : ℝ))) ^ d ≤
        ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * (μ ^ d / (d.factorial : ℝ)) := by
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      calc (μ / (2 * (d : ℝ))) ^ d
          = (1 / 2 : ℝ) ^ d * (μ ^ d / (d : ℝ) ^ d) := by
              rw [div_pow, mul_pow, one_div_pow]
              field_simp
        _ ≤ ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * (μ ^ d / (d.factorial : ℝ)) := by
            gcongr
    exact mul_le_mul_of_nonneg_right hmid (by positivity)
  -- Show `log ((m) * ((μ / (2 d))^d * ((m - 1) / m)^(n - d))) ≥ 0`.
  have hlog_ge0 :
      0 ≤ Real.log ((m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
        (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d))) := by
    rw [Real.log_mul hm_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    -- Bound `(n - d) * log ((m - 1) / m) ≥ -2 * μ > -(1 / 128) * log m`.
    have hlog_m1 : -(2 / (m : ℝ)) ≤ Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hinv : Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have hinv_eq : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) =
          -Real.log ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : (m : ℝ) / ((m - 1 : ℕ) : ℝ) - 1 ≤ 2 / (m : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have h1 : (m : ℝ) / ((m : ℝ) - 1) - 1 = 1 / ((m : ℝ) - 1) := by
          field_simp [(by linarith : (m : ℝ) - 1 ≠ 0)]; ring
        rw [h1, div_le_div_iff₀ (by linarith) hm_pos]
        linarith
      linarith
    have hterm_bin : -(2 * μ) ≤ ((n - d : ℕ) : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have hnd_le : ((n - d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n d
      have hlog_neg : Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.sub_le m 1))
      calc -(2 * μ) = (n : ℝ) * (-(2 / (m : ℝ))) := by simp only [μ]; field_simp [hm_pos.ne']
        _ ≤ (n : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_m1 hn_pos.le
        _ ≤ ((n - d : ℕ) : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
            mul_le_mul_of_nonpos_right hnd_le hlog_neg
    have h2μ_lt : 2 * μ ≤ Real.log (m : ℝ) / 128 := by
      have hμx : μ * x = Real.log (m : ℝ) := by
        simp only [μ, x]; field_simp [hm_pos.ne', hn_pos.ne']
      nlinarith
    -- Bound `d * log (μ / (2 d)) = -d * log (2 d / μ) ≥ -(1 / 8) * log m`.
    have h2d_div_le : 2 * (d : ℝ) / μ ≤ 1 + x := by
      have h1 : 2 * (d : ℝ) / μ ≤ x / (4 * Real.log (1 + x)) := by
        have hmul : Real.log (m : ℝ) / μ = x := by
          simp only [μ, x]; field_simp [hm_pos.ne', hn_pos.ne']
        rw [div_le_iff₀ hμ_pos]
        calc 2 * (d : ℝ) ≤ 2 * (Real.log (m : ℝ) / (8 * Real.log (1 + x))) := by linarith
          _ = (Real.log (m : ℝ) / μ) / (4 * Real.log (1 + x)) * μ := by
              field_simp [hμ_pos.ne', hlogx_gt1.ne']
              ring
          _ = x / (4 * Real.log (1 + x)) * μ := by rw [hmul]
      have h2 : x / (4 * Real.log (1 + x)) ≤ x :=
        div_le_self (by linarith) (by linarith)
      linarith
    have hlog_ratio : -Real.log (1 + x) ≤ Real.log (μ / (2 * (d : ℝ))) := by
      have hinv : Real.log (μ / (2 * (d : ℝ))) = -Real.log (2 * (d : ℝ) / μ) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, neg_le_neg_iff]
      exact Real.log_le_log (by positivity) h2d_div_le
    have hterm_d : -(Real.log (m : ℝ) / 8) ≤ (d : ℝ) * Real.log (μ / (2 * (d : ℝ))) := by
      have hd_mul : (d : ℝ) * Real.log (1 + x) ≤ Real.log (m : ℝ) / 8 := by
        have h := (le_div_iff₀ (by positivity : 0 < 8 * Real.log (1 + x))).mp hd_le_L
        linarith
      calc -(Real.log (m : ℝ) / 8) ≤ -((d : ℝ) * Real.log (1 + x)) := by linarith
        _ = (d : ℝ) * (-Real.log (1 + x)) := by ring
        _ ≤ (d : ℝ) * Real.log (μ / (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hlog_ratio hd_pos_r.le
    linarith
  have h1_le : 1 ≤ (m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d)) := by
    rw [← Real.log_le_log_iff zero_lt_one (by positivity), Real.log_one]
    exact hlog_ge0
  exact h1_le.trans hlower

/-- **General `(n, m)` balls-into-bins expected maximum occupancy lower bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`(1 / 47) * (log m / log (1 + (m / n) * log m)) ≤ expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_ge {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 / 47 : ℝ) * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) ≤
      expectedMaxOccupancy n m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set L : ℝ := Real.log (m : ℝ) / Real.log (1 + x)
  have hL_pos : 0 < L := div_pos hlogm_pos hlogx_pos
  by_cases hx_le : x ≤ 256
  · -- Case 1: dense regime `x ≤ 256`, where pigeonhole `n / m ≤ E[max L_j]` suffices.
    have hlog_ge := inv_47_mul_le_log_one_add hx_pos hx_le
    have hL_le : (1 / 47 : ℝ) * L ≤ (n : ℝ) / (m : ℝ) := by
      have h1 : Real.log (m : ℝ) / Real.log (1 + x) ≤ Real.log (m : ℝ) / ((1 / 47 : ℝ) * x) :=
        div_le_div_of_nonneg_left hlogm_pos.le (by positivity) hlog_ge
      have h2 : (1 / 47 : ℝ) * (Real.log (m : ℝ) / ((1 / 47 : ℝ) * x)) = (n : ℝ) / (m : ℝ) := by
        simp only [x]
        field_simp [hm_pos.ne', hn_pos.ne', hlogm_pos.ne']
      calc (1 / 47 : ℝ) * L ≤ (1 / 47 : ℝ) * (Real.log (m : ℝ) / ((1 / 47 : ℝ) * x)) := by gcongr
        _ = (n : ℝ) / (m : ℝ) := h2
    exact hL_le.trans (div_le_expectedMaxOccupancy n m)
  · push Not at hx_le
    by_cases hL_le : L ≤ 16
    · -- Case 2: sparse / small-`m` regime `L ≤ 16`, where `1 ≤ E[max L_j]` suffices.
      exact (by linarith : (1 / 47 : ℝ) * L ≤ 1).trans (one_le_expectedMaxOccupancy hn)
    · -- Case 3: intermediate regime `x > 256` and `L > 16`; apply Paley–Zygmund at `d = ⌊L / 8⌋₊`.
      push Not at hL_le
      set d : ℕ := ⌊L / 8⌋₊
      have hd_le_L8 : (d : ℝ) ≤ L / 8 := Nat.floor_le (by positivity)
      have hd_gt : L / 8 - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (L / 8)]
      have hd_ge_L16 : L / 16 ≤ (d : ℝ) := by linarith
      have hd_ge2 : 2 ≤ d := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
      have hlogx_gt1 : 1 < Real.log (1 + x) := by
        have h1 : Real.exp 1 < 1 + x := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (1 + x) := Real.log_lt_log (Real.exp_pos 1) h1
      -- Check `2 * n ≤ d * m` via `32 * log (1 + x) ≤ x`.
      have h2n_le_dm : 2 * n ≤ d * m := by
        have h32 := mul_log_one_add_le_of_gt_256 hx_le
        have hreal : (2 : ℝ) * (n : ℝ) ≤ (d : ℝ) * (m : ℝ) := by
          have hxm : (n : ℝ) * x = (m : ℝ) * Real.log (m : ℝ) := by
            simp only [x]; field_simp [hn_pos.ne']
          have h16 : 32 * (n : ℝ) * Real.log (1 + x) ≤ (m : ℝ) * Real.log (m : ℝ) := by
            have := mul_le_mul_of_nonneg_left h32 hn_pos.le
            linarith
          have h2 : 2 * (n : ℝ) ≤ (L / 16) * (m : ℝ) := by
            rw [show (L / 16) * (m : ℝ) = ((m : ℝ) * Real.log (m : ℝ)) / (16 * Real.log (1 + x)) by
              simp only [L]; ring, le_div_iff₀ (by positivity)]
            linarith
          nlinarith
        exact_mod_cast hreal
      -- Check `2 * d ≤ n` via `x < m` (since `log x < log (1 + x) < log m / 16 < log m`).
      have h2d_le_n : 2 * d ≤ n := by
        have hx_lt_m : x < (m : ℝ) := by
          rw [← Real.log_lt_log_iff hx_pos hm_pos]
          have h1 : Real.log x < Real.log (1 + x) := Real.log_lt_log hx_pos (by linarith)
          have h2 : 16 * Real.log (1 + x) < Real.log (m : ℝ) := (lt_div_iff₀ hlogx_pos).mp hL_le
          linarith
        have hreal : (2 : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
          have h2d_x : (2 * (d : ℝ)) * x < (n : ℝ) * x := by
            have hd_lt_log : (d : ℝ) ≤ Real.log (m : ℝ) / 8 :=
              hd_le_L8.trans (by
                have : Real.log (m : ℝ) / Real.log (1 + x) ≤ Real.log (m : ℝ) :=
                  div_le_self hlogm_pos.le hlogx_gt1.le
                linarith)
            have hnx : (n : ℝ) * x = (m : ℝ) * Real.log (m : ℝ) := by
              simp only [x]; field_simp [hn_pos.ne']
            nlinarith
          exact le_of_lt (lt_of_mul_lt_mul_right h2d_x hx_pos.le)
        exact_mod_cast hreal
      have hBp_ge1 := one_le_expected_count_general hn hm (by omega) h2d_le_n
        (by
          rw [show Real.log (m : ℝ) / (8 * Real.log (1 + x)) = L / 8 by simp only [L]; ring]
          exact hd_le_L8)
        hx_le
      have htail := ballsIntoBins_tail_ge_half_of_one_le (n := n) (B := m) (d := d)
        hm h2n_le_dm h2d_le_n hBp_ge1
      -- Deduce `d / 2 ≤ expectedMaxOccupancy n m`.
      have hpt : ∀ A : Fin n → Fin m,
          (d : ℝ) * (if ∃ j : Fin m, d ≤ #(univ.filter fun i : Fin n => A i = j) then
              (1 / (m : ℝ)) ^ n else 0) ≤
            productWeight (uniformBallsProfile n m) A * (unitBallsGame n m).makespan A := by
        intro A
        rw [productWeight_uniformBallsProfile]
        split_ifs with hex
        · obtain ⟨j, hj⟩ := hex
          have hms : (d : ℝ) ≤ (unitBallsGame n m).makespan A :=
            calc (d : ℝ) ≤ (#(univ.filter fun i : Fin n => A i = j) : ℝ) := by exact_mod_cast hj
              _ = (unitBallsGame n m).load A j := (load_unitBallsGame_eq_card n m A j).symm
              _ ≤ (unitBallsGame n m).makespan A := (unitBallsGame n m).load_le_makespan A j
          nlinarith [show (0 : ℝ) ≤ (1 / (m : ℝ)) ^ n by positivity]
        · rw [mul_zero]
          exact mul_nonneg (by positivity) ((unitBallsGame n m).makespan_nonneg A)
      have hd_half : (d : ℝ) / 2 ≤ expectedMaxOccupancy n m :=
        calc (d : ℝ) / 2 = (d : ℝ) * (1 / 2 : ℝ) := by ring
          _ ≤ (d : ℝ) * ∑ A : Fin n → Fin m,
                if ∃ j : Fin m, d ≤ #(univ.filter fun i : Fin n => A i = j) then
                  (1 / (m : ℝ)) ^ n else 0 :=
              mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg d)
          _ = ∑ A : Fin n → Fin m, (d : ℝ) *
                (if ∃ j : Fin m, d ≤ #(univ.filter fun i : Fin n => A i = j) then
                  (1 / (m : ℝ)) ^ n else 0) := mul_sum _ _ _
          _ ≤ expectedMaxOccupancy n m := sum_le_sum fun A _ => hpt A
      linarith

end LowerBound

end Cslib.GameTheory.LoadBalancingGame
