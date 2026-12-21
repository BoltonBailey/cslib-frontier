/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.GameTheory.LoadBalancing.MixedPoA
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# General `(n, m)` balls-into-bins expected maximum occupancy

This module formalizes the full two-sided general `(n, m)` balls-into-bins expected maximum
occupancy theorem ([Vocking2007], §20.4.1, Proposition 20.11, p. 530): when `n ≥ 1` balls are
placed independently and uniformly at random into `m ≥ 2` bins, the expected maximum occupancy is
`Θ(log m / log (1 + (m / n) * log m))` (and equals `n` when `m = 1`).

## Proof overview

We model `n` unit balls in `m` bins directly via `unitBallsGame n m` and `uniformBallsProfile n m`
(defined in and re-exported from `CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins`), so
`expectedMaxOccupancy n m` coincides definitionally with
`(unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)` and agrees with
`(unitIdenticalGame m).expectedMakespan (uniformMixedProfile m)` at `n = m`.

1. **Upper bound** (`expectedMaxOccupancy_le`): setting
   `T = 6 * log m / log (1 + (m / n) * log m)` and applying the weighted Chernoff tail
   `LoadBalancingGame.prob_subset_load_ge_le_one_div_pow` to each bin at thresholds `(r + 1) * T`
   gives `Pr[L_j ≥ (r + 1) * T] ≤ 1 / m ^ (2 * (r + 1))` via the universal inequality
   `√(1 + x) * log (1 + x) ≤ 2 * x < (6 / e) * x` for all `x > 0`. Union-bounding over `m ≥ 2`
   bins and summing the resulting `(1 / 2) ^ (r + 1)` geometric tail
   (`LoadBalancingGame.sum_mul_le_two_mul_of_coord_tail`) yields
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

/-- The expected maximum occupancy when `n` balls are placed independently and uniformly at random
into `m` bins ([Vocking2007], §20.4.1, Proposition 20.11, p. 530). -/
noncomputable def expectedMaxOccupancy (n m : ℕ) [NeZero m] : ℝ :=
  (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m)

theorem expectedMaxOccupancy_def (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m = (unitBallsGame n m).expectedMakespan (uniformBallsProfile n m) := by
  rw [expectedMaxOccupancy]

/-- Explicit balls-into-bins sum formula for `expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_eq_sum (n m : ℕ) [NeZero m] :
    expectedMaxOccupancy n m =
      ∑ A : Fin n → Fin m,
        (1 / (m : ℝ)) ^ n *
          (univ.sup' univ_nonempty fun j : Fin m =>
            (#(univ.filter fun i : Fin n => A i = j) : ℝ)) := by
  rw [expectedMaxOccupancy, expectedMakespan]
  exact sum_congr rfl fun A _ => congrArg₂ (· * ·) (productWeight_uniformBallsProfile n m A) <| by
    rw [makespan, UnrelatedLoadBalancingGame.makespan_def]
    exact congrArg _ (funext (load_unitBallsGame_eq_card n m A))

/-- For `n = m`, `expectedMaxOccupancy m m` coincides with the uniform mixed equilibrium makespan
of `unitIdenticalGame m`. -/
theorem expectedMaxOccupancy_self (m : ℕ) [NeZero m] :
    expectedMaxOccupancy m m = (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  rfl

/-- Exact expected maximum occupancy for a single bin (`m = 1`): all `n` balls land in bin `0`. -/
theorem expectedMaxOccupancy_one (n : ℕ) : expectedMaxOccupancy n 1 = (n : ℝ) := by
  rw [expectedMaxOccupancy_eq_sum]
  simp

/-- Pigeonhole lower bound: for any `n` balls and `m ≥ 1` bins, `n / m ≤ expectedMaxOccupancy n m`.
-/
theorem div_le_expectedMaxOccupancy (n m : ℕ) [NeZero m] :
    (n : ℝ) / (m : ℝ) ≤ expectedMaxOccupancy n m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine (unitBallsGame n m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile n m) fun A => (div_le_iff₀ hm_pos).mpr ?_
  simpa only [unitBallsGame_weight, unitBallsGame_speed, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, one_mul, mul_comm (m : ℝ)] using
    (unitBallsGame n m).sum_weight_le_sum_speed_mul_makespan A

/-- For `n ≥ 1` balls and `m ≥ 1` bins, every assignment has maximum occupancy at least `1`. -/
theorem one_le_expectedMaxOccupancy {n m : ℕ} [NeZero m] (hn : 1 ≤ n) :
    1 ≤ expectedMaxOccupancy n m :=
  (unitBallsGame n m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile n m) fun A => by
      simpa only [unitBallsGame_weight, unitBallsGame_speed, div_one] using
        (unitBallsGame n m).weight_div_speed_le_makespan A ⟨0, hn⟩

section UpperBound

/-- Key universal inequality behind the general balls-into-bins upper bound: for every `x > 0`,
`√(1 + x) * log (1 + x) ≤ 2 * x`, and hence
`(1 / 2) * log (1 + x) ≤ log ((6 / e) * x / log (1 + x))`. -/
private theorem half_log_one_add_le_log_ratio {x : ℝ} (hx : 0 < x) :
    Real.log (1 + x) / 2 ≤ Real.log ((6 / Real.exp 1) * x / Real.log (1 + x)) := by
  have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set u : ℝ := √(1 + x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu_sq : u * u = 1 + x := Real.mul_self_sqrt (by linarith)
  have hlog_le : Real.log (1 + x) ≤ 2 * (u - 1) := by
    rw [show Real.log (1 + x) = 2 * Real.log u by real_log [u]]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h2_le_6e : (2 : ℝ) ≤ 6 / Real.exp 1 :=
    (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_lt_d9])
  real_log [u, (le_div_iff₀ hlog_pos).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hlog_le hu_pos.le,
      Real.one_le_sqrt.mpr (by linarith : 1 ≤ 1 + x)] :
      u * Real.log (1 + x) ≤ (6 / Real.exp 1) * x)]

/-- **General `(n, m)` balls-into-bins expected maximum occupancy upper bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`expectedMaxOccupancy n m ≤ 12 * (log m / log (1 + (m / n) * log m))`. -/
theorem expectedMaxOccupancy_le {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    expectedMaxOccupancy n m ≤
      12 * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by cast_linarith only [hm])
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith [show 0 < x by positivity])
  set T : ℝ := 6 * (Real.log (m : ℝ) / Real.log (1 + x))
  have hμ_le_T : μ ≤ T := by
    have hμx : μ * x = Real.log (m : ℝ) := by
      simp only [μ, x]
      field_simp [hm_pos.ne', hn_pos.ne']
    linarith [(le_div_iff₀ hlogx_pos).mpr
      (by nlinarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x)] :
        μ * Real.log (1 + x) ≤ Real.log (m : ℝ))]
  have htail_j (r : ℕ) (j : Fin m) :
      (∑ A : Fin n → Fin m,
          if ((r + 1 : ℕ) : ℝ) * T ≤ (unitBallsGame n m).load A j then
            productWeight (uniformBallsProfile n m) A else 0) ≤
        1 / (m : ℝ) ^ (2 * (r + 1)) := by
    set tr : ℝ := ((r + 1 : ℕ) : ℝ) * T
    have htr_ge_T : T ≤ tr :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos r)
    have hlog_tr_ge : Real.log (1 + x) / 2 ≤ Real.log (tr / μ) - 1 := by
      real_log [show T / (Real.exp 1 * μ) = (6 / Real.exp 1) * x / Real.log (1 + x) by
          simp only [T, μ, x]
          field_simp [hm_pos.ne', hn_pos.ne', hlogx_pos.ne', (Real.exp_pos 1).ne'],
        htr_ge_T, half_log_one_add_le_log_ratio (by positivity : 0 < x)]
    refine (unitBallsGame n m).prob_subset_load_ge_le_one_div_pow
      (isMixedStrategy_uniformBallsProfile n m) j univ (2 * (r + 1)) (z := 1) (μ := μ) (t := tr)
      zero_lt_one hμ_pos (hμ_le_T.trans htr_ge_T)
      (fun _ _ _ => by simp only [unitBallsGame_weight, unitBallsGame_speed, div_one, le_rfl])
      (by
        simp only [uniformBallsProfile_apply, unitBallsGame_weight, unitBallsGame_speed, div_one,
          mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
        field_simp [hm_pos.ne']
        rfl) hm_pos ?_
    have htr_mul : tr * (Real.log (1 + x) / 2) = ((r + 1 : ℕ) : ℝ) * (3 * Real.log (m : ℝ)) := by
      simp only [tr, T]
      field_simp [hlogx_pos.ne']
      ring
    rw [div_one]
    have := mul_le_mul_of_nonneg_left hlog_tr_ge (by positivity : 0 ≤ tr)
    cast_nlinarith
  refine (sum_mul_le_two_mul_of_coord_tail (f := (unitBallsGame n m).load)
    (fun A => by rw [productWeight_uniformBallsProfile]; positivity)
    (sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n m i).sum_eq_one)
    (by simpa using hm)
    (fun A => ((unitBallsGame n m).exists_load_eq_makespan A).imp fun _ h => h.ge)
    (by positivity : 0 < T) (by simpa only [Fintype.card_fin] using htail_j)).trans_eq
    (by simp only [T]; ring)

end UpperBound

section LowerBound

/-- Concavity lower bound on `[0, 256]`: for `0 < x ≤ 256`, `(1 / 47) * x ≤ log (1 + x)`. -/
private theorem inv_47_mul_le_log_one_add {x : ℝ} (hx : 0 < x) (hx256 : x ≤ 256) :
    (1 / 47 : ℝ) * x ≤ Real.log (1 + x) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 257))
    (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hx256)) (by positivity)
    (sub_add_cancel 1 (x / 256))
  have hlog257 : (256 / 47 : ℝ) ≤ Real.log 257 := by
    real_log [show (256 : ℝ) ≤ 257 by norm_num, Real.log_two_gt_d9]
  simp only [smul_eq_mul, show (1 - x / 256) * 1 + (x / 256) * 257 = 1 + x by ring,
    Real.log_one, mul_zero, zero_add] at hconc
  nlinarith

/-- For `x > 256`, `32 * log (1 + x) ≤ x`. -/
private theorem mul_log_one_add_le_of_gt_256 {x : ℝ} (hx : 256 < x) :
    32 * Real.log (1 + x) ≤ x := by
  have hlog257_lt : Real.log (257 : ℝ) < 5.56 := by
    real_log [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 257 / 256), Real.log_two_lt_d9]
  have hsplit : Real.log (1 + x) = Real.log 257 + Real.log ((1 + x) / 257) := by real_log
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + x) / 257)]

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
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  set μ : ℝ := (n : ℝ) / (m : ℝ)
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hμx : μ * x = Real.log (m : ℝ) := by
    simp only [μ, x]
    field_simp [hm_pos.ne', hn_pos.ne']
  have hlogx_gt1 : 1 < Real.log (1 + x) := by
    real_log [show Real.exp 1 < 1 + x by linarith [Real.exp_one_lt_d9]]
  have hlog_ge0 : 0 ≤ Real.log ((m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d))) := by
    rw [Real.log_mul hm_pos.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hlog_m1 : -(2 / (m : ℝ)) ≤ Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [inv_div] at h1
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h1 ⊢
      have h2 : (m : ℝ) / ((m : ℝ) - 1) - 1 ≤ 2 / (m : ℝ) := by
        rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hm_pos]
        linarith
      linarith
    have hterm_bin : -(2 * μ) ≤ ((n - d : ℕ) : ℝ) * Real.log (((m - 1 : ℕ) : ℝ) / (m : ℝ)) :=
      ((show -(2 * μ) = (n : ℝ) * (-(2 / (m : ℝ))) by
          simp only [μ]
          field_simp [hm_pos.ne']).le.trans (mul_le_mul_of_nonneg_left hlog_m1 hn_pos.le)).trans
        (mul_le_mul_of_nonpos_right (by exact_mod_cast Nat.sub_le n d)
          (Real.log_nonpos (by positivity)
            ((div_le_one hm_pos).mpr (by exact_mod_cast Nat.sub_le m 1))))
    have hd_mul := (le_div_iff₀ (by positivity : 0 < 8 * Real.log (1 + x))).mp hd_le_L
    have h2d_div_le : 2 * (d : ℝ) / μ ≤ 1 + x := by
      linarith [(div_le_iff₀ (by positivity : 0 < μ)).mpr (by nlinarith : 2 * (d : ℝ) ≤ x * μ)]
    have hlog_ratio : -Real.log (1 + x) ≤ Real.log (μ / (2 * (d : ℝ))) := by real_log [h2d_div_le]
    nlinarith [mul_le_mul_of_nonneg_left hlog_ratio hd_pos_r.le]
  refine (show 1 ≤ (m : ℝ) * ((μ / (2 * (d : ℝ))) ^ d *
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (n - d)) by real_log [hlog_ge0]).trans ?_
  rw [exactBinLoadProb_eq_descFactorial_mul (by omega) (by omega),
    show (μ / (2 * (d : ℝ))) ^ d = (1 / 2 : ℝ) ^ d * (μ ^ d / (d : ℝ) ^ d) by
      rw [div_pow, mul_pow, one_div_pow]
      field_simp]
  have hdesc := half_pow_le_descFactorial_div_pow hn h2d
  have hfac : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  gcongr

/-- **General `(n, m)` balls-into-bins expected maximum occupancy lower bound** ([Vocking2007],
§20.4.1, Proposition 20.11, p. 530): for all `n ≥ 1` balls thrown independently and uniformly into
`m ≥ 2` bins,
`(1 / 47) * (log m / log (1 + (m / n) * log m)) ≤ expectedMaxOccupancy n m`. -/
theorem expectedMaxOccupancy_ge {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (1 / 47 : ℝ) * (Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n : ℝ) * Real.log (m : ℝ))) ≤
      expectedMaxOccupancy n m := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by cast_linarith only [hm])
  set x : ℝ := (m : ℝ) / (n : ℝ) * Real.log (m : ℝ)
  have hx_pos : 0 < x := by positivity
  have hlogx_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  set L : ℝ := Real.log (m : ℝ) / Real.log (1 + x)
  have hnx : (n : ℝ) * x = (m : ℝ) * Real.log (m : ℝ) := by simp only [x]; field_simp [hn_pos.ne']
  by_cases hx_le : x ≤ 256
  · have hlog_ge := inv_47_mul_le_log_one_add hx_pos hx_le
    refine (le_trans ?_ (div_le_expectedMaxOccupancy n m))
    rw [show (1 / 47 : ℝ) * L = Real.log (m : ℝ) / (47 * Real.log (1 + x)) by simp only [L]; ring,
      div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith
  · push Not at hx_le
    by_cases hL_le : L ≤ 16
    · exact (by linarith : (1 / 47 : ℝ) * L ≤ 1).trans (one_le_expectedMaxOccupancy hn)
    · push Not at hL_le
      set d : ℕ := ⌊L / 8⌋₊
      have hd_le_L8 : (d : ℝ) ≤ L / 8 := Nat.floor_le (by positivity)
      have hd_ge_L16 : L / 16 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one (L / 8)]
      have hd_ge2 : 2 ≤ d := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
      have hlogx_gt1 : 1 < Real.log (1 + x) := by
        real_log [show Real.exp 1 < 1 + x by linarith [Real.exp_one_lt_d9]]
      have h2n_le_dm : 2 * n ≤ d * m := by
        have hL_mul : L * Real.log (1 + x) = Real.log (m : ℝ) := div_mul_cancel₀ _ hlogx_pos.ne'
        exact_mod_cast le_of_mul_le_mul_right (calc
          (2 * (n : ℝ)) * x = 2 * (m : ℝ) * (L * Real.log (1 + x)) := by rw [hL_mul]; linarith
          _ ≤ (d : ℝ) * (m : ℝ) * (32 * Real.log (1 + x)) := by
              nlinarith [mul_nonneg hm_pos.le hlogx_pos.le]
          _ ≤ ((d : ℝ) * (m : ℝ)) * x := mul_le_mul_of_nonneg_left
              (mul_log_one_add_le_of_gt_256 hx_le) (mul_nonneg (Nat.cast_nonneg d) hm_pos.le))
          hx_pos
      have h2d_le_n : 2 * d ≤ n := by
        have hx_lt_m : x < (m : ℝ) := by
          real_log [show x < 1 + x by linarith,
            show 16 * Real.log (1 + x) < Real.log (m : ℝ) from (lt_div_iff₀ hlogx_pos).mp hL_le]
        have hd_le_log : (d : ℝ) ≤ Real.log (m : ℝ) / 8 :=
          hd_le_L8.trans (by linarith [div_le_self hlogm_pos.le hlogx_gt1.le])
        exact_mod_cast le_of_lt (lt_of_mul_lt_mul_right
          (by nlinarith : (2 * (d : ℝ)) * x < (n : ℝ) * x) hx_pos.le)
      have htail := ballsIntoBins_tail_ge_half_of_one_le (n := n) (B := m) (d := d) hm h2n_le_dm
        h2d_le_n (one_le_expected_count_general hn hm (by omega) h2d_le_n
          (by rwa [show Real.log (m : ℝ) / (8 * Real.log (1 + x)) = L / 8 by simp only [L]; ring])
          hx_le)
      have hd_half : (d : ℝ) * (1 / 2 : ℝ) ≤ expectedMaxOccupancy n m := by
        rw [expectedMaxOccupancy_def, expectedMakespan]
        simp_rw [productWeight_uniformBallsProfile]
        exact mul_le_sum_mul_of_tail_le (Nat.cast_nonneg d) (fun _ => by positivity)
          (fun A => (unitBallsGame n m).makespan_nonneg A) (fun A ⟨j, hj⟩ =>
            (Nat.cast_le.mpr hj).trans ((load_unitBallsGame_eq_card n m A j).symm.trans_le
              ((unitBallsGame n m).load_le_makespan A j))) htail
      linarith

end LowerBound

end Cslib.GameTheory.LoadBalancingGame
