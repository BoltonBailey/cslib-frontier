/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.EditDistance.Subquadratic.Params
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Quadratic `O(N² / (log N)²)` Asymptotic Term Bounds for Four-Russians Edit Distance

Isolates the real-logarithm term bounds for `subquadraticEditDistSteps` above `Subquadratic.Params`,
compiling in parallel with the Word-RAM program execution proofs:

* `blockGridTerm_le_div_log_sq`, `remainderTerm_le_div_log_sq`, `linearTerm_le_div_log_sq`:
  per-term `O(N² / (log N)²)` bounds assembled in `SubquadraticEditDistance`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.blockGridTerm_le_div_log_sq`
* `Cslib.Algorithms.WordRAM.EditDistance.remainderTerm_le_div_log_sq`
* `Cslib.Algorithms.WordRAM.EditDistance.linearTerm_le_div_log_sq`
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open FourRussiansTiling Cslib.ForMathlib.Real

/-- Two-sided logarithmic comparison for `blockSize σ m n` when `max m n ≥ 4`. -/
private theorem blockSize_log_bounds {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    Real.log (N : ℝ) ≤ 8 * (b : ℝ) * (t : ℝ) ∧ (t : ℝ) ≤ 6 * Real.log (N : ℝ) := by
  intro N b t
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set lg := Nat.log 2 (m + n + 2)
  have hlg_le : lg + 1 ≤ 8 * b * t := by
    have := Nat.div_add_mod lg (4 * b)
    have := Nat.mod_lt lg (show 0 < 4 * b by unfold b alphabetBits; omega)
    have hmul : 4 * b * (lg / (4 * b)) ≤ 4 * b * t := Nat.mul_le_mul_left _ (le_max_right 1 _)
    have ht_pos : 1 ≤ t := blockSize_pos σ m n
    nlinarith
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ (lg + 1) := by
    have hpow_gt : m + n + 2 < 2 ^ (lg + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two (m + n + 2)
    exact_mod_cast (show N ≤ 2 ^ (lg + 1) by omega)
  refine ⟨by cast_nlinarith [Real.log_le_of_le_two_pow hN_pos hN_le_pow, hlg_le], ?_⟩
  have hpow_le : 2 ^ t ≤ 4 * N :=
    ((Nat.pow_le_pow_right (by decide) (blockSize_le_log σ m n)).trans
      (Nat.pow_log_le_self 2 (by omega))).trans (by omega)
  have h1 : (t : ℝ) * Real.log 2 ≤ Real.log (4 * (N : ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow_le)
  rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
  nlinarith [Real.log_le_log (by positivity) (by exact_mod_cast hN4 : (4 : ℝ) ≤ N),
    half_le_log_two]

private theorem le_div_log_sq_of_ge_four {N : ℕ} (hN4 : 4 ≤ N) :
    (N : ℝ) ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  rw [le_div_iff₀ (sq_pos_of_pos (Real.log_pos hN1))]
  have hlog := log_pow_le_pow_mul 2 hN1.le
  norm_num at hlog
  nlinarith

/-- `O(N² / (log N)²)` bound on the `P × Q` block-lookup term of `subquadraticEditDistSteps`. -/
theorem blockGridTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    let b := alphabetBits σ
    let t := blockSize σ m n
    (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N b t
  have hlog_le := (blockSize_log_bounds (σ := σ) hN4).1
  have hN_div := le_div_log_sq_of_ge_four hN4
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have ht_pos : 1 ≤ t := blockSize_pos σ m n
  have hm_div : ((m / t : ℕ) : ℝ) ≤ (N : ℝ) / t :=
    Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left m n) (by positivity))
  have hQ_le : (colBlocks t n : ℝ) ≤ (N : ℝ) / t + 1 := by
    have hnat : colBlocks t n ≤ n / t + 1 := by
      have h2 := Nat.div_le_div_right (c := t) (show n + t - 1 ≤ n + t by omega)
      rwa [Nat.add_div_right n ht_pos] at h2
    have hndiv : ((n / t : ℕ) : ℝ) ≤ (N : ℝ) / t :=
      Nat.cast_div_le.trans
        (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right m n) (by positivity))
    cast_linarith [hnat]
  have hstep1 : (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      19 * ((N : ℝ) / t) ^ 2 + 19 * ((N : ℝ) / t) := by
    nlinarith [show (19 : ℝ) * ((m / t : ℕ) : ℝ) * (colBlocks t n : ℝ) ≤
      19 * ((N : ℝ) / t) * ((N : ℝ) / t + 1) by gcongr]
  have hN_t : (N : ℝ) / t ≤ 8 * (b : ℝ) * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast ht_pos) hlog_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsq : ((N : ℝ) / t) ^ 2 ≤ 64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hN_t 2).trans_eq (by ring)
  have hNt : (N : ℝ) / t ≤ N := div_le_self (Nat.cast_nonneg N) (by exact_mod_cast ht_pos)
  linarith [show (1216 * (b : ℝ) ^ 2 + 76) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 =
    19 * (64 * (b : ℝ) ^ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) +
      19 * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]

/-- `O(N² / (log N)²)` bound on the `< t` remainder-row term of `subquadraticEditDistSteps`. -/
theorem remainderTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    (21 : ℝ) * (blockSize σ m n : ℝ) * (n : ℝ) ≤
      3402 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N
  have ht_upper : (blockSize σ m n : ℝ) ≤ 6 * Real.log (N : ℝ) := (blockSize_log_bounds hN4).2
  have hnN : n ≤ N := le_max_right m n
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hlog_cube := log_pow_le_pow_mul 3 hN1.le
  norm_num at hlog_cube
  have h1 : (21 : ℝ) * (blockSize σ m n : ℝ) * n ≤ 126 * N * Real.log N := by
    cast_nlinarith [hnN, ht_upper, hlog_pos]
  refine h1.trans ((le_div_iff₀ (sq_pos_of_pos hlog_pos)).mpr ?_)
  nlinarith [show Real.log (N : ℝ) ^ 3 = Real.log (N : ℝ) * Real.log (N : ℝ) ^ 2 by ring]

/-- `O(N² / (log N)²)` bound on the linear and constant terms of `subquadraticEditDistSteps`. -/
theorem linearTerm_le_div_log_sq {σ m n : ℕ} (hN4 : 4 ≤ max m n) :
    let N := max m n
    (220 : ℝ) * ((m : ℝ) + (n : ℝ)) + 920 * (σ : ℝ) ^ 2 + 460 ≤
      (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
  intro N
  change 4 ≤ N at hN4
  have hmN : m ≤ N := le_max_left m n
  have hnN : n ≤ N := le_max_right m n
  have hlin : (220 : ℝ) * ((m : ℝ) + n) + 920 * (σ : ℝ) ^ 2 + 460 ≤
      (920 * (σ : ℝ) ^ 2 + 555) * N := by
    cast_nlinarith [hmN, hnN, hN4]
  have hmul := mul_le_mul_of_nonneg_left (le_div_log_sq_of_ge_four hN4)
    (by positivity : (0 : ℝ) ≤ 920 * (σ : ℝ) ^ 2 + 555)
  have hnn : 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 := by positivity
  linarith [show (3680 * (σ : ℝ) ^ 2 + 2222) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2 -
      (920 * (σ : ℝ) ^ 2 + 555) * (4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) =
      2 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 2) by ring]

end Cslib.Algorithms.WordRAM.EditDistance
