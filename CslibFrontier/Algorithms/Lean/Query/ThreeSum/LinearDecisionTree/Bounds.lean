/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Block-Size Parameters and Asymptotic Real-Analysis Bounds

This module collects the block-size parameters (`logParam`, `gpBlockSize`) and discrete-to-real
asymptotic inequalities translating the exact `ℕ` query counts of Grønlund–Pettie 3SUM,
Convolution-3SUM, and `k`-SUM decision trees into explicit `O(n^{3/2} √(log₂ (n + 2)))` and
`O_k(n^{k/2} √(log₂ (n + 2)))` real bounds.

## Main definitions

* `Cslib.Query.ThreeSum.logParam`: discrete log parameter `⌊log₂ (n + 2)⌋ + 1`.
* `Cslib.Query.ThreeSum.gpBlockSize`: block size `min n (max 1 ⌊√(n * logParam n)⌋)`.
* `Cslib.Query.ThreeSum.gpGridSize`, `Cslib.Query.ThreeSum.gpDiffCount`: grid dimension
  `⌈N / s⌉ = (N + s - 1) / s` and difference-form count `g * (s * (s - 1))`.
* `Cslib.Query.ThreeSum.gpLogScaleReal`: continuous-log real scale `n √n √(log₂ (n + 2))`.

## Main results

* `Cslib.Query.ThreeSum.threeSum_real_bound_core`: reduces the `ℕ` query count of 3-set 4-linear
  3SUM to `24 * n ^ (3 / 2) * √(log₂ (n + 2))`.
* `Cslib.Query.ThreeSum.conv3Sum_real_bound_core`: reduces the `ℕ` query count of 4-linear
  Convolution-3SUM to `20 * n ^ (3 / 2) * √(log₂ (n + 2))`.
* `Cslib.Query.ThreeSum.distinctThreeSum_prefix_real_le`,
  `Cslib.Query.ThreeSum.distinctThreeSum_case3_term1_real_le`,
  `Cslib.Query.ThreeSum.distinctThreeSum_case3_term2_real_le`: termwise real bounds for
  distinct-position 4-linear 3SUM.

## Implementation notes

Small regimes `2 ≤ n < 16` are handled symbolically via `SmallGpBounds` and `SmallGpConcrete` to
avoid kernel reduction of `Nat.log` and `Nat.sqrt`.
-/

public section

namespace Cslib.Query.ThreeSum

section Parameters

/-- Discrete log parameter `⌊log₂ (n + 2)⌋ + 1`. -/
@[expose] def logParam (n : ℕ) : ℕ :=
  Nat.log 2 (n + 2) + 1

/-- Block size `min n (max 1 ⌊√(n * logParam n)⌋)` for 4-linear 3SUM and Convolution-3SUM. -/
@[expose] def gpBlockSize (n : ℕ) : ℕ :=
  min n (max 1 (Nat.sqrt (n * logParam n)))

/-- Number of blocks `⌈N / s⌉ = (N + s - 1) / s` covering `N` items with block size `s`. -/
@[expose] def gpGridSize (N s : ℕ) : ℕ :=
  (N + s - 1) / s

/-- Total intra-block difference count `⌈N / s⌉ * (s * (s - 1))`. -/
@[expose] def gpDiffCount (N s : ℕ) : ℕ :=
  gpGridSize N s * (s * (s - 1))

/-- Discrete-log real scale `n √n √(logParam n)`. -/
private noncomputable def gpScaleReal (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)

/-- Continuous-log real scale `n √n √(log₂ (n + 2))`. -/
@[expose] noncomputable def gpLogScaleReal (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ))

/-- At `n = 1`, `gpBlockSize 1 = 1`. -/
lemma gpBlockSize_one : gpBlockSize 1 = 1 :=
  min_eq_left (le_max_left 1 _)

end Parameters

section BasicRealNatBounds

/-- For `n ≥ 2`, `3 ≤ logParam n`. -/
lemma three_le_logParam {n : ℕ} (hn : 2 ≤ n) : 3 ≤ logParam n :=
  Nat.succ_le_succ (by nat_log)

/-- For `n ≥ 16`, `5 ≤ logParam n`. -/
private lemma five_le_logParam {n : ℕ} (hn : 16 ≤ n) : 5 ≤ logParam n :=
  Nat.succ_le_succ (by nat_log)

/-- For `n ≥ 16`, `3 * logParam n ≤ n`. -/
private lemma three_mul_logParam_le {n : ℕ} (hn : 16 ≤ n) : 3 * logParam n ≤ n := by
  have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hge : 4 ≤ Nat.log 2 (n + 2) := by nat_log
  have hind : ∀ m ≥ 5, 3 * (m + 1) + 2 < 2 ^ m := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih =>
      rw [pow_succ]
      omega
  unfold logParam
  rcases hge.eq_or_lt with h4 | h5
  · omega
  · have := hind (Nat.log 2 (n + 2)) h5
    omega

/-- For `n ≥ 2`, `2 * logParam n ≤ 3 * n`. -/
lemma two_mul_logParam_le {n : ℕ} (hn : 2 ≤ n) : 2 * logParam n ≤ 3 * n := by
  by_cases h16 : 16 ≤ n
  · have := three_mul_logParam_le h16
    omega
  · unfold logParam
    by_cases h6 : 6 ≤ n
    · have : Nat.log 2 (n + 2) < 5 := by nat_log
      omega
    · have : Nat.log 2 (n + 2) < 3 := by nat_log
      omega

/-- Nonnegativity of `gpScaleReal`. -/
private lemma gpScaleReal_nonneg (n : ℕ) : 0 ≤ gpScaleReal n := by
  unfold gpScaleReal
  positivity

/-- Nonnegativity of `gpLogScaleReal`. -/
private lemma gpLogScaleReal_nonneg (n : ℕ) : 0 ≤ gpLogScaleReal n := by
  unfold gpLogScaleReal
  positivity

/-- Grid-size upper bound `⌈N / s⌉ ≤ ⌊N / s⌋ + 1` for `s > 0`. -/
lemma gpGridSize_le_div_add_one {N s : ℕ} (hs : 0 < s) : gpGridSize N s ≤ N / s + 1 := by
  rw [gpGridSize, Nat.add_sub_one_div_eq_ite hs]
  split_ifs <;> omega

/-- Difference-count upper bound `gpDiffCount N s ≤ 2 * N * s` whenever `0 < s ≤ N`. -/
lemma gpDiffCount_le_two_mul {N s : ℕ} (hs : 0 < s) (hsN : s ≤ N) :
    gpDiffCount N s ≤ 2 * N * s := by
  have hgs : gpGridSize N s * s ≤ N + s :=
    (Nat.ceilDiv_eq_add_pred_div N s ▸ Nat.ceilDiv_mul_lt hs).le
  have : s - 1 ≤ s := Nat.sub_le s 1
  unfold gpDiffCount
  nlinarith

/-- Lower bound on `Real.logb 2 (n + 2)` from a power-of-two inequality `2 ^ k ≤ n + 2`. -/
private lemma nat_le_real_logb_of_pow {n k : ℕ} (hpow : 2 ^ k ≤ n + 2) :
    (k : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
  have : k ≤ Nat.log 2 (n + 2) := by nat_log
  cast_linarith [Real.natLog_le_logb (n + 2) 2]

/-- Real square-root upper bound `√(n * L) < s + 1` from `n * L < (s + 1) ^ 2`. -/
lemma sqrt_mul_lt_succ_of_lt {s n L : ℕ} (h : n * L < (s + 1) * (s + 1)) :
    Real.sqrt ((n : ℝ) * (L : ℝ)) < (s : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity)]
  cast_nlinarith

/-- Real square-root lower bound `s ≤ √(n * L)` from `s ^ 2 ≤ n * L`. -/
lemma nat_le_sqrt_mul_of_sq_le {s n L : ℕ} (hsq : s * s ≤ n * L) :
    (s : ℝ) ≤ Real.sqrt ((n : ℝ) * (L : ℝ)) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  cast_nlinarith

/-- Upper bound on `⌊N / s⌋` from a real lower bound `α * M ≤ s` with `α * β = 1`. -/
lemma div_le_mul_div_of_lower {N s : ℕ} {α β M : ℝ} (hα : 0 < α)
    (hM : 0 < M) (hinv : α * β = 1) (hlow : α * M ≤ (s : ℝ)) :
    ((N / s : ℕ) : ℝ) ≤ β * ((N : ℝ) / M) := by
  have hdiv : ((N / s : ℕ) : ℝ) ≤ (N : ℝ) / (s : ℝ) :=
    (le_div_iff₀ (by nlinarith)).mpr (by exact_mod_cast Nat.div_mul_le_self N s)
  have h1 : (N : ℝ) / (s : ℝ) ≤ (N : ℝ) / (α * M) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hlow
  rw [eq_one_div_of_mul_eq_one_right hinv]
  have : (N : ℝ) / (α * M) = 1 / α * ((N : ℝ) / M) := by ring
  linarith

/-- Algebraic simplification `a * (c / √(a * b)) * b = c * √a * √b` for `a, b > 0`. -/
lemma mul_div_sqrt_mul_eq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * (c / Real.sqrt (a * b)) * b = c * Real.sqrt a * Real.sqrt b := by
  rw [Real.sqrt_mul ha.le]
  field_simp
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  ring

/-- `n ^ ((2 * r + 1) / 2) = n ^ r * √n` for all `r, n : ℕ`. -/
lemma real_rpow_odd_half (r n : ℕ) :
    (n : ℝ) ^ ((2 * r + 1 : ℝ) / 2) = (n : ℝ) ^ r * Real.sqrt (n : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by positivity : (2 * (r : ℝ) + 1) / 2 ≠ 0)]
  · rw [show ((2 * r + 1 : ℝ) / 2) = (r : ℝ) + 1 / 2 by ring,
      Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_natCast]

/-- `n ^ (3 / 2) = n * √n` for every `n : ℕ`. -/
lemma real_rpow_three_halves (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
  simpa only [Nat.cast_one, pow_one, show (2 * (1 : ℝ) + 1) / 2 = (3 / 2 : ℝ) by norm_num]
    using real_rpow_odd_half 1 n

/-- `Nat.clog 2 n ≤ logParam n`. -/
private lemma clog_le_logParam (n : ℕ) : Nat.clog 2 n ≤ logParam n := by
  unfold logParam
  nat_log

/-- For `n ≥ 2`, `Nat.log 2 (n * logParam n) < 2 * logParam n`. -/
lemma nat_log_mul_logParam_lt {n : ℕ} (hn : 2 ≤ n) :
    Nat.log 2 (n * logParam n) < 2 * logParam n := by
  have h1 : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hL : logParam n ≤ n + 2 := Nat.log_lt_self 2 (by omega)
  have : n ≤ n + 2 := by omega
  have := three_le_logParam hn
  have : 0 < n * logParam n := Nat.mul_pos (by omega) (by omega)
  nat_log

/-- For `n ≥ 16`, `√(logParam n) ≤ (3 / 5) * √n`. -/
private lemma sqrt_logParam_le_three_fifths {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (3 / 5 : ℝ) * Real.sqrt (n : ℝ) := by
  have := three_mul_logParam_le h16
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by cast_linarith)

/-- For `n ≥ 16`, `√(logParam n) ≤ (9 / 8) * √(log₂ (n + 2))`. -/
private lemma sqrt_logParam_le_nine_eighths_logb {n : ℕ} (h16 : 16 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (9 / 8 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog4 := nat_le_real_logb_of_pow (n := n) (k := 4) (by omega)
  unfold logParam
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 8), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by cast_linarith [Real.natLog_le_logb (n + 2) 2])

/-- For `n ≥ 2`, `√(logParam n) ≤ (5 / 4) * √(log₂ (n + 2))`. -/
lemma sqrt_logParam_le_five_fourths_logb {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (logParam n : ℝ) ≤ (5 / 4 : ℝ) * Real.sqrt (Real.logb 2 ((n + 2 : ℕ) : ℝ)) := by
  have hlog2 := nat_le_real_logb_of_pow (n := n) (k := 2) (by omega)
  unfold logParam
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by cast_linarith [Real.natLog_le_logb (n + 2) 2])

private lemma mul_logParam_le_three_fifths_X {n : ℕ} (h16 : 16 ≤ n) :
    (n : ℝ) * (logParam n : ℝ) ≤ (3 / 5 : ℝ) * gpScaleReal n := by
  have := sqrt_logParam_le_three_fifths h16
  rw [gpScaleReal, show (3 / 5 : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (logParam n : ℝ)) =
      (n : ℝ) * ((3 / 5 : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (logParam n : ℝ) by ring]
  conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (logParam n)), ← mul_assoc]
  gcongr

private lemma real_le_of_sq_nat_le {n q c : ℕ} (hn : 2 ≤ n) (hsq : q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n := by
  have hlog2 := nat_le_real_logb_of_pow (n := n) (k := 2) (by omega)
  have h2 : ((c : ℝ) * gpLogScaleReal n) ^ 2 =
      (c : ℝ) ^ 2 * (n : ℝ) ^ 3 * Real.logb 2 ((n + 2 : ℕ) : ℝ) := by
    unfold gpLogScaleReal
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by cast_linarith)]
    ring
  cast_nlinarith [sq_nonneg ((q : ℝ) - (c : ℝ) * gpLogScaleReal n),
    mul_nonneg (Nat.cast_nonneg c) (gpLogScaleReal_nonneg n),
    show (0 : ℝ) ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 3 by positivity]

/-- `1 ≤ √(log₂ (n + 2))` for every `n : ℕ`. -/
lemma one_le_sqrt_logb_add_two (n : ℕ) :
    (1 : ℝ) ≤ Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  have h1 := nat_le_real_logb_of_pow (n := n) (k := 1) (by omega)
  push_cast at h1
  exact Real.sqrt_one ▸ Real.sqrt_le_sqrt h1

/-- Constant bound at `n = 1` lifted to the `c * 1 ^ (3 / 2) * √(log₂ (1 + 2))` form. -/
lemma real_le_of_le_const_sqrt {q c : ℕ} (hq : q ≤ c) :
    (q : ℝ) ≤ (c : ℝ) * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hsqrt := one_le_sqrt_logb_add_two 1
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at hsqrt ⊢
  cast_nlinarith

/-- Simplify the `n = 1` block-query expression when `s = g = 1`. -/
lemma nat_le_of_gp_one {q a k c : ℕ} (hk : k ≤ c)
    (hq : q ≤ a * Nat.clog 2 (gpDiffCount 1 (gpBlockSize 1) + 1) +
      2 * (gpDiffCount 1 (gpBlockSize 1) - 1) + k) :
    q ≤ c := by
  simp only [gpDiffCount, gpGridSize, gpBlockSize_one, Nat.add_sub_cancel, Nat.div_one,
    Nat.sub_self, mul_zero, zero_add, show Nat.clog 2 1 = 0 by decide] at hq
  omega

end BasicRealNatBounds

section GpBlockBounds

/-- Bundled discrete block-parameter bounds for `n ≥ 16`. -/
private structure GpLargeBlockBounds (n : ℕ) : Prop where
  eight_le_s : 8 ≤ gpBlockSize n
  s_lt_n : gpBlockSize n < n
  sq_le : gpBlockSize n * gpBlockSize n ≤ n * logParam n
  lt_succ_sq : n * logParam n < (gpBlockSize n + 1) * (gpBlockSize n + 1)
  g_le : gpGridSize n (gpBlockSize n) ≤ n / gpBlockSize n + 1
  diff_le : gpDiffCount n (gpBlockSize n) ≤ 2 * n * gpBlockSize n
  clog_diff_le : Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) ≤ 2 * logParam n + 1
  log_sq_lt : Nat.log 2 (gpBlockSize n * gpBlockSize n) < 2 * logParam n
  log_s_lt : Nat.log 2 (gpBlockSize n) < logParam n

/-- Bundled large-`n` (`n ≥ 16`) real bounds for `gpDiffCount` and staircase terms. -/
private structure GpLargeTerms (n : ℕ) : Prop where
  /-- Intra-block difference count bound `≤ 2 * gpScaleReal n`. -/
  diff_real_le : ((gpDiffCount n (gpBlockSize n) - 1 : ℕ) : ℝ) ≤ 2 * gpScaleReal n
  /-- Ceiling-log bound on difference count. -/
  clog_diff_le : Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) ≤ 2 * logParam n + 1
  /-- Non-strict 3SUM staircase term bound (`+ 2` overhead). -/
  stair_two_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2)) : ℕ) : ℝ) ≤ (63 / 10 : ℝ) * gpScaleReal n
  /-- Strict-mode 3SUM staircase term bound (`+ 3` overhead). -/
  stair_three_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 3)) : ℕ) : ℝ) ≤ 7 * gpScaleReal n
  /-- Convolution-3SUM anti-diagonal search term bound. -/
  conv_le :
    ((n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
      (Nat.log 2 (gpBlockSize n) + 1)) : ℕ) : ℝ) ≤ (4 : ℝ) * gpScaleReal n

/-- Symbolic piecewise bounds on `logParam n`, `gpBlockSize n`, `gpGridSize`, and `Nat.clog 2 n`
for `2 ≤ n < 16`. -/
private structure SmallGpBounds (n : ℕ) : Prop where
  /-- Upper bound on `logParam n`. -/
  logParam_le : logParam n ≤ if n < 6 then 3 else if n < 14 then 4 else 5
  /-- Upper bound on `gpGridSize n (gpBlockSize n)`. -/
  gridSize_le : gpGridSize n (gpBlockSize n) ≤ if n < 4 then 1 else 2
  /-- Upper bound on `gpBlockSize n`. -/
  blockSize_le :
    gpBlockSize n ≤
      if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else if n < 14 then 7 else 8
  /-- Upper bound on `Nat.clog 2 n`. -/
  clog_le : Nat.clog 2 n ≤ if n < 3 then 1 else if n < 5 then 2 else if n < 9 then 3 else 4

/-- Concrete squared-integer query bounds for `2 ≤ n < 16` across 3-set 3SUM, distinct-position
3SUM (Case 3), and Convolution-3SUM. -/
private structure SmallGpConcrete (n : ℕ) : Prop where
  /-- Squared bound for 3-set 3SUM (`c = 24`). -/
  threeSet_sq_le :
    (2 * n * Nat.clog 2 n +
      4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2))) ^ 2 ≤ 2 * 24 ^ 2 * n ^ 3
  /-- Squared bound for distinct-position 3SUM Case 3 (`c = 13`). -/
  distinct_sq_le :
    (2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 3))) ^ 2 ≤ 2 * 13 ^ 2 * n ^ 3
  /-- Squared bound for Convolution-3SUM (`c = 20`). -/
  conv_sq_le :
    (4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n) + 1))) ^ 2 ≤ 2 * 20 ^ 2 * n ^ 3

private lemma gp_large_block_nat {n : ℕ} (h16 : 16 ≤ n) : GpLargeBlockBounds n := by
  set L := logParam n
  set s := gpBlockSize n
  have hL5 := five_le_logParam h16
  have h3L := three_mul_logParam_le h16
  have hs_lt : Nat.sqrt (n * L) < n := Nat.sqrt_lt'.mpr (by nlinarith)
  have hs_ge8 : 8 ≤ Nat.sqrt (n * L) := Nat.le_sqrt.mpr (by nlinarith)
  have hs_eq : s = Nat.sqrt (n * L) := by
    rw [show s = min n (max 1 (Nat.sqrt (n * L))) from rfl, max_eq_right (by omega),
      min_eq_right hs_lt.le]
  have hsq_le : s * s ≤ n * L := hs_eq ▸ Nat.sqrt_le (n * L)
  have hlt_succ : n * L < (s + 1) * (s + 1) := hs_eq ▸ Nat.lt_succ_sqrt (n * L)
  have hm_le := gpDiffCount_le_two_mul (N := n) (s := s) (by omega) (by omega)
  have hpowL : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hclog : Nat.clog 2 (gpDiffCount n s + 1) ≤ 2 * L + 1 := by
    have : gpDiffCount n s + 1 ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
    nat_log
  exact ⟨by omega, by omega, hsq_le, hlt_succ, gpGridSize_le_div_add_one (by omega), hm_le, hclog,
    (Nat.log_mono_right hsq_le).trans_lt (nat_log_mul_logParam_lt (by omega)),
    show Nat.log 2 s < L by nat_log⟩

/-- Large-`n` (`n ≥ 16`) real bounds on `gpDiffCount` and staircase search terms. -/
private theorem gp_large_terms {n : ℕ} (h16 : 16 ≤ n) : GpLargeTerms n := by
  set L := logParam n
  set s := gpBlockSize n
  set g := gpGridSize n s
  set X := gpScaleReal n
  have hL5 := five_le_logParam h16
  have hb := gp_large_block_nat h16
  have hX_eq : (n : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) = X := by
    unfold X gpScaleReal
    rw [Real.sqrt_mul (by positivity)]
    ring
  have hs_lower : (8 / 9 : ℝ) * Real.sqrt ((n : ℝ) * (L : ℝ)) ≤ (s : ℝ) := by
    cast_linarith [hb.eight_le_s, sqrt_mul_lt_succ_of_lt hb.lt_succ_sq]
  have hdiv_sqrt : ((n / s : ℕ) : ℝ) ≤
      (9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) :=
    div_le_mul_div_of_lower (N := n) (by norm_num) (by positivity) (by norm_num) hs_lower
  have hmul_div : (n : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ))) * (L : ℝ) = X :=
    mul_div_sqrt_mul_eq (by positivity) (by positivity)
  have hnL_le := mul_logParam_le_three_fifths_X h16
  have hm_real : ((gpDiffCount n s - 1 : ℕ) : ℝ) ≤ 2 * X := by
    have : gpDiffCount n s - 1 ≤ 2 * n * s := (Nat.sub_le _ 1).trans hb.diff_le
    have := nat_le_sqrt_mul_of_sq_le hb.sq_le
    cast_nlinarith [hX_eq]
  have hg_le : g ≤ n / s + 1 := hb.g_le
  have hfin (B M : ℕ) (c K : ℝ) (hBM : B ≤ M) (hMc : (M : ℝ) ≤ c * (L : ℝ))
      (hcK : (57 / 20 : ℝ) * c ≤ K) : ((n * ((2 * g - 1) * B) : ℕ) : ℝ) ≤ K * X := by
    have h2g : 2 * g - 1 ≤ 2 * (n / s) + 1 := by omega
    have hnat : n * ((2 * g - 1) * B) ≤ n * ((2 * (n / s) + 1) * B) := by gcongr
    have hB : (B : ℝ) ≤ c * (L : ℝ) := by cast_linarith
    have hstep : (n : ℝ) * (2 * ((n / s : ℕ) : ℝ) + 1) * (B : ℝ) ≤
        (n : ℝ) * (2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1) *
          (c * (L : ℝ)) := by gcongr
    have hring : (n : ℝ) * (2 * ((9 / 8 : ℝ) * ((n : ℝ) / Real.sqrt ((n : ℝ) * (L : ℝ)))) + 1) *
        (c * (L : ℝ)) = (9 / 4 : ℝ) * c * X + c * ((n : ℝ) * (L : ℝ)) := by
      rw [← hmul_div]
      ring
    have hc_nn : 0 ≤ c := by cast_nlinarith
    cast_nlinarith [gpScaleReal_nonneg n]
  have := hb.log_sq_lt
  have := hb.log_s_lt
  exact
    { diff_real_le := hm_real
      clog_diff_le := hb.clog_diff_le
      stair_two_le :=
        hfin _ (2 * L + 1) (11 / 5) (63 / 10) (by omega) (by cast_linarith) (by norm_num)
      stair_three_le := hfin _ (2 * L + 2) (12 / 5) 7 (by omega) (by cast_linarith) (by norm_num)
      conv_le := hfin _ L 1 4 (by omega) (by linarith) (by norm_num) }

/-- Symbolic bounds on `logParam n`, `gpBlockSize n`, and `gpGridSize` for `2 ≤ n < 16`,
avoiding kernel reduction of `Nat.log` and `Nat.sqrt`. -/
private theorem small_gp_bounds {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) : SmallGpBounds n := by
  set s := gpBlockSize n
  have hL_eq : logParam n = if n < 6 then 3 else if n < 14 then 4 else 5 := by
    unfold logParam
    split_ifs <;> exact le_antisymm (Nat.succ_le_of_lt (by nat_log)) (Nat.succ_le_succ (by nat_log))
  have hs_lo : (if n < 4 then n else if n < 6 then 3 else if n < 9 then 4 else
      if n < 13 then 6 else if n < 14 then 7 else 8) ≤ s := by
    refine le_min (by split_ifs <;> omega) ((Nat.le_sqrt.mpr ?_).trans (le_max_right 1 _))
    rw [hL_eq]
    split_ifs <;> nlinarith
  have hs_hi : s ≤ if n < 4 then n else if n < 6 then 3 else if n < 9 then 5 else
      if n < 14 then 7 else 8 := by
    split_ifs
    · exact min_le_left _ _
    all_goals
      refine (min_le_right _ _).trans (max_le (by omega) (Nat.lt_succ_iff.mp ?_))
      rw [Nat.sqrt_lt', hL_eq]
      split_ifs <;> nlinarith
  have hg_le : gpGridSize n s ≤ if n < 4 then 1 else 2 := by
    have : s ≤ n := min_le_left _ _
    split_ifs at hs_lo ⊢ <;> exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))
  exact ⟨hL_eq.le, hg_le, hs_hi, by split_ifs <;> nat_log⟩

private lemma small_gp_concrete_of_bounds {m gB sB cN cM lSS lS : ℕ}
    (hgB : gpGridSize m (gpBlockSize m) ≤ gB)
    (hsB : gpBlockSize m ≤ sB) (hcN : Nat.clog 2 m ≤ cN)
    (hcM : gB * (sB * (sB - 1)) + 1 ≤ 2 ^ cM)
    (hlSS : sB * sB < 2 ^ (lSS + 1)) (hlS : sB < 2 ^ (lS + 1))
    (hb1 : (2 * m * cN + 4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lSS + 2))) ^ 2 ≤ 2 * 24 ^ 2 * m ^ 3)
    (hb2 : (2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lSS + 3))) ^ 2 ≤ 2 * 13 ^ 2 * m ^ 3)
    (hb3 : (4 * m * cM + 2 * (gB * (sB * (sB - 1))) +
      m * ((2 * gB - 1) * (lS + 1))) ^ 2 ≤ 2 * 20 ^ 2 * m ^ 3) :
    SmallGpConcrete m := by
  set s := gpBlockSize m
  have hm : gpDiffCount m s ≤ gB * (sB * (sB - 1)) :=
    Nat.mul_le_mul hgB (Nat.mul_le_mul hsB (by omega))
  have hm' : gpDiffCount m s - 1 ≤ gB * (sB * (sB - 1)) := (Nat.sub_le _ 1).trans hm
  have hcM' : Nat.clog 2 (gpDiffCount m s + 1) ≤ cM := by nat_log
  have hs2 : s * s ≤ sB * sB := Nat.mul_le_mul hsB hsB
  have hlSS' : Nat.log 2 (s * s) ≤ lSS := by nat_log
  have hlS' : Nat.log 2 s ≤ lS := by nat_log
  exact
    { threeSet_sq_le := le_trans (by gcongr) hb1
      distinct_sq_le := le_trans (by gcongr) hb2
      conv_sq_le := le_trans (by gcongr) hb3 }

/-- Concrete small-`n` (`2 ≤ n < 16`) squared bounds for 3SUM and Convolution-3SUM. -/
private theorem small_gp_concrete {n : ℕ} (hn : 2 ≤ n) (h16 : n < 16) : SmallGpConcrete n := by
  have hb := small_gp_bounds hn h16
  refine small_gp_concrete_of_bounds hb.gridSize_le hb.blockSize_le hb.clog_le
    (cM := if n < 3 then 2 else if n < 4 then 3 else if n < 6 then 4 else if n < 9 then 6 else 7)
    (lSS := if n < 3 then 2 else if n < 6 then 3 else if n < 9 then 4 else if n < 14 then 5 else 6)
    (lS := if n < 6 then 1 else if n < 14 then 2 else 3)
    ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · interval_cases n <;> decide

private lemma gp_X_to_logb {n : ℕ} {q cX cLog : ℝ} (h16 : 16 ≤ n)
    (hqX : q ≤ cX * gpScaleReal n) (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    q ≤ cLog * gpLogScaleReal n := by
  have := sqrt_logParam_le_nine_eighths_logb h16
  have : gpScaleReal n ≤ (9 / 8 : ℝ) * gpLogScaleReal n := by
    rw [gpScaleReal, gpLogScaleReal, mul_left_comm (9 / 8 : ℝ) ((n : ℝ) * Real.sqrt (n : ℝ))]
    gcongr
  nlinarith [gpLogScaleReal_nonneg n]

private lemma gp_large_linear_comb {n q a b : ℕ} {cStair cX cLog : ℝ} (h16 : 16 ≤ n)
    (hq : q ≤ a * n * logParam n + 4 * n + 2 * (gpDiffCount n (gpBlockSize n) - 1) + b)
    (hb : (b : ℝ) ≤ cStair * gpScaleReal n)
    (hc1 : ((3 / 5 : ℝ) * ((a : ℝ) + 4 / 5) + 4 + cStair) ≤ cX)
    (hcX : 0 ≤ cX) (hcoef : (9 / 8 : ℝ) * cX ≤ cLog) :
    (q : ℝ) ≤ cLog * gpLogScaleReal n := by
  have := five_le_logParam h16
  have := (gp_large_terms h16).diff_real_le
  have := mul_logParam_le_three_fifths_X h16
  have := gpScaleReal_nonneg n
  exact gp_X_to_logb h16 (cX := cX) (by cast_nlinarith) hcX hcoef

private lemma gp_threeHalf_bound_of_cases {n q c : ℕ} (hn : 2 ≤ n)
    (hlarge : 16 ≤ n → (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n)
    (hsmall : n < 16 → q ^ 2 ≤ 2 * c ^ 2 * n ^ 3) :
    (q : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  rw [show ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) by norm_cast, real_rpow_three_halves]
  have hres : (q : ℝ) ≤ (c : ℝ) * gpLogScaleReal n :=
    if h16 : 16 ≤ n then hlarge h16 else real_le_of_sq_nat_le (c := c) hn (hsmall (by omega))
  simpa only [gpLogScaleReal, mul_assoc] using hres

/-- Reduce the `ℕ` query bound for 3-set 4-linear 3SUM (`n ≥ 2`) to `24 n^{3/2} √(log₂ (n + 2))`. -/
theorem threeSum_real_bound_core {n : ℕ} (hn : 2 ≤ n) (q : ℕ)
    (hq : q ≤ 2 * n * Nat.clog 2 n +
      4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) *
        (Nat.log 2 (gpBlockSize n * gpBlockSize n) + 2))) :
    (q : ℝ) ≤ 24 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 24) hn
    (fun h16 => by
      have ht := gp_large_terms h16
      have := Nat.mul_le_mul_left (2 * n) (clog_le_logParam n)
      have := Nat.mul_le_mul_left (4 * n) ht.clog_diff_le
      exact gp_large_linear_comb (a := 10) (cStair := 63 / 10) (cX := 18) h16 (by linarith)
        ht.stair_two_le (by norm_num) (by norm_num) (by norm_num))
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).threeSet_sq_le)

/-- Reduce the `ℕ` query bound for 4-linear Convolution-3SUM (`n ≥ 2`) to
`20 n^{3/2} √(log₂ (n + 2))`. -/
theorem conv3Sum_real_bound_core {n : ℕ} (hn : 2 ≤ n) (q : ℕ)
    (hq : q ≤ 4 * n * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
      2 * (gpDiffCount n (gpBlockSize n) - 1) +
      n * ((2 * gpGridSize n (gpBlockSize n) - 1) * (Nat.log 2 (gpBlockSize n) + 1))) :
    (q : ℝ) ≤ 20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  simpa only [Nat.cast_ofNat] using gp_threeHalf_bound_of_cases (c := 20) hn
    (fun h16 => by
      have ht := gp_large_terms h16
      have := Nat.mul_le_mul_left (4 * n) ht.clog_diff_le
      exact gp_large_linear_comb (a := 8) (cStair := 4) (cX := 14) h16 (by linarith)
        ht.conv_le (by norm_num) (by norm_num) (by norm_num))
    (fun hlt => (Nat.pow_le_pow_left hq 2).trans (small_gp_concrete hn hlt).conv_sq_le)

end GpBlockBounds

section DistinctThreeSumBounds

private lemma linear_nlog_bound_real_le {n a b c : ℕ} (hn : 3 ≤ n)
    (hlarge : ((a : ℝ) + (b : ℝ) / 5) * (27 / 40 : ℝ) ≤ (c : ℝ))
    (hsmall : ∀ m : ℕ, 3 ≤ m → m < 16 →
      (a * m * (if m < 6 then 3 else if m < 14 then 4 else 5) + b * m) ^ 2 ≤ 2 * c ^ 2 * m ^ 3) :
    ((a * n * logParam n + b * n : ℕ) : ℝ) ≤ (c : ℝ) * gpLogScaleReal n := by
  by_cases h16 : 16 ≤ n
  · have := five_le_logParam h16
    have := gp_X_to_logb h16 (cX := 3 / 5) (cLog := 27 / 40)
      (mul_logParam_le_three_fifths_X h16) (by norm_num) (by norm_num)
    have hbn : (b : ℝ) * (n : ℝ) ≤ ((b : ℝ) / 5) * ((n : ℝ) * (logParam n : ℝ)) := by
      cast_nlinarith [show (0 : ℝ) ≤ (b : ℝ) * (n : ℝ) by positivity]
    have := gpLogScaleReal_nonneg n
    cast_nlinarith
  · have hL := (small_gp_bounds (by omega) (by omega : n < 16)).logParam_le
    exact real_le_of_sq_nat_le (c := c) (by omega)
      (le_trans (by gcongr) (hsmall n hn (by omega)))

/-- Real bound `2 n L + 3 n ≤ 5 * gpLogScaleReal n` for the distinct-3SUM prefix phase. -/
theorem distinctThreeSum_prefix_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * logParam n + 3 * n : ℕ) : ℝ) ≤ 5 * gpLogScaleReal n := by
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 2) (b := 3) (c := 5) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

/-- Real bound `2 n (2 L + 1) ≤ 6 * gpLogScaleReal n` for the Case-3 Fredman log term. -/
theorem distinctThreeSum_case3_term1_real_le {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n * (2 * logParam n + 1) : ℕ) : ℝ) ≤ 6 * gpLogScaleReal n := by
  rw [show 2 * n * (2 * logParam n + 1) = 4 * n * logParam n + 2 * n by ring]
  simpa only [Nat.cast_ofNat] using linear_nlog_bound_real_le (a := 4) (b := 2) (c := 6) hn
    (by norm_num) fun m hm h16 => by split_ifs <;> nlinarith

/-- Real bound for the Case-3 difference-and-staircase terms on `R ≥ 3` runs. -/
theorem distinctThreeSum_case3_term2_real_le {R : ℕ} (hR : 3 ≤ R) :
    ((2 * (gpDiffCount R (gpBlockSize R) - 1) +
        R * ((2 * gpGridSize R (gpBlockSize R) - 1) *
          (Nat.log 2 (gpBlockSize R * gpBlockSize R) + 3)) : ℕ) : ℝ) ≤
      13 * gpLogScaleReal R := by
  by_cases h16 : 16 ≤ R
  · have ht := gp_large_terms h16
    exact gp_X_to_logb h16 (cX := 11) (by cast_linarith [ht.diff_real_le, ht.stair_three_le])
      (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using real_le_of_sq_nat_le (c := 13) (by omega)
      (small_gp_concrete (by omega) (by omega)).distinct_sq_le

/-- `Nat.clog 2 (gpDiffCount R (gpBlockSize R) + 1) ≤ 2 * logParam n + 1` for `1 ≤ R ≤ n`. -/
theorem clog_gpBlock_le {R n : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) :
    Nat.clog 2 (gpDiffCount R (gpBlockSize R) + 1) ≤ 2 * logParam n + 1 := by
  have hs_le : gpBlockSize R ≤ R := min_le_left _ _
  have hmR : gpDiffCount R (gpBlockSize R) ≤ 2 * R * gpBlockSize R :=
    gpDiffCount_le_two_mul (le_min hR (le_max_left 1 _)) hs_le
  have : n + 2 < 2 ^ logParam n := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have : gpDiffCount R (gpBlockSize R) + 1 ≤ 2 * ((n + 2) * (n + 2)) := by nlinarith
  nat_log

/-- Discrete prefix query bound for distinct-position 3SUM (`n ≥ 3`). -/
theorem distinctThreeSum_prefix_nat_le {n : ℕ} (hn3 : 3 ≤ n) :
    n * Nat.clog 2 n + (n - 1) + (Nat.log 2 n + 2) + n * (Nat.log 2 n + 2) ≤
      2 * n * logParam n + 3 * n := by
  have := clog_le_logParam n
  have : Nat.log 2 n + 1 ≤ logParam n := by
    unfold logParam
    nat_log
  have : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  have : n - 1 + 1 = n := by omega
  nlinarith

end DistinctThreeSumBounds

end Cslib.Query.ThreeSum
