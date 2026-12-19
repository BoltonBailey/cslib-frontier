/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic estimates from logarithms

Elementary estimates for dyadic scales and shells selected by `⌊Real.logb 2 x⌋₊`, bracketing
positive reals between consecutive natural powers of `2` and bounding
`(1 + 2 * (r0 * 2 ^ (k + 1))) ^ ρ` by a geometric factor in `k`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic`). Compared with upstream,
`lt_two_pow_floor_logb_add_one` weakens `1 ≤ x` to `0 < x`, `dyadicShell_upper_bound` gives the
strict inequality `x < r0 * 2 ^ (⌊logb 2 (x / r0)⌋₊ + 1)` for `0 < x`,
`dyadicShell_lower_bound` and `dyadicShell_upper_bound` state natural-number powers of `2` directly
without a redundant `k` index equality hypothesis, and `one_add_two_mul_dyadicRadius_rpow_le` drops
the redundant `|·|` under `0 ≤ r0`, allows `r0 = 0`, and uses natural powers `(2 : ℝ) ^ (k + 1)` via
`Real.rpow_pow_comm`.

## Main results

* `Cslib.ForMathlib.Real.two_pow_floor_logb_le`,
  `Cslib.ForMathlib.Real.lt_two_pow_floor_logb_add_one`: bracket `x` between consecutive natural
  powers of `2` using `⌊Real.logb 2 x⌋₊`.
* `Cslib.ForMathlib.Real.dyadicShell_lower_bound`,
  `Cslib.ForMathlib.Real.dyadicShell_upper_bound`: scaled dyadic shell bounds at base radius `r0`.
* `Cslib.ForMathlib.Real.one_add_two_mul_dyadicRadius_rpow_le`: bounds
  `(1 + 2 * (r0 * 2 ^ (k + 1))) ^ ρ` by `(1 + 4 * r0) ^ ρ * (2 ^ ρ) ^ k` for `0 ≤ r0` and `0 ≤ ρ`.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

/-- The dyadic lower endpoint `(2 : ℝ) ^ ⌊Real.logb 2 x⌋₊` is at most `x` for `1 ≤ x`. -/
theorem two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ ⌊logb 2 x⌋₊ ≤ x := by
  rw [← rpow_natCast]
  exact (le_logb_iff_rpow_le one_lt_two (by linarith)).1 <| Nat.floor_le (logb_nonneg one_lt_two hx)

/-- Every `0 < x` lies strictly below `(2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ + 1)`. -/
theorem lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 0 < x) :
    x < (2 : ℝ) ^ (⌊logb 2 x⌋₊ + 1) := by
  rw [← rpow_natCast, Nat.cast_add, Nat.cast_one]
  exact (logb_lt_iff_lt_rpow one_lt_two hx).1 <| Nat.lt_floor_add_one (logb 2 x)

/-- If `0 < r0` and `r0 ≤ x`, then `r0 * 2 ^ ⌊Real.logb 2 (x / r0)⌋₊ ≤ x`. -/
theorem dyadicShell_lower_bound {r0 x : ℝ} (hr0 : 0 < r0) (hx : r0 ≤ x) :
    r0 * (2 : ℝ) ^ ⌊logb 2 (x / r0)⌋₊ ≤ x :=
  (le_div_iff₀' hr0).1 <| two_pow_floor_logb_le ((one_le_div hr0).2 hx)

/-- If `0 < r0` and `0 < x`, then `x < r0 * 2 ^ (⌊Real.logb 2 (x / r0)⌋₊ + 1)`. -/
theorem dyadicShell_upper_bound {r0 x : ℝ} (hr0 : 0 < r0) (hx : 0 < x) :
    x < r0 * (2 : ℝ) ^ (⌊logb 2 (x / r0)⌋₊ + 1) :=
  (div_lt_iff₀' hr0).1 <| lt_two_pow_floor_logb_add_one (div_pos hx hr0)

/-- A dyadic radius `r0 * 2 ^ (k + 1)` obeys
`(1 + 2 * (r0 * 2 ^ (k + 1))) ^ ρ ≤ (1 + 4 * r0) ^ ρ * (2 ^ ρ) ^ k` for `0 ≤ r0` and `0 ≤ ρ`. -/
theorem one_add_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (hr0 : 0 ≤ r0) (hρ : 0 ≤ ρ) (k : ℕ) :
    (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ ≤
      (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
  have hbase : 1 + 2 * (r0 * (2 : ℝ) ^ (k + 1)) ≤ (1 + 4 * r0) * (2 : ℝ) ^ k := by
    rw [pow_succ]
    nlinarith
  calc (1 + 2 * (r0 * (2 : ℝ) ^ (k + 1))) ^ ρ
      ≤ ((1 + 4 * r0) * (2 : ℝ) ^ k) ^ ρ := rpow_le_rpow (by positivity) hbase hρ
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ k) ^ ρ := mul_rpow (by positivity) (by positivity)
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by rw [rpow_pow_comm two_pos.le]

private example : (1 / 2 : ℝ) < (2 : ℝ) ^ (⌊logb 2 (1 / 2 : ℝ)⌋₊ + 1) :=
  lt_two_pow_floor_logb_add_one (by norm_num)

private example : (1 + 2 * ((0 : ℝ) * (2 : ℝ) ^ (3 + 1))) ^ (2 : ℝ) ≤
    (1 + 4 * 0) ^ (2 : ℝ) * ((2 : ℝ) ^ (2 : ℝ)) ^ 3 :=
  one_add_two_mul_dyadicRadius_rpow_le (r0 := 0) (ρ := 2) le_rfl (by norm_num) 3

end Cslib.ForMathlib.Real
