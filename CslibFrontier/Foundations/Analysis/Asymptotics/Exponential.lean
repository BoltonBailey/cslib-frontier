/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Floor.Semiring
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Tactic.LinarithCast

/-!
# Exponentiating sublinear bounds

If `e(n) = o(n)`, then every constant multiple of the ceiling of `C * 2 ^ e(n)` is eventually
at most `2 ^ (ε * n)` for every positive real `ε`. The estimate accounts for natural-number
rounding and is useful when converting asymptotic circuit or formula bounds into integer sizes.
Conversely, an exponential bound on `n * n + s` is still an exponential bound on `s`.

## Main results

* `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_mul_natCeil_two_rpow_le`: absorb fixed factors
  and rounding into any positive exponential rate.
* `Cslib.ForMathlib.eventually_two_pow_div_lt`: `2 ^ (c n) ≤ n * n + s` gives `2 ^ (n / k) < s`
  for some `k > 0` and all large `n`.
-/

public section

open Filter

namespace Cslib.ForMathlib.Asymptotics.IsLittleO

/-- If an exponent is little-o of the input, fixed factors and natural ceiling rounding can be
absorbed into every positive exponential rate. The exponent itself need not be nonnegative. -/
theorem eventually_mul_natCeil_two_rpow_le {e : ℕ → ℝ}
    (he : e =o[atTop] (fun n => (n : ℝ))) (C : ℝ) (hC : 0 ≤ C) (a : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((a * ⌈C * (2 : ℝ) ^ e n⌉₊ : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (ε * (n : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (ε / 2 * (n : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      ((tendsto_const_mul_atTop_of_pos (half_pos hε)).mpr tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_le_mul he (half_pos hε),
    ht.eventually_ge_atTop ((a : ℝ) * (C + 1))] with n he' ha
  have hpow : (2 : ℝ) ^ e n ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two he'
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hceil : (⌈C * (2 : ℝ) ^ e n⌉₊ : ℝ) ≤ (C + 1) * (2 : ℝ) ^ (ε / 2 * (n : ℝ)) := by
    nlinarith [(Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ C * (2 : ℝ) ^ e n)).le]
  calc ((a * ⌈C * (2 : ℝ) ^ e n⌉₊ : ℕ) : ℝ)
      ≤ ((a : ℝ) * (C + 1)) * (2 : ℝ) ^ (ε / 2 * (n : ℝ)) := by
        rw [Nat.cast_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
    _ ≤ (2 : ℝ) ^ (ε / 2 * (n : ℝ)) * (2 : ℝ) ^ (ε / 2 * (n : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (ε * (n : ℝ)) := by rw [← Real.rpow_add two_pos, ← add_mul, add_halves]

end Cslib.ForMathlib.Asymptotics.IsLittleO

namespace Cslib.ForMathlib

/-- An exponential bound survives subtracting a quadratic term: `2 ^ (c n) ≤ n² + s` gives
`2 ^ (n / k) < s` for large `n`, for some `k > 0` (the proof takes `k = ⌈2 / c⌉`). Circuit lower
bounds use it to discard the `n * n` input nodes of a gate graph. -/
theorem eventually_two_pow_div_lt {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (2 : ℝ) ^ (c * n) ≤ n * n + s →
      2 ^ (n / k) < s := by
  refine ⟨⌈2 / c⌉₊, Nat.ceil_pos.2 (by positivity), ?_⟩
  have r1 : (1 : ℝ) < 2 ^ (c / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 2 r1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [small, eventually_ge_atTop 1] with n hn hn1 s hs
  set t : ℝ := ((2 : ℝ) ^ (c / 2)) ^ n with ht
  have tpos : 0 < t := by positivity
  have tval : t = (2 : ℝ) ^ (c / 2 * n) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have tsq : (2 : ℝ) ^ (c * n) = t * t := by
    rw [tval, ← Real.rpow_add (by norm_num)]
    ring_nf
  have nsq : (n : ℝ) ^ 2 < t / 2 := by
    rw [div_lt_iff₀ tpos] at hn
    linarith
  have t2 : 2 ≤ t := by cast_linarith [Nat.one_le_pow 2 n hn1]
  -- `2 ^ (n / k) ≤ t`, because `n / k ≤ n c / 2`.
  have lower : ((2 ^ (n / ⌈2 / c⌉₊ : ℕ) : ℕ) : ℝ) ≤ t := by
    rw [tval, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk : (2 / c : ℝ) ≤ ⌈2 / c⌉₊ := Nat.le_ceil _
    have kpos : (0 : ℝ) < ⌈2 / c⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    calc ((n / ⌈2 / c⌉₊ : ℕ) : ℝ) ≤ n / ⌈2 / c⌉₊ := Nat.cast_div_le
      _ ≤ n / (2 / c) := div_le_div_of_nonneg_left (by positivity) (by positivity) hk
      _ = c / 2 * n := by field_simp
  have : t < (s : ℝ) := by nlinarith
  exact_mod_cast lower.trans_lt this

end Cslib.ForMathlib
