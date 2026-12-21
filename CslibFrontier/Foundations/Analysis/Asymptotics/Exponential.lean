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

/-!
# Exponentiating sublinear bounds

If `e(n) = o(n)`, then every constant multiple of the ceiling of `C * 2 ^ e(n)` is eventually
at most `2 ^ (ε * n)` for every positive real `ε`. The estimate accounts for natural-number
rounding and is useful when converting asymptotic circuit or formula bounds into integer sizes.

## Main results

* `Cslib.ForMathlib.Asymptotics.IsLittleO.eventually_mul_natCeil_two_rpow_le`: absorb fixed factors
  and rounding into any positive exponential rate.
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
