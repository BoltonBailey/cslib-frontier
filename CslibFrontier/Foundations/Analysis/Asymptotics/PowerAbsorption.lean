/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorbing a constant into a larger power

For real exponents `a < b` and any real constant `c`, `c n ^ a ≤ n ^ b` for every large natural
number `n` (`Cslib.eventually_mul_rpow_le_rpow`): `n ^ (b - a)` tends to infinity. Callers with an
additive constant and a positive lower exponent absorb it first, since then `n ^ a ≥ 1`.

## Main results

* `Cslib.eventually_mul_rpow_le_rpow`.
-/

public section

open Filter

namespace Cslib

/-- **Power absorption.** For real exponents `a < b` and any real constant `c`, `c n ^ a ≤ n ^ b`
for every large natural number `n`. -/
theorem eventually_mul_rpow_le_rpow {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop c, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc c * (n : ℝ) ^ a
      ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hn0.le a)
    _ = (n : ℝ) ^ b := by rw [← Real.rpow_add hn0, sub_add_cancel]

end Cslib
