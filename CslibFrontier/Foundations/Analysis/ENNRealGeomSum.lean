/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Operations

/-!
# Finite geometric series identity in `ℝ≥0∞`

Provides the telescoping identity `(1 - p) * ∑ i ∈ Finset.range n, p ^ i = 1 - p ^ n` for any
`p : ℝ≥0∞` with `p ≤ 1`, avoiding `ℝ`-conversion casts.

## Main results

* `Cslib.ForMathlib.ENNReal.one_sub_mul_geom_sum`: finite geometric-sum telescoping identity for
  `p ≤ 1` in `ℝ≥0∞`.
-/

public section

open scoped ENNReal

namespace Cslib.ForMathlib.ENNReal

/-- Finite geometric-series telescoping identity in `ℝ≥0∞`: for `p ≤ 1`,
`(1 - p) * ∑ i ∈ Finset.range t, p ^ i = 1 - p ^ t`. -/
theorem one_sub_mul_geom_sum {p : ℝ≥0∞} (hp : p ≤ 1) (t : ℕ) :
    (1 - p) * ∑ i ∈ Finset.range t, p ^ i = 1 - p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hpow : p ^ t ≤ 1 := pow_le_one₀ zero_le hp
    rw [Finset.sum_range_succ, mul_add, ih, ENNReal.sub_mul fun _ _ =>
      ne_top_of_le_ne_top ENNReal.one_ne_top hpow, one_mul, ← pow_succ']
    exact tsub_add_tsub_cancel hpow (pow_le_pow_of_le_one zero_le hp t.le_succ)

end Cslib.ForMathlib.ENNReal
