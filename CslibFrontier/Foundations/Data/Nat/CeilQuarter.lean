/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith

/-!
# The ceiling of the fourth root

`Cslib.ForMathlib.Nat.ceilQuarter n` is `⌈n ^ (1/4)⌉`, the least `J` with `n ≤ J ^ 4`. It is
positive for `n ≥ 1`, at most `n`, and its square is at most `4 n`.

## Main definitions

* `Cslib.ForMathlib.Nat.ceilQuarter`: `⌈n ^ (1/4)⌉`.

## Main results

* `Cslib.ForMathlib.Nat.le_ceilQuarter_pow`, `Cslib.ForMathlib.Nat.ceilQuarter_pos`,
  `Cslib.ForMathlib.Nat.ceilQuarter_le_self`, `Cslib.ForMathlib.Nat.ceilQuarter_mul_self_le`: its
  bounds.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- **`⌈n ^ (1/4)⌉`**, the least `J` with `n ≤ J ^ 4`. -/
@[expose] def ceilQuarter (n : ℕ) : ℕ :=
  _root_.Nat.find (⟨n, _root_.Nat.le_self_pow (by norm_num) n⟩ : ∃ J, n ≤ J ^ 4)

theorem le_ceilQuarter_pow (n : ℕ) : n ≤ ceilQuarter n ^ 4 :=
  _root_.Nat.find_spec (⟨n, _root_.Nat.le_self_pow (by norm_num) n⟩ : ∃ J, n ≤ J ^ 4)

theorem ceilQuarter_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ceilQuarter n := by
  rcases _root_.Nat.eq_zero_or_pos (ceilQuarter n) with h0 | h
  · have := le_ceilQuarter_pow n
    rw [h0, zero_pow (by norm_num)] at this
    omega
  · exact h

theorem ceilQuarter_le_self (n : ℕ) : ceilQuarter n ≤ n :=
  _root_.Nat.find_min' _ (_root_.Nat.le_self_pow (by norm_num) n)

/-- Rounding the fourth root up increases its fourth power by at most a factor of sixteen
for a positive argument. -/
theorem ceilQuarter_pow_four_le {n : ℕ} (hn : 1 ≤ n) : ceilQuarter n ^ 4 ≤ 16 * n := by
  set J := ceilQuarter n
  have hJ := ceilQuarter_pos hn
  have hmin : ¬ n ≤ (J - 1) ^ 4 :=
    _root_.Nat.find_min (⟨n, _root_.Nat.le_self_pow (by norm_num) n⟩ : ∃ J, n ≤ J ^ 4)
      (show J - 1 < ceilQuarter n by omega)
  by_cases h : J = 1
  · simp [h]; omega
  · calc
      J ^ 4 ≤ (2 * (J - 1)) ^ 4 := _root_.Nat.pow_le_pow_left (by omega) _
      _ ≤ 16 * n := by rw [mul_pow]; omega

/-- `J² ≤ 4 n` for `J = ⌈n ^ (1/4)⌉` and `n ≥ 1`. -/
theorem ceilQuarter_mul_self_le {n : ℕ} (hn : 1 ≤ n) : ceilQuarter n * ceilQuarter n ≤ 4 * n := by
  have hsq : (ceilQuarter n * ceilQuarter n) ^ 2 ≤ (4 * n) ^ 2 := by
    calc
      _ = ceilQuarter n ^ 4 := by rw [← sq, ← pow_mul]
      _ ≤ 16 * n := ceilQuarter_pow_four_le hn
      _ ≤ (4 * n) ^ 2 := by nlinarith [_root_.Nat.le_mul_of_pos_left n hn]
  exact (_root_.Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

end Cslib.ForMathlib.Nat
