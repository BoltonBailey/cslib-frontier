/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real Iterated Base-2 Logarithm

This module defines the real iterated base-2 logarithm `iterLogReal k x`, clamped to `0` once an
iterate falls into `(-∞, 1]`, and develops its monotonicity, antitone-in-depth, and `Nat.twoTower`
/ `Nat.logStar` comparison API.

## Main definitions

* `Cslib.Analysis.SpecialFunctions.iterLogReal`: `k`-fold base-2 logarithm on
  `ℝ`, returning `0` after an iterate reaches `≤ 1`.

## Main results

* `Cslib.Analysis.SpecialFunctions.iterLogReal_mono`: `iterLogReal k` is
  monotone on `ℝ`.
* `Cslib.Analysis.SpecialFunctions.iterLogReal_anti`: `iterLogReal k x` is
  antitone in `k` for `0 ≤ x`.
* `Cslib.Analysis.SpecialFunctions.iterLogReal_twoTower_add`: exact
  evaluation `iterLogReal k (Nat.twoTower (k + m)) = Nat.twoTower m`.
* `Cslib.Analysis.SpecialFunctions.twoTower_lt_iterLogReal_of_logStar`:
  strict lower bound relating `Nat.logStar` to `iterLogReal`.
-/

public section

namespace Cslib.Analysis.SpecialFunctions

/-- Iterated base-2 real logarithm `log₂^(k)(x)`, clamped to `0` once an iterate reaches `≤ 1`. -/
@[expose] noncomputable def iterLogReal : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => if iterLogReal k x ≤ 1 then 0 else Real.logb 2 (iterLogReal k x)

@[simp]
theorem iterLogReal_zero (x : ℝ) : iterLogReal 0 x = x := rfl

/-- Step equation for `iterLogReal` on its natural domain `1 < iterLogReal k x`. -/
theorem iterLogReal_succ_of_one_lt {k : ℕ} {x : ℝ} (h : 1 < iterLogReal k x) :
    iterLogReal (k + 1) x = Real.logb 2 (iterLogReal k x) := by
  simp [iterLogReal, not_le.mpr h]

/-- Step equation when `iterLogReal k x ≤ 1`: all further iterates vanish. -/
theorem iterLogReal_succ_of_le_one {k : ℕ} {x : ℝ} (h : iterLogReal k x ≤ 1) :
    iterLogReal (k + 1) x = 0 := by
  simp [iterLogReal, h]

/-- Every positive iterate (`k ≥ 1`) is nonnegative. -/
theorem iterLogReal_nonneg {k : ℕ} (hk : 1 ≤ k) (x : ℝ) : 0 ≤ iterLogReal k x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  dsimp only [iterLogReal]
  split_ifs with h
  · exact le_rfl
  · exact Real.logb_nonneg one_lt_two (not_le.mp h).le

/-- Positive `iterLogReal (k + 1) x` forces `1 < iterLogReal k x`. -/
theorem one_lt_of_iterLogReal_succ_pos {k : ℕ} {x : ℝ} (h : 0 < iterLogReal (k + 1) x) :
    1 < iterLogReal k x := by
  by_contra hle
  rw [iterLogReal_succ_of_le_one (not_lt.mp hle)] at h
  exact lt_irrefl 0 h

/-- For `iterLogReal (k + 1) x > 0`, `2 ^ iterLogReal (k + 1) x = iterLogReal k x`. -/
theorem two_rpow_iterLogReal_succ {k : ℕ} {x : ℝ} (hpos : 0 < iterLogReal (k + 1) x) :
    (2 : ℝ) ^ iterLogReal (k + 1) x = iterLogReal k x := by
  have h1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos hpos
  rw [iterLogReal_succ_of_one_lt h1]
  exact Real.rpow_logb two_pos one_lt_two.ne' (by linarith)

/-- `iterLogReal k` is unconditionally monotone in `x`. -/
theorem iterLogReal_mono (k : ℕ) : Monotone (iterLogReal k) := by
  intro x y hxy
  induction k with
  | zero => exact hxy
  | succ k ih =>
    dsimp only [iterLogReal]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact Real.logb_nonneg one_lt_two (not_le.mp hy).le
    · exfalso; exact hx (ih.trans hy)
    · exact Real.logb_le_logb_of_le one_lt_two (by linarith [not_le.mp hx]) ih

/-- Strict monotonicity of `iterLogReal k` when the lower argument keeps `0 < iterLogReal k x`. -/
theorem iterLogReal_lt_iterLogReal {k : ℕ} {x y : ℝ}
    (hx : 0 < iterLogReal k x) (hxy : x < y) :
    iterLogReal k x < iterLogReal k y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    have hx1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos hx
    have hlt : iterLogReal k x < iterLogReal k y := ih (by linarith)
    rw [iterLogReal_succ_of_one_lt hx1, iterLogReal_succ_of_one_lt (hx1.trans hlt)]
    exact Real.logb_lt_logb one_lt_two (by linarith) hlt

/-- Applying `Real.logb 2` once on `1 < x` shifts `iterLogReal`. -/
theorem iterLogReal_succ_apply_of_one_lt {k : ℕ} {x : ℝ} (hx : 1 < x) :
    iterLogReal (k + 1) x = iterLogReal k (Real.logb 2 x) := by
  induction k with
  | zero => exact iterLogReal_succ_of_one_lt hx
  | succ k ih =>
    change (if iterLogReal (k + 1) x ≤ 1 then 0 else Real.logb 2 (iterLogReal (k + 1) x)) =
      if iterLogReal k (Real.logb 2 x) ≤ 1 then 0 else Real.logb 2 (iterLogReal k (Real.logb 2 x))
    simp only [ih]

/-- Base-2 iterated logarithm of a tower of twos:
`iterLogReal k (Nat.twoTower (k + m)) = Nat.twoTower m`. -/
theorem iterLogReal_twoTower_add (k m : ℕ) :
    iterLogReal k ((Nat.twoTower (k + m) : ℕ) : ℝ) = (Nat.twoTower m : ℝ) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    have hgt : (1 : ℝ) < (Nat.twoTower (k + 1 + m) : ℕ) := by
      have h1 : 1 < Nat.twoTower (k + 1 + m) := by
        rw [Nat.add_right_comm, Nat.twoTower_succ]
        have := Nat.twoTower_pos (k + m)
        exact Nat.one_lt_pow (by omega) one_lt_two
      exact_mod_cast h1
    rw [iterLogReal_succ_apply_of_one_lt hgt, Nat.add_right_comm, Nat.twoTower_succ,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]
    exact ih m

/-- If `Nat.twoTower (k + m) ≤ ℓ`, then `Nat.twoTower m ≤ iterLogReal k ℓ`. -/
theorem twoTower_le_iterLogReal {k m ℓ : ℕ} (h : Nat.twoTower (k + m) ≤ ℓ) :
    (Nat.twoTower m : ℝ) ≤ iterLogReal k (ℓ : ℝ) := by
  rw [← iterLogReal_twoTower_add k m]
  exact iterLogReal_mono k (Nat.cast_le.mpr h)

/-- If `k + m + 1 ≤ Nat.logStar ℓ`, then `Nat.twoTower m < iterLogReal k ℓ`. -/
theorem twoTower_lt_iterLogReal_of_logStar {k m ℓ : ℕ}
    (hk : k + m + 1 ≤ Nat.logStar ℓ) :
    (Nat.twoTower m : ℝ) < iterLogReal k (ℓ : ℝ) := by
  have hℓ : 1 < ℓ := by
    by_contra hle
    have h0 := Nat.logStar_of_le_one (Nat.le_of_not_lt hle)
    omega
  have hlt : Nat.twoTower (k + m) < ℓ :=
    lt_of_le_of_lt (Nat.twoTower_monotone (by omega)) (Nat.twoTower_logStar_pred_lt hℓ)
  rw [← iterLogReal_twoTower_add k m]
  exact iterLogReal_lt_iterLogReal
    (by rw [iterLogReal_twoTower_add]; exact Nat.cast_pos.mpr (Nat.twoTower_pos m))
    (Nat.cast_lt.mpr hlt)

/-- For `x > 0`, `Real.logb 2 x ≤ x`. -/
private lemma logb_two_le_self {x : ℝ} (hx : 0 < x) : Real.logb 2 x ≤ x := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx.ne' two_ne_zero] at h1
  have h2lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  nlinarith

/-- If `1 ≤ iterLogReal (k + 1) x`, then `2 ≤ iterLogReal k x`. -/
theorem two_le_of_one_le_iterLogReal_succ {k : ℕ} {x : ℝ} (h : 1 ≤ iterLogReal (k + 1) x) :
    2 ≤ iterLogReal k x := by
  have h1 : 1 < iterLogReal k x := one_lt_of_iterLogReal_succ_pos (by linarith)
  rw [iterLogReal_succ_of_one_lt h1] at h
  simpa only [Real.rpow_one] using (Real.le_logb_iff_rpow_le one_lt_two (by linarith)).mp h

/-- `iterLogReal (k + 1) x ≤ iterLogReal k x` whenever `0 ≤ iterLogReal k x`. -/
theorem iterLogReal_succ_le {k : ℕ} {x : ℝ} (hx : 0 ≤ iterLogReal k x) :
    iterLogReal (k + 1) x ≤ iterLogReal k x := by
  dsimp only [iterLogReal]
  split_ifs with h
  · exact hx
  · exact logb_two_le_self (by linarith [not_le.mp h])

/-- `iterLogReal k x` is antitone in `k` for `0 ≤ x`. -/
theorem iterLogReal_anti {j k : ℕ} {x : ℝ} (hx : 0 ≤ x) (hjk : j ≤ k) :
    iterLogReal k x ≤ iterLogReal j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hnn : 0 ≤ iterLogReal (j + d) x := by
      rcases Nat.eq_zero_or_pos (j + d) with h0 | hpos
      · rwa [h0, iterLogReal_zero]
      · exact iterLogReal_nonneg hpos x
    exact (iterLogReal_succ_le hnn).trans ih

/-- If `1 ≤ iterLogReal k x`, then `1 ≤ iterLogReal j x` for all `j ≤ k`. -/
theorem one_le_iterLogReal_of_le {k j : ℕ} {x : ℝ} (hjk : j ≤ k) (hk : 1 ≤ iterLogReal k x) :
    1 ≤ iterLogReal j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    have h2 : 2 ≤ iterLogReal (j + d) x := two_le_of_one_le_iterLogReal_succ hk
    exact ih (by linarith)

end Cslib.Analysis.SpecialFunctions
