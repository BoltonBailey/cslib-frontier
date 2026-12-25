/-
Copyright (c) 2026 Phillipp Schoppmann, Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Cubic Newton–Schulz Sign Iteration

Analyzes the odd real cubic map `cubicSignStep x = (3 * x - x ^ 3) / 2` and its `k`-fold iterate
`cubicSignStep^[k]` on `[-1, 1]`. Every iterate preserves `[-1, 1]` and `[0, 1]`, is monotone in
the iteration count on `[0, 1]`, grows by at least a factor `11 / 8` per step while in `[0, 1 / 2]`
(`cubicSignStep_iter_ge_min_half`), and converges quadratically to `1` on `[1 / 2, 1]` via
`1 - cubicSignStep y ≤ (3 / 2) * (1 - y) ^ 2` (`one_sub_cubicSignStep_iter_le`). Combining the two
phases yields
`|cubicSignStep^[k₁ + k₂] x - (if 0 < x then 1 else -1)| ≤ (2 / 3) * (3 / 4) ^ (2 ^ k₂)`
whenever `δ ≤ |x| ≤ 1` and `1 / 2 ≤ (11 / 8) ^ k₁ * δ` (`abs_cubicSignStep_iter_sub_sign_le`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.ForMathlib.cubicSignStep`: one step `(3 * x - x ^ 3) / 2` of the cubic Newton–Schulz sign
  iteration.

## Main results

* `Cslib.ForMathlib.cubicSignStep_neg`, `Cslib.ForMathlib.cubicSignStep_iter_neg`: oddness of the
  step and its `k`-fold iterate.
* `Cslib.ForMathlib.cubicSignStep_mem_Icc`, `Cslib.ForMathlib.cubicSignStep_iter_mem_Icc`,
  `Cslib.ForMathlib.cubicSignStep_iter_mono`: invariance and monotonicity on `[0, 1]`.
* `Cslib.ForMathlib.abs_cubicSignStep_le_one`,
  `Cslib.ForMathlib.abs_cubicSignStep_iter_le_one`: invariance of `[-1, 1]`.
* `Cslib.ForMathlib.cubicSignStep_iter_ge_min_half`: growth phase on `[0, 1]` with factor `11 / 8`
  up to `1 / 2`.
* `Cslib.ForMathlib.one_sub_cubicSignStep_iter_le`: quadratic convergence
  `1 - cubicSignStep^[k] x ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ k)` on `[0, 1]`.
* `Cslib.ForMathlib.abs_cubicSignStep_iter_sub_sign_le`: combined two-phase sign approximation
  bound on `[-1, 1] \ (-δ, δ)`.
-/

public section

namespace Cslib.ForMathlib

/-- One step `x ↦ (3 * x - x ^ 3) / 2` of the scalar cubic Newton–Schulz sign iteration. -/
@[expose] noncomputable def cubicSignStep (x : ℝ) : ℝ := (3 * x - x ^ 3) / 2

/-- `cubicSignStep` is odd. -/
theorem cubicSignStep_neg (x : ℝ) : cubicSignStep (-x) = -cubicSignStep x := by
  simp only [cubicSignStep]
  ring

/-- The `k`-fold iterate `cubicSignStep^[k]` is odd. -/
theorem cubicSignStep_iter_neg (k : ℕ) (x : ℝ) :
    cubicSignStep^[k] (-x) = -cubicSignStep^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, cubicSignStep_neg]

/-- On `[0, 1]`, one step moves upward toward `1` without overshooting:
`x ≤ cubicSignStep x ≤ 1`. -/
theorem cubicSignStep_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ≤ cubicSignStep x ∧ cubicSignStep x ≤ 1 := by
  unfold cubicSignStep
  constructor <;> nlinarith [sq_nonneg (1 - x), sq_nonneg x]

/-- Every iterate `cubicSignStep^[k]` maps `[0, 1]` into `[0, 1]`. -/
theorem cubicSignStep_iter_mem_Icc (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ cubicSignStep^[k] x ∧ cubicSignStep^[k] x ≤ 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := cubicSignStep_mem_Icc ih.1 ih.2
    exact ⟨ih.1.trans h.1, h.2⟩

/-- On `[0, 1]`, `k ↦ cubicSignStep^[k] x` is monotone in the iteration count `k`. -/
theorem cubicSignStep_iter_mono {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    cubicSignStep^[a] x ≤ cubicSignStep^[b] x := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    have hm := cubicSignStep_iter_mem_Icc m h0 h1
    exact ih.trans (cubicSignStep_mem_Icc hm.1 hm.2).1

/-- `cubicSignStep` maps `[-1, 1]` into itself. -/
theorem abs_cubicSignStep_le_one {x : ℝ} (hx : |x| ≤ 1) : |cubicSignStep x| ≤ 1 := by
  rw [abs_le] at hx ⊢
  unfold cubicSignStep
  constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

/-- Every iterate `cubicSignStep^[k]` maps `[-1, 1]` into itself. -/
theorem abs_cubicSignStep_iter_le_one (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |cubicSignStep^[k] x| ≤ 1 := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact abs_cubicSignStep_le_one ih

/-- Growth phase: on `[0, 1]`, `cubicSignStep^[k] x` is at least
`min (1 / 2) ((11 / 8) ^ k * x)`. -/
theorem cubicSignStep_iter_ge_min_half (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    min (1 / 2) ((11 / 8 : ℝ) ^ k * x) ≤ cubicSignStep^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hy0, hy1⟩ := cubicSignStep_iter_mem_Icc k h0 h1
    have hstep := cubicSignStep_mem_Icc hy0 hy1
    rw [Function.iterate_succ_apply']
    set y := cubicSignStep^[k] x
    by_cases hy : 1 / 2 ≤ y
    · exact (min_le_left _ _).trans (hy.trans hstep.1)
    · have hk : (11 / 8 : ℝ) ^ k * x ≤ y := (min_le_iff.mp ih).resolve_left hy
      have hy2 : y ^ 2 ≤ 1 / 4 := by nlinarith
      have hgrow : (11 / 8 : ℝ) * y ≤ cubicSignStep y := by
        unfold cubicSignStep
        nlinarith [mul_nonneg hy0 (sub_nonneg.2 hy2)]
      refine (min_le_right _ _).trans ?_
      rw [pow_succ']
      nlinarith

/-- Quadratic convergence phase: on `[0, 1]`,
`1 - cubicSignStep^[k] x ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ k)`. -/
theorem one_sub_cubicSignStep_iter_le (k : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - cubicSignStep^[k] x ≤ (2 / 3) * ((3 / 2) * (1 - x)) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
    linarith
  | succ k ih =>
    obtain ⟨hy0, hy1⟩ := cubicSignStep_iter_mem_Icc k h0 h1
    rw [Function.iterate_succ_apply']
    set y := cubicSignStep^[k] x
    have hstep : 1 - cubicSignStep y ≤ (3 / 2) * (1 - y) ^ 2 := by
      unfold cubicSignStep
      nlinarith [sq_nonneg (1 - y)]
    have hu : (3 / 2) * (1 - y) ≤ ((3 / 2) * (1 - x)) ^ (2 ^ k) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hu 2
    rw [← pow_mul, ← pow_succ] at hsq
    nlinarith

private theorem pos_of_half_le_pow_mul {k₁ : ℕ} {δ : ℝ} (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) :
    0 < δ :=
  pos_of_mul_pos_right (a := (11 / 8 : ℝ) ^ k₁) (by linarith) (by positivity)

private theorem one_sub_cubicSignStep_iter_add_le {k₁ k₂ : ℕ} {δ x : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hδx : δ ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - cubicSignStep^[k₁ + k₂] x ∧
      1 - cubicSignStep^[k₁ + k₂] x ≤ (2 / 3) * (3 / 4) ^ (2 ^ k₂) := by
  have hx0 : 0 ≤ x := (pos_of_half_le_pow_mul hk₁).le.trans hδx
  obtain ⟨hy0, hy1⟩ := cubicSignStep_iter_mem_Icc k₁ hx0 hx1
  have hyh : 1 / 2 ≤ cubicSignStep^[k₁] x := (le_min le_rfl (hk₁.trans
    (mul_le_mul_of_nonneg_left hδx (by positivity)))).trans
    (cubicSignStep_iter_ge_min_half k₁ hx0 hx1)
  rw [add_comm, Function.iterate_add_apply]
  refine ⟨by linarith [(cubicSignStep_iter_mem_Icc k₂ hy0 hy1).2],
    (one_sub_cubicSignStep_iter_le k₂ hy0 hy1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by norm_num))⟩

/-- Two-phase sign bound: for `δ ≤ |x| ≤ 1` and `1 / 2 ≤ (11 / 8) ^ k₁ * δ` (so `0 < δ`), after
`k₁ + k₂` steps `cubicSignStep^[k₁ + k₂] x` is within `(2 / 3) * (3 / 4) ^ (2 ^ k₂)` of the sign
of `x`. -/
theorem abs_cubicSignStep_iter_sub_sign_le {k₁ k₂ : ℕ} {δ x : ℝ}
    (hk₁ : 1 / 2 ≤ (11 / 8 : ℝ) ^ k₁ * δ) (hδx : δ ≤ |x|) (hx : |x| ≤ 1) :
    |cubicSignStep^[k₁ + k₂] x - (if 0 < x then 1 else -1)| ≤ (2 / 3) * (3 / 4) ^ (2 ^ k₂) := by
  obtain ⟨h0, h1⟩ := one_sub_cubicSignStep_iter_add_le (k₂ := k₂) hk₁ hδx hx
  have hδ := pos_of_half_le_pow_mul hk₁
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [abs_zero] at hδx
    linarith
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · rw [abs_of_neg hneg, cubicSignStep_iter_neg] at h0 h1
    rw [ite_eq_right (not_lt.mpr hneg.le), abs_le]
    constructor <;> linarith
  · rw [abs_of_pos hpos] at h0 h1
    rw [ite_eq_left hpos, abs_le]
    constructor <;> linarith

end Cslib.ForMathlib
