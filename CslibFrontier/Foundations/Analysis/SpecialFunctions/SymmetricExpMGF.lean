/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moment generating function bounds for a symmetric lazy step

This module studies the moment generating function
`symmStepMGF α = (2 + exp α + exp (-α)) / 4 = (1 + cosh α) / 2`
of a uniform step on `{-1, 0, 0, +1}` (a lazy symmetric Rademacher variable taking `0` with
probability `1/2` and `±1` each with probability `1/4`).

## Main definitions and results

* `Cslib.Analysis.SpecialFunctions.symmStepMGF`: `(2 + Real.exp α + Real.exp (-α)) / 4`.
* `Cslib.Analysis.SpecialFunctions.symmStepMGF_ge_one_add_sq_div_four`:
  `1 + x² / 4 ≤ symmStepMGF x` for all `x : ℝ`.
* `Cslib.Analysis.SpecialFunctions.symmStepMGF_le_one_add_sq`:
  `symmStepMGF y ≤ 1 + y²` for all `|y| ≤ 1`.
* `Cslib.Analysis.SpecialFunctions.symmStepMGF_sq_le_two_mul`:
  `(symmStepMGF α)² ≤ symmStepMGF (2 * α)` for all `α : ℝ`.
* `Cslib.Analysis.SpecialFunctions.symmStepMGF_two_mul_sq_sub_pow_four_nonneg`,
  `Cslib.Analysis.SpecialFunctions.symmStepMGF_two_mul_sq_sub_pow_four_le`:
  variance-factor bounds `0 ≤ symmStepMGF (2 * α)² - symmStepMGF α⁴ ≤ 12 * α²` for
  `0 ≤ α ≤ 1 / 2`.
-/

public section

namespace Cslib.Analysis.SpecialFunctions

/-- Moment generating function `(2 + exp α + exp (-α)) / 4` of a lazy symmetric Rademacher
step taking `0` with probability `1/2` and `±1` each with probability `1/4`. -/
@[expose] noncomputable def symmStepMGF (α : ℝ) : ℝ :=
  (2 + Real.exp α + Real.exp (-α)) / 4

@[simp]
theorem symmStepMGF_neg (α : ℝ) : symmStepMGF (-α) = symmStepMGF α := by
  simp [symmStepMGF]
  ring

theorem symmStepMGF_pos (α : ℝ) : 0 < symmStepMGF α := by
  dsimp [symmStepMGF]
  have h1 := Real.exp_pos α
  have h2 := Real.exp_pos (-α)
  linarith

@[simp]
theorem symmStepMGF_zero : symmStepMGF 0 = 1 := by
  simp [symmStepMGF]
  norm_num

/-- Quadratic lower bound `1 + x² / 4 ≤ symmStepMGF x` for all `x : ℝ`. -/
theorem symmStepMGF_ge_one_add_sq_div_four (x : ℝ) : 1 + x ^ 2 / 4 ≤ symmStepMGF x := by
  suffices h : ∀ u : ℝ, 0 ≤ u → 1 + u ^ 2 / 4 ≤ symmStepMGF u by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [symmStepMGF_neg, neg_sq] using h (-x) (neg_nonneg.mpr hx)
  intro u hu
  set y : ℝ := u / 2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have h1 : 1 + y + y ^ 2 / 2 ≤ Real.exp y := Real.quadratic_le_exp_of_nonneg hy
  have h2 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := Real.exp_neg_le_one_sub_add_sq_div_two hy
  have hdiff : u ≤ Real.exp y - Real.exp (-y) := by
    have : u = 2 * y := by dsimp [y]; ring
    linarith
  have hsq : u ^ 2 ≤ (Real.exp y - Real.exp (-y)) ^ 2 :=
    sq_le_sq' (by linarith [Real.exp_pos y, Real.exp_pos (-y)]) hdiff
  have hexp_sq : (Real.exp y - Real.exp (-y)) ^ 2 = Real.exp u - 2 + Real.exp (-u) := by
    have hmul : Real.exp y * Real.exp (-y) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hp1 : Real.exp y ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; congr 1; dsimp [y]; ring
    have hp2 : Real.exp (-y) ^ 2 = Real.exp (-u) := by
      rw [sq, ← Real.exp_add]; congr 1; dsimp [y]; ring
    linarith [show (Real.exp y - Real.exp (-y)) ^ 2 =
      Real.exp y ^ 2 - 2 * (Real.exp y * Real.exp (-y)) + Real.exp (-y) ^ 2 by ring]
  dsimp [symmStepMGF]
  linarith

/-- Quadratic upper bound `symmStepMGF y ≤ 1 + y²` for `|y| ≤ 1`. -/
theorem symmStepMGF_le_one_add_sq {y : ℝ} (hy : |y| ≤ 1) : symmStepMGF y ≤ 1 + y ^ 2 := by
  have hy' : |-y| ≤ 1 := by rwa [abs_neg]
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy)).2
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy')).2
  dsimp [symmStepMGF]
  linarith [sq_nonneg y]

private def lazyRademacherVal (w : Fin 4) : ℤ :=
  match w.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | _ => -1

/-- Cauchy–Schwarz inequality `(symmStepMGF α)² ≤ symmStepMGF (2 * α)`. -/
theorem symmStepMGF_sq_le_two_mul (α : ℝ) : (symmStepMGF α) ^ 2 ≤ symmStepMGF (2 * α) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
    (fun _ ↦ (1 : ℝ)) (fun w ↦ Real.exp (α * (lazyRademacherVal w : ℝ)))
  have hsum1 : ∑ w : Fin 4, (1 : ℝ) * Real.exp (α * (lazyRademacherVal w : ℝ)) =
      4 * symmStepMGF α := by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, one_mul, lazyRademacherVal, Fin.val_zero, Fin.val_one, Fin.val_two,
      Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, Real.exp_zero, mul_one, mul_neg]
    dsimp [symmStepMGF]
    ring
  have hsum2 : ∑ w : Fin 4, (Real.exp (α * (lazyRademacherVal w : ℝ))) ^ 2 =
      4 * symmStepMGF (2 * α) := by
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, lazyRademacherVal, Fin.val_zero, Fin.val_one, Fin.val_two,
      Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, Real.exp_zero, mul_one, mul_neg,
      ← Real.exp_natCast_mul]
    dsimp [symmStepMGF]
    ring_nf
  have hones : ∑ _w : Fin 4, ((1 : ℝ) ^ 2) = 4 := by norm_num
  rw [hsum1, hones, hsum2] at hcs
  linarith

/-- Nonnegativity of the second-moment minus squared-mean factor for `symmStepMGF`. -/
theorem symmStepMGF_two_mul_sq_sub_pow_four_nonneg (α : ℝ) :
    0 ≤ (symmStepMGF (2 * α)) ^ 2 - (symmStepMGF α) ^ 4 := by
  have h1 := symmStepMGF_sq_le_two_mul α
  have hpos := symmStepMGF_pos α
  nlinarith [sq_nonneg ((symmStepMGF α) ^ 2)]

/-- Upper bound `(symmStepMGF (2 * α))² - (symmStepMGF α)⁴ ≤ 12 * α²` for `0 ≤ α ≤ 1 / 2`. -/
theorem symmStepMGF_two_mul_sq_sub_pow_four_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    (symmStepMGF (2 * α)) ^ 2 - (symmStepMGF α) ^ 4 ≤ 12 * α ^ 2 := by
  have h2α : |2 * α| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hup := symmStepMGF_le_one_add_sq h2α
  have hlo : (1 : ℝ) ≤ symmStepMGF α := by
    linarith [symmStepMGF_ge_one_add_sq_div_four α, sq_nonneg α]
  have hsq_le : (symmStepMGF (2 * α)) ^ 2 ≤ (1 + (2 * α) ^ 2) ^ 2 := by
    nlinarith [symmStepMGF_pos (2 * α)]
  have hpow4 : (1 : ℝ) ≤ (symmStepMGF α) ^ 4 := one_le_pow₀ hlo
  have hα4 : α ^ 4 ≤ α ^ 2 / 4 := by
    have hsq : α ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg α]
  linarith

end Cslib.Analysis.SpecialFunctions
