/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Geometry.Euclidean.Angle.Cap
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Concrete spherical-cap angle-sum tests (`Angle/Cap`) -/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Geometry.Euclidean.Angle.Cap

open Real Finset
open scoped RealInnerProductSpace
open Cslib.ForMathlib.InnerProductGeometry (sum_offDiag_angle_le)

/-- At the minimal valid boundary `#s = 2`, two unit vectors `(4/5, ±3/5)` in the spherical cap
around `(1, 0)` of threshold `κ = 4/5 ≥ √2 / 2` satisfy `sum_offDiag_angle_le` with bound
`2 * arccos (7 / 25)`. -/
example :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![4 / 5, 3 / 5], WithLp.toLp 2 ![4 / 5, -3 / 5]]
    ∑ p ∈ (univ : Finset (Fin 2)).offDiag, InnerProductGeometry.angle (y p.1) (y p.2) ≤
      2 * arccos (7 / 25) := by
  intro y
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hy : ∀ i ∈ (univ : Finset (Fin 2)), ‖y i‖ = 1 := by
    intro i _
    fin_cases i <;>
    · rw [EuclideanSpace.norm_eq]
      simp only [y, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
      norm_num
  have hκ : √2 / 2 ≤ (4 / 5 : ℝ) := by
    have hsq : √2 ≤ 8 / 5 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  have hyx : ∀ i ∈ (univ : Finset (Fin 2)), (4 / 5 : ℝ) ≤ ⟪y i, x⟫ := by
    intro i _
    fin_cases i <;>
    · simp only [x, y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have h := sum_offDiag_angle_le hx (s := univ) (by decide) hy hκ hyx
  simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat, show (2 : ℝ) * (2 - 1) = 2 by norm_num,
    show ((2 : ℝ) * (4 / 5 : ℝ) ^ 2 - 1) / (2 - 1) = 7 / 25 by norm_num] using h

/-- For `#s = 3` unit vectors `(4/5, 3/5)`, `(4/5, -3/5)`, `(1, 0)` in the spherical cap around
`(1, 0)` of threshold `κ = 4/5`, `sum_offDiag_angle_le` yields `6 * arccos (23 / 50)`. -/
example :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![4 / 5, 3 / 5], WithLp.toLp 2 ![4 / 5, -3 / 5], x]
    ∑ p ∈ (univ : Finset (Fin 3)).offDiag, InnerProductGeometry.angle (y p.1) (y p.2) ≤
      6 * arccos (23 / 50) := by
  intro x y
  have hx : ‖x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x]
  have hy : ∀ i ∈ (univ : Finset (Fin 3)), ‖y i‖ = 1 := by
    intro i _
    fin_cases i <;>
    · rw [EuclideanSpace.norm_eq]
      simp only [x, y, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs, sq_abs]
      norm_num
  have hκ : √2 / 2 ≤ (4 / 5 : ℝ) := by
    have hsq : √2 ≤ 8 / 5 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  have hyx : ∀ i ∈ (univ : Finset (Fin 3)), (4 / 5 : ℝ) ≤ ⟪y i, x⟫ := by
    intro i _
    fin_cases i <;>
    · simp only [x, y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
  have h := sum_offDiag_angle_le hx (s := univ) (by decide) hy hκ hyx
  simpa only [card_univ, Fintype.card_fin, Nat.cast_ofNat, show (3 : ℝ) * (3 - 1) = 6 by norm_num,
    show ((3 : ℝ) * (4 / 5 : ℝ) ^ 2 - 1) / (3 - 1) = 23 / 50 by norm_num] using h

end CslibFrontierTests.Foundations.Geometry.Euclidean.Angle.Cap
