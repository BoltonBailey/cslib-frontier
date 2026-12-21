/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck`

Exercises Grothendieck's inequality with Krivine's constant, Krivine's finite-dimensional
sine-lift, Alon–Naor cut-norm equivalence (including exact sharpness witnesses `[[1, -1], [-1, 1]]`
at ratio `4`, `[[1, 1], [1, 1]]` at ratio `1`, and the empty-matrix boundary case), unit-ball
lifting with `u 0 = 0`, and the CHSH lower bound `√2 ≤ krivineConstant`.
-/

open Finset Matrix Cslib.ForMathlib.Matrix
open scoped RealInnerProductSpace

/-! ### Sharpness witnesses for cut-norm equivalence -/

/-- Sharp `4×` factor on `A = [[1, -1], [-1, 1]]`: `cutNorm A = 1` and `inftyToOneNorm A = 4`,
matching `inftyToOneNorm_le_four_mul_cutNorm` with equality. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = j then (1 : ℝ) else -1
    cutNorm A = 1 ∧ inftyToOneNorm A = 4 := by
  intro A
  have hcut_ge : 1 ≤ cutNorm A := by
    have h := abs_sum_le_cutNorm A {0} {0}
    simpa [A] using h
  have hcut_le : cutNorm A ≤ 1 := by
    rw [cutNorm_le_iff]
    intro S T
    have hdec : ∀ (X : Finset (Fin 2)), X = ∅ ∨ X = {0} ∨ X = {1} ∨ X = {0, 1} := by
      intro X
      by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X
      · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
    rcases hdec S with rfl | rfl | rfl | rfl <;> rcases hdec T with rfl | rfl | rfl | rfl <;>
      simp [A]
  have hinf_ge : 4 ≤ inftyToOneNorm A := by
    have h := abs_sum_sign_le_inftyToOneNorm A (fun i => decide (i = 0)) (fun j => decide (j = 0))
    simp only [Fin.sum_univ_two, A, Matrix.of_apply, Fin.isValue, decide_true, ↓reduceIte,
      one_ne_zero, decide_false, Bool.false_eq_true, zero_ne_one] at h
    norm_num at h
    exact h
  have hinf_le : inftyToOneNorm A ≤ 4 := by
    have h := inftyToOneNorm_le_four_mul_cutNorm A
    linarith
  exact ⟨le_antisymm hcut_le hcut_ge, le_antisymm hinf_le hinf_ge⟩

/-- Sharp `1×` factor on `J₂ = [[1, 1], [1, 1]]`: `cutNorm J₂ = 4` and `inftyToOneNorm J₂ = 4`,
matching `cutNorm_le_inftyToOneNorm` with equality. -/
example :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    cutNorm J = 4 ∧ inftyToOneNorm J = 4 := by
  intro J
  have hcut_ge : 4 ≤ cutNorm J := by
    have h := abs_sum_le_cutNorm J Finset.univ Finset.univ
    have hval : |∑ i ∈ (Finset.univ : Finset (Fin 2)), ∑ j ∈ (Finset.univ : Finset (Fin 2)),
        J i j| = 4 := by
      simp only [Fin.sum_univ_two, J, Matrix.of_apply]
      norm_num
    linarith
  have hinf_le : inftyToOneNorm J ≤ 4 := by
    rw [inftyToOneNorm_le_iff]
    intro σ τ
    simp only [Fin.sum_univ_two, J, Matrix.of_apply]
    cases σ 0 <;> cases σ 1 <;> cases τ 0 <;> cases τ 1 <;> norm_num
  have hle := cutNorm_le_inftyToOneNorm J
  exact ⟨by linarith, by linarith⟩

/-! ### Krivine sine-lift, unit-ball Grothendieck, and CHSH witnesses -/

/-- Krivine's sine-lift on orthogonal unit vectors `(1, 0)` and `(0, 1)` produces orthogonal unit
vectors in `EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))`. -/
example :
    ∃ (X : Fin 1 → EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)))
      (Y : Fin 1 → EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))),
      ‖X 0‖ = 1 ∧ ‖Y 0‖ = 1 ∧ ⟪X 0, Y 0⟫ = 0 := by
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => WithLp.toLp 2 ![1, 0]
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => WithLp.toLp 2 ![0, 1]
  have hu : ∀ i, ‖u i‖ = 1 := fun _ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_two]
  have hv : ∀ j, ‖v j‖ = 1 := fun _ => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
  obtain ⟨X, Y, hX, hY, hXY⟩ := exists_krivine_sine_lift u v hu hv
  have horth : ⟪u 0, v 0⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u, v, dotProduct, Fin.sum_univ_two]
  refine ⟨X, Y, hX 0, hY 0, ?_⟩
  simpa [horth] using hXY 0 0

/-- Unit-ball Grothendieck inequality and cut-norm SDP bound exercised with an interior vector
`u 0 = 0` (`‖u 0‖ = 0 < 1`). -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) :
    let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, WithLp.toLp 2 ![1, 0] ]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1] ]
    |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ 4 * krivineConstant * cutNorm A := by
  intro u v
  have hu : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    fin_cases i
    · simp [u]
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      simp [u, Fin.sum_univ_two]
  have hv : ∀ j, ‖v j‖ ≤ 1 := fun j => by
    fin_cases j <;>
    · rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
      simp [v, Fin.sum_univ_two]
  exact abs_sum_inner_le_four_mul_krivineConstant_cutNorm A u v hu hv

/-- Universal CHSH lower bound `√2 ≤ K` for any valid Grothendieck constant, together with
`0 < krivineConstant` and `√2 ≤ krivineConstant`. -/
example :
    (∀ K : ℝ,
      (∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
        (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
        |∑ i, ∑ j, A i j * ⟪u i, v j⟫| ≤ K * inftyToOneNorm A) →
      √2 ≤ K) ∧
    0 < krivineConstant ∧ √2 ≤ krivineConstant :=
  ⟨fun _ hK => sqrt_two_le_of_grothendieck hK, krivineConstant_pos, sqrt_two_le_krivineConstant⟩

/-- Empty-matrix boundary case: `cutNorm` and `inftyToOneNorm` both vanish on `0 × 2` matrices
without relying on a `sSup ∅` default. -/
example (A : Matrix (Fin 0) (Fin 2) ℝ) : cutNorm A = 0 ∧ inftyToOneNorm A = 0 := by
  have hcut : cutNorm A ≤ 0 := cutNorm_le_iff A |>.mpr fun S _ => by
    rw [Finset.eq_empty_of_isEmpty S]; simp
  have hinf : inftyToOneNorm A ≤ 0 := inftyToOneNorm_le_iff A |>.mpr fun _ _ => by simp
  exact ⟨le_antisymm hcut (cutNorm_nonneg A), le_antisymm hinf (inftyToOneNorm_nonneg A)⟩
