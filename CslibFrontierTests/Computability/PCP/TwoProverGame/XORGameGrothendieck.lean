/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck

/-!
# Concrete tests for `XORGameGrothendieck` (CHTW Theorem 7 and converse)

Exercises the CHSH bias matrix norm `‖W_CHSH‖_{∞→1} = 1/2`, exact CHSH quantum-to-classical
advantage ratio `√2`, CHTW Theorem 7 bound on `chsh`, and the converse
`grothendieck_of_xorGame_bound` instantiated on the `2 × 2` Hadamard matrix.
-/

namespace CslibFrontierTests.XORGameGrothendieck

open Cslib.PCP
open Cslib.PCP.TwoProverGame
open Matrix Real
open Cslib.ForMathlib.Matrix (inftyToOneNorm inftyToOneNorm_le_iff inftyToOneNorm_nonneg
  krivineConstant)

example :
    inftyToOneNorm chsh.xorWeightMatrix = 1 / 2 := by
  have hchsh : chsh.IsXORGame := chsh_eq_xorGame ▸ isXORGame_xorGame _ _
  rw [xorWeightMatrix_inftyToOneNorm hchsh, value_chsh, trivialWinProb_chsh]
  norm_num

example :
    chsh.quantumValue - chsh.trivialWinProb = √2 * (chsh.value - chsh.trivialWinProb) ∧
      chsh.quantumValue - chsh.trivialWinProb ≤
        krivineConstant * (chsh.value - chsh.trivialWinProb) := by
  have hchsh : chsh.IsXORGame := chsh_eq_xorGame ▸ isXORGame_xorGame _ _
  exact ⟨quantumValue_sub_trivialWinProb_chsh,
    quantumValue_sub_trivialWinProb_le_krivineConstant hchsh⟩

example {K : ℝ}
    (hK : ∀ (p q : ℕ) [NeZero p] [NeZero q] (μ : PMF (Fin p × Fin q)) (f : Fin p → Fin q → Bool),
      (xorGame μ f).quantumValue - 1 / 2 ≤ K * ((xorGame μ f).value - 1 / 2)) :
    √2 ≤ K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i => EuclideanSpace.single i 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j =>
    (√2)⁻¹ • (u 0 + (if j = 0 then (1 : ℝ) else -1) • u 1)
  have hu (i : Fin 2) : ‖u i‖ ≤ 1 := by
    fin_cases i <;> simp [u]
  have hv (j : Fin 2) : ‖v j‖ ≤ 1 := by
    have hsq : ‖v j‖ ^ 2 = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow,
        EuclideanSpace.norm_sq_eq]
      have hcoord :
          (∑ k : Fin 2, ‖(u 0 + (if j = 0 then (1 : ℝ) else -1) • u 1) k‖ ^ 2) = 2 := by
        fin_cases j <;> simp [u, Fin.sum_univ_two] <;> norm_num
      rw [hcoord, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (v j)]
  have hnorm : inftyToOneNorm A ≤ 2 := by
    rw [inftyToOneNorm_le_iff]
    intro σ τ
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    cases σ 0 <;> cases σ 1 <;> cases τ 0 <;> cases τ 1 <;> norm_num
  have hinner : |∑ i : Fin 2, ∑ j : Fin 2, A i j * inner ℝ (u i) (v j)| = 2 * √2 := by
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j * inner ℝ (u i) (v j)) = 4 * (√2)⁻¹ := by
      have hi01 : inner ℝ (u 0) (u 1) = 0 := by
        dsimp only [u]; rw [EuclideanSpace.inner_single_left]; simp
      have hi10 : inner ℝ (u 1) (u 0) = 0 := by
        dsimp only [u]; rw [EuclideanSpace.inner_single_left]; simp
      simp only [Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [v]
      simp [inner_smul_right, inner_add_right, hi01, hi10, u]
      ring
    have hpos : 0 ≤ 4 * (√2)⁻¹ := by positivity
    rw [hsum, abs_of_nonneg hpos]
    have hsqrt_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 4 * (√2)⁻¹ = (2 * (√2 * √2)) * (√2)⁻¹ := by rw [hsq]; norm_num
      _ = 2 * √2 := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hsqrt_ne, mul_one]
  have hg := grothendieck_of_xorGame_bound hK A u v hu hv
  rw [hinner] at hg
  have hK0 : 0 ≤ K := by
    by_contra h
    nlinarith [inftyToOneNorm_nonneg A, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hle : 2 * √2 ≤ K * 2 := hg.trans (mul_le_mul_of_nonneg_left hnorm hK0)
  linarith

end CslibFrontierTests.XORGameGrothendieck
