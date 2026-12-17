/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.Lattice.CoarseDichotomy

/-!
# Coarse dichotomy and `projZ` boundary regressions

Verifies:
1. Non-Hermitian matrices cannot inhabit `ZLattice.CoarseDichotomy.Dual` or
   `ZLattice.CoarseDichotomy.Primal`, even though `CFC.posPart` evaluates to `0` on
   non-Hermitian `slack Q 0`.
2. `ZLattice.CoarseDichotomy.projZ` evaluates to `0` at `n = 0` (matching the feasible set `{0}`),
   satisfies `projZ_spec` at `n = 0`, maps `0` to `0`, and scales non-trivially onto the radius
   `2 n` Frobenius sphere for `n > 0`.
3. Non-vacuous positive Hermitian witnesses for `Dual` (including a nonzero `Z`), `Primal`,
   `isHermitian_slack_of_dual`, and `lo_dim`, alongside a Hermitian matrix where `Dual` fails.
-/

namespace CslibFrontierTests.CoarseDichotomy

open Matrix Real ZLattice.CoarseDichotomy
open Cslib.ForMathlib.ZLattice.CoarseDichotomy
open scoped MatrixOrder Cslib.ForMathlib.ZLattice.CoarseDichotomy

/-- Negative non-Hermitian regression: even though `slack Q 0` is non-Hermitian so
`(slack Q 0)⁺ = 0` and the raw trace inequality would hold vacuously at `Z = 0`,
neither `Dual` nor `Primal` can be inhabited on a non-Hermitian `Q`. -/
example :
    let Q : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
      Matrix.of fun p q => if p.1 = 0 ∧ q.1 = 1 then 1 else 0
    ¬ Q.IsHermitian ∧
      (slack Q 0)⁺ = 0 ∧
      (1 : ℝ) * (0 : Matrix (Fin 1) (Fin 1) ℝ).trace + (slack Q 0)⁺.trace ≤
        dichotomyGap 1 8 ∧
      (∀ Z : Matrix (Fin 1) (Fin 1) ℝ, ¬ Dual 8 Q Z) ∧
      (∀ S : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ, ¬ Primal 8 Q S) := by
  intro Q
  have hnotH : ¬ Q.IsHermitian := by
    intro h
    have h01 := congrFun (congrFun h.eq (0, 0)) (1, 0)
    simp [Q] at h01
  have hnotS : ¬ IsSelfAdjoint (slack Q 0) := by
    intro hsa
    apply hnotH
    have h1 : (1 - Q).IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
      simpa [slack] using hsa.star_eq
    have hsub : (1 - (1 - Q)).IsHermitian := Matrix.isHermitian_one.sub h1
    simpa using hsub
  have hpos0 : (slack Q 0)⁺ = 0 := CFC.posPart_eq_zero_of_not_isSelfAdjoint hnotS
  have hceil : flatDim 1 8 = 1 := by
    rw [flatDim]
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨hnotH, hpos0, ?_, fun Z hZ => hnotH hZ.q_herm, fun S hS => hnotH hS.q_herm⟩
  rw [hpos0]
  norm_num [dichotomyGap, hceil, tt]

/-- `n = 0` and `X = 0` boundary tests for `projZ`: at `n = 0` the projection onto
`{Z ⪰ 0 | ‖Z‖_F ≤ 0} = {0}` vanishes even for `X = I₂`, satisfies `projZ_spec`, and closes
automatically under `simp` and `grind`. -/
example :
    projZ 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      projZ 3 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
      (projZ 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      √((projZ 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * projZ 0 1).trace ≤ 2 * (0 : ℕ) := by
  have h0 : projZ 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by grind
  have h0m : projZ 3 (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by grind
  have hspec := projZ_spec (n := 0) (X := (1 : Matrix (Fin 2) (Fin 2) ℝ)) Matrix.isHermitian_one
  exact ⟨h0, h0m, hspec.1, hspec.2.1⟩

/-- Non-degenerate `n > 0` witness for `projZ`: projecting `3 I₁` onto `{Z ⪰ 0 | ‖Z‖_F ≤ 2}`
scales cleanly onto `2 I₁`. -/
example :
    projZ 1 ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hpos : ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁺ =
      (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    (CFC.posPart_eq_self _).mpr
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (by norm_num)))
  rw [projZ_of_ne_zero one_ne_zero, hpos]
  have htr : (((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
      ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).trace = 3 ^ 2 := by
    simp [Matrix.transpose_smul, sq]
  rw [htr, Real.sqrt_sq (by norm_num), Nat.cast_one, mul_one,
    max_eq_right (by norm_num : (1 : ℝ) ≤ 3 / 2), smul_smul]
  norm_num

/-- Non-vacuous positive Hermitian witness with nonzero `Z`, exercising `Dual`,
`isHermitian_slack_of_dual`, and `lo_dim`, alongside a Hermitian operator `Q = 0` that admits
`Primal` while rejecting `Dual 8 0 0`. -/
example :
    let Q : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := (1 - 1 / 100000 : ℝ) • 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := (1 / 100000 : ℝ) • 1
    Dual 1 Q Z ∧
      Z ≠ 0 ∧
      (slack Q Z).IsHermitian ∧
      1 ≤ stretch 1 Q Z ∧
      Primal 8 (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 1 ∧
      ¬ Dual 8 (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 0 := by
  intro Q Z
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  have hZ_psd : Z.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hslack : slack Q Z = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [slack, Q, Z]
  have hceil1 : flatDim 1 1 = 1 := by
    rw [flatDim]
    norm_num
  have hDual : Dual 1 Q Z := by
    refine ⟨hQ_herm, hZ_psd, ?_⟩
    rw [hslack, CFC.posPart_zero]
    simp only [Z, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
      smul_eq_mul, mul_one, Matrix.trace_zero, add_zero]
    norm_num [dichotomyGap, hceil1, tt]
  have hZ_ne : Z ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [Z] at h00
  have hceil8 : flatDim 1 8 = 1 := by
    rw [flatDim]
    exact Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  have hPrimal0 : Primal 8 (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 1 := by
    refine ⟨Matrix.isHermitian_zero, Matrix.PosSemidef.one, le_rfl, ?_, ?_⟩
    · have htr : Cslib.Quantum.partialTraceLeft
          (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) =
          (2 * (1 : ℕ) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b
        fin_cases a
        fin_cases b
        simp [Cslib.Quantum.partialTraceLeft_apply]
      exact htr.le
    · have htr : ((1 - (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)) * 1).trace = 2 := by
        simp [Fintype.card_prod]
      rw [htr]
      norm_num [dichotomyGap, hceil8, tt]
  have hNotDual0 : ¬ Dual 8 (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 0 := by
    intro hD
    have hsm := hD.small
    have hsl : slack (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) 0 = 1 := by
      simp [slack]
    have hpos1 : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ)⁺ = 1 :=
      (CFC.posPart_eq_self _).mpr (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
    rw [hsl, hpos1] at hsm
    simp only [Matrix.trace_zero, mul_zero, zero_add, Matrix.trace_one, Fintype.card_prod,
      Fintype.card_fin, mul_one, Nat.cast_ofNat] at hsm
    norm_num [dichotomyGap, hceil8, tt] at hsm
  exact ⟨hDual, hZ_ne, isHermitian_slack_of_dual hDual,
    (lo_dim one_pos one_pos hDual).2.2.1, hPrimal0, hNotDual0⟩

end CslibFrontierTests.CoarseDichotomy
