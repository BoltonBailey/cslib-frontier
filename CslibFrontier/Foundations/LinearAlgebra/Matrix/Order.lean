/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, matrix Loewner order)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order

/-!
# Loewner order on matrices

Multiplication by a nonnegative rational is monotone for the matrix order
(`MatrixOrder.instPosSMulMonoNNRat`), letting uniform averages use the Loewner order with the usual
scalar action on matrices. Also provides upward closure of positive definiteness
(`Cslib.ForMathlib.Matrix.posDef_of_le`), operator antitonicity of inversion on positive
definite matrices (`Cslib.ForMathlib.Matrix.inv_le_inv_of_le`), and Loewner congruence monotonicity
(`Cslib.ForMathlib.Matrix.conj_le_conj`) over any `[RCLike 𝕜]`.

## Main results

* `MatrixOrder.instPosSMulMonoNNRat`: nonnegative rational scaling preserves the Loewner order.
* `Cslib.ForMathlib.Matrix.posDef_of_le`: positive definiteness is upward-closed in the Loewner
  order.
* `Cslib.ForMathlib.Matrix.inv_le_inv_of_le`: `A.PosDef` and `A ≤ B` implies `B⁻¹ ≤ A⁻¹`.
* `Cslib.ForMathlib.Matrix.conj_le_conj`: `A ≤ B` implies `Cᴴ * A * C ≤ Cᴴ * B * C`.
-/

public section

namespace MatrixOrder

open scoped ComplexOrder MatrixOrder

/-- Nonnegative rational scaling preserves the Loewner order. -/
scoped instance instPosSMulMonoNNRat {n 𝕜 : Type*} [RCLike 𝕜] :
    PosSMulMono ℚ≥0 (Matrix n n 𝕜) :=
  .of_smul_nonneg fun q _ M hM => by
    rw [← NNRat.cast_smul_eq_nnqsmul 𝕜, Matrix.nonneg_iff_posSemidef]
    have hq : 0 ≤ (q : 𝕜) := by
      rw [← RCLike.ofReal_nnratCast (K := 𝕜), RCLike.ofReal_nonneg]
      exact q.cast_nonneg
    exact (Matrix.nonneg_iff_posSemidef.mp hM).smul hq

end MatrixOrder

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped ComplexOrder MatrixOrder

/-- Positive definiteness is upward-closed in the Loewner order. -/
theorem posDef_of_le {n 𝕜 : Type*} [RCLike 𝕜] {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) :
    B.PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hAB)

/-- Operator antitonicity of matrix inversion on positive definite matrices:
if `0 ≺ A` and `A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem inv_le_inv_of_le {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hAB : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let : Invertible A := hA.isUnit.invertible
  have hB : B.PosDef := posDef_of_le hA hAB
  let : Invertible B := hB.isUnit.invertible
  have hblkA : (fromBlocks A (1 : Matrix n n 𝕜) 1 A⁻¹).PosSemidef := by
    simpa only [conjTranspose_one] using (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) A⁻¹ hA).mpr <| by
      simp only [conjTranspose_one, one_mul, mul_one, sub_self, PosSemidef.zero]
  have hblkdiff : (fromBlocks (B - A) (0 : Matrix n n 𝕜) 0 0).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change (fromBlocks (B - A) (0 : Matrix n n 𝕜) 0 0)ᴴ = _
      rw [fromBlocks_conjTranspose, (Matrix.le_iff.mp hAB).isHermitian.eq, conjTranspose_zero]
    · simpa only [fromBlocks_mulVec, zero_mulVec, add_zero, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Pi.star_apply, Function.comp_apply] using
        (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg (v ∘ Sum.inl)
  have hblkB : (fromBlocks B (1 : Matrix n n 𝕜) 1 A⁻¹).PosSemidef := by
    simpa only [fromBlocks_add, add_sub_cancel, add_zero] using hblkA.add hblkdiff
  have hres := (PosDef.fromBlocks₁₁ (1 : Matrix n n 𝕜) A⁻¹ hB).mp <| by
    simpa only [conjTranspose_one] using hblkB
  simp only [conjTranspose_one, one_mul, mul_one] at hres
  exact Matrix.le_iff.mpr hres

/-- Congruence by `Cᴴ * · * C` preserves the Loewner order:
if `A ≤ B`, then `Cᴴ * A * C ≤ Cᴴ * B * C`. -/
theorem conj_le_conj {n m 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {A B : Matrix n n 𝕜}
    (hAB : A ≤ B) (C : Matrix n m 𝕜) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  rw [Matrix.le_iff] at hAB ⊢
  have heq : Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact hAB.conjTranspose_mul_mul_same C

end Cslib.ForMathlib.Matrix
