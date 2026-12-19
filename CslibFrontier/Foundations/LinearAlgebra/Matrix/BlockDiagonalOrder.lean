/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, block-diagonal matrix order)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block

/-!
# Loewner order on block-diagonal matrices

Positivity (semidefinite or definite) of each block over any `RCLike` field implies positivity of
the block diagonal. Consequently
block diagonalization is monotone for the pointwise Loewner order.
-/

public section

namespace Matrix

open scoped ComplexOrder MatrixOrder

/-- The block diagonal of two positive semidefinite matrices is positive semidefinite. -/
theorem fromBlocks_posSemidef_diagonal {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [Finite ι] [Finite κ]
    (X : Matrix ι ι R) (Y : Matrix κ κ R)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : (fromBlocks X 0 0 Y).PosSemidef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · change (fromBlocks X 0 0 Y)ᴴ = _
    rw [fromBlocks_conjTranspose, hX.isHermitian.eq, hY.isHermitian.eq, conjTranspose_zero,
      conjTranspose_zero]
  · intro v
    simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    exact add_nonneg (hX.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
      (hY.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

/-- The block diagonal of two positive definite matrices is positive definite. -/
theorem fromBlocks_posDef_diagonal {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [IsOrderedAddMonoid R] [Finite ι] [Finite κ]
    (X : Matrix ι ι R) (Y : Matrix κ κ R)
    (hX : X.PosDef) (hY : Y.PosDef) : (fromBlocks X 0 0 Y).PosDef := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv => ?_⟩
  · change (fromBlocks X 0 0 Y)ᴴ = _
    rw [fromBlocks_conjTranspose, hX.isHermitian.eq, hY.isHermitian.eq, conjTranspose_zero,
      conjTranspose_zero]
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, dotProduct,
      Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases hl : v ∘ Sum.inl = 0
    · have hr : v ∘ Sum.inr ≠ 0 := fun hr => hv (funext fun i => by
        cases i with
        | inl a => exact congrFun hl a
        | inr b => exact congrFun hr b)
      exact add_pos_of_nonneg_of_pos (hX.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl))
        (hY.dotProduct_mulVec_pos hr)
    · exact add_pos_of_pos_of_nonneg (hX.dotProduct_mulVec_pos hl)
        (hY.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

variable {ι α 𝕜 : Type*} [Finite ι] [Finite α] [DecidableEq α] [RCLike 𝕜]

/-- A block diagonal of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_blockDiagonal {A : α → Matrix ι ι 𝕜} (hA : ∀ a, (A a).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite α
  choose B hB using fun a => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA a).nonneg
  have h : blockDiagonal A = (blockDiagonal B)ᴴ * blockDiagonal B := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hB)
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

/-- A comparison in each block implies a comparison of the full matrices. -/
theorem blockDiagonal_mono {A B : α → Matrix ι ι 𝕜} (h : ∀ a, A a ≤ B a) :
    blockDiagonal A ≤ blockDiagonal B := by
  rw [Matrix.le_iff, ← blockDiagonal_sub]
  exact posSemidef_blockDiagonal fun a => Matrix.le_iff.mp (h a)

end Matrix

namespace Cslib.ForMathlib.Matrix

open scoped ComplexOrder MatrixOrder

/-- A block diagonal of positive definite matrices is positive definite. -/
theorem posDef_blockDiagonal {ι α 𝕜 : Type*} [Finite ι] [Finite α] [DecidableEq α] [RCLike 𝕜]
    {A : α → _root_.Matrix ι ι 𝕜} (hA : ∀ a, (A a).PosDef) :
    (_root_.Matrix.blockDiagonal A).PosDef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite α
  refine (_root_.Matrix.posSemidef_blockDiagonal fun a =>
    (hA a).posSemidef).posDef_iff_isUnit.mpr ?_
  rw [_root_.Matrix.isUnit_iff_isUnit_det, _root_.Matrix.det_blockDiagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => (hA a).det_pos.ne'

end Cslib.ForMathlib.Matrix
