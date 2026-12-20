/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, positive-definite block LDL and Schur complements)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Positive-definite block LDL factorization and Schur complements

Every real positive-definite block matrix `Ω` on `ι ⊕ κ` admits a unique block `LDLᵀ`
factorization `Ω = blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ` with `A = Ω.toBlocks₁₁`,
regression matrix `X = blockRegr Ω = Ω₁₁⁻¹ Ω₁₂`, and Schur complement
`D = schurComplement Ω = Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂`. More generally, for an injective block inclusion
`e : κ → ι`, the block Schur complement `blockSchur e Ω = (Ω⁻¹.submatrix e e)⁻¹` equals
`schurComplement` when `e = Sum.inr`, minimizes the quadratic form `v ⬝ᵥ Ω *ᵥ v` over all `v`
with `v ∘ e = w`, is monotone in the Loewner order, satisfies the block-compression inequality
(with equality when the complementary block is preserved), and satisfies the shear-extension
identities.

Adapted natively to Mathlib's `Matrix.PosDef` and `MatrixOrder` from `anthropics/formal-math`
(commit `6bb031d7`, Paper 4, §2.3, equations (2.2)–(2.3) and Lemma 2.6(a)–(c)).

## Main definitions

* `Cslib.ForMathlib.Matrix.blockShear`: lower-block unitriangular shear `fromBlocks 1 0 Xᵀ 1`.
* `Cslib.ForMathlib.Matrix.blockRegr`: block regression matrix `Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂`.
* `Cslib.ForMathlib.Matrix.schurComplement`: Schur complement `Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂` of the
  top-left block.
* `Cslib.ForMathlib.Matrix.blockSchur`: Schur complement `(Ω⁻¹.submatrix e e)⁻¹` onto an injected
  index block `e`.

## Main results

* `Cslib.ForMathlib.Matrix.blockLDL_eq`, `Cslib.ForMathlib.Matrix.blockLDL_unique`: existence and
  uniqueness of the block `LDLᵀ` factorization.
* `Cslib.ForMathlib.Matrix.posSemidef_schurComplement`,
  `Cslib.ForMathlib.Matrix.posDef_schurComplement`, `Cslib.ForMathlib.Matrix.posDef_blockSchur`:
  positive (semi)definiteness of Schur complements.
* `Cslib.ForMathlib.Matrix.blockSchur_inr_eq_schurComplement`,
  `Cslib.ForMathlib.Matrix.blockSchur_eq_schurComplement`: agreement of `blockSchur` with
  `schurComplement`.
* `Cslib.ForMathlib.Matrix.isLeast_quad_blockSchur`, `Cslib.ForMathlib.Matrix.le_blockSchur_iff`:
  variational characterization of `blockSchur`.
* `Cslib.ForMathlib.Matrix.blockSchur_mono`: Loewner monotonicity of `blockSchur`.
* `Cslib.ForMathlib.Matrix.blockSchur_compress`: compression inequality and equality criterion for
  `blockSchur`.
* `Cslib.ForMathlib.Matrix.blockSchur_shear_extension`: block-shear extension identities for
  `blockSchur`.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped MatrixOrder

section BlockShear

variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R]

/-- The lower-block unitriangular shear `fromBlocks 1 0 Xᵀ 1` acting as
`(y₁, y₂) ↦ (y₁, y₂ + Xᵀ y₁)`. -/
@[expose] def blockShear (X : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks 1 0 Xᵀ 1

@[simp]
theorem blockShear_zero : blockShear (0 : Matrix ι κ R) = 1 := by
  simp [blockShear, fromBlocks_one]

variable [Fintype ι] [Fintype κ]

theorem blockShear_mul (X Y : Matrix ι κ R) :
    blockShear X * blockShear Y = blockShear (X + Y) := by
  simp only [blockShear, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, transpose_add, add_comm]

theorem blockShear_mul_neg (X : Matrix ι κ R) :
    blockShear X * blockShear (-X) = 1 := by
  rw [blockShear_mul, add_neg_cancel, blockShear_zero]

theorem blockShear_neg_mul (X : Matrix ι κ R) :
    blockShear (-X) * blockShear X = 1 := by
  rw [blockShear_mul, neg_add_cancel, blockShear_zero]

theorem isUnit_blockShear (X : Matrix ι κ R) : IsUnit (blockShear X) :=
  isUnit_fromBlocks_zero₁₂.mpr ⟨isUnit_one, isUnit_one⟩

theorem blockShear_conj (X : Matrix ι κ R) (A : Matrix ι ι R) (D : Matrix κ κ R) :
    blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ =
      fromBlocks A (A * X) (Xᵀ * A) (Xᵀ * A * X + D) := by
  simp only [blockShear, fromBlocks_transpose, transpose_one, transpose_zero, transpose_transpose,
    fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add]

theorem inv_blockShear_conj (X : Matrix ι κ R)
    {A : Matrix ι ι R} {D : Matrix κ κ R} (hA : IsUnit A.det) (hD : IsUnit D.det) :
    (blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ)⁻¹ =
      (blockShear (-X))ᵀ * fromBlocks A⁻¹ 0 0 D⁻¹ * blockShear (-X) := by
  have h1 : (blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ) *
      ((blockShear (-X))ᵀ * fromBlocks A⁻¹ 0 0 D⁻¹ * blockShear (-X)) = 1 := by
    have htr : (blockShear X)ᵀ * (blockShear (-X))ᵀ = 1 := by
      rw [← transpose_mul, blockShear_neg_mul, transpose_one]
    calc
      blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ *
          ((blockShear (-X))ᵀ * fromBlocks A⁻¹ 0 0 D⁻¹ * blockShear (-X))
          = blockShear X * (fromBlocks A 0 0 D * ((blockShear X)ᵀ * (blockShear (-X))ᵀ) *
              fromBlocks A⁻¹ 0 0 D⁻¹) * blockShear (-X) := by simp only [Matrix.mul_assoc]
      _ = blockShear X * (fromBlocks A 0 0 D * fromBlocks A⁻¹ 0 0 D⁻¹) * blockShear (-X) := by
            rw [htr, Matrix.mul_one]
      _ = blockShear X * 1 * blockShear (-X) := by
            simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
              mul_nonsing_inv _ hA, mul_nonsing_inv _ hD, fromBlocks_one]
      _ = 1 := by rw [Matrix.mul_one, blockShear_mul_neg]
  exact inv_eq_right_inv h1

end BlockShear

section SchurRing

variable {ι κ ρ R : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [CommRing R]

/-- The block regression matrix `Ω₁₁⁻¹ Ω₁₂`. -/
@[expose] noncomputable def blockRegr [DecidableEq ι] (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    Matrix ι κ R :=
  Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

/-- The Schur complement `Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂` of the top-left block. -/
@[expose] noncomputable def schurComplement [DecidableEq ι] (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    Matrix κ κ R :=
  Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

/-- The Schur complement `(Ω⁻¹.submatrix e e)⁻¹` onto the block selected by `e : κ → ι`. -/
@[expose] noncomputable def blockSchur [DecidableEq ι] [DecidableEq κ] (e : κ → ι)
    (Ω : Matrix ι ι R) : Matrix κ κ R :=
  (Ω⁻¹.submatrix e e)⁻¹

theorem blockSchur_submatrix [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (Ω : Matrix ι ι R) (σ : ρ ≃ ι) (e : κ → ρ) :
    blockSchur e (Ω.submatrix σ σ) = blockSchur (σ ∘ e) Ω := by
  simp only [blockSchur, inv_submatrix_equiv, submatrix_submatrix]

theorem blockSchur_comp_equiv [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    (e : κ → ι) (Ω : Matrix ι ι R) (σ : ρ ≃ κ) :
    blockSchur (e ∘ σ) Ω = (blockSchur e Ω).submatrix σ σ := by
  simp only [blockSchur, ← inv_submatrix_equiv, submatrix_submatrix]

omit [Fintype κ] in
theorem blockRegr_smul [DecidableEq ι] {c : R} (hc : IsUnit c) (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    blockRegr (c • Ω) = blockRegr Ω := by
  let _ : Invertible c := hc.invertible
  have hi : (c • Ω.toBlocks₁₁)⁻¹ = ⅟c • Ω.toBlocks₁₁⁻¹ := by
    by_cases hdet : IsUnit Ω.toBlocks₁₁.det
    · exact Matrix.inv_smul (A := Ω.toBlocks₁₁) c hdet
    · have hcdet : ¬IsUnit (c • Ω.toBlocks₁₁).det := by
        rw [det_smul, IsUnit.mul_iff]
        exact fun h => hdet h.2
      rw [nonsing_inv_apply_not_isUnit _ hdet, nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]
  change (c • Ω.toBlocks₁₁)⁻¹ * (c • Ω.toBlocks₁₂) = _
  rw [hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invOf_mul_self, one_smul]
  rfl

omit [Fintype κ] in
theorem schurComplement_smul [DecidableEq ι] {c : R} (hc : IsUnit c)
    (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    schurComplement (c • Ω) = c • schurComplement Ω := by
  change c • Ω.toBlocks₂₂ - (c • Ω.toBlocks₂₁) * (c • Ω.toBlocks₁₁)⁻¹ * (c • Ω.toBlocks₁₂) = _
  rw [Matrix.mul_assoc (c • Ω.toBlocks₂₁), show (c • Ω.toBlocks₁₁)⁻¹ * (c • Ω.toBlocks₁₂) =
      blockRegr (c • Ω) from rfl, blockRegr_smul hc, blockRegr, ← Matrix.mul_assoc,
    Matrix.smul_mul, Matrix.smul_mul, ← smul_sub]
  rfl

theorem eq_blockShear_conj [DecidableEq ι] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R}
    (hSymm : Ω.IsSymm) (h11 : IsUnit Ω.toBlocks₁₁.det) :
    Ω = blockShear (blockRegr Ω) * fromBlocks Ω.toBlocks₁₁ 0 0 (schurComplement Ω) *
      (blockShear (blockRegr Ω))ᵀ := by
  have h11T : Ω.toBlocks₁₁ᵀ = Ω.toBlocks₁₁ := hSymm.submatrix Sum.inl
  have h12T : Ω.toBlocks₁₂ᵀ = Ω.toBlocks₂₁ := by
    ext i j
    exact hSymm.apply _ _
  rw [blockShear_conj, blockRegr, schurComplement, transpose_mul, transpose_nonsing_inv, h11T, h12T,
    mul_nonsing_inv_cancel_left _ _ h11, nonsing_inv_mul_cancel_right _ _ h11, ← Matrix.mul_assoc,
    add_sub_cancel, fromBlocks_toBlocks]

theorem eq_of_blockShear_conj [DecidableEq ι] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R}
    {X : Matrix ι κ R} {A : Matrix ι ι R} {D : Matrix κ κ R} (h11 : IsUnit Ω.toBlocks₁₁.det)
    (h : Ω = blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ) :
    A = Ω.toBlocks₁₁ ∧ X = blockRegr Ω ∧ D = schurComplement Ω := by
  rw [blockShear_conj] at h
  subst h
  rw [toBlocks_fromBlocks₁₁] at h11
  simp [blockRegr, schurComplement, nonsing_inv_mul_cancel_left _ _ h11, Matrix.mul_assoc]

theorem det_eq_mul_det_schurComplement [DecidableEq ι] [DecidableEq κ]
    {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R} (h11 : IsUnit Ω.toBlocks₁₁.det) :
    Ω.det = Ω.toBlocks₁₁.det * (schurComplement Ω).det := by
  let _ := Ω.toBlocks₁₁.invertibleOfIsUnitDet h11
  rw [schurComplement, ← invOf_eq_nonsing_inv, ← det_fromBlocks₁₁, fromBlocks_toBlocks]

theorem inv_schurComplement [DecidableEq ι] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R}
    (h11 : IsUnit Ω.toBlocks₁₁.det) (hS : IsUnit (schurComplement Ω).det) :
    (schurComplement Ω)⁻¹ = Ω⁻¹.submatrix Sum.inr Sum.inr := by
  let _ := Ω.toBlocks₁₁.invertibleOfIsUnitDet h11
  have hΩ : IsUnit (fromBlocks Ω.toBlocks₁₁ Ω.toBlocks₁₂ Ω.toBlocks₂₁ Ω.toBlocks₂₂).det := by
    rw [fromBlocks_toBlocks, det_eq_mul_det_schurComplement h11]
    exact h11.mul hS
  let _ := (fromBlocks Ω.toBlocks₁₁ Ω.toBlocks₁₂ Ω.toBlocks₂₁ Ω.toBlocks₂₂).invertibleOfIsUnitDet hΩ
  have hS' : IsUnit (Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * ⅟Ω.toBlocks₁₁ * Ω.toBlocks₁₂).det := by
    rwa [invOf_eq_nonsing_inv]
  let _ := (Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * ⅟Ω.toBlocks₁₁ * Ω.toBlocks₁₂).invertibleOfIsUnitDet hS'
  have hinv := invOf_fromBlocks₁₁_eq Ω.toBlocks₁₁ Ω.toBlocks₁₂ Ω.toBlocks₂₁ Ω.toBlocks₂₂
  rw [invOf_eq_nonsing_inv, fromBlocks_toBlocks] at hinv
  ext i j
  simp [schurComplement, hinv, invOf_eq_nonsing_inv]

theorem blockSchur_inr_eq_schurComplement [DecidableEq ι] [DecidableEq κ]
    {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R} (h11 : IsUnit Ω.toBlocks₁₁.det) (hΩ : IsUnit Ω.det) :
    blockSchur Sum.inr Ω = schurComplement Ω := by
  have hS : IsUnit (schurComplement Ω).det :=
    isUnit_of_mul_isUnit_right (det_eq_mul_det_schurComplement h11 ▸ hΩ)
  rw [blockSchur, ← inv_schurComplement h11 hS, nonsing_inv_nonsing_inv _ hS]

theorem quad_eq_add_quad_schurComplement [DecidableEq ι] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) R}
    (hSymm : Ω.IsSymm) (h11 : IsUnit Ω.toBlocks₁₁.det) (v : ι ⊕ κ → R) :
    v ⬝ᵥ Ω *ᵥ v =
      (v ∘ Sum.inl + blockRegr Ω *ᵥ (v ∘ Sum.inr)) ⬝ᵥ
        Ω.toBlocks₁₁ *ᵥ (v ∘ Sum.inl + blockRegr Ω *ᵥ (v ∘ Sum.inr)) +
      (v ∘ Sum.inr) ⬝ᵥ schurComplement Ω *ᵥ (v ∘ Sum.inr) := by
  let _ : StarRing R := starRingOfComm
  let _ : TrivialStar R := ⟨fun _ => rfl⟩
  let _ := Ω.toBlocks₁₁.invertibleOfIsUnitDet h11
  have h21 : Ω.toBlocks₁₂ᴴ = Ω.toBlocks₂₁ := Matrix.ext fun i j => hSymm.apply _ _
  have h11H : Ω.toBlocks₁₁.IsHermitian := hSymm.submatrix Sum.inl
  have h := schur_complement_eq₁₁ (A := Ω.toBlocks₁₁) Ω.toBlocks₁₂ Ω.toBlocks₂₂
    (v ∘ Sum.inl) (v ∘ Sum.inr) h11H
  simpa only [blockRegr, schurComplement, h21, fromBlocks_toBlocks, Sum.elim_comp_inl_inr,
    dotProduct_mulVec, star_trivial] using h

end SchurRing

section PosDefSchur

variable {ι κ ι' κ' ρ : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype ρ]

/-- Existence of the block `LDLᵀ` factorization for a real positive-definite block matrix
(Paper 4, §2.3, equation (2.2)). -/
theorem blockLDL_eq [DecidableEq ι] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hΩ : Ω.PosDef) :
    Ω = blockShear (blockRegr Ω) * fromBlocks Ω.toBlocks₁₁ 0 0 (schurComplement Ω) *
      (blockShear (blockRegr Ω))ᵀ :=
  eq_blockShear_conj hΩ.isHermitian.isSymm (hΩ.submatrix Sum.inl_injective).det_pos.ne'.isUnit

/-- Uniqueness of the block `LDLᵀ` factorization (Paper 4, §2.3, equation (2.2)). -/
theorem blockLDL_unique [DecidableEq ι] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hΩ : Ω.PosDef) {X : Matrix ι κ ℝ} {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ}
    (h : Ω = blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ) :
    A = Ω.toBlocks₁₁ ∧ X = blockRegr Ω ∧ D = schurComplement Ω :=
  eq_of_blockShear_conj (hΩ.submatrix Sum.inl_injective).det_pos.ne'.isUnit h

/-- Positive definiteness is preserved by `blockSchur`. -/
theorem posDef_blockSchur [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (blockSchur e Ω).PosDef :=
  (hΩ.inv.submatrix he).inv

/-- Positive semidefiniteness is preserved by `schurComplement` when the top-left block is
positive definite. -/
theorem posSemidef_schurComplement {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosSemidef) (h11 : Ω.toBlocks₁₁.PosDef) :
    (schurComplement Ω).PosSemidef := by
  let _ := Ω.toBlocks₁₁.invertibleOfIsUnitDet h11.det_pos.ne'.isUnit
  have h21 : Ω.toBlocks₁₂ᴴ = Ω.toBlocks₂₁ := by
    ext i j
    exact hΩ.isHermitian.isSymm.apply _ _
  rw [schurComplement, ← h21]
  refine (PosDef.fromBlocks₁₁ Ω.toBlocks₁₂ Ω.toBlocks₂₂ h11).mp ?_
  rwa [h21, fromBlocks_toBlocks]

/-- Positive definiteness is preserved by `schurComplement`. -/
theorem posDef_schurComplement {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) :
    (schurComplement Ω).PosDef := by
  let _ := Fintype.ofFinite κ
  classical
  rw [← blockSchur_inr_eq_schurComplement
    (hΩ.submatrix Sum.inl_injective).det_pos.ne'.isUnit hΩ.det_pos.ne'.isUnit]
  exact posDef_blockSchur Sum.inr_injective hΩ

theorem inv_blockSchur [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    (blockSchur e Ω)⁻¹ = Ω⁻¹.submatrix e e :=
  nonsing_inv_nonsing_inv _ (hΩ.inv.submatrix he).det_pos.ne'.isUnit

theorem blockSchur_comp [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    {e : κ → ι} (he : e.Injective) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (e' : ρ → κ) :
    blockSchur e' (blockSchur e Ω) = blockSchur (e ∘ e') Ω := by
  rw [blockSchur, inv_blockSchur he hΩ, submatrix_submatrix, blockSchur]

theorem blockSchur_eq_schurComplement [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (σ : ρ ⊕ κ ≃ ι) :
    blockSchur (σ ∘ Sum.inr) Ω = schurComplement (Ω.submatrix σ σ) := by
  have h := hΩ.submatrix σ.injective
  rw [← blockSchur_submatrix Ω σ Sum.inr,
    blockSchur_inr_eq_schurComplement
      (h.submatrix Sum.inl_injective).det_pos.ne'.isUnit h.det_pos.ne'.isUnit]

private theorem isLeast_quad_schurComplement [DecidableEq ι] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hΩ : Ω.PosDef) (w : κ → ℝ) :
    IsLeast {x | ∃ v : ι ⊕ κ → ℝ, v ∘ Sum.inr = w ∧ x = v ⬝ᵥ Ω *ᵥ v}
      (w ⬝ᵥ schurComplement Ω *ᵥ w) := by
  have h11 := hΩ.submatrix Sum.inl_injective
  have key := quad_eq_add_quad_schurComplement hΩ.isHermitian.isSymm h11.det_pos.ne'.isUnit
  refine ⟨⟨Sum.elim (-(blockRegr Ω *ᵥ w)) w, rfl, ?_⟩, ?_⟩
  · rw [key]
    simp [dotProduct]
  · rintro _ ⟨v, rfl, rfl⟩
    rw [key]
    have hnn := h11.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl + blockRegr Ω *ᵥ (v ∘ Sum.inr))
    simp only [star_trivial] at hnn
    exact le_add_of_nonneg_left hnn

/-- Variational characterization of the block Schur complement (Paper 4, §2.3, equation (2.3)):
`wᵀ Sch_e(Ω) w` is the minimum of `vᵀ Ω v` over all `v` agreeing with `w` on the block `e`. -/
theorem isLeast_quad_blockSchur [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (w : κ → ℝ) :
    IsLeast {x | ∃ v : ι → ℝ, v ∘ e = w ∧ x = v ⬝ᵥ Ω *ᵥ v} (w ⬝ᵥ blockSchur e Ω *ᵥ w) := by
  let σ : {i : ι // i ∉ Set.range e} ⊕ κ ≃ ι :=
    ((Equiv.refl _).sumCongr (Equiv.ofInjective e he)).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl (Set.range e)))
  have hσr : σ ∘ Sum.inr = e := rfl
  have h := isLeast_quad_schurComplement (hΩ.submatrix σ.injective) w
  rw [← blockSchur_eq_schurComplement hΩ σ, hσr] at h
  have hquad (v : ι → ℝ) : (v ∘ σ) ⬝ᵥ (Ω.submatrix σ σ) *ᵥ (v ∘ σ) = v ⬝ᵥ Ω *ᵥ v := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
    have hinner : ∀ a, (∑ b, Ω (σ a) (σ b) * v (σ b)) = ∑ j, Ω (σ a) j * v j := fun a =>
      Equiv.sum_comp σ fun j => Ω (σ a) j * v j
    simp_rw [hinner]
    exact Equiv.sum_comp σ fun i => v i * ∑ j, Ω i j * v j
  convert h using 1
  ext x
  refine ⟨fun ⟨v, hv, hx⟩ => ⟨v ∘ σ, hv, hx.trans (hquad v).symm⟩,
    fun ⟨v, hv, hx⟩ => ⟨v ∘ σ.symm, ?_, ?_⟩⟩
  · ext b
    have := congrFun hv b
    simpa [Function.comp_apply, ← hσr] using this
  · rw [hx, ← hquad (v ∘ σ.symm)]
    have hcomp : (v ∘ σ.symm) ∘ σ = v := by
      ext a
      simp
    rw [hcomp]

/-- Projection onto a block Schur complement does not increase the quadratic form. -/
theorem quad_blockSchur_le [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (v : ι → ℝ) :
    (v ∘ e) ⬝ᵥ blockSchur e Ω *ᵥ (v ∘ e) ≤ v ⬝ᵥ Ω *ᵥ v :=
  (isLeast_quad_blockSchur he hΩ (v ∘ e)).2 ⟨v, rfl, rfl⟩

private theorem quad_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) (v : ι → ℝ) :
    v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v := by
  have hnn := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  exact hnn

private theorem le_of_quad_le {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ v : ι → ℝ, v ⬝ᵥ A *ᵥ v ≤ v ⬝ᵥ B *ᵥ v) : A ≤ B := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, hB.eq, hA.eq]
  · simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h v

/-- Loewner characterization of `G ≤ blockSchur e Ω` via the quadratic form of `Ω`. -/
theorem le_blockSchur_iff [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) {G : Matrix κ κ ℝ} (hG : G.IsSymm) :
    G ≤ blockSchur e Ω ↔ ∀ v : ι → ℝ, (v ∘ e) ⬝ᵥ G *ᵥ (v ∘ e) ≤ v ⬝ᵥ Ω *ᵥ v := by
  refine ⟨fun h v => (quad_mono h (v ∘ e)).trans (quad_blockSchur_le he hΩ v),
    fun h => le_of_quad_le hG (posDef_blockSchur he hΩ).isHermitian.isSymm fun w => ?_⟩
  obtain ⟨v, rfl, hv⟩ := (isLeast_quad_blockSchur he hΩ w).1
  exact hv ▸ h v

/-- Loewner monotonicity of the block Schur complement (Paper 4, §2.3, Lemma 2.6(a)). -/
theorem blockSchur_mono [DecidableEq ι] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    {Ω Ω' : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (h : Ω ≤ Ω') :
    blockSchur e Ω ≤ blockSchur e Ω' := by
  have hΩ' : Ω'.PosDef := by
    have hpsd : (Ω' - Ω).PosSemidef := Matrix.le_iff.mp h
    have hadd : Ω' = Ω + (Ω' - Ω) := (add_sub_cancel Ω Ω').symm
    rw [hadd]
    exact hΩ.add_posSemidef hpsd
  exact (le_blockSchur_iff he hΩ' (posDef_blockSchur he hΩ).isHermitian.isSymm).mpr fun v =>
    (quad_blockSchur_le he hΩ v).trans (quad_mono h v)

private theorem quad_mul_mul_transpose {A : Matrix ι ι ℝ} (E : Matrix ι' ι ℝ) (v : ι' → ℝ) :
    v ⬝ᵥ (E * A * Eᵀ) *ᵥ v = (v ᵥ* E) ⬝ᵥ A *ᵥ (v ᵥ* E) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec, mulVec_transpose]

/-- Compression inequality and equality criterion for the block Schur complement
(Paper 4, §2.3, Lemma 2.6(b)). -/
theorem blockSchur_compress [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    {e : κ → ι} (he : e.Injective) {e' : κ' → ι'} (he' : e'.Injective)
    {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) (E : Matrix ι' ι ℝ)
    (hE : Function.Injective (· ᵥ* E)) (hZero : ∀ a ∉ Set.range e', ∀ b, E a (e b) = 0) :
    E.submatrix e' e * blockSchur e Ω * (E.submatrix e' e)ᵀ ≤ blockSchur e' (E * Ω * Eᵀ) ∧
      ((∀ u : ι → ℝ, u ∘ e = 0 → ∃ v : ι' → ℝ, v ∘ e' = 0 ∧ v ᵥ* E = u) →
        E.submatrix e' e * blockSchur e Ω * (E.submatrix e' e)ᵀ = blockSchur e' (E * Ω * Eᵀ)) := by
  have hΩ' : (E * Ω * Eᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hΩ.mul_mul_conjTranspose_same hE
  have hSymm : (E.submatrix e' e * blockSchur e Ω * (E.submatrix e' e)ᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      (posDef_blockSchur he hΩ).isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hkey (v : ι' → ℝ) : (v ∘ e') ᵥ* E.submatrix e' e = (v ᵥ* E) ∘ e := by
    ext b
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e'))]
    · rw [Finset.sum_image fun _ _ _ _ h => he' h]
    · intro a _ ha
      have hna : a ∉ Set.range e' := fun ⟨c, hc⟩ =>
        ha (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
      rw [hZero a hna b, mul_zero]
  have hle : E.submatrix e' e * blockSchur e Ω * (E.submatrix e' e)ᵀ ≤
      blockSchur e' (E * Ω * Eᵀ) :=
    (le_blockSchur_iff he' hΩ' hSymm).mpr fun v => by
      rw [quad_mul_mul_transpose, quad_mul_mul_transpose, hkey]
      exact quad_blockSchur_le he hΩ (v ᵥ* E)
  refine ⟨hle, fun hSurj => le_antisymm hle
    (le_of_quad_le (posDef_blockSchur he' hΩ').isHermitian.isSymm hSymm fun w => ?_)⟩
  let v₀ : ι' → ℝ := Function.extend e' w 0
  have hv₀ : v₀ ∘ e' = w := funext fun c => he'.extend_apply w 0 c
  obtain ⟨u, hu, hqu⟩ := (isLeast_quad_blockSchur he hΩ ((v₀ ∘ e') ᵥ* E.submatrix e' e)).1
  have hdiff : (u - v₀ ᵥ* E) ∘ e = 0 := by
    rw [Pi.sub_comp, hu, hkey, sub_self]
  obtain ⟨v, hv, hve⟩ := hSurj (u - v₀ ᵥ* E) hdiff
  have hstep := quad_blockSchur_le he' hΩ' (v₀ + v)
  rw [quad_mul_mul_transpose, add_vecMul, hve, add_sub_cancel, Pi.add_comp, hv, add_zero, ← hqu,
    ← quad_mul_mul_transpose, hv₀] at hstep
  exact hstep

/-- Block-shear extension identities (Paper 4, §2.3, Lemma 2.6(c)): for
`Ω = blockShear X * fromBlocks (e ^ 2 • 1) 0 0 Ω₀ * (blockShear X)ᵀ` where `X = fromCols x 0`
is supported on the second block, the compression to `κ ⊕ ρ` is `Ω₀ + e ^ 2 • (Xᵀ * X)`,
every Schur complement inside `κ ⊕ ρ` agrees with `Ω₀`, and the Schur complement onto `ι` is
`((e ^ 2)⁻¹ • 1 + x * (blockSchur Sum.inl Ω₀)⁻¹ * xᵀ)⁻¹`. -/
theorem blockSchur_shear_extension [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
    {Ω₀ : Matrix (κ ⊕ ρ) (κ ⊕ ρ) ℝ} (hΩ₀ : Ω₀.PosDef) {e : ℝ} (he : e ≠ 0) (x : Matrix ι κ ℝ) :
    let X : Matrix ι (κ ⊕ ρ) ℝ := fromCols x 0
    let Ω : Matrix (ι ⊕ (κ ⊕ ρ)) (ι ⊕ (κ ⊕ ρ)) ℝ :=
      blockShear X * fromBlocks (e ^ 2 • 1) 0 0 Ω₀ * (blockShear X)ᵀ
    Ω.PosDef ∧
      Ω.toBlocks₂₂ = Ω₀ + e ^ 2 • (Xᵀ * X) ∧
      (∀ {α : Type*} [Fintype α] [DecidableEq α] (f : α → κ ⊕ ρ),
        blockSchur (Sum.inr ∘ f) Ω = blockSchur f Ω₀) ∧
      blockSchur Sum.inl Ω = ((e ^ 2)⁻¹ • 1 + x * (blockSchur Sum.inl Ω₀)⁻¹ * xᵀ)⁻¹ := by
  intro X Ω
  have he2 : 0 < e ^ 2 := sq_pos_of_ne_zero he
  have h1 : (e ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul he2
  have hdiag : (fromBlocks (e ^ 2 • (1 : Matrix ι ι ℝ)) 0 0 Ω₀).PosDef :=
    fromBlocks_posDef_diagonal _ _ h1 hΩ₀
  have hΩ : Ω.PosDef := by
    have hinj : Function.Injective (· ᵥ* blockShear X) :=
      vecMul_injective_iff_isUnit.mpr (isUnit_blockShear X)
    simpa [Ω, conjTranspose_eq_transpose_of_trivial] using hdiag.mul_mul_conjTranspose_same hinj
  have h22 : Ω.toBlocks₂₂ = Ω₀ + e ^ 2 • (Xᵀ * X) := by
    simp only [Ω, blockShear_conj, toBlocks_fromBlocks₂₂, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    exact add_comm _ _
  have hinv : Ω⁻¹ = fromBlocks ((e ^ 2)⁻¹ • 1 + X * Ω₀⁻¹ * Xᵀ) (-(X * Ω₀⁻¹))
      (-(Ω₀⁻¹ * Xᵀ)) Ω₀⁻¹ := by
    have h1inv : (e ^ 2 • (1 : Matrix ι ι ℝ))⁻¹ = (e ^ 2)⁻¹ • 1 := by
      let _ : Invertible (e ^ 2) := invertibleOfNonzero he2.ne'
      simpa [invOf_eq_inv] using Matrix.inv_smul (A := (1 : Matrix ι ι ℝ)) (e ^ 2) (by simp)
    rw [show Ω = blockShear X * fromBlocks (e ^ 2 • 1) 0 0 Ω₀ * (blockShear X)ᵀ from rfl,
      inv_blockShear_conj X h1.det_pos.ne'.isUnit hΩ₀.det_pos.ne'.isUnit, h1inv]
    simp only [blockShear, fromBlocks_transpose, transpose_one, transpose_zero, transpose_neg,
      transpose_transpose, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine ⟨hΩ, h22, ?_, ?_⟩
  · intro α _ _ f
    have hsub : Ω⁻¹.submatrix (Sum.inr ∘ f) (Sum.inr ∘ f) = Ω₀⁻¹.submatrix f f := by
      ext i j
      simp [hinv]
    simp only [blockSchur, hsub]
  · have hsub1 : Ω⁻¹.submatrix Sum.inl Sum.inl = (e ^ 2)⁻¹ • 1 + X * Ω₀⁻¹ * Xᵀ := by
      ext i j
      simp [hinv]
    have hX : X * Ω₀⁻¹ * Xᵀ = x * (blockSchur Sum.inl Ω₀)⁻¹ * xᵀ := by
      rw [inv_blockSchur Sum.inl_injective hΩ₀]
      conv_lhs => rw [← fromBlocks_toBlocks Ω₀⁻¹]
      simp only [X, transpose_fromCols, transpose_zero, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      rfl
    simp only [blockSchur, hsub1, hX]

private example :
    let A : Matrix Unit Unit ℝ := (4 : ℝ) • 1
    let X : Matrix Unit Unit ℝ := (1 / 2 : ℝ) • 1
    let D : Matrix Unit Unit ℝ := (4 : ℝ) • 1
    let Ω : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ :=
      blockShear X * fromBlocks A 0 0 D * (blockShear X)ᵀ
    Ω.PosDef ∧ Ω (Sum.inr ()) (Sum.inr ()) = 5 ∧ blockRegr Ω = X ∧
      schurComplement Ω = D ∧ blockSchur Sum.inr Ω = D := by
  intro A X D Ω
  have hA : A.PosDef := PosDef.one.smul (by norm_num)
  have hD : D.PosDef := PosDef.one.smul (by norm_num)
  have hΩ : Ω.PosDef := by
    have hinj : Function.Injective (· ᵥ* blockShear X) :=
      vecMul_injective_iff_isUnit.mpr (isUnit_blockShear X)
    simpa [Ω, conjTranspose_eq_transpose_of_trivial] using
      (fromBlocks_posDef_diagonal _ _ hA hD).mul_mul_conjTranspose_same hinj
  obtain ⟨-, hX, hD'⟩ := blockLDL_unique hΩ rfl
  refine ⟨hΩ, ?_, hX.symm, hD'.symm, (blockSchur_eq_schurComplement hΩ (.refl _)).trans hD'.symm⟩
  simp only [Ω, A, X, D, blockShear_conj, fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_smul,
    Matrix.transpose_smul, transpose_one, Matrix.mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul]
  norm_num

end PosDefSchur

end Cslib.ForMathlib.Matrix
