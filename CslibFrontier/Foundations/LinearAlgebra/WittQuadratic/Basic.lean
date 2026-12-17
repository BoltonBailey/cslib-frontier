/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric Bilinear Pairings, Householder Reflections, and Diagonalization

Foundational matrix-congruence, Householder-reflection, orthogonal-complement, and diagonalization
infrastructure over arbitrary fields (strictly zero-`Real`, zero-`Complex`), supporting Witt
cancellation, Witt isometric extension, hyperbolic decomposition, Cartan–Dieudonné reflections,
Sylvester inertia, and Chevalley–Dickson finite-field quadratic classification.

## Main definitions

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.symmPair`: bilinear pairing `xᵀ A y`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.symmQuad`: quadratic form `xᵀ A x`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsMatCongruent`: matrix congruence `Pᵀ A P = B`
  with invertible `P`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.householderRefl`: Householder reflection across
  `v⊥` for the symmetric form `A`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.matBlockDiag`: block-diagonal direct sum `C ⊕ A`
  reindexed onto `Fin (m + n)`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.orthCompl`: orthogonal complement `U⊥` of a
  subspace `U` with respect to `A`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.IsTotallyIsotropicSubspace`: totally isotropic
  subspace predicate (`symmPair A x y = 0` on `W`).

## Main results

* `Cslib.LinearAlgebra.WittAndCartanDieudonne.isMatCongruent_equiv_and_det`: matrix congruence is
  an equivalence relation preserving symmetry and the square class of the determinant.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.symmQuad_polarization_and_parallelogram`: symmetry,
  parallelogram law, and polarization identity for `symmPair` / `symmQuad`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.householderRefl_spec`: orthogonality, involution,
  determinant `-1`, reflection `v ↦ -v`, and pointwise fixation of `v⊥`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.householderRefl_exchange`: Householder exchange
  mapping `u` to `±v` whenever `symmQuad A u = symmQuad A v ≠ 0`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.exists_isMatCongruent_diagonal`: orthogonal
  diagonalization of every symmetric matrix over fields of characteristic `≠ 2`.
* `Cslib.LinearAlgebra.WittAndCartanDieudonne.finrank_orthCompl`,
  `Cslib.LinearAlgebra.WittAndCartanDieudonne.orthCompl_orthCompl`: dimension formula and double
  orthogonal complement for nondegenerate symmetric forms.

## Implementation notes

* `symmPair`, `symmQuad`, `IsMatCongruent`, `householderRefl`, `matBlockDiag`, `orthCompl`, and
  `IsTotallyIsotropicSubspace` are `@[expose]` so downstream quadratic-form modules and concrete
  finite-field tests can unfold or evaluate them directly.
* `matBlockDiag_apply` (backed by private `finSumFinEquiv_symm_of_lt` / `finSumFinEquiv_symm_of_le`)
  serves as the shared normal-form layer for `matBlockDiag` index arithmetic across the Witt,
  hyperbolic, and Chevalley–Dickson modules.
* `householderRefl_det` computes `det (householderRefl A v) = -1` by combining `K ∙ v` and
  `v⊥` via `Submodule.prodEquivOfIsCompl` and `Module.Basis.prod`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.LinearAlgebra.WittAndCartanDieudonne

universe u

section Pairings

variable {K : Type u} [Field K] {m n : ℕ}

/-- The bilinear pairing `xᵀ A y` associated with a matrix `A`. -/
@[expose] def symmPair (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) : K :=
  dotProduct x (A.mulVec y)

/-- The quadratic form `xᵀ A x` associated with a matrix `A`. -/
@[expose] def symmQuad (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : K :=
  symmPair A x x

/-- Congruence of square matrices `Pᵀ A P = B` with invertible `P`. -/
@[expose] def IsMatCongruent (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧ P.transpose * A * P = B

/-- Left additivity of `symmPair`. -/
theorem symmPair_add_left (A : Matrix (Fin n) (Fin n) K) (x₁ x₂ y : Fin n → K) :
    symmPair A (x₁ + x₂) y = symmPair A x₁ y + symmPair A x₂ y := by
  simp [symmPair, add_dotProduct]

/-- Right additivity of `symmPair`. -/
theorem symmPair_add_right (A : Matrix (Fin n) (Fin n) K) (x y₁ y₂ : Fin n → K) :
    symmPair A x (y₁ + y₂) = symmPair A x y₁ + symmPair A x y₂ := by
  simp [symmPair, Matrix.mulVec_add, dotProduct_add]

/-- Left subtractivity of `symmPair`. -/
theorem symmPair_sub_left (A : Matrix (Fin n) (Fin n) K) (x₁ x₂ y : Fin n → K) :
    symmPair A (x₁ - x₂) y = symmPair A x₁ y - symmPair A x₂ y := by
  simp [symmPair, sub_dotProduct]

/-- Right subtractivity of `symmPair`. -/
theorem symmPair_sub_right (A : Matrix (Fin n) (Fin n) K) (x y₁ y₂ : Fin n → K) :
    symmPair A x (y₁ - y₂) = symmPair A x y₁ - symmPair A x y₂ := by
  simp [symmPair, Matrix.mulVec_sub, dotProduct_sub]

/-- Left scalar linearity of `symmPair`. -/
theorem symmPair_smul_left (A : Matrix (Fin n) (Fin n) K) (c : K) (x y : Fin n → K) :
    symmPair A (c • x) y = c * symmPair A x y := by
  simp [symmPair, smul_dotProduct]

/-- Right scalar linearity of `symmPair`. -/
theorem symmPair_smul_right (A : Matrix (Fin n) (Fin n) K) (c : K) (x y : Fin n → K) :
    symmPair A x (c • y) = c * symmPair A x y := by
  simp [symmPair, Matrix.mulVec_smul, dotProduct_smul]

/-- Left negation of `symmPair`. -/
private theorem symmPair_neg_left (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    symmPair A (-x) y = -symmPair A x y := by
  simp [symmPair, neg_dotProduct]

/-- Right negation of `symmPair`. -/
theorem symmPair_neg_right (A : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    symmPair A x (-y) = -symmPair A x y := by
  simp [symmPair, Matrix.mulVec_neg, dotProduct_neg]

/-- Right zero evaluation of `symmPair`. -/
theorem symmPair_zero_right (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    symmPair A x 0 = 0 := by
  simp [symmPair]

/-- Symmetry of `symmPair` for a symmetric matrix `A`. -/
theorem symmPair_comm {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmPair A x y = symmPair A y x :=
  hA.dotProduct_mulVec_comm

/-- Standard basis evaluation `eᵢᵀ A eⱼ = A i j`. -/
theorem symmPair_single (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    symmPair A (Pi.single i 1) (Pi.single j 1) = A i j := by
  simp [symmPair, Matrix.mulVec_single]

/-- Pullback of `symmPair` along matrix congruence `Pᵀ A P`. -/
theorem symmPair_conj (A : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin m) (Fin n) K)
    (x y : Fin n → K) :
    symmPair (P.transpose * A * P) x y = symmPair A (P.mulVec x) (P.mulVec y) := by
  unfold symmPair
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Pullback of `symmQuad` along matrix congruence `Pᵀ A P`. -/
theorem symmQuad_conj (A : Matrix (Fin m) (Fin m) K) (P : Matrix (Fin m) (Fin n) K)
    (x : Fin n → K) :
    symmQuad (P.transpose * A * P) x = symmQuad A (P.mulVec x) :=
  symmPair_conj A P x x

/-- Quadratic homogeneity of `symmQuad`. -/
theorem symmQuad_smul (A : Matrix (Fin n) (Fin n) K) (c : K) (x : Fin n → K) :
    symmQuad A (c • x) = c * c * symmQuad A x := by
  unfold symmQuad
  rw [symmPair_smul_left, symmPair_smul_right, mul_assoc]

/-- Expansion of `symmQuad A (x + y)` for symmetric `A`. -/
theorem symmQuad_add {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmQuad A (x + y) = symmQuad A x + 2 * symmPair A x y + symmQuad A y := by
  unfold symmQuad
  rw [symmPair_add_left, symmPair_add_right, symmPair_add_right, symmPair_comm hA y x]
  ring

/-- Expansion of `symmQuad A (x - y)` for symmetric `A`. -/
theorem symmQuad_sub {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (x y : Fin n → K) :
    symmQuad A (x - y) = symmQuad A x - 2 * symmPair A x y + symmQuad A y := by
  unfold symmQuad
  rw [symmPair_sub_left, symmPair_sub_right, symmPair_sub_right, symmPair_comm hA y x]
  ring

/-- Evenness `symmQuad A (-x) = symmQuad A x`. -/
private theorem symmQuad_neg (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    symmQuad A (-x) = symmQuad A x := by
  unfold symmQuad
  rw [symmPair_neg_left, symmPair_neg_right, neg_neg]

/-- Polarization identity `Q(x + y) - Q(x - y) = 4 * B(x, y)` for symmetric `A`. -/
private theorem symmQuad_polarization {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    (x y : Fin n → K) :
    symmQuad A (x + y) - symmQuad A (x - y) = 4 * symmPair A x y := by
  rw [symmQuad_add hA, symmQuad_sub hA]
  ring

/-- Symmetry, parallelogram law, and polarization identity for `symmPair` / `symmQuad`. -/
theorem symmQuad_polarization_and_parallelogram {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) (x y : Fin n → K) :
    symmPair A x y = symmPair A y x ∧
    symmQuad A (x + y) + symmQuad A (x - y) = 2 * (symmQuad A x + symmQuad A y) ∧
    symmQuad A (x + y) - symmQuad A (x - y) = 4 * symmPair A x y := by
  refine ⟨symmPair_comm hA x y, ?_, symmQuad_polarization hA x y⟩
  rw [symmQuad_add hA, symmQuad_sub hA]
  ring

private theorem four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [h4]
  exact mul_ne_zero h2 h2

/-- Two symmetric matrices inducing the same quadratic form over a field with `2 ≠ 0` are equal. -/
theorem symm_eq_of_symmQuad_eq (h2 : (2 : K) ≠ 0) {A B : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hQ : ∀ x : Fin n → K, symmQuad A x = symmQuad B x) :
    A = B := by
  ext i j
  rw [← symmPair_single A i j, ← symmPair_single B i j]
  have hpolA := symmQuad_polarization hA (Pi.single i 1) (Pi.single j 1)
  have hpolB := symmQuad_polarization hB (Pi.single i 1) (Pi.single j 1)
  have hmul : 4 * symmPair A (Pi.single i 1) (Pi.single j 1) =
      4 * symmPair B (Pi.single i 1) (Pi.single j 1) := by
    rw [← hpolA, ← hpolB, hQ, hQ]
  exact mul_left_cancel₀ (four_ne_zero h2) hmul

end Pairings

section Congruence

variable {K : Type u} [Field K] {m n : ℕ}

/-- Congruence preserves symmetry of a matrix. -/
theorem isSymm_conj {A : Matrix (Fin m) (Fin m) K} (hA : A.IsSymm)
    (P : Matrix (Fin m) (Fin n) K) :
    (P.transpose * A * P).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]

/-- Reflexivity of matrix congruence. -/
theorem IsMatCongruent.refl (A : Matrix (Fin n) (Fin n) K) : IsMatCongruent A A :=
  ⟨1, by simp, by simp⟩

/-- Symmetry of matrix congruence. -/
theorem IsMatCongruent.symm {A B : Matrix (Fin n) (Fin n) K} (hAB : IsMatCongruent A B) :
    IsMatCongruent B A := by
  rcases hAB with ⟨P, hP, rfl⟩
  have hPinv_det : IsUnit P⁻¹.det := by
    rw [Matrix.det_nonsing_inv]
    exact hP.ringInverse
  refine ⟨P⁻¹, hPinv_det, ?_⟩
  calc P⁻¹.transpose * (P.transpose * A * P) * P⁻¹
      = (P⁻¹.transpose * P.transpose) * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (P * P⁻¹).transpose * A * (P * P⁻¹) := by rw [Matrix.transpose_mul]
    _ = A := by
        rw [Matrix.mul_nonsing_inv P hP, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of matrix congruence. -/
theorem IsMatCongruent.trans {A B C : Matrix (Fin n) (Fin n) K}
    (hAB : IsMatCongruent A B) (hBC : IsMatCongruent B C) :
    IsMatCongruent A C := by
  rcases hAB with ⟨P, hP, rfl⟩
  rcases hBC with ⟨Q, hQ, rfl⟩
  refine ⟨P * Q, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hP.mul hQ
  · rw [Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

/-- Congruence preserves matrix symmetry. -/
private theorem IsMatCongruent.isSymm {A B : Matrix (Fin n) (Fin n) K}
    (hAB : IsMatCongruent A B) (hA : A.IsSymm) : B.IsSymm := by
  rcases hAB with ⟨P, _, rfl⟩
  exact isSymm_conj hA P

/-- Congruent matrices have determinants differing by a square factor:
`IsSquare (A.det * B.det)`. -/
theorem IsMatCongruent.isSquare_det_mul {A B : Matrix (Fin n) (Fin n) K}
    (hAB : IsMatCongruent A B) : IsSquare (A.det * B.det) := by
  rcases hAB with ⟨P, _, rfl⟩
  refine ⟨A.det * P.det, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Reindexing both sides of a matrix congruence by an equivalence preserves congruence. -/
theorem IsMatCongruent.submatrix {A B : Matrix (Fin m) (Fin m) K}
    (hAB : IsMatCongruent A B) (e : Fin n ≃ Fin m) :
    IsMatCongruent (A.submatrix e e) (B.submatrix e e) := by
  rcases hAB with ⟨P, hP, hPeq⟩
  refine ⟨P.submatrix e e, by rwa [Matrix.det_submatrix_equiv_self], ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hPeq]

/-- Simultaneous row/column permutation produces a congruent matrix. -/
theorem isMatCongruent_of_perm (A : Matrix (Fin n) (Fin n) K) (σ : Equiv.Perm (Fin n)) :
    IsMatCongruent A (A.submatrix σ σ) := by
  let P : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if i = σ j then 1 else 0
  let Pinv : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => if i = σ.symm j then 1 else 0
  have hP_inv : P * Pinv = 1 := by
    ext i j
    simp only [P, Pinv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdet : IsUnit P.det := by
    have hmul : P.det * Pinv.det = 1 := by
      rw [← Matrix.det_mul, hP_inv, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨Pinv.det, hmul⟩
  refine ⟨P, hdet, ?_⟩
  ext i j
  simp only [P, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply]
  have hsum1 : ∀ k, (∑ l : Fin n, (if l = σ i then (1 : K) else 0) * A l k) = A (σ i) k := by
    intro k
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hsum1]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Matrix congruence is an equivalence relation preserving symmetry and square class of the
determinant. -/
theorem isMatCongruent_equiv_and_det :
    (∀ A : Matrix (Fin n) (Fin n) K, IsMatCongruent A A) ∧
    (∀ {A B : Matrix (Fin n) (Fin n) K}, IsMatCongruent A B → IsMatCongruent B A) ∧
    (∀ {A B C : Matrix (Fin n) (Fin n) K},
      IsMatCongruent A B → IsMatCongruent B C → IsMatCongruent A C) ∧
    (∀ {A B : Matrix (Fin n) (Fin n) K},
      A.IsSymm → IsMatCongruent A B → B.IsSymm ∧ IsSquare (A.det * B.det)) :=
  ⟨IsMatCongruent.refl, fun h => h.symm, fun h1 h2 => h1.trans h2,
    fun hA hAB => ⟨hAB.isSymm hA, hAB.isSquare_det_mul⟩⟩

/-- Every diagonal entry of a diagonal matrix congruent to a nonsingular matrix is nonzero. -/
theorem diag_entries_ne_zero_of_isMatCongruent {A : Matrix (Fin n) (Fin n) K}
    (hAdet : IsUnit A.det) {d : Fin n → K}
    (hcong : IsMatCongruent A (Matrix.diagonal d)) :
    ∀ i : Fin n, d i ≠ 0 := by
  rcases hcong with ⟨P, hP, hPeq⟩
  have hdet : (Matrix.diagonal d).det ≠ 0 := by
    rw [← hPeq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hP.ne_zero hAdet.ne_zero) hP.ne_zero
  rw [Matrix.det_diagonal] at hdet
  exact fun i hi => hdet (Finset.prod_eq_zero (Finset.mem_univ i) hi)

end Congruence

section BlockDiag

variable {K : Type u} [Field K] {m n : ℕ}

/-- Block-diagonal sum `C ⊕ A` reindexed along `finSumFinEquiv.symm`. -/
@[expose] def matBlockDiag (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (m + n)) (Fin (m + n)) K :=
  (Matrix.fromBlocks C 0 0 A).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Normal form for `finSumFinEquiv.symm` on indices below `m`. -/
private theorem finSumFinEquiv_symm_of_lt (i : Fin (m + n)) (hi : i.val < m) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
  apply finSumFinEquiv.injective
  apply Fin.ext
  simp

/-- Normal form for `finSumFinEquiv.symm` on indices at least `m`. -/
private theorem finSumFinEquiv_symm_of_le (i : Fin (m + n)) (hi : m ≤ i.val) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - m, by omega⟩ := by
  apply finSumFinEquiv.injective
  apply Fin.ext
  simp
  omega

/-- Entry formula for `matBlockDiag C A` in terms of index comparison against `m`. -/
theorem matBlockDiag_apply (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K)
    (i j : Fin (m + n)) :
    matBlockDiag C A i j =
      if hi : i.val < m then
        if hj : j.val < m then C ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m then 0
        else A ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ := by
  simp only [matBlockDiag, Matrix.submatrix_apply]
  by_cases hi : i.val < m
  · rw [finSumFinEquiv_symm_of_lt i hi, dite_eq_left hi]
    by_cases hj : j.val < m
    · rw [finSumFinEquiv_symm_of_lt j hj, dite_eq_left hj]
      rfl
    · rw [finSumFinEquiv_symm_of_le j (by omega), dite_eq_right hj]
      rfl
  · rw [finSumFinEquiv_symm_of_le i (by omega), dite_eq_right hi]
    by_cases hj : j.val < m
    · rw [finSumFinEquiv_symm_of_lt j hj, dite_eq_left hj]
      rfl
    · rw [finSumFinEquiv_symm_of_le j (by omega), dite_eq_right hj]
      rfl

/-- Symmetry of a block-diagonal matrix. -/
theorem matBlockDiag_isSymm {C : Matrix (Fin m) (Fin m) K} {A : Matrix (Fin n) (Fin n) K}
    (hC : C.IsSymm) (hA : A.IsSymm) :
    (matBlockDiag C A).IsSymm := by
  simp only [matBlockDiag, Matrix.IsSymm, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, hC.eq, hA.eq]

/-- Determinant of a block-diagonal matrix. -/
theorem matBlockDiag_det (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    (matBlockDiag C A).det = C.det * A.det := by
  rw [matBlockDiag, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]

/-- Multiplication of block-diagonal matrices. -/
theorem matBlockDiag_mul (C₁ C₂ : Matrix (Fin m) (Fin m) K) (A₁ A₂ : Matrix (Fin n) (Fin n) K) :
    matBlockDiag C₁ A₁ * matBlockDiag C₂ A₂ = matBlockDiag (C₁ * C₂) (A₁ * A₂) := by
  simp only [matBlockDiag, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- Transpose of a block-diagonal matrix. -/
theorem matBlockDiag_transpose (C : Matrix (Fin m) (Fin m) K) (A : Matrix (Fin n) (Fin n) K) :
    (matBlockDiag C A).transpose = matBlockDiag C.transpose A.transpose := by
  simp only [matBlockDiag, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero]

/-- Congruence is compatible with `matBlockDiag`. -/
theorem matBlockDiag_congr {C₁ C₂ : Matrix (Fin m) (Fin m) K} {A₁ A₂ : Matrix (Fin n) (Fin n) K}
    (hC : IsMatCongruent C₁ C₂) (hA : IsMatCongruent A₁ A₂) :
    IsMatCongruent (matBlockDiag C₁ A₁) (matBlockDiag C₂ A₂) := by
  rcases hC with ⟨P, hP, rfl⟩
  rcases hA with ⟨Q, hQ, rfl⟩
  refine ⟨matBlockDiag P Q, ?_, ?_⟩
  · rw [matBlockDiag_det]
    exact hP.mul hQ
  · rw [matBlockDiag_transpose, matBlockDiag_mul, matBlockDiag_mul]

end BlockDiag

section Householder

variable {K : Type u} [Field K] {n : ℕ}

/-- The Householder reflection across `v⊥` for the symmetric bilinear form `A`. -/
@[expose] def householderRefl (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (if i = j then (1 : K) else 0) - 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j

/-- Action of a Householder reflection on a vector. -/
theorem mulVec_householderRefl {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (v x : Fin n → K) :
    (householderRefl A v).mulVec x = x - (2 * (symmQuad A v)⁻¹ * symmPair A v x) • v := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hcoord : ∑ j : Fin n, householderRefl A v i j * x j =
      x i - ∑ j : Fin n, 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j * x j := by
    simp [householderRefl, sub_mul, Finset.sum_sub_distrib]
  have hsum : ∑ j : Fin n, 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j * x j =
      2 * (symmQuad A v)⁻¹ * symmPair A v x * v i := by
    have hfactor : ∑ j : Fin n, 2 * (symmQuad A v)⁻¹ * v i * A.mulVec v j * x j =
        2 * (symmQuad A v)⁻¹ * v i * ∑ j : Fin n, A.mulVec v j * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hpair : ∑ j : Fin n, A.mulVec v j * x j = symmPair A v x := by
      rw [symmPair_comm hA v x, symmPair, dotProduct_comm]
      rfl
    rw [hfactor, hpair]
    ring
  rw [hcoord, hsum]
  simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- A Householder reflection negates its axis vector `v`. -/
private theorem householderRefl_mulVec_self {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    (householderRefl A v).mulVec v = -v := by
  rw [mulVec_householderRefl hA]
  change v - (2 * (symmQuad A v)⁻¹ * symmQuad A v) • v = -v
  rw [mul_assoc, inv_mul_cancel₀ hv, mul_one, two_smul]
  abel

/-- A Householder reflection fixes every vector orthogonal to `v`. -/
theorem householderRefl_mulVec_of_orth {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v w : Fin n → K} (hw : symmPair A v w = 0) :
    (householderRefl A v).mulVec w = w := by
  rw [mulVec_householderRefl hA, hw, mul_zero, zero_smul, sub_zero]

/-- A Householder reflection preserves `symmPair A`. -/
private theorem householderRefl_symmPair {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) (x y : Fin n → K) :
    symmPair A ((householderRefl A v).mulVec x) ((householderRefl A v).mulVec y) =
      symmPair A x y := by
  rw [mulVec_householderRefl hA, mulVec_householderRefl hA, symmPair_sub_left,
    symmPair_sub_right, symmPair_sub_right, symmPair_smul_left, symmPair_smul_right,
    symmPair_smul_left, symmPair_smul_right, symmPair_comm hA x v]
  change symmPair A x y - 2 * (symmQuad A v)⁻¹ * symmPair A v y * symmPair A v x -
      (2 * (symmQuad A v)⁻¹ * symmPair A v x * symmPair A v y -
        2 * (symmQuad A v)⁻¹ * symmPair A v x *
          (2 * (symmQuad A v)⁻¹ * symmPair A v y * symmQuad A v)) = symmPair A x y
  field_simp [hv]
  ring

/-- A Householder reflection is `A`-orthogonal. -/
private theorem householderRefl_orth {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    (householderRefl A v).transpose * A * householderRefl A v = A := by
  ext i j
  rw [← symmPair_single ((householderRefl A v).transpose * A * householderRefl A v) i j,
    symmPair_conj, householderRefl_symmPair hA hv, symmPair_single]

/-- A Householder reflection is an involution. -/
theorem householderRefl_mul_self {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    householderRefl A v * householderRefl A v = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, mulVec_householderRefl hA,
    mulVec_householderRefl hA, symmPair_sub_right, symmPair_smul_right]
  change Pi.single j 1 - (2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1)) • v -
      (2 * (symmQuad A v)⁻¹ * (symmPair A v (Pi.single j 1) -
        2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1) * symmQuad A v)) • v =
    Pi.single j 1
  have hcoeff : 2 * (symmQuad A v)⁻¹ * (symmPair A v (Pi.single j 1) -
      2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1) * symmQuad A v) =
      -(2 * (symmQuad A v)⁻¹ * symmPair A v (Pi.single j 1)) := by
    field_simp [hv]
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- A Householder reflection has determinant `-1`. -/
theorem householderRefl_det {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    (householderRefl A v).det = -1 := by
  -- Decompose `K^n = (K ∙ v) ⊕ v⊥` using the functional `φ x = symmPair A v x`.
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x => symmPair A v x
      map_add' := fun x y => symmPair_add_right A v x y
      map_smul' := fun c x => by simp [symmPair_smul_right] }
  let L : Submodule K (Fin n → K) := Submodule.span K {v}
  let H : Submodule K (Fin n → K) := LinearMap.ker φ
  have hv_ne : v ≠ 0 := fun h0 => hv (by simp [h0, symmQuad, symmPair])
  have hcompl : IsCompl L H := by
    rw [isCompl_iff]
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxL hxH
      rcases Submodule.mem_span_singleton.mp hxL with ⟨c, rfl⟩
      have h0 : c * symmQuad A v = 0 := by
        simpa [φ, symmPair_smul_right, symmQuad] using LinearMap.mem_ker.mp hxH
      have hc : c = 0 := (mul_eq_zero.mp h0).resolve_right hv
      simp [hc]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let α : K := (symmQuad A v)⁻¹ * symmPair A v x
      have hw : x - α • v ∈ H := by
        rw [LinearMap.mem_ker]
        change symmPair A v (x - α • v) = 0
        rw [symmPair_sub_right, symmPair_smul_right]
        change symmPair A v x - (symmQuad A v)⁻¹ * symmPair A v x * symmQuad A v = 0
        field_simp [hv]
        ring
      have hdecomp : α • v + (x - α • v) = x := by abel
      exact Submodule.mem_sup.mpr ⟨α • v,
        Submodule.smul_mem L α (Submodule.subset_span (Set.mem_singleton v)),
        x - α • v, hw, hdecomp⟩
  -- Build the adapted basis `b` with `b (inl ()) = v` and `b (inr i) ∈ H`.
  let bL : Module.Basis Unit K L :=
    (Module.Basis.singleton Unit K).map (LinearEquiv.toSpanNonzeroSingleton K (Fin n → K) v hv_ne)
  let bH := Module.finBasis K H
  let e : (L × H) ≃ₗ[K] (Fin n → K) := Submodule.prodEquivOfIsCompl L H hcompl
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank K H)) K (Fin n → K) :=
    (bL.prod bH).map e
  have hb_inl : b (Sum.inl ()) = v := by
    simp [b, bL, e, LinearEquiv.toSpanNonzeroSingleton]
  have hb_inr : ∀ i, b (Sum.inr i) ∈ H := by
    intro i
    have hval : b (Sum.inr i) = (bH i).val := by
      simp [b, e]
    rw [hval]
    exact (bH i).property
  -- In basis `b`, `householderRefl A v` is diagonal with entries `-1` on `inl ()` and `1` on `inr`.
  have hmat : LinearMap.toMatrix b b (householderRefl A v).mulVecLin =
      Matrix.diagonal (Sum.elim (fun _ => (-1 : K)) (fun _ => (1 : K))) := by
    ext t s
    rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply]
    cases s with
    | inl u =>
      cases u
      rw [hb_inl, householderRefl_mulVec_self hA hv, map_neg, ← hb_inl, b.repr_self,
        FunLike.coe_neg, Pi.neg_apply, Finsupp.single_apply]
      by_cases ht : t = Sum.inl ()
      · subst ht
        simp [Matrix.diagonal]
      · simp [ht, Matrix.diagonal]
    | inr i =>
      rw [householderRefl_mulVec_of_orth hA (LinearMap.mem_ker.mp (hb_inr i)), b.repr_self,
        Finsupp.single_apply]
      by_cases ht : t = Sum.inr i
      · subst ht
        simp [Matrix.diagonal]
      · simp [ht, Matrix.diagonal]
  rw [← Matrix.det_mulVecLin, ← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  simp

/-- Complete specification of a Householder reflection: `A`-orthogonality, involution, determinant
`-1`, reflection of `v` to `-v`, and pointwise fixation of `v⊥`. -/
theorem householderRefl_spec {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {v : Fin n → K} (hv : symmQuad A v ≠ 0) :
    (householderRefl A v).transpose * A * householderRefl A v = A ∧
    (∀ x y : Fin n → K,
      symmPair A ((householderRefl A v).mulVec x) ((householderRefl A v).mulVec y) =
        symmPair A x y) ∧
    householderRefl A v * householderRefl A v = 1 ∧
    (householderRefl A v).det = -1 ∧
    (householderRefl A v).mulVec v = -v ∧
    (∀ w : Fin n → K, symmPair A v w = 0 → (householderRefl A v).mulVec w = w) :=
  ⟨householderRefl_orth hA hv, householderRefl_symmPair hA hv, householderRefl_mul_self hA hv,
    householderRefl_det hA hv, householderRefl_mulVec_self hA hv,
    fun _ hw => householderRefl_mulVec_of_orth hA hw⟩

/-- Left multiplication by a Householder reflection preserves congruence action on `A`. -/
theorem householderRefl_mul_conj {A H : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {u : Fin n → K} (hu : symmQuad A u ≠ 0) :
    (householderRefl A u * H).transpose * A * (householderRefl A u * H) =
      H.transpose * A * H := by
  rw [Matrix.transpose_mul]
  calc H.transpose * (householderRefl A u).transpose * A * (householderRefl A u * H)
      = H.transpose * ((householderRefl A u).transpose * A * householderRefl A u) * H := by
          simp only [Matrix.mul_assoc]
    _ = H.transpose * A * H := by rw [householderRefl_orth hA hu]

/-- If `symmQuad A u = symmQuad A v` and `symmQuad A (u - v) ≠ 0`, the reflection along `u - v`
sends `u` to `v`. -/
theorem householderRefl_sub_mulVec {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm)
    {u v : Fin n → K} (heq : symmQuad A u = symmQuad A v) (hsub : symmQuad A (u - v) ≠ 0) :
    (householderRefl A (u - v)).mulVec u = v := by
  rw [mulVec_householderRefl hA]
  have hpair : 2 * symmPair A (u - v) u = symmQuad A (u - v) := by
    rw [symmPair_sub_left, symmQuad_sub hA, symmPair_comm hA v u, ← heq]
    change 2 * (symmQuad A u - symmPair A u v) = symmQuad A u - 2 * symmPair A u v + symmQuad A u
    ring
  have hcoeff : 2 * (symmQuad A (u - v))⁻¹ * symmPair A (u - v) u = 1 := by
    rw [mul_comm (2 : K), mul_assoc, hpair, inv_mul_cancel₀ hsub]
  rw [hcoeff, one_smul]
  abel

/-- Householder exchange lemma: for `u, v` with `symmQuad A u = symmQuad A v ≠ 0` (`(2 : K) ≠ 0`),
either `householderRefl A (u - v)` maps `u` to `v` or `householderRefl A (u + v)` maps `u` to
`-v`. -/
theorem householderRefl_exchange (h2 : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) {u v : Fin n → K}
    (hu : symmQuad A u ≠ 0) (heq : symmQuad A u = symmQuad A v) :
    (symmQuad A (u - v) ≠ 0 ∧ (householderRefl A (u - v)).mulVec u = v) ∨
    (symmQuad A (u + v) ≠ 0 ∧ (householderRefl A (u + v)).mulVec u = -v) := by
  have hsum : symmQuad A (u - v) + symmQuad A (u + v) = 4 * symmQuad A u := by
    rw [symmQuad_sub hA, symmQuad_add hA, ← heq]
    ring
  by_cases hsub : symmQuad A (u - v) = 0
  · right
    have hadd : symmQuad A (u + v) ≠ 0 := by
      intro h0
      rw [hsub, h0, add_zero] at hsum
      exact mul_ne_zero (four_ne_zero h2) hu hsum.symm
    refine ⟨hadd, ?_⟩
    have hrewrite : u + v = u - (-v) := by abel
    rw [hrewrite]
    exact householderRefl_sub_mulVec hA (heq.trans (symmQuad_neg A v).symm)
      (by rwa [sub_neg_eq_add])
  · exact Or.inl ⟨hsub, householderRefl_sub_mulVec hA heq hsub⟩

end Householder

section Diagonalization

variable {K : Type u} [Field K] {n : ℕ}

/-- Orthogonal diagonalization of every symmetric matrix over any field with `(2 : K) ≠ 0`,
bridging Mathlib's `QuadraticForm.equivalent_weightedSumSquares` to matrix congruence. -/
theorem exists_isMatCongruent_diagonal (h2 : (2 : K) ≠ 0) {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) :
    ∃ d : Fin n → K, IsMatCongruent A (Matrix.diagonal d) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  let Q : QuadraticForm K (Fin n → K) := (Matrix.toBilin' A).toQuadraticMap
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  let eqvFin : Fin n ≃ Fin (Module.finrank K (Fin n → K)) :=
    finCongr (Module.finrank_fin_fun K).symm
  let d : Fin n → K := fun i => w (eqvFin i)
  let eqvFun : (Fin n → K) ≃ₗ[K] (Fin (Module.finrank K (Fin n → K)) → K) :=
    LinearEquiv.funCongrLeft K K eqvFin.symm
  let L : (Fin n → K) ≃ₗ[K] (Fin n → K) := eqvFun.trans e.symm.toLinearEquiv
  let P : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' L.toLinearMap
  have hP_det : IsUnit P.det := by
    have hmul : P * LinearMap.toMatrix' L.symm.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_mul]
      have hcomp : L.toLinearMap * L.symm.toLinearMap = 1 := by
        ext x
        simp
      rw [hcomp, LinearMap.toMatrix'_one]
    have hd : P.det * (LinearMap.toMatrix' L.symm.toLinearMap).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨_, hd⟩
  refine ⟨d, P, hP_det, ?_⟩
  refine symm_eq_of_symmQuad_eq h2 (isSymm_conj hA P) (Matrix.isSymm_diagonal d) fun x => ?_
  rw [symmQuad_conj]
  have hPx : P.mulVec x = L x := by
    rw [← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
    rfl
  rw [hPx]
  have hQ_apply : ∀ z : Fin n → K, Q z = symmQuad A z := fun z => by
    simp [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply', symmQuad, symmPair]
  have hiso : Q (L x) = QuadraticMap.weightedSumSquares K w (eqvFun x) :=
    e.symm.map_app (eqvFun x)
  rw [← hQ_apply, hiso, QuadraticMap.weightedSumSquares_apply]
  have hsum_eq : ∑ i : Fin (Module.finrank K (Fin n → K)),
      w i • (eqvFun x i * eqvFun x i) = ∑ j : Fin n, d j * (x j * x j) := by
    rw [← Equiv.sum_comp eqvFin]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d, eqvFun, smul_eq_mul]
  rw [hsum_eq]
  simp only [symmQuad, symmPair, Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun j _ => by ring

end Diagonalization

section OrthCompl

variable {K : Type u} [Field K] {n : ℕ}

/-- Orthogonal complement `U⊥ = {v | ∀ x ∈ U, symmPair A v x = 0}` with respect to `A`. -/
@[expose] def orthCompl (A : Matrix (Fin n) (Fin n) K) (U : Submodule K (Fin n → K)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ x ∈ U, symmPair A v x = 0}
  add_mem' ha hb x hx := by rw [symmPair_add_left, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := by simp [symmPair]
  smul_mem' c v hv x hx := by rw [symmPair_smul_left, hv x hx, mul_zero]

/-- Membership characterization for `orthCompl`. -/
@[simp]
theorem mem_orthCompl {A : Matrix (Fin n) (Fin n) K} {U : Submodule K (Fin n → K)}
    {v : Fin n → K} :
    v ∈ orthCompl A U ↔ ∀ x ∈ U, symmPair A v x = 0 :=
  Iff.rfl

/-- Dimension formula `dim U⊥ + dim U = n` for a nondegenerate symmetric matrix `A`. -/
theorem finrank_orthCompl {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) :
    Module.finrank K (orthCompl A U) + Module.finrank K U = n := by
  let ψ : (Fin n → K) →ₗ[K] Module.Dual K U :=
    { toFun := fun v =>
        { toFun := fun x => symmPair A v x.val
          map_add' := fun x y => symmPair_add_right A v x.val y.val
          map_smul' := fun c x => by simp [symmPair_smul_right] }
      map_add' := fun v₁ v₂ => by
        ext x
        exact symmPair_add_left A v₁ v₂ x.val
      map_smul' := fun c v => by
        ext x
        simp [symmPair_smul_left] }
  have hker : LinearMap.ker ψ = orthCompl A U := by
    ext v
    rw [LinearMap.mem_ker, mem_orthCompl, LinearMap.ext_iff]
    constructor
    · intro h x hx
      exact h ⟨x, hx⟩
    · intro h x
      exact h x.val x.property
  have hsurj : Function.Surjective ψ := by
    intro φ
    obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend (p := U) φ
    let w : Fin n → K := fun i => Φ (Pi.single i 1)
    let v : Fin n → K := A⁻¹.mulVec w
    refine ⟨v, ?_⟩
    ext ⟨x, hx⟩
    have hΦx : Φ x = dotProduct w x := by
      have hx_sum : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx_sum]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, w]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hAv : A.mulVec v = w := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
    have hpair : symmPair A v x = dotProduct w x := by
      rw [symmPair_comm hA v x, symmPair, hAv, dotProduct_comm]
    have hres : Φ x = φ ⟨x, hx⟩ := by
      have h := LinearMap.ext_iff.mp hΦ ⟨x, hx⟩
      simpa using h
    change symmPair A v x = φ ⟨x, hx⟩
    rw [hpair, ← hΦx, hres]
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_fin_fun, add_comm] at hrn
  exact hrn

/-- Double orthogonal complement `(U⊥)⊥ = U` for a nondegenerate symmetric matrix `A`. -/
theorem orthCompl_orthCompl {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) (hAdet : IsUnit A.det)
    (U : Submodule K (Fin n → K)) :
    orthCompl A (orthCompl A U) = U := by
  have hle : U ≤ orthCompl A (orthCompl A U) := fun x hx v hv =>
    (symmPair_comm hA x v).trans (hv x hx)
  have hdim1 := finrank_orthCompl hA hAdet U
  have hdim2 := finrank_orthCompl hA hAdet (orthCompl A U)
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- A subspace `W` is totally isotropic for `A` if `symmPair A x y = 0` for all `x, y ∈ W`. -/
@[expose] def IsTotallyIsotropicSubspace (A : Matrix (Fin n) (Fin n) K)
    (W : Submodule K (Fin n → K)) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, symmPair A x y = 0

/-- Over fields of characteristic `≠ 2`, vanishing of `symmQuad A` on a subspace implies it is
totally isotropic. -/
theorem isTotallyIsotropic_of_symmQuad_eq_zero (h2 : (2 : K) ≠ 0)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.IsSymm) {W : Submodule K (Fin n → K)}
    (hW : ∀ z ∈ W, symmQuad A z = 0) : IsTotallyIsotropicSubspace A W := by
  intro x hx y hy
  have hpol := symmQuad_polarization hA x y
  rw [hW _ (W.add_mem hx hy), hW _ (W.sub_mem hx hy), sub_self] at hpol
  exact (mul_eq_zero.mp hpol.symm).resolve_left (four_ne_zero h2)

end OrthCompl

end Cslib.LinearAlgebra.WittAndCartanDieudonne
