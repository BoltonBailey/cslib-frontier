/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Invertibility and Schur complements for 2×2 block matrices over general rings

This module establishes invertibility criteria and factorizations for 2×2 block matrices over
arbitrary (possibly noncommutative) rings `R`.

Mathlib's `Mathlib.LinearAlgebra.Matrix.SchurComplement` proves analogous results
(`fromBlocks_eq_of_invertible₁₁`, `isUnit_fromBlocks_iff_of_invertible₁₁`,
`isUnit_fromBlocks_zero₂₁`) for commutative rings (`[CommRing α]`). The lemmas here generalize those
results to the $D = 0$ cases over arbitrary rings `[Ring R]`, which is required when the matrix
entries themselves are matrices (e.g. in rational circuit evaluations).

## Main results

* `Cslib.ForMathlib.Matrix.isUnit_fromBlocks_one_zero₂₁`: an upper unitriangular block matrix is
  invertible.
* `Cslib.ForMathlib.Matrix.isUnit_fromBlocks_one_zero₁₂`: a lower unitriangular block matrix is
  invertible.
* `Cslib.ForMathlib.Matrix.isUnit_fromBlocks_diagonal_iff`: a block diagonal matrix is invertible
  iff both diagonal blocks are.
* `Cslib.ForMathlib.Matrix.fromBlocks_zero₂₂_schur_factor`: Schur factorization of a block matrix
  with a zero corner and an invertible corner.
* `Cslib.ForMathlib.Matrix.isUnit_fromBlocks_zero₂₂_iff`: invertibility of a block matrix with a
  zero corner via its Schur complement.
* `Cslib.ForMathlib.Matrix.inv_smul_mul_smul`,
  `Cslib.ForMathlib.Matrix.inv_smul_mul_smul_of_ne_zero`: rescaling two matrices by the same
  invertible scalar cancels in `(c • A)⁻¹ * (c • B) = A⁻¹ * B`.
* `Cslib.ForMathlib.Matrix.det_eq_pivot_mul_schur`,
  `Cslib.ForMathlib.Matrix.isUnit_and_inv_pivot_schur`: top-left pivot Schur-complement
  determinant and block-entry inverse factorizations on `Fin (n + 1)` over a field.

## References

* [OpenAI2026RationalHitting]
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

variable {R : Type*} [Ring R] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

/-- An upper unitriangular block matrix is invertible. -/
theorem isUnit_fromBlocks_one_zero₂₁ (B : Matrix ι κ R) :
    IsUnit (fromBlocks (1 : Matrix ι ι R) B 0 (1 : Matrix κ κ R)) := by
  apply isUnit_iff_exists.mpr
  refine ⟨fromBlocks 1 (-B) 0 1, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]

/-- A lower unitriangular block matrix is invertible. -/
theorem isUnit_fromBlocks_one_zero₁₂ (C : Matrix κ ι R) :
    IsUnit (fromBlocks (1 : Matrix ι ι R) 0 C (1 : Matrix κ κ R)) := by
  apply isUnit_iff_exists.mpr
  refine ⟨fromBlocks 1 0 (-C) 1, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]

/-- A block diagonal matrix is invertible exactly when both diagonal blocks are. -/
theorem isUnit_fromBlocks_diagonal_iff (A : Matrix ι ι R) (D : Matrix κ κ R) :
    IsUnit (fromBlocks A 0 0 D) ↔ IsUnit A ∧ IsUnit D := by
  simp only [isUnit_iff_exists]
  constructor
  · rintro ⟨B, hAB, hBA⟩
    rw [← fromBlocks_toBlocks B, fromBlocks_multiply, ← fromBlocks_one] at hAB hBA
    simp only [fromBlocks_inj, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hAB hBA
    exact ⟨⟨B.toBlocks₁₁, hAB.1, hBA.1⟩, ⟨B.toBlocks₂₂, hAB.2.2.2, hBA.2.2.2⟩⟩
  · rintro ⟨⟨A', hAA', hA'A⟩, ⟨D', hDD', hD'D⟩⟩
    refine ⟨fromBlocks A' 0 0 D', ?_, ?_⟩ <;>
      simp [fromBlocks_multiply, hAA', hA'A, hDD', hD'D]

/-- The Schur factorization of a block matrix with a zero corner and an invertible corner. -/
theorem fromBlocks_zero₂₂_schur_factor (A A' : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) :
    fromBlocks A B C 0 =
      fromBlocks 1 0 (C * A') 1 * fromBlocks A 0 0 (-C * A' * B) *
      fromBlocks 1 (A' * B) 0 1 := by
  simp only [fromBlocks_multiply, add_zero, zero_add,
    one_mul, mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc A A' B, hAA', Matrix.one_mul, Matrix.mul_assoc C A' A, hA'A,
    Matrix.mul_one]
  simp [Matrix.mul_assoc, Matrix.neg_mul]

/-- A block matrix with a zero corner and an invertible corner is invertible exactly when its
Schur complement is. -/
theorem isUnit_fromBlocks_zero₂₂_iff (A A' : Matrix ι ι R) (B : Matrix ι κ R) (C : Matrix κ ι R)
    (hAA' : A * A' = 1) (hA'A : A' * A = 1) :
    IsUnit (fromBlocks A B C 0) ↔ IsUnit (C * A' * B) := by
  rw [fromBlocks_zero₂₂_schur_factor A A' B C hAA' hA'A]
  obtain ⟨u, hu⟩ := isUnit_fromBlocks_one_zero₂₁ (A' * B)
  obtain ⟨v, hv⟩ := isUnit_fromBlocks_one_zero₁₂ (C * A')
  rw [← hu, ← hv, Units.isUnit_mul_units, Units.isUnit_units_mul, isUnit_fromBlocks_diagonal_iff]
  have hA : IsUnit A := isUnit_iff_exists.mpr ⟨A', hAA', hA'A⟩
  simp [hA, Matrix.neg_mul, IsUnit.neg_iff]

/-- Rescaling two matrices by the same invertible scalar cancels in `(c • A)⁻¹ * (c • B) = A⁻¹ * B`
when `A.det` is a unit. -/
theorem inv_smul_mul_smul {S : Type*} [CommRing S] {m : Type*} (A : Matrix ι ι S)
    (B : Matrix ι m S) (hA : IsUnit A.det) (c : S) [Invertible c] :
    (c • A)⁻¹ * (c • B) = A⁻¹ * B := by
  have hi : (c • A)⁻¹ = ⅟c • A⁻¹ := Matrix.inv_smul (A := A) c hA
  rw [hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, invOf_mul_self, one_smul]

/-- Over a field, rescaling two matrices by the same nonzero scalar cancels in
`(c • A)⁻¹ * (c • B) = A⁻¹ * B` when `A.det ≠ 0`. -/
theorem inv_smul_mul_smul_of_ne_zero {K : Type*} [Field K] {m : Type*} (A : Matrix ι ι K)
    (B : Matrix ι m K) (hA : A.det ≠ 0) {c : K} (hc : c ≠ 0) :
    (c • A)⁻¹ * (c • B) = A⁻¹ * B := by
  let : Invertible c := invertibleOfNonzero hc
  exact inv_smul_mul_smul A B (isUnit_iff_ne_zero.mpr hA) c

private def pivotEquiv (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := x.casesOn (fun a => congrArg Sum.inl (Subsingleton.elim 0 a)) (fun _ => rfl)
  right_inv := Fin.cases rfl (fun _ => rfl)

@[instance_reducible]
private def pivotB₁₁Invertible {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    Invertible (Matrix.of (fun _ _ : Fin 1 => a)) where
  invOf := Matrix.of fun _ _ => a⁻¹
  invOf_mul_self := Matrix.ext fun i j => by
    rw [Subsingleton.elim i j]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      inv_mul_cancel₀ ha]
  mul_invOf_self := Matrix.ext fun i j => by
    rw [Subsingleton.elim i j]
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq,
      mul_inv_cancel₀ ha]

private theorem submatrix_pivotEquiv_eq_fromBlocks {K : Type*} {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    A.submatrix (pivotEquiv n) (pivotEquiv n) =
      Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 => A 0 0)
        (Matrix.of fun (_ : Fin 1) (j : Fin n) => A 0 j.succ)
        (Matrix.of fun (i : Fin n) (_ : Fin 1) => A i.succ 0)
        (Matrix.of fun (i j : Fin n) => A i.succ j.succ) :=
  Matrix.ext fun x y => by cases x <;> cases y <;> rfl

/-- Top-left pivot Schur-complement determinant factorization for an `(n + 1) × (n + 1)` matrix
over a field with `A 0 0 ≠ 0`. -/
theorem det_eq_pivot_mul_schur {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h00 : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun (a b : Fin n) =>
      A a.succ b.succ - A a.succ 0 * (A 0 0)⁻¹ * A 0 b.succ).det := by
  let _ : Invertible (Matrix.of (fun _ _ : Fin 1 => A 0 0)) := pivotB₁₁Invertible h00
  have hsub : (Matrix.of fun (i j : Fin n) => A i.succ j.succ) -
      (Matrix.of fun (i : Fin n) (_ : Fin 1) => A i.succ 0) *
        ⅟(Matrix.of fun _ _ : Fin 1 => A 0 0) *
      (Matrix.of fun (_ : Fin 1) (j : Fin n) => A 0 j.succ) =
      Matrix.of fun a b : Fin n => A a.succ b.succ - A a.succ 0 * (A 0 0)⁻¹ * A 0 b.succ := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    rfl
  rw [← Matrix.det_submatrix_equiv_self (pivotEquiv n) A, submatrix_pivotEquiv_eq_fromBlocks,
    Matrix.det_fromBlocks₁₁, Matrix.det_fin_one, hsub]
  rfl

/-- Top-left pivot Schur-complement invertibility and explicit block-entry inverse formulas for an
`(n + 1) × (n + 1)` matrix over a field with `A 0 0 ≠ 0` and invertible Schur complement `S`. -/
theorem isUnit_and_inv_pivot_schur {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h00 : A 0 0 ≠ 0)
    (hS : IsUnit (Matrix.of fun (a b : Fin n) =>
      A a.succ b.succ - A a.succ 0 * (A 0 0)⁻¹ * A 0 b.succ)) :
    let S : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun a b => A a.succ b.succ - A a.succ 0 * (A 0 0)⁻¹ * A 0 b.succ
    IsUnit A ∧
      A⁻¹ 0 0 = (A 0 0)⁻¹ +
        (A 0 0)⁻¹ * (∑ a : Fin n, ∑ b : Fin n, A 0 a.succ * S⁻¹ a b * A b.succ 0) * (A 0 0)⁻¹ ∧
      (∀ j : Fin n, A⁻¹ 0 j.succ = -((A 0 0)⁻¹ * ∑ a : Fin n, A 0 a.succ * S⁻¹ a j)) ∧
      (∀ i : Fin n, A⁻¹ i.succ 0 = -((∑ b : Fin n, S⁻¹ i b * A b.succ 0) * (A 0 0)⁻¹)) ∧
      (∀ i j : Fin n, A⁻¹ i.succ j.succ = S⁻¹ i j) := by
  let B₁₁ : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ => A 0 0
  let B₁₂ : Matrix (Fin 1) (Fin n) K := Matrix.of fun _ j => A 0 j.succ
  let B₂₁ : Matrix (Fin n) (Fin 1) K := Matrix.of fun i _ => A i.succ 0
  let B₂₂ : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => A i.succ j.succ
  let _ : Invertible B₁₁ := pivotB₁₁Invertible h00
  let S : Matrix (Fin n) (Fin n) K := B₂₂ - B₂₁ * ⅟B₁₁ * B₁₂
  have hSeq : S = Matrix.of fun a b : Fin n =>
      A a.succ b.succ - A a.succ 0 * (A 0 0)⁻¹ * A 0 b.succ := Matrix.ext fun a b => by
    simp only [S, B₂₂, B₂₁, B₁₂, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.of_apply]
    rfl
  let _ : Invertible S := (hSeq ▸ hS).invertible
  let _ : Invertible (Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂) :=
    Matrix.fromBlocks₁₁Invertible B₁₁ B₁₂ B₂₁ B₂₂
  have hblocks : A.submatrix (pivotEquiv n) (pivotEquiv n) = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ :=
    submatrix_pivotEquiv_eq_fromBlocks A
  have hAunit : IsUnit A := by
    have hAe : IsUnit (A.submatrix (pivotEquiv n) (pivotEquiv n)) :=
      hblocks ▸ isUnit_of_invertible _
    rw [Matrix.isUnit_iff_isUnit_det] at hAe ⊢
    rwa [Matrix.det_submatrix_equiv_self] at hAe
  have hMinv : A⁻¹ = (⅟(Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂)).submatrix
      (pivotEquiv n).symm (pivotEquiv n).symm := by
    rw [Matrix.invOf_eq_nonsing_inv, ← hblocks, Matrix.inv_submatrix_equiv,
      Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  have hSinv : ⅟S = S⁻¹ := Matrix.invOf_eq_nonsing_inv S
  have hinv_eq := Matrix.invOf_fromBlocks₁₁_eq B₁₁ B₁₂ B₂₁ B₂₂
  refine ⟨hAunit, ?_, ?_, ?_, ?_⟩
  · rw [hMinv, Matrix.submatrix_apply, hinv_eq]
    change (⅟B₁₁ + ⅟B₁₁ * B₁₂ * ⅟S * B₂₁ * ⅟B₁₁) 0 0 = _
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_one, hSinv, ← hSeq,
      Finset.mul_sum, Finset.sum_mul]
    have hB11_0 : (⅟B₁₁) 0 0 = (A 0 0)⁻¹ := rfl
    rw [hB11_0, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [B₁₂, B₂₁, Matrix.of_apply, mul_assoc]
  · intro j
    rw [hMinv, Matrix.submatrix_apply, hinv_eq]
    change (-(⅟B₁₁ * B₁₂ * ⅟S)) 0 j = _
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, hSinv, ← hSeq,
      B₁₂, Matrix.of_apply, Finset.mul_sum]
    have hB11_0 : (⅟B₁₁) 0 0 = (A 0 0)⁻¹ := rfl
    rw [hB11_0]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun a _ => mul_assoc _ _ _)
  · intro i
    rw [hMinv, Matrix.submatrix_apply, hinv_eq]
    change (-(⅟S * B₂₁ * ⅟B₁₁)) i 0 = _
    simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one, hSinv, ← hSeq,
      B₂₁, Matrix.of_apply]
    rfl
  · intro i j
    rw [hMinv, Matrix.submatrix_apply, hinv_eq]
    change (⅟S) i j = _
    rw [hSinv, ← hSeq]

end Cslib.ForMathlib.Matrix
