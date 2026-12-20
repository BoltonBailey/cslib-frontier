/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, bipartite matrix partial transpose)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bipartite Matrix Partial Transpose

This module defines the right- and left-factor partial transposes of a bipartite matrix
`Z : Matrix (ι × κ) (ι × κ) R`:

* `(Z.partialTransposeRight) (i, j) (i', j') = Z (i, j') (i', j)` (transposing the second factor),
* `(Z.partialTransposeLeft) (i, j) (i', j') = Z (i', j) (i, j')` (transposing the first factor).

Both maps are involutive, linear, trace-preserving, commute with transposition and conjugate
transposition (hence preserve Hermiticity), act as `A ⊗ₖ B ↦ A ⊗ₖ Bᵀ` and `A ⊗ₖ B ↦ Aᵀ ⊗ₖ B`
on Kronecker products, and satisfy `partialTransposeLeft Z = (partialTransposeRight Z)ᵀ`.

## Main definitions

* `Cslib.ForMathlib.Matrix.partialTransposeRight`: right-factor partial transpose on
  `Matrix (ι × κ) (ι × κ) R`.
* `Cslib.ForMathlib.Matrix.partialTransposeLeft`: left-factor partial transpose on
  `Matrix (ι × κ) (ι × κ) R`.

## Main results

* `Cslib.ForMathlib.Matrix.partialTransposeRight_kronecker`,
  `Cslib.ForMathlib.Matrix.partialTransposeLeft_kronecker`: action on Kronecker products.
* `Cslib.ForMathlib.Matrix.partialTransposeLeft_eq_transpose_partialTransposeRight`: relation
  between left and right partial transposes via full transpose.
* `Cslib.ForMathlib.Matrix.isHermitian_partialTransposeRight`,
  `Cslib.ForMathlib.Matrix.isHermitian_partialTransposeLeft`: preservation of Hermiticity.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped Kronecker

variable {ι κ R : Type*}

/-- Right-factor partial transpose of a bipartite matrix:
`(partialTransposeRight Z) (i, j) (i', j') = Z (i, j') (i', j)`. -/
@[expose] def partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => Z (p.1, q.2) (q.1, p.2)

/-- Left-factor partial transpose of a bipartite matrix:
`(partialTransposeLeft Z) (i, j) (i', j') = Z (i', j) (i, j')`. -/
@[expose] def partialTransposeLeft (Z : Matrix (ι × κ) (ι × κ) R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => Z (q.1, p.2) (p.1, q.2)

@[simp] theorem partialTransposeRight_apply (Z : Matrix (ι × κ) (ι × κ) R) (p q : ι × κ) :
    partialTransposeRight Z p q = Z (p.1, q.2) (q.1, p.2) := rfl

@[simp] theorem partialTransposeLeft_apply (Z : Matrix (ι × κ) (ι × κ) R) (p q : ι × κ) :
    partialTransposeLeft Z p q = Z (q.1, p.2) (p.1, q.2) := rfl

theorem partialTransposeLeft_eq_transpose_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft Z = (partialTransposeRight Z)ᵀ := rfl

@[simp] theorem partialTransposeRight_partialTransposeRight (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (partialTransposeRight Z) = Z := rfl

@[simp] theorem partialTransposeLeft_partialTransposeLeft (Z : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (partialTransposeLeft Z) = Z := rfl

theorem partialTransposeRight_involutive :
    Function.Involutive (partialTransposeRight (ι := ι) (κ := κ) (R := R)) :=
  partialTransposeRight_partialTransposeRight

theorem partialTransposeLeft_involutive :
    Function.Involutive (partialTransposeLeft (ι := ι) (κ := κ) (R := R)) :=
  partialTransposeLeft_partialTransposeLeft

@[simp] theorem partialTransposeRight_zero [Zero R] :
    partialTransposeRight (0 : Matrix (ι × κ) (ι × κ) R) = 0 := rfl

@[simp] theorem partialTransposeLeft_zero [Zero R] :
    partialTransposeLeft (0 : Matrix (ι × κ) (ι × κ) R) = 0 := rfl

@[simp] theorem partialTransposeRight_add [Add R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A + B) = partialTransposeRight A + partialTransposeRight B := rfl

@[simp] theorem partialTransposeLeft_add [Add R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (A + B) = partialTransposeLeft A + partialTransposeLeft B := rfl

@[simp] theorem partialTransposeRight_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (A - B) = partialTransposeRight A - partialTransposeRight B := rfl

@[simp] theorem partialTransposeLeft_sub [Sub R] (A B : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (A - B) = partialTransposeLeft A - partialTransposeLeft B := rfl

@[simp] theorem partialTransposeRight_neg [Neg R] (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (-A) = -partialTransposeRight A := rfl

@[simp] theorem partialTransposeLeft_neg [Neg R] (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (-A) = -partialTransposeLeft A := rfl

@[simp] theorem partialTransposeRight_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (c • A) = c • partialTransposeRight A := rfl

@[simp] theorem partialTransposeLeft_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (c • A) = c • partialTransposeLeft A := rfl

theorem partialTransposeRight_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeRight (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeRight (f a) := by
  ext p q; simp only [partialTransposeRight_apply, Matrix.sum_apply]

theorem partialTransposeLeft_sum {α : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Matrix (ι × κ) (ι × κ) R) :
    partialTransposeLeft (∑ a ∈ s, f a) = ∑ a ∈ s, partialTransposeLeft (f a) := by
  ext p q; simp only [partialTransposeLeft_apply, Matrix.sum_apply]

@[simp] theorem partialTransposeRight_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeRight (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [partialTransposeRight_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj, eq_comm]

@[simp] theorem partialTransposeLeft_one [Zero R] [One R] [DecidableEq ι] [DecidableEq κ] :
    partialTransposeLeft (1 : Matrix (ι × κ) (ι × κ) R) = 1 := by
  rw [partialTransposeLeft_eq_transpose_partialTransposeRight, partialTransposeRight_one,
    Matrix.transpose_one]

@[simp] theorem partialTransposeRight_kronecker [Mul R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    partialTransposeRight (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

@[simp] theorem partialTransposeLeft_kronecker [Mul R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    partialTransposeLeft (A ⊗ₖ B) = Aᵀ ⊗ₖ B := rfl

theorem partialTransposeRight_trace [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTransposeRight_apply]

theorem partialTransposeLeft_trace [Fintype ι] [Fintype κ] [AddCommMonoid R]
    (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeLeft Z).trace = Z.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTransposeLeft_apply]

theorem partialTransposeRight_transpose (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᵀ = partialTransposeRight Zᵀ := rfl

theorem partialTransposeLeft_transpose (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeLeft Z)ᵀ = partialTransposeLeft Zᵀ := rfl

theorem partialTransposeRight_conjTranspose [Star R] (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeRight Z)ᴴ = partialTransposeRight Zᴴ := rfl

theorem partialTransposeLeft_conjTranspose [Star R] (Z : Matrix (ι × κ) (ι × κ) R) :
    (partialTransposeLeft Z)ᴴ = partialTransposeLeft Zᴴ := rfl

theorem isHermitian_partialTransposeRight [Star R] {Z : Matrix (ι × κ) (ι × κ) R}
    (hZ : Z.IsHermitian) : (partialTransposeRight Z).IsHermitian := by
  rw [Matrix.IsHermitian, partialTransposeRight_conjTranspose, hZ.eq]

theorem isHermitian_partialTransposeLeft [Star R] {Z : Matrix (ι × κ) (ι × κ) R}
    (hZ : Z.IsHermitian) : (partialTransposeLeft Z).IsHermitian := by
  rw [Matrix.IsHermitian, partialTransposeLeft_conjTranspose, hZ.eq]

end Cslib.ForMathlib.Matrix
