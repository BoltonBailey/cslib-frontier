/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Local unitaries on a pair of registers

A quantum system with two registers has computational basis `ι × κ`. A unitary `U` on the first
register acts on the whole system as `U ⊗ I`, the Kronecker product with the identity
(`Cslib.Quantum.onFirst`), with entries `(U ⊗ I)((i, k), (i', k')) = U(i, i') · [k = k']`.
Symmetrically, a unitary `U` on the second register acts on the whole system as `I ⊗ U`
(`Cslib.Quantum.onSecond`).

## Main definitions

* `Cslib.Quantum.onFirst`: the unitary `U ⊗ I` on `ι × κ`.
* `Cslib.Quantum.onSecond`: the unitary `I ⊗ U` on `ι × κ`.
* `Cslib.Quantum.kronUnitary`: the Kronecker product `U ⊗ V` of two unitaries.
* `Cslib.Quantum.reindexUnitary`: basis-reindexing of a unitary along an equivalence `ι ≃ κ`.
* `Cslib.Quantum.embedBlockUnitary`: a unitary on `ι` acting on `κ ≃ ι ⊕ τ` as the identity on
  the complement `τ`.
* `Cslib.Quantum.projSubset`: diagonal orthogonal projector onto a subset of basis states.

## Main results

* `Cslib.Quantum.onFirst_apply`, `Cslib.Quantum.onSecond_apply`: their entries.
* `Cslib.Quantum.coe_onFirst`, `Cslib.Quantum.coe_onSecond`: their matrices are `U ⊗ₖ 1` and
  `1 ⊗ₖ U`.
* `Cslib.Quantum.kronUnitary_mul`, `Cslib.Quantum.kronUnitary_one`: multiplicativity of Kronecker
  products of unitaries.
* `Cslib.Quantum.isHermitian_projSubset`, `Cslib.Quantum.projSubset_mul_self`: `projSubset S` is
  a Hermitian projector.
-/

public section

namespace Cslib.Quantum

open Matrix
open scoped Kronecker

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The unitary `U ⊗ I` acting as `U` on the first register of `ι × κ` and trivially on the
second. -/
noncomputable def onFirst (U : unitaryGroup ι ℂ) : unitaryGroup (ι × κ) ℂ :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ), kronecker_mem_unitary U.property (one_mem _)⟩

theorem onFirst_apply (U : unitaryGroup ι ℂ) (p q : ι × κ) :
    (onFirst (κ := κ) U : Matrix (ι × κ) (ι × κ) ℂ) p q =
      (U : Matrix ι ι ℂ) p.1 q.1 * if p.2 = q.2 then 1 else 0 := by
  rfl

theorem coe_onFirst (U : unitaryGroup ι ℂ) :
    (onFirst (κ := κ) U : Matrix (ι × κ) (ι × κ) ℂ) = (U : Matrix ι ι ℂ) ⊗ₖ 1 := by
  rfl

/-- The unitary `I ⊗ U` acting trivially on the first register of `ι × κ` and as `U` on the
second. -/
noncomputable def onSecond (U : unitaryGroup κ ℂ) : unitaryGroup (ι × κ) ℂ :=
  ⟨(1 : Matrix ι ι ℂ) ⊗ₖ (U : Matrix κ κ ℂ), kronecker_mem_unitary (one_mem _) U.property⟩

theorem onSecond_apply (U : unitaryGroup κ ℂ) (p q : ι × κ) :
    (onSecond (ι := ι) U : Matrix (ι × κ) (ι × κ) ℂ) p q =
      (if p.1 = q.1 then 1 else 0) * (U : Matrix κ κ ℂ) p.2 q.2 := by
  rfl

theorem coe_onSecond (U : unitaryGroup κ ℂ) :
    (onSecond (ι := ι) U : Matrix (ι × κ) (ι × κ) ℂ) = 1 ⊗ₖ (U : Matrix κ κ ℂ) := by
  rfl

/-- Kronecker product of two unitary matrices as an element of `unitaryGroup (ι × κ) ℂ`. -/
@[expose] noncomputable def kronUnitary (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ) :
    unitaryGroup (ι × κ) ℂ :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ), kronecker_mem_unitary U.property V.property⟩

@[simp] theorem kronUnitary_coe (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ) :
    ((kronUnitary U V : unitaryGroup (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ) =
      (U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ) := rfl

theorem kronUnitary_mul (U₁ U₂ : unitaryGroup ι ℂ) (V₁ V₂ : unitaryGroup κ ℂ) :
    kronUnitary (U₁ * U₂) (V₁ * V₂) = kronUnitary U₁ V₁ * kronUnitary U₂ V₂ := by
  apply Subtype.ext
  simp only [kronUnitary_coe, Submonoid.coe_mul, mul_kronecker_mul]

theorem kronUnitary_one : kronUnitary (1 : unitaryGroup ι ℂ) (1 : unitaryGroup κ ℂ) = 1 := by
  apply Subtype.ext
  simp only [kronUnitary_coe, OneMemClass.coe_one, one_kronecker_one]

/-- Reindexing a unitary matrix along a basis equivalence `e : ι ≃ κ`. -/
@[expose] noncomputable def reindexUnitary (e : ι ≃ κ) (U : unitaryGroup ι ℂ) :
    unitaryGroup κ ℂ :=
  ⟨(U : Matrix ι ι ℂ).submatrix e.symm e.symm,
    submatrix_equiv_mem_unitary.mpr U.property⟩

@[simp] theorem reindexUnitary_coe (e : ι ≃ κ) (U : unitaryGroup ι ℂ) :
    ((reindexUnitary e U : unitaryGroup κ ℂ) : Matrix κ κ ℂ) =
      (U : Matrix ι ι ℂ).submatrix e.symm e.symm := rfl

/-- Embed a unitary `U` on `ι` into `κ` along a splitting `e : ι ⊕ τ ≃ κ`: the block-diagonal
unitary `U ⊕ I`, which acts as `U` on `ι` and as the identity on the complement `τ`. -/
@[expose] noncomputable def embedBlockUnitary {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : ι ⊕ τ ≃ κ) (U : unitaryGroup ι ℂ) : unitaryGroup κ ℂ :=
  reindexUnitary e ⟨fromBlocks (U : Matrix ι ι ℂ) 0 0 1, by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := mem_unitaryGroup_iff'.mp U.property
    simp only [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, fromBlocks_multiply,
      hU, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, fromBlocks_one]⟩

@[simp] theorem embedBlockUnitary_coe {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : ι ⊕ τ ≃ κ) (U : unitaryGroup ι ℂ) :
    ((embedBlockUnitary e U : unitaryGroup κ ℂ) : Matrix κ κ ℂ) =
      (fromBlocks (U : Matrix ι ι ℂ) 0 0 1).submatrix e.symm e.symm := rfl

omit [Fintype ι] in
/-- Orthogonal projection matrix onto a subset `S` of basis states. -/
@[expose] def projSubset (S : Finset ι) : Matrix ι ι ℂ :=
  diagonal fun i => if i ∈ S then 1 else 0

omit [Fintype ι] in
theorem isHermitian_projSubset (S : Finset ι) : (projSubset S).IsHermitian := by
  ext i j
  simp only [projSubset, conjTranspose_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

theorem projSubset_mul_self (S : Finset ι) : projSubset S * projSubset S = projSubset S := by
  ext i j
  simp only [projSubset, diagonal_mul_diagonal, diagonal_apply]
  split_ifs <;> simp

end Cslib.Quantum
