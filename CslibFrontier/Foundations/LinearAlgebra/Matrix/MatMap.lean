/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.BigOperators

/-!
# Scalar matrices acting on modules

`Cslib.ForMathlib.Matrix.matMap` applies a scalar matrix to a vector of module elements, using a
finite linear combination for each output row. This action respects matrix products and block
decompositions.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Finset _root_.Matrix

variable {K M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- A scalar matrix acting on vectors of module elements: `(A v) r = ∑ i, A r i • v i`. -/
@[expose] def matMap {m n : Type*} [Fintype n] (A : Matrix m n K) :
    (n → M) →ₗ[K] (m → M) :=
  LinearMap.pi fun r => (Fintype.bilinearCombination K K).flip (A r)

theorem matMap_apply {m n : Type*} [Fintype n] (A : Matrix m n K) (v : n → M) (r : m) :
    matMap A v r = ∑ i, A r i • v i := rfl

theorem matMap_mul {l m n : Type*} [Fintype m] [Fintype n] (A : Matrix l m K) (B : Matrix m n K) :
    (matMap (A * B) : (n → M) →ₗ[K] (l → M)) = (matMap A).comp (matMap B) := by
  ext v r
  simp only [matMap_apply, LinearMap.comp_apply, Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]

theorem matMap_one {n : Type*} [Fintype n] [DecidableEq n] :
    (matMap (1 : Matrix n n K) : (n → M) →ₗ[K] (n → M)) = LinearMap.id := by
  ext v r
  simp [matMap_apply, Matrix.one_apply, ite_smul]

theorem matMap_zero {m n : Type*} [Fintype n] :
    (matMap (0 : Matrix m n K) : (n → M) →ₗ[K] (m → M)) = 0 := by
  ext v r
  simp [matMap_apply]

theorem matMap_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n K}
    {A' : Matrix n m K} (h : A' * A = 1) : Function.Injective (matMap A : (n → M) → (m → M)) := by
  intro v w hvw
  have := congrArg (matMap A') hvw
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← matMap_mul, h, matMap_one] at this
  exact this

theorem matMap_fromRows_inl {m₁ m₂ n : Type*} [Fintype n] (A : Matrix m₁ n K) (B : Matrix m₂ n K)
    (v : n → M) (g : m₁) : matMap (Matrix.fromRows A B) v (Sum.inl g) = matMap A v g := by
  simp [matMap_apply]

theorem matMap_fromRows_inr {m₁ m₂ n : Type*} [Fintype n] (A : Matrix m₁ n K) (B : Matrix m₂ n K)
    (v : n → M) (r : m₂) : matMap (Matrix.fromRows A B) v (Sum.inr r) = matMap B v r := by
  simp [matMap_apply]

theorem matMap_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι → Type*}
    [∀ i, Fintype (n i)] (A : ∀ i, Matrix (m i) (n i) K) (v : (Σ i, n i) → M) (i : ι)
    (r : m i) : matMap (Matrix.blockDiagonal' A) v ⟨i, r⟩ =
      matMap (A i) (fun x => v ⟨i, x⟩) r := by
  simp only [matMap_apply, Fintype.sum_sigma]
  rw [sum_eq_single i]
  · simp [Matrix.blockDiagonal'_apply]
  · intro b _ hb
    refine sum_eq_zero fun x _ => ?_
    simp [Matrix.blockDiagonal'_apply, Ne.symm hb]
  · simp

end Cslib.ForMathlib.Matrix
