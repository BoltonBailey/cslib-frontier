/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Analysis/CStarAlgebra/Matrix.lean)

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Euclidean operator-norm bounds for Kronecker products

Submultiplicativity of the `ℓ²` (`L2Operator`) matrix operator norm under Kronecker products over
any `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`).

## Main results

* `Cslib.ForMathlib.Matrix.l2_opNorm_kronecker_le`: `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`.
* `Cslib.ForMathlib.Matrix.l2_opNorm_one_kronecker_le`: `‖(1 : Matrix k k 𝕜) ⊗ₖ B‖ ≤ ‖B‖`.
* `Matrix.l2_opNorm_kronecker_one_le`: `‖A ⊗ₖ (1 : Matrix k k 𝕜)‖ ≤ ‖A‖`.
* `Matrix.l2_opNorm_submatrix_equiv`: `‖B.submatrix σ τ‖ = ‖B‖` for equivalences `σ, τ`.
-/

public section

open Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

private theorem sum_norm_mulVec_sq_le_l2_opNorm {𝕜 X Y : Type*} [RCLike 𝕜]
    [Fintype X] [Fintype Y] [DecidableEq Y] (A : Matrix X Y 𝕜) (v : Y → 𝕜) :
    ∑ x : X, ‖(A *ᵥ v) x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ y : Y, ‖v y‖ ^ 2 := by
  have hop := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  exact hsq

/-- Submultiplicativity of the `ℓ²` (`L2Operator`) norm under the Kronecker product:
`‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖` over any `RCLike` field `𝕜`. -/
theorem l2_opNorm_kronecker_le {𝕜 X₁ Y₁ X₂ Y₂ : Type*} [RCLike 𝕜]
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂] [DecidableEq Y₁] [DecidableEq Y₂]
    (A : Matrix X₁ Y₁ 𝕜) (B : Matrix X₂ Y₂ 𝕜) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    fun v => ?_
  let w : Y₁ → X₂ → 𝕜 := fun y₁ x₂ => (B *ᵥ fun y₂ => v.ofLp (y₁, y₂)) x₂
  have hstepB : ∑ y₁ : Y₁, ∑ x₂ : X₂, ‖w y₁ x₂‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_sum]
    exact sum_le_sum fun y₁ _ => sum_norm_mulVec_sq_le_l2_opNorm B fun y₂ => v.ofLp (y₁, y₂)
  have hstepA :
      ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ x₂ : X₂, ∑ y₁ : Y₁, ‖w y₁ x₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sum_comm, mul_sum]
    refine sum_le_sum fun x₂ _ => ?_
    have hcoord (x₁ : X₁) :
        (((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans
          LinearMap.toContinuousLinearMap (A ⊗ₖ B)) v).ofLp (x₁, x₂) =
        (A *ᵥ fun y₁ => w y₁ x₂) x₁ := by
      change ((A ⊗ₖ B) *ᵥ v.ofLp) (x₁, x₂) = (A *ᵥ fun y₁ => w y₁ x₂) x₁
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        w, mul_sum]
      exact sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => by ring
    simpa only [hcoord] using sum_norm_mulVec_sq_le_l2_opNorm A fun y₁ => w y₁ x₂
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc _ ≤ ‖A‖ ^ 2 * ∑ x₂ : X₂, ∑ y₁ : Y₁, ‖w y₁ x₂‖ ^ 2 := hstepA
    _ = ‖A‖ ^ 2 * ∑ y₁ : Y₁, ∑ x₂ : X₂, ‖w y₁ x₂‖ ^ 2 := by rw [sum_comm]
    _ ≤ ‖A‖ ^ 2 * (‖B‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hstepB (sq_nonneg _)
    _ = (‖A‖ * ‖B‖ * ‖v‖) ^ 2 := by ring

/-- Left tensoring by an identity matrix does not increase the `ℓ²` (`L2Operator`) norm:
`‖(1 : Matrix k k 𝕜) ⊗ₖ B‖ ≤ ‖B‖`. -/
theorem l2_opNorm_one_kronecker_le {𝕜 k m n : Type*} [RCLike 𝕜]
    [Fintype k] [DecidableEq k] [Fintype m] [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜) :
    ‖(1 : Matrix k k 𝕜) ⊗ₖ B‖ ≤ ‖B‖ := by
  have h1 : ‖(1 : Matrix k k 𝕜)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  exact (l2_opNorm_kronecker_le (1 : Matrix k k 𝕜) B).trans
    ((mul_le_mul_of_nonneg_right h1 (norm_nonneg B)).trans_eq (one_mul _))

end Cslib.ForMathlib.Matrix

namespace Matrix

/-- Right tensoring by an identity matrix does not increase the `ℓ²` (`L2Operator`) norm:
`‖A ⊗ₖ (1 : Matrix k k 𝕜)‖ ≤ ‖A‖`. -/
theorem l2_opNorm_kronecker_one_le {𝕜 m n k : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (A : Matrix m n 𝕜) :
    ‖A ⊗ₖ (1 : Matrix k k 𝕜)‖ ≤ ‖A‖ := by
  have h1 : ‖(1 : Matrix k k 𝕜)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  exact (Cslib.ForMathlib.Matrix.l2_opNorm_kronecker_le A (1 : Matrix k k 𝕜)).trans
    ((mul_le_mul_of_nonneg_left h1 (norm_nonneg A)).trans_eq (mul_one _))

private theorem l2_opNorm_submatrix_equiv_le {𝕜 α₁ α₂ β₁ β₂ : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    (σ : α₁ ≃ β₁) (τ : α₂ ≃ β₂) (B : Matrix β₁ β₂ 𝕜) :
    ‖B.submatrix σ τ‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
  let w : EuclideanSpace 𝕜 β₂ := WithLp.toLp 2 fun b => v.ofLp (τ.symm b)
  have hw_norm : ‖w‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_equiv τ _ _ fun a => by simp only [w, Equiv.symm_apply_apply]).symm
  have hmv_norm :
      ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap
          (B.submatrix σ τ)) v‖ =
        ‖(EuclideanSpace.equiv β₁ 𝕜).symm (B *ᵥ w.ofLp)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Fintype.sum_equiv σ _ _ fun a => ?_
    congr 2
    change ((B.submatrix σ τ) *ᵥ v.ofLp) a = (B *ᵥ w.ofLp) (σ a)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact Fintype.sum_equiv τ _ _ fun c => by simp only [w, Equiv.symm_apply_apply]
  rw [hmv_norm, ← hw_norm]
  exact Matrix.l2_opNorm_mulVec B w

/-- Reindexing rows and columns by equivalences preserves the `ℓ²` (`L2Operator`) norm:
`‖B.submatrix σ τ‖ = ‖B‖`. -/
theorem l2_opNorm_submatrix_equiv {𝕜 α₁ α₂ β₁ β₂ : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    (σ : α₁ ≃ β₁) (τ : α₂ ≃ β₂) (B : Matrix β₁ β₂ 𝕜) :
    ‖B.submatrix σ τ‖ = ‖B‖ := by
  refine le_antisymm (l2_opNorm_submatrix_equiv_le σ τ B) ?_
  have h := l2_opNorm_submatrix_equiv_le σ.symm τ.symm (B.submatrix σ τ)
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h

end Matrix
