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
* `Cslib.ForMathlib.Matrix.l2_opNorm_submatrix_le_of_injective`:
  `‖B.submatrix σ τ‖ ≤ ‖B‖` for injective `σ, τ`.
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

/-- Extracting a submatrix along injective row and column maps does not increase the `ℓ²`
(`L2Operator`) norm: `‖B.submatrix σ τ‖ ≤ ‖B‖`. -/
theorem l2_opNorm_submatrix_le_of_injective {𝕜 α₁ α₂ β₁ β₂ : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    {σ : α₁ → β₁} {τ : α₂ → β₂} (hσ : Function.Injective σ) (hτ : Function.Injective τ)
    (B : _root_.Matrix β₁ β₂ 𝕜) :
    ‖B.submatrix σ τ‖ ≤ ‖B‖ := by
  classical
  rw [_root_.Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
  let w : EuclideanSpace 𝕜 β₂ := WithLp.toLp 2 (Function.extend τ v.ofLp 0)
  have hw_zero (b : β₂) (hb : b ∉ Finset.univ.image τ) : w.ofLp b = 0 :=
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
  have hw_norm : ‖w‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ))
        (fun b _ hb => by simp [hw_zero b hb]),
      Finset.sum_image (fun _ _ _ _ h => hτ h)]
    exact Finset.sum_congr rfl fun a _ => by simp [w, hτ.extend_apply]
  have hmv_norm :
      ‖((_root_.Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap
          (B.submatrix σ τ)) v‖ ≤
        ‖(EuclideanSpace.equiv β₁ 𝕜).symm (B *ᵥ w.ofLp)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord (a : α₁) : ((B.submatrix σ τ) *ᵥ v.ofLp) a = (B *ᵥ w.ofLp) (σ a) := by
      simp only [_root_.Matrix.mulVec, dotProduct, _root_.Matrix.submatrix_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image τ))
          (fun b _ hb => by simp [hw_zero b hb]),
        Finset.sum_image (fun _ _ _ _ h => hτ h)]
      exact Finset.sum_congr rfl fun c _ => by simp [w, hτ.extend_apply]
    calc ∑ a : α₁, ‖((B.submatrix σ τ) *ᵥ v.ofLp) a‖ ^ 2
        = ∑ b ∈ Finset.univ.image σ, ‖(B *ᵥ w.ofLp) b‖ ^ 2 := by
          rw [Finset.sum_image (fun _ _ _ _ h => hσ h)]
          exact Finset.sum_congr rfl fun a _ => by rw [hcoord a]
      _ ≤ ∑ b : β₁, ‖(B *ᵥ w.ofLp) b‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  exact hmv_norm.trans ((_root_.Matrix.l2_opNorm_mulVec B w).trans_eq (by rw [hw_norm]))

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

/-- Reindexing rows and columns by equivalences preserves the `ℓ²` (`L2Operator`) norm:
`‖B.submatrix σ τ‖ = ‖B‖`. -/
theorem l2_opNorm_submatrix_equiv {𝕜 α₁ α₂ β₁ β₂ : Type*} [RCLike 𝕜]
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂] [DecidableEq α₂] [DecidableEq β₂]
    (σ : α₁ ≃ β₁) (τ : α₂ ≃ β₂) (B : Matrix β₁ β₂ 𝕜) :
    ‖B.submatrix σ τ‖ = ‖B‖ := by
  refine le_antisymm
    (Cslib.ForMathlib.Matrix.l2_opNorm_submatrix_le_of_injective σ.injective τ.injective B) ?_
  have h := Cslib.ForMathlib.Matrix.l2_opNorm_submatrix_le_of_injective
    σ.symm.injective τ.symm.injective (B.submatrix σ τ)
  simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using h

end Matrix
