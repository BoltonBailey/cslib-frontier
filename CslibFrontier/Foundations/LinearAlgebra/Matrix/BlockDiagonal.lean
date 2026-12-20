/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, block-diagonal matrix calculus)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.LinearAlgebra.Lagrange

/-!
# Block-diagonal matrices as operators

A block-diagonal matrix acts independently on each component of a vector. For Hermitian
blocks over any `RCLike` field, the real continuous functional calculus also acts independently
on each block. Interpolate one polynomial on the finite union of the relevant spectra, then use
that block diagonalization commutes with polynomial evaluation.

## Main results

* `Matrix.reindex_blockDiagonal`: relabel the blocks by an equivalence.
* `Matrix.blockDiagonal_mulVec_apply`: blockwise action on vectors.
* `Cslib.ForMathlib.Matrix.cfc_blockDiagonal`: blockwise evaluation in the functional calculus.
* `Cslib.ForMathlib.Matrix.cfc_diagonal_real`: entrywise evaluation on a real diagonal matrix.
* `Cslib.ForMathlib.Matrix.spectrum_blockDiagonal_subset`: the real spectrum of a block-diagonal
  family is contained in the union of block spectra.
-/

public section

namespace Matrix

open Finset

/-- Reindexing the block labels independently of the matrix indices reindexes the family of
blocks. -/
theorem reindex_blockDiagonal {ι X Y α : Type*} [DecidableEq X] [DecidableEq Y] [Zero α]
    (e : X ≃ Y) (A : X → Matrix ι ι α) :
    reindex (Equiv.prodCongr (Equiv.refl ι) e) (Equiv.prodCongr (Equiv.refl ι) e)
      (blockDiagonal A) = blockDiagonal (A ∘ e.symm) := by
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp only [reindex_apply, submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.refl_symm, Equiv.refl_apply, blockDiagonal_apply,
    Function.comp_apply, e.symm.injective.eq_iff]

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Matrix-vector multiplication by a block diagonal matrix is blockwise. -/
theorem blockDiagonal_mulVec_apply {R : Type*} [NonUnitalNonAssocSemiring R] (A : X → Matrix ι ι R)
    (v : ι × X → R) (i : ι) (x : X) :
    (blockDiagonal A *ᵥ v) (i, x) = (A x *ᵥ fun j => v (j, x)) i := by
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by simp [blockDiagonal_apply, ite_mul]

variable [DecidableEq ι]

private def blockDiagonalAlgHom (𝕜 : Type*) [RCLike 𝕜] :
    (X → Matrix ι ι 𝕜) →ₐ[ℝ] Matrix (ι × X) (ι × X) 𝕜 where
  toRingHom := blockDiagonalRingHom ι X 𝕜
  commutes' z := by
    change blockDiagonal (fun _ : X => algebraMap ℝ (Matrix ι ι 𝕜) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal_smul z 1).trans (congrArg (z • ·) blockDiagonal_one)

private def diagonalRealAlgHom (𝕜 : Type*) [RCLike 𝕜] :
    (ι → ℝ) →ₐ[ℝ] Matrix ι ι 𝕜 where
  toFun v := diagonal fun i => (v i : 𝕜)
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  map_mul' u v := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_zero' := by
    ext i j
    simp
  map_add' u v := by
    ext i j
    by_cases h : i = j <;> simp [h]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {ι X 𝕜 : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq ι] [RCLike 𝕜]

/-- Evaluating a real function on a block-diagonal Hermitian matrix acts blockwise. -/
theorem cfc_blockDiagonal (f : ℝ → ℝ) (A : X → Matrix ι ι 𝕜)
    (hA : ∀ x, (A x).IsHermitian) :
    cfc f (blockDiagonal A) = blockDiagonal (fun x => cfc f (A x)) := by
  classical
  let T := spectrum ℝ (blockDiagonal A) ∪ ⋃ x, spectrum ℝ (A x)
  have hT : T.Finite := (blockDiagonal A).finite_real_spectrum.union
    (Set.finite_iUnion fun x => (A x).finite_real_spectrum)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hbig : IsSelfAdjoint (blockDiagonal A) :=
    (blockDiagonal_conjTranspose A).trans (congrArg blockDiagonal (funext hA))
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P _ hbig)]
  simp only [fun x => (cfc_congr fun r hr =>
    (hp r (Or.inr (Set.mem_iUnion.mpr ⟨x, hr⟩))).symm).trans
      (cfc_polynomial P (A x) (show IsSelfAdjoint (A x) from hA x))]
  change Polynomial.aeval (blockDiagonalAlgHom 𝕜 A) P =
    blockDiagonalAlgHom 𝕜 fun x => Polynomial.aeval (A x) P
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]

/-- Evaluating a real function on a real diagonal matrix acts entrywise. -/
theorem cfc_diagonal_real (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (diagonal fun i => (d i : 𝕜)) = diagonal fun i => (f (d i) : 𝕜) := by
  classical
  let A : Matrix ι ι 𝕜 := diagonal fun i => (d i : 𝕜)
  let T : Set ℝ := spectrum ℝ A ∪ Set.range d
  have hT : T.Finite := A.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hA : IsSelfAdjoint A := Matrix.isHermitian_diagonal_of_self_adjoint _ <| by
    ext i
    simp [RCLike.star_def]
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P A hA)]
  have hP : diagonal (fun i => (f (d i) : 𝕜)) = diagonalRealAlgHom 𝕜 (Polynomial.aeval d P) := by
    congr 1
    funext i
    simp only [Polynomial.aeval_pi_apply, Polynomial.coe_aeval_eq_eval, hp (d i) (Or.inr ⟨i, rfl⟩)]
  rw [hP]
  change Polynomial.aeval (diagonalRealAlgHom 𝕜 d) P =
    diagonalRealAlgHom 𝕜 (Polynomial.aeval d P)
  rw [Polynomial.aeval_algHom_apply]

/-- The real spectrum of a block-diagonal family is contained in the union of block spectra. -/
theorem spectrum_blockDiagonal_subset (T : X → Matrix ι ι 𝕜) :
    spectrum ℝ (blockDiagonal T) ⊆ ⋃ i : X, spectrum ℝ (T i) := by
  simpa only [blockDiagonalAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, blockDiagonalRingHom_apply, Pi.spectrum_eq] using
    AlgHom.spectrum_apply_subset (_root_.Matrix.blockDiagonalAlgHom (ι := ι) (X := X) 𝕜) T

end Cslib.ForMathlib.Matrix
