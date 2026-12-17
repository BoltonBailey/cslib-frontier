/-
Copyright (c) 2026 Edward Lockhart, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet

/-!
# Exterior Compound Matrices (Commutative-Ring Core)

For a square matrix `M : Matrix ι ι R` over a commutative ring and a linearly ordered index type
`ι`, the `k`-th exterior compound matrix `Matrix.compoundMatrix k M` is indexed by
`Set.powersetCard ι k` and has `(S, T)`-entry equal to the `k × k` minor of `M` on the increasing
enumerations of `S` and `T`.

This core module contains the `Real`-free and `Complex`-free commutative-ring and `StarRing`
algebra (`Matrix.compoundMatrix`, diagonal/identity evaluation, Cauchy–Binet multiplicativity,
conjugate transpose, and ring-homomorphism functoriality); continuity and complex
positive-semidefinite/unitary results live in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Compound`.

## Main definitions

* `Matrix.compoundMatrix`: the `k`-th exterior compound matrix on `Set.powersetCard ι k`.

## Main results

* `Matrix.compoundMatrix_diagonal`: the `k`-th compound matrix of a diagonal matrix.
* `Matrix.compoundMatrix_one`: the `k`-th compound matrix of the identity matrix.
* `Matrix.compoundMatrix_mul`: multiplicativity `compoundMatrix k (A * B) = compoundMatrix k A *
  compoundMatrix k B` via Cauchy–Binet.
* `Matrix.compoundMatrix_conjTranspose`: conjugate transpose commutes with `compoundMatrix k`.
* `Cslib.ForMathlib.Matrix.compoundMatrix_map`: ring-homomorphism functoriality of
  `compoundMatrix k`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Matrix

open Finset Set.powersetCard

section CommRing

variable {ι R : Type*} [LinearOrder ι] [CommRing R]

/-- The `k`-th exterior compound matrix of `M : Matrix ι ι R`, whose `(S, T)`-entry is the `k × k`
minor of `M` on the strictly increasing enumerations of `S, T : Set.powersetCard ι k`. -/
@[expose] def compoundMatrix (k : ℕ) (M : Matrix ι ι R) :
    Matrix (Set.powersetCard ι k) (Set.powersetCard ι k) R :=
  fun S T => (M.submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm T)).det

/-- The `k`-th compound matrix of a diagonal matrix is diagonal with `k`-fold products along each
`k`-subset `S`. -/
theorem compoundMatrix_diagonal [DecidableEq ι] (k : ℕ) (v : ι → R) :
    compoundMatrix k (diagonal v) =
      diagonal fun S : Set.powersetCard ι k => ∏ j : Fin k, v (ofFinEmbEquiv.symm S j) := by
  ext S T
  by_cases hST : S = T
  · subst hST
    have hsub : (diagonal v).submatrix (ofFinEmbEquiv.symm S) (ofFinEmbEquiv.symm S) =
        diagonal fun j : Fin k => v (ofFinEmbEquiv.symm S j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij,
          diagonal_apply_ne _ ((ofFinEmbEquiv.symm S).injective.ne hij)]
    rw [compoundMatrix, hsub, det_diagonal, diagonal_apply_eq]
  · obtain ⟨x, hxS, hxT⟩ := (exists_mem_notMem_iff_ne S T).mp hST
    obtain ⟨i₀, hi₀⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hxS
    rw [compoundMatrix, det_eq_zero_of_row_eq_zero i₀ fun j => by
      rw [submatrix_apply, diagonal_apply_ne v fun h =>
        hxT ((mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨j, hi₀ ▸ h.symm⟩)],
      diagonal_apply_ne _ hST]

/-- The `k`-th compound matrix of the identity is the identity. -/
@[simp] theorem compoundMatrix_one [DecidableEq ι] (k : ℕ) :
    compoundMatrix k (1 : Matrix ι ι R) = 1 := by
  simpa [← diagonal_one] using compoundMatrix_diagonal k (1 : ι → R)

/-- **Multiplicativity of compound matrices** (via Cauchy–Binet):
`compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B`. -/
theorem compoundMatrix_mul [Fintype ι] (k : ℕ) (A B : Matrix ι ι R) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext S T
  have hsub := (submatrix_mul A B (ofFinEmbEquiv.symm S) id (ofFinEmbEquiv.symm T)
    Function.bijective_id).symm
  rw [Matrix.mul_apply, compoundMatrix, ← hsub, det_mul_eq_sum_powersetCard]
  rfl

/-- Conjugate transpose commutes with `compoundMatrix k`. -/
theorem compoundMatrix_conjTranspose [StarRing R] (k : ℕ) (M : Matrix ι ι R) :
    compoundMatrix k Mᴴ = (compoundMatrix k M)ᴴ := by
  ext S T
  simp only [compoundMatrix, conjTranspose_apply, ← det_conjTranspose]
  rfl

end CommRing

end Matrix

namespace Cslib.ForMathlib.Matrix

/-- Applying a ring homomorphism `φ : R →+* S` entrywise commutes with `Matrix.compoundMatrix k`. -/
theorem compoundMatrix_map {ι R S : Type*} [LinearOrder ι] [CommRing R] [CommRing S]
    (k : ℕ) (φ : R →+* S) (M : Matrix ι ι R) :
    Matrix.compoundMatrix k (M.map φ) = (Matrix.compoundMatrix k M).map φ := by
  ext s' s
  simp only [Matrix.compoundMatrix, Matrix.map_apply]
  exact (RingHom.map_det φ _).symm

end Cslib.ForMathlib.Matrix
