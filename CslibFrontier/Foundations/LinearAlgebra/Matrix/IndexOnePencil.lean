/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The normal form of a matrix pencil of index at most one

Let `E` and `F` be square matrices over a field, such that a vector `ζ` with `E ζ = 0` whose image
`F ζ` lies in the range of `E` is `0`. Then there are invertible `T` and `U` with

  `T E U = [[1, 0], [0, 0]]`,  `T F U = [[A, 0], [0, 1]]`

(`Cslib.ForMathlib.Matrix.exists_index_one_normalForm`). This is the Weierstrass form for index at
most one. It splits the equations `E ż = F z` into the differential equation `ẋ = A x` and the
algebraic equations `y = 0`. The two groups of unknowns belong to the complementary subspaces
`{ζ | F ζ ∈ range E}` and `ker E` (`Cslib.ForMathlib.Matrix.isCompl_ker_comap_range`).

## Main results

* `Cslib.ForMathlib.Matrix.isCompl_ker_comap_range`.
* `Cslib.ForMathlib.Matrix.exists_index_one_normalForm`.
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝕜]

omit [DecidableEq ι] in
private theorem mul_toMatrix_apply {κ : Type*} (M : Matrix ι ι 𝕜)
    (z : κ → ι → 𝕜) (i : ι) (s : κ) :
    (M * (Pi.basisFun 𝕜 ι).toMatrix z) i s = (M *ᵥ z s) i := rfl

omit [DecidableEq ι] in
/-- For a pencil of index at most one, the vectors that `F` maps into the range of `E` are a
complement of the kernel of `E`. -/
theorem isCompl_ker_comap_range {E F : Matrix ι ι 𝕜}
    (h : ∀ ζ η, E *ᵥ ζ = 0 → F *ᵥ ζ = E *ᵥ η → ζ = 0) :
    IsCompl (LinearMap.ker E.mulVecLin) ((LinearMap.range E.mulVecLin).comap F.mulVecLin) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2
    (Submodule.disjoint_def.2 fun ζ hE ⟨η, hη⟩ => h ζ η hE hη.symm)
  have h1 := E.mulVecLin.finrank_range_add_finrank_ker
  have h2 := ((LinearMap.range E.mulVecLin).mkQ ∘ₗ F.mulVecLin).finrank_range_add_finrank_ker
  have h3 := (LinearMap.range E.mulVecLin).finrank_quotient_add_finrank
  have h4 := Submodule.finrank_le
    (LinearMap.range ((LinearMap.range E.mulVecLin).mkQ ∘ₗ F.mulVecLin))
  rw [LinearMap.ker_comp, Submodule.ker_mkQ] at h2
  omega

/-- **The normal form of a pencil of index at most one.** The columns of `U` are a basis of
`{ζ | F ζ ∈ range E}` and a basis of `ker E`; those of `T'` are the images of the first under `E`
and of the second under `F`. -/
theorem exists_index_one_normalForm {E F : Matrix ι ι 𝕜}
    (h : ∀ ζ η, E *ᵥ ζ = 0 → F *ᵥ ζ = E *ᵥ η → ζ = 0) :
    ∃ (k r : ℕ) (T : Matrix (Fin k ⊕ Fin r) ι 𝕜)
      (T' U : Matrix ι (Fin k ⊕ Fin r) 𝕜) (U' : Matrix (Fin k ⊕ Fin r) ι 𝕜)
      (A : Matrix (Fin k) (Fin k) 𝕜),
      k + r = Fintype.card ι ∧ T' * T = 1 ∧ T * T' = 1 ∧ U * U' = 1 ∧ U' * U = 1 ∧
        T * E * U = fromBlocks 1 0 0 0 ∧
        T * F * U = fromBlocks A 0 0 1 := by
  set W := LinearMap.ker E.mulVecLin with hW
  set C := (LinearMap.range E.mulVecLin).comap F.mulVecLin
  have hC : IsCompl W C := isCompl_ker_comap_range h
  set bC := Module.finBasis 𝕜 C
  set bW := Module.finBasis 𝕜 W
  set b := (bC.prod bW).map (Submodule.prodEquivOfIsCompl C W hC.symm) with hb
  have hinl : ∀ i, b (.inl i) = bC i := fun i => by simp [hb]
  have hinr : ∀ j, b (.inr j) = bW j := fun j => by simp [hb]
  have hE0 : ∀ j, E *ᵥ (bW j : ι → 𝕜) = 0 := fun j => (bW j).property
  -- the images of the two bases are independent
  set y : Fin _ ⊕ Fin _ → ι → 𝕜 :=
    Sum.elim (fun i => E *ᵥ (bC i : ι → 𝕜)) fun j => F *ᵥ (bW j : ι → 𝕜) with hy
  have hli : LinearIndependent 𝕜 y := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    set u : C := ∑ i, g (.inl i) • bC i with hu
    set v : W := ∑ j, g (.inr j) • bW j with hv
    have h1 : E *ᵥ (u : ι → 𝕜) + F *ᵥ (v : ι → 𝕜) = 0 := by
      rw [← hg, Fintype.sum_sum_type]
      simp [hu, hv, hy, mulVec_sum, mulVec_smul]
    have hv0 : v = 0 := Subtype.ext <| h v (-u) v.property (by
      rw [mulVec_neg]; exact (neg_eq_of_add_eq_zero_right h1).symm)
    have hu0 : u = 0 := by
      have : (u : ι → 𝕜) ∈ W := by simpa [hv0, hW] using h1
      exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ this u.property)
    exact Sum.rec (Fintype.linearIndependent_iff.1 bC.linearIndependent _ hu0)
      (Fintype.linearIndependent_iff.1 bW.linearIndependent _ hv0)
  have hcard : Fintype.card (Fin (Module.finrank 𝕜 C) ⊕ Fin (Module.finrank 𝕜 W)) =
      Module.finrank 𝕜 (ι → 𝕜) := (Module.finrank_eq_card_basis b).symm
  set b' := basisOfLinearIndependentOfCardEqFinrank' y hli hcard with hb'
  have hb'y : ⇑b' = y := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  set e := Pi.basisFun 𝕜 ι
  have hTY := b'.toMatrix_mul_toMatrix_flip e
  have hTE : b'.toMatrix e * E = fromBlocks 1 0 0 0 * b.toMatrix e := by
    have : E * e.toMatrix b = e.toMatrix b' * fromBlocks 1 0 0 0 := by
      ext i (s | s)
      · rw [mul_toMatrix_apply, hinl, Matrix.mul_apply, Fintype.sum_sum_type]
        simp [Module.Basis.toMatrix_apply, hb'y, hy, e, Matrix.one_apply]
      · rw [mul_toMatrix_apply, hinr, hE0, Matrix.mul_apply, Fintype.sum_sum_type]
        simp
    rw [← Matrix.mul_one (_ * E), ← e.toMatrix_mul_toMatrix_flip b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ E, this, ← Matrix.mul_assoc, hTY, Matrix.one_mul]
  refine ⟨_, _, b'.toMatrix e, e.toMatrix b', e.toMatrix b, b.toMatrix e,
    (b'.toMatrix e * F * e.toMatrix b).toBlocks₁₁,
    by simpa [Module.finrank_pi] using hcard, e.toMatrix_mul_toMatrix_flip b', hTY,
    e.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip e, ?_, ?_⟩
  · rw [hTE, Matrix.mul_assoc, b.toMatrix_mul_toMatrix_flip e, Matrix.mul_one]
  · have hinr' : ∀ s j, (b'.toMatrix e * F * e.toMatrix b) s (.inr j) =
        (1 : Matrix (Fin _ ⊕ Fin _) (Fin _ ⊕ Fin _) 𝕜) s (.inr j) := fun s j => by
      rw [← hTY, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_toMatrix_apply, hinr]
      simp [Module.Basis.toMatrix_apply, hb'y, hy, e]
    have hinl' : ∀ i j, (b'.toMatrix e * F * e.toMatrix b) (.inr i) (.inl j) = 0 := fun i j => by
      obtain ⟨η, hη⟩ := (bC j).property
      have h0 : (b'.toMatrix e *ᵥ (F *ᵥ (bC j : ι → 𝕜))) (.inr i) = 0 := by
        rw [show F *ᵥ (bC j : ι → 𝕜) = E *ᵥ η from hη.symm, mulVec_mulVec, hTE, ← mulVec_mulVec]
        simp [mulVec, dotProduct]
      rwa [mulVec_mulVec, ← hinl] at h0
    ext (i | i) (j | j) <;> simp [hinr', hinl', Matrix.one_apply, toBlocks₁₁]

end Cslib.ForMathlib.Matrix
