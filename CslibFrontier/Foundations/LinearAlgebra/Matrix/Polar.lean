/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral -- shake: keep

/-!
# Unitary extension and polar decomposition of matrices

An isometry `V : n × ι`, `Vᴴ V = 1`, whose columns are placed at injective positions extends to a
unitary (`Cslib.ForMathlib.Matrix.exists_unitary_extension`): extend the orthonormal columns to an
orthonormal basis. Consequently a square matrix `y : m × n` with `|m| = |n|` has a **polar
decomposition** `y = R |y|` with `R` unitary and `|y| ≥ 0`, `|y|² = yᴴ y`
(`Cslib.ForMathlib.Matrix.exists_polar`): in an eigenbasis of `yᴴ y` the columns of `y` are
orthogonal, the normalized nonzero ones form an isometry, and `R` extends it.

## Main results

* `Cslib.ForMathlib.Matrix.exists_unitary_extension`: an isometry extends to a unitary.
* `Cslib.ForMathlib.Matrix.exists_polar`: polar decomposition of a square matrix; `yᴴ y ≤ 1` gives
  `|y| ≤ 1`.
* `Cslib.ForMathlib.Matrix.IsHermitian.exists_isometry_of_mul_self`: a Hermitian projection is
  `E Eᴴ` for an isometry `E`.
* `Cslib.ForMathlib.Matrix.exists_singular_value_decomposition`: rectangular diagonalization in
  orthonormal bases.
-/

public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace Cslib.ForMathlib.Matrix

private theorem orthonormal_columns {m n : Type*} [Fintype m] [DecidableEq n]
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    Orthonormal ℂ fun j => (WithLp.toLp 2 (fun i => V i j) : EuclideanSpace ℂ m) :=
  orthonormal_iff_ite.mpr fun j k => by
    simpa [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, Matrix.one_apply, mul_comm] using
      congrFun (congrFun hV j) k

/-- **Unitary extension of an isometry**: if the columns of `V : n × ι` are orthonormal and
`j : ι → n` is injective, some unitary `U` has the columns of `V` at the positions `j i`. -/
theorem exists_unitary_extension {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]
    (V : Matrix n ι ℂ) (hV : Vᴴ * V = 1) {j : ι → n}
    (hj : Function.Injective j) : ∃ U ∈ unitaryGroup n ℂ, ∀ k i, U k (j i) = V k i := by
  set v := Function.extend j (fun i => WithLp.toLp 2 fun k => V k i) 0
  have hv : Orthonormal ℂ ((Set.range j).domRestrict v) := by
    convert (orthonormal_columns V hV).comp _ (Equiv.ofInjective j hj).symm.injective
    exact funext fun ⟨_, ⟨i, rfl⟩⟩ => by simp [v, hj.extend_apply]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  exact ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b,
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary _ _, fun k i => by
      simp [Module.Basis.toMatrix_apply, hb (j i) ⟨i, rfl⟩, v, hj.extend_apply]⟩

/-- In the right eigenbasis of `yᴴ * y`, the normalized nonzero columns of `y * U` form an
isometry `W` scaling each column by `√(μ k)`. -/
private theorem exists_singular_columns {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (y : Matrix m n ℂ) :
    let hB := posSemidef_conjTranspose_mul_self y
    let μ := hB.1.eigenvalues
    let U : Matrix n n ℂ := hB.1.eigenvectorUnitary
    ∃ W : Matrix m {k : n // μ k ≠ 0} ℂ, Wᴴ * W = 1 ∧
      ∀ i k, (y * U) i k =
        if hk : μ k ≠ 0 then W i ⟨k, hk⟩ * (Real.sqrt (μ k) : ℂ) else 0 := by
  classical
  intro hB μ U
  set Y := y * U
  have hYY : Yᴴ * Y = diagonal fun k => (μ k : ℂ) := by
    simpa [Y, U, μ, Function.comp_def, Matrix.mul_assoc, Unitary.conjStarAlgAut_star_apply,
      star_eq_conjTranspose] using hB.1.conjStarAlgAut_star_eigenvectorUnitary
  have hs0 (k : {k : n // μ k ≠ 0}) : Real.sqrt (μ k.val) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (hB.eigenvalues_nonneg _) k.property.symm)).ne'
  refine ⟨Y.submatrix id Subtype.val * diagonal fun k => (((Real.sqrt (μ k.val))⁻¹ : ℝ) : ℂ),
    ?_, fun i k => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Y.submatrix id Subtype.val),
      conjTranspose_submatrix, ← Equiv.coe_refl, Matrix.submatrix_mul_equiv, hYY]
    refine Matrix.ext fun k l => ?_
    by_cases hkl : k = l
    · subst hkl
      have hmul : (Real.sqrt (μ k.val))⁻¹ * (μ k.val * (Real.sqrt (μ k.val))⁻¹) = 1 := by
        rw [mul_left_comm, ← mul_inv,
          Real.mul_self_sqrt (show 0 ≤ μ k.val from hB.eigenvalues_nonneg _),
          mul_inv_cancel₀ k.property]
      simp [diagonal_mul, mul_diagonal, -Complex.ofReal_inv, ← Complex.ofReal_mul, hmul]
    · simp [diagonal_mul, mul_diagonal, hkl, Subtype.val_inj]
  · split_ifs with hk
    · simp [mul_diagonal, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr (hs0 ⟨k, hk⟩))]
    · have h0 : ∑ i : m, ‖Y i k‖ ^ 2 = 0 := by
        simpa [Matrix.mul_apply, not_not.mp hk, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow] using congrArg Complex.re (congrFun (congrFun hYY k) k)
      simpa using (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0 i (mem_univ i)

/-- **Polar decomposition** of a square matrix `y : m × n`, `|m| = |n|`: a unitary `R` and
`h = |y| ≥ 0` with `h² = yᴴ y` and `y = R h`; if `yᴴ y ≤ 1` then `h ≤ 1`. -/
theorem exists_polar {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (y : Matrix m n ℂ) (hmn : Fintype.card m = Fintype.card n) :
    ∃ (R : Matrix m n ℂ) (h : Matrix n n ℂ), Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧ h.PosSemidef ∧
      h * h = yᴴ * y ∧ y = R * h ∧ (yᴴ * y ≤ 1 → h ≤ 1) := by
  classical
  set hB := posSemidef_conjTranspose_mul_self y
  let U := hB.1.eigenvectorUnitary
  obtain ⟨W, hW, hcolumns⟩ := exists_singular_columns y
  let σ : n ≃ m := Fintype.equivOfCardEq hmn.symm
  obtain ⟨U', hU', hU'W⟩ := exists_unitary_extension W hW
    (j := fun k => σ k.val) (fun _ _ hab => Subtype.ext (σ.injective hab))
  let R' : Matrix m n ℂ := U'.submatrix (Equiv.refl m) σ
  have hR'Y : R' * diagonal (RCLike.ofReal ∘ Real.sqrt ∘ hB.1.eigenvalues) = y * U.val := by
    ext i k
    rw [mul_diagonal, hcolumns]
    split_ifs with hk
    · simp [R', hU'W i ⟨k, hk⟩]
    · simp [not_not.mp hk]
  refine ⟨R' * U.valᴴ, cfc Real.sqrt (yᴴ * y),
    by simp [R', Matrix.mul_assoc, ← Matrix.mul_assoc ((star U').submatrix _ _), -Equiv.coe_refl,
      Matrix.submatrix_mul_equiv, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hU'],
    by simp [R', Matrix.mul_assoc, ← Matrix.mul_assoc _ U.val, ← star_eq_conjTranspose,
      Matrix.submatrix_mul_equiv, mem_unitaryGroup_iff.mp hU'],
    Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun _ _ => Real.sqrt_nonneg _), ?_, ?_,
    fun hB1 => ?_⟩
  · rw [← cfc_mul Real.sqrt Real.sqrt (yᴴ * y)]
    exact (cfc_congr fun _ hr => Real.mul_self_sqrt
      (spectrum_nonneg_of_nonneg hB.nonneg hr)).trans (cfc_id' ℝ _ hB.1.isSelfAdjoint)
  · rw [hB.1.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc R', ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self, Matrix.mul_one, hR'Y, Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem U.prop, Matrix.mul_one]
  · rw [← cfc_const_one ℝ (yᴴ * y) (ha := hB.1.isSelfAdjoint), hB.1.cfc_le_cfc_iff]
    exact fun i => Real.sqrt_le_one.mpr <|
      hB.1.le_smul_one_iff_eigenvalues_le.mp (by simpa using hB1) i

/-- A Hermitian projection factors through an isometry: `P = E Eᴴ` with `Eᴴ E = 1`, where the
columns of `E` are the eigenvectors of `P` for the eigenvalue `1`. -/
theorem IsHermitian.exists_isometry_of_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (hAA : A * A = A) :
    ∃ L : Finset n, ∃ E : Matrix n L ℂ, Eᴴ * E = 1 ∧ E * Eᴴ = A := by
  have hl01 (k : n) (hk : hA.eigenvalues k ≠ 1) : hA.eigenvalues k = 0 := by
    have h1 := congrArg (A *ᵥ ·) (hA.mulVec_eigenvectorBasis k)
    rw [Matrix.mulVec_mulVec, hAA, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul] at h1
    have := smul_left_injective ℝ
      ((WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero k)) h1.symm
    grind
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  refine ⟨univ.filter (hA.eigenvalues · = 1), U.submatrix (Equiv.refl n) Subtype.val, ?_, ?_⟩
  · rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← star_eq_conjTranspose,
      Unitary.coe_star_mul_self]
    exact Matrix.ext fun _ _ => by simp [Matrix.one_apply]
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    conv_rhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [star_eq_conjTranspose, mul_diagonal, conjTranspose_apply, submatrix_apply,
      Equiv.refl_apply, Function.comp_apply]
    rw [Finset.sum_coe_sort (univ.filter _) (fun k => U i k * star (U j k)), Finset.sum_filter]
    exact sum_congr rfl fun k _ => by split_ifs with hk <;> simp [U, hk, hl01]

/-- Rectangular singular value decomposition in orthonormal bases. The nonzero singular
values occupy matching positions specified by the injection into the left basis. -/
theorem exists_singular_value_decomposition {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (y : Matrix m n ℂ) :
    ∃ (μ : n → ℝ) (e : {k : n // μ k ≠ 0} ↪ m) (L : Matrix m m ℂ) (R : Matrix n n ℂ),
      (∀ k, 0 ≤ μ k) ∧ L ∈ unitaryGroup m ℂ ∧ R ∈ unitaryGroup n ℂ ∧
      ∀ i k, (Lᴴ * y * R) i k =
        if hk : μ k ≠ 0 then if i = e ⟨k, hk⟩ then (Real.sqrt (μ k) : ℂ) else 0 else 0 := by
  classical
  set hB := posSemidef_conjTranspose_mul_self y
  obtain ⟨W, hW, hcolumns⟩ := exists_singular_columns y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le <|
    (orthonormal_columns W hW).linearIndependent.fintype_card_le_finrank.trans_eq
      finrank_euclideanSpace
  obtain ⟨L, hL, hLW⟩ := exists_unitary_extension W hW e.injective
  refine ⟨hB.1.eigenvalues, e, L, hB.1.eigenvectorUnitary, hB.eigenvalues_nonneg, hL,
    hB.1.eigenvectorUnitary.prop, fun i k => ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  by_cases hk : hB.1.eigenvalues k ≠ 0
  · simp only [hcolumns, dite_eq_left hk, ← hLW _ ⟨k, hk⟩, ← mul_assoc, ← sum_mul,
      ← Matrix.mul_apply, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.mp hL, Matrix.one_apply,
      ite_mul, one_mul, zero_mul]
  · simp [hcolumns, hk]

end Cslib.ForMathlib.Matrix
