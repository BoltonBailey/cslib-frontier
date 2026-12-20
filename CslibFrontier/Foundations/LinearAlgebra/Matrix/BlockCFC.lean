/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, matrix block and reindex functional calculus)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Algebra.Algebra.Spectrum.Pi
import Mathlib.LinearAlgebra.Lagrange

/-!
# Block-diagonal, reindex, and unitary dilation functional calculus for `RCLike` matrices

This module provides reusable helper lemmas over any `[RCLike 𝕜]` scalar field for:
* matrix index-equivalence (`reindex`) compatibility for `cfc`, `spectrum`, and `≤`,
* unitary conjugation and `fromBlocks` functional calculus and spectrum compatibility,
* the Halmos unitary dilation of a rectangular contraction and a Young-type `2 × 2` block bound, and
* compression of `cfc` along an isometry that intertwines two Hermitian matrices.

## Main results

* `Cslib.ForMathlib.Matrix.reindex_le_reindex_iff`: reindexing preserves and reflects `≤`.
* `Cslib.ForMathlib.Matrix.add_smul_one_inv_eq_cfc`, `Cslib.ForMathlib.Matrix.cfc_div_add_eq`:
  resolvent identities `(A + s • 1)⁻¹ = cfc (fun t => (t + s)⁻¹) A` and
  `cfc (fun t => t / (t + s)) A = 1 - s • (A + s • 1)⁻¹`.
* `Cslib.ForMathlib.Matrix.cfc_unitary_conj`, `Cslib.ForMathlib.Matrix.spectrum_unitary_conj`:
  unitary conjugation commutes with `cfc` and preserves the real spectrum.
* `Cslib.ForMathlib.Matrix.cfc_fromBlocks_diagonal`: `cfc` acts blockwise on `fromBlocks A 0 0 B`.
* `Cslib.ForMathlib.Matrix.fromBlocks_dilation_unitary`: the Halmos unitary dilation.
* `Cslib.ForMathlib.Matrix.fromBlocks_conj_le_smul_diagonal`: the Young-type block inequality.
* `Cslib.ForMathlib.Matrix.cfc_reindex`, `Cslib.ForMathlib.Matrix.spectrum_reindex`:
  reindexing commutes with `cfc` and preserves the real spectrum.
* `Cslib.ForMathlib.Matrix.spectrum_fromBlocks_diagonal_subset`: real spectrum inclusion for
  `fromBlocks A 0 0 B`.
* `Cslib.ForMathlib.Matrix.conjTranspose_mul_cfc_mul_of_mul_eq`: `Vᴴ * cfc f Q * V = cfc f N`
  for an isometry `V` with `Q * V = V * N`.
-/

public section

open _root_.Matrix
open scoped MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

section OrderAndSpectral

variable {m n 𝕜 : Type*} [RCLike 𝕜]

/-- Reindexing reflects and preserves the Loewner order. -/
theorem reindex_le_reindex_iff (e : m ≃ n) {A B : Matrix m m 𝕜} :
    A.reindex e e ≤ B.reindex e e ↔ A ≤ B :=
  Matrix.posSemidef_submatrix_equiv (M := B - A) e.symm

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- For Hermitian `A` and scalar `s` with `hA.eigenvalues i + s ≠ 0` for every `i`,
`(A + s • 1)⁻¹ = cfc (fun t => (t + s)⁻¹) A`. -/
theorem add_smul_one_inv_eq_cfc {A : Matrix n n 𝕜} (hA : A.IsHermitian) {s : ℝ}
    (hne : ∀ i, hA.eigenvalues i + s ≠ 0) :
    (A + s • (1 : Matrix n n 𝕜))⁻¹ = cfc (fun t : ℝ => (t + s)⁻¹) A := by
  rw [← hA.inv_cfc hne, cfc_add (f := fun t => t) (g := fun _ => s), cfc_id' ℝ A hA.isSelfAdjoint,
    cfc_const s A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

/-- Resolvent identity `cfc (fun t => t / (t + s)) A = 1 - s • (A + s • 1)⁻¹` for `0 ≤ A` and
`0 < s`. -/
theorem cfc_div_add_eq {A : Matrix n n 𝕜} (hA : 0 ≤ A) {s : ℝ} (hs : 0 < s) :
    cfc (fun t : ℝ => t / (t + s)) A = 1 - s • (A + s • (1 : Matrix n n 𝕜))⁻¹ := by
  have hAh := hA.posSemidef.isHermitian
  rw [add_smul_one_inv_eq_cfc hAh fun i => by linarith [hA.posSemidef.eigenvalues_nonneg i],
    ← cfc_const_one ℝ A (ha := hAh.isSelfAdjoint),
    ← cfc_smul s _ A (continuousOn_spectrum_matrix A _),
    ← cfc_sub _ _ A (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _)]
  exact cfc_congr fun t ht => by grind [spectrum_nonneg_of_nonneg hA ht, smul_eq_mul]

private def unitaryConjStarAlgEquiv (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    Matrix m m 𝕜 ≃⋆ₐ[ℝ] Matrix n n 𝕜 where
  toFun A := Uᴴ * A * U
  invFun B := U * B * Uᴴ
  left_inv A := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.mul_assoc, hU2,
      Matrix.mul_one]
  right_inv B := by
    dsimp only
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul, Matrix.mul_assoc, hU1,
      Matrix.mul_one]
  map_mul' A B := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU2]
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by simp
  map_star' A := by simp [star_eq_conjTranspose, Matrix.mul_assoc]

/-- Functional calculus commutes with unitary conjugation (`Uᴴ * U = 1`, `U * Uᴴ = 1`). -/
theorem cfc_unitary_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (f : ℝ → ℝ) {T : Matrix m m 𝕜} (hT : T.IsHermitian) :
    Uᴴ * cfc f T * U = cfc f (Uᴴ * T * U) :=
  (unitaryConjStarAlgEquiv U hU1 hU2).toStarAlgHom.map_cfc f T (continuousOn_spectrum_matrix T f)
    (unitaryConjStarAlgEquiv U hU1 hU2).toLinearMap.continuous_of_finiteDimensional hT.isSelfAdjoint
    (isHermitian_conjTranspose_mul_mul U hT).isSelfAdjoint

/-- Unitary conjugation preserves the real spectrum. -/
theorem spectrum_unitary_conj (U : Matrix m n 𝕜) (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1)
    (T : Matrix m m 𝕜) : spectrum ℝ (Uᴴ * T * U) = spectrum ℝ T :=
  AlgEquiv.spectrum_eq (unitaryConjStarAlgEquiv U hU1 hU2).toAlgEquiv T

/-- Intertwining of continuous functional calculus: if `M` and `N` are Hermitian and
`A * N = M * A`, then `A * cfc f N = cfc f M * A`. -/
private theorem mul_cfc_eq_cfc_mul {M : Matrix m m 𝕜} {N : Matrix n n 𝕜}
    (hM : M.IsHermitian) (hN : N.IsHermitian) {A : Matrix m n 𝕜}
    (h : A * N = M * A) (f : ℝ → ℝ) :
    A * cfc f N = cfc f M * A := by
  have hpow : ∀ k : ℕ, A * N ^ k = M ^ k * A := Nat.rec (by simp) fun k ih => by
    rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc]
  let S := (M.finite_real_spectrum.union N.finite_real_spectrum).toFinset
  let P := Lagrange.interpolate S id f
  have hP {r} (hr : r ∈ S) := Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hr
  rw [(cfc_congr fun _ hr => (hP (by simp [S, hr])).symm).trans
        (cfc_polynomial P N hN.isSelfAdjoint),
    (cfc_congr fun _ hr => (hP (by simp [S, hr])).symm).trans
      (cfc_polynomial P M hM.isSelfAdjoint)]
  induction P using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial k r => simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hpow]

private def fromBlocksProdAlgHom (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    (Matrix m m 𝕜 × Matrix n n 𝕜) →ₐ[ℝ] Matrix (m ⊕ n) (m ⊕ n) 𝕜 where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := by simp only [Prod.fst_one, Prod.snd_one, fromBlocks_one]
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
  map_zero' := by simp only [Prod.fst_zero, Prod.snd_zero, fromBlocks_zero]
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, fromBlocks_add, add_zero]
  commutes' r := by
    ext x y
    rcases x with i | i <;> rcases y with j | j <;>
      simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]

/-- Functional calculus on a `2 × 2` block-diagonal Hermitian matrix acts blockwise. -/
theorem cfc_fromBlocks_diagonal (f : ℝ → ℝ) {A : Matrix m m 𝕜} {B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hD : (fromBlocks A 0 0 B).IsHermitian := by
    simp [IsHermitian, fromBlocks_conjTranspose, hA.eq, hB.eq]
  have h1 := mul_cfc_eq_cfc_mul hD hA (A := fromRows 1 0)
    (by ext (i | i) j <;> simp [Matrix.mul_apply, Matrix.one_apply]) f
  have h2 := mul_cfc_eq_cfc_mul hD hB (A := fromRows 0 1)
    (by ext (i | i) j <;> simp [Matrix.mul_apply, Matrix.one_apply]) f
  rw [← Matrix.mul_one (cfc f _),
    show (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) = fromCols (fromRows 1 0) (fromRows 0 1) by
      ext (i | i) (j | j) <;> simp [Matrix.one_apply],
    mul_fromCols, ← h1, ← h2]
  ext (i | i) (j | j) <;> simp

end OrderAndSpectral

section DilationsAndReindex

variable {m n k 𝕜 : Type*} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [RCLike 𝕜]

/-- The Halmos unitary dilation of a rectangular contraction `A` (`Aᴴ * A ≤ 1`):
`U = fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ)` satisfies
`Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
theorem fromBlocks_dilation_unitary {A : Matrix m n 𝕜} (hA : Aᴴ * A ≤ 1) :
    (fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ))ᴴ *
        fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ) = 1 ∧
      fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ) *
        (fromBlocks A (CFC.sqrt (1 - A * Aᴴ)) (CFC.sqrt (1 - Aᴴ * A)) (-Aᴴ))ᴴ = 1 := by
  have _ : Invertible (1 : Matrix m m 𝕜) := invertibleOne
  have _ : Invertible (1 : Matrix n n 𝕜) := invertibleOne
  have hA' : 0 ≤ 1 - A * Aᴴ := Matrix.nonneg_iff_posSemidef.mpr <| by
    simpa using (PosDef.fromBlocks₂₂ 1 A PosDef.one).mp <|
      (PosDef.fromBlocks₁₁ A 1 PosDef.one).mpr (by simpa using Matrix.le_iff.mp hA)
  have hcomm : A * CFC.sqrt (1 - Aᴴ * A) = CFC.sqrt (1 - A * Aᴴ) * A := by
    simpa only [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real, hA', sub_nonneg.mpr hA] using
      mul_cfc_eq_cfc_mul hA'.posSemidef.1 (sub_nonneg.mpr hA).posSemidef.1 (A := A)
        (by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]) _
  have := conjTranspose_mul _ A ▸ conjTranspose_mul A _ ▸ congrArg conjTranspose hcomm
  simp_all [fromBlocks_conjTranspose, fromBlocks_multiply, ← star_eq_conjTranspose,
    IsSelfAdjoint.star_eq, IsSelfAdjoint.of_nonneg, CFC.sqrt_mul_sqrt_self, sub_nonneg.mpr hA]

omit [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k] in
/-- Young-type `2 × 2` block bound for the Gram matrix of `T ≥ 0` on the columns `A`, `X`:
for `0 < ε`, `fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) ≤
  fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (Xᴴ * T * X))`. -/
theorem fromBlocks_conj_le_smul_diagonal {T : Matrix m m 𝕜} (hT : 0 ≤ T) (A : Matrix m n 𝕜)
    (X : Matrix m k 𝕜) {ε : ℝ} (hε : 0 < ε) :
    fromBlocks (Aᴴ * T * A) (Aᴴ * T * X) (Xᴴ * T * A) (Xᴴ * T * X) ≤
      fromBlocks ((1 + ε) • (Aᴴ * T * A)) 0 0 ((1 + ε⁻¹) • (Xᴴ * T * X)) := by
  rw [Matrix.le_iff]
  convert hT.posSemidef.conjTranspose_mul_mul_same
    (fromCols (Real.sqrt ε • A) (-((Real.sqrt ε)⁻¹ • X))) using 1
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc (fromRows _ _),
    mul_fromCols, fromRows_mul_fromCols]
  simp [Matrix.mul_assoc, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, smul_smul,
    Real.mul_self_sqrt hε.le, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne',
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne', ← mul_inv, add_smul]

/-- Functional calculus commutes with matrix reindexing by an equivalence. -/
theorem cfc_reindex (e : m ≃ n) (f : ℝ → ℝ) {A : Matrix m m 𝕜} (hA : A.IsHermitian) :
    cfc f (A.reindex e e) = (cfc f A).reindex e e :=
  ((reindexStarAlgEquiv ℝ 𝕜 e).toStarAlgHom.map_cfc f A (continuousOn_spectrum_matrix A f)
    (reindexStarAlgEquiv ℝ 𝕜 e).toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
    hA.isSelfAdjoint (hA.submatrix e.symm).isSelfAdjoint).symm

/-- Real spectrum is invariant under matrix reindexing by an equivalence. -/
theorem spectrum_reindex (e : m ≃ n) (A : Matrix m m 𝕜) :
    spectrum ℝ (A.reindex e e) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (reindexAlgEquiv ℝ 𝕜 e) A

/-- The real spectrum of `fromBlocks A 0 0 B` is contained in `spectrum ℝ A ∪ spectrum ℝ B`. -/
theorem spectrum_fromBlocks_diagonal_subset (A : Matrix m m 𝕜) (B : Matrix n n 𝕜) :
    spectrum ℝ (fromBlocks A 0 0 B) ⊆ spectrum ℝ A ∪ spectrum ℝ B := by
  simpa [fromBlocksProdAlgHom, Prod.spectrum_eq] using
    AlgHom.spectrum_apply_subset (fromBlocksProdAlgHom (𝕜 := 𝕜) m n) (A, B)

/-- Compression of `cfc` along an intertwining isometry: if `Vᴴ * V = 1`, `Q` is Hermitian, and
`Q * V = V * N`, then `Vᴴ * cfc f Q * V = cfc f N`. -/
theorem conjTranspose_mul_cfc_mul_of_mul_eq (f : ℝ → ℝ) {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1)
    {Q : Matrix m m 𝕜} {N : Matrix n n 𝕜} (hQ : Q.IsHermitian)
    (hQV : Q * V = V * N) : Vᴴ * cfc f Q * V = cfc f N := by
  have hN : N.IsHermitian :=
    (show Vᴴ * Q * V = N by rw [Matrix.mul_assoc, hQV, ← Matrix.mul_assoc, hV, Matrix.one_mul]) ▸
      isHermitian_conjTranspose_mul_mul V hQ
  rw [Matrix.mul_assoc, ← mul_cfc_eq_cfc_mul hQ hN hQV.symm f, ← Matrix.mul_assoc, hV,
    Matrix.one_mul]

end DilationsAndReindex

end Cslib.ForMathlib.Matrix
