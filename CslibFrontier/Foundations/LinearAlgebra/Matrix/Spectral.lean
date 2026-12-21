/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, spectral calculus, quadratic forms, and Gram realization)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral Calculus, Quadratic Forms, and Gram Realization for Hermitian Matrices

Reusable spectral-calculus, quadratic-form, Frobenius trace Cauchy–Schwarz, and Gram-factorization
lemmas for Hermitian and positive (semi)definite matrices over an `RCLike` scalar field `𝕜`,
bridging `Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.Analysis.Matrix.HermitianFunctionalCalculus`,
and `Mathlib.Analysis.Matrix.Order`.

## Main results

* **Isometry conjugation:** `Matrix.isometry_mul_conjTranspose_mul`,
  `Matrix.trace_isometry_mul_conjTranspose`, `Matrix.sum_norm_sq_isometry_mulVec`.
* **Spectral functional calculus:** `Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix`,
  `Matrix.IsHermitian.cfc_affine`,
  `Matrix.IsHermitian.re_trace_cfc`,
  `Matrix.IsHermitian.re_trace_mul_self_eq_sum_eigenvalues_sq`,
  `Matrix.IsHermitian.cfc_le_cfc_iff`, `Matrix.IsHermitian.posDef_cfc_iff`,
  `Matrix.IsHermitian.inv_cfc`, `Matrix.IsHermitian.le_smul_one_iff_eigenvalues_le`,
  `Matrix.IsHermitian.smul_one_le_iff_le_eigenvalues`.
* **Real-symmetric spectral diagonalization and Parseval:**
  `Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_transpose_mul_self`,
  `Cslib.ForMathlib.Matrix.IsHermitian.eigenvectorUnitary_mul_transpose_self`,
  `Cslib.ForMathlib.Matrix.IsHermitian.eq_mul_diagonal_mul_transpose`,
  `Cslib.ForMathlib.Matrix.IsHermitian.sum_sq_transpose_mulVec_eigenvectorUnitary`.
* **`toEuclideanCLM` spectral expansion and operator norm:**
  `Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis`,
  `Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eq_sum_eigenvectorBasis`,
  `Cslib.ForMathlib.Matrix.IsHermitian.opNorm_toEuclideanCLM_le_iff`,
  `Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm`.
* **Hermitian trace and Frobenius bounds:** `Matrix.IsHermitian.ofReal_re_trace`,
  `Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul`,
  `Matrix.IsHermitian.eq_zero_of_re_trace_mul_self_eq_zero`,
  `Matrix.sq_re_trace_mul_conjTranspose_le`.
* **Quadratic forms, coercivity, and Gram vectors:**
  `Matrix.IsHermitian.re_star_dotProduct_cfc_mulVec`,
  `Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg`,
  `Matrix.PosDef.exists_pos_mul_re_dotProduct_self_le`,
  `LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues`,
  `Matrix.PosSemidef.exists_gram_vectors`,
  `Matrix.PosSemidef.norm_apply_le_sqrt_mul_sqrt`.
* **Rectangular Rayleigh bounds:**
  `Matrix.re_star_dotProduct_self`,
  `Matrix.sum_norm_sq_mulVec_eq_re_dotProduct`,
  `Matrix.sum_norm_sq_mulVec_le_sup_eigenvalues`,
  `Matrix.exists_unit_sum_norm_sq_mulVec_eq_sup_eigenvalues`.
-/

public section

open Finset
open scoped MatrixOrder ComplexOrder InnerProductSpace

namespace Cslib.ForMathlib.Matrix

/-- Every real function is continuous on the finite real spectrum of a matrix. -/
theorem continuousOn_spectrum_matrix {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : _root_.Matrix n n 𝕜) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- The trace of a product of two Hermitian matrices is real:
`((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace`. -/
theorem IsHermitian.ofReal_re_trace_mul {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : _root_.Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((RCLike.re (A * B).trace : ℝ) : 𝕜) = (A * B).trace := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← _root_.Matrix.trace_conjTranspose, _root_.Matrix.conjTranspose_mul, hA.eq, hB.eq,
      _root_.Matrix.trace_mul_comm]
  exact RCLike.conj_eq_iff_re.mp (by simpa only [RCLike.star_def] using hstar)

end Cslib.ForMathlib.Matrix

namespace Matrix

/-! ### Isometry conjugation -/

section Isometry

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- Conjugation by a left isometry `Vᴴ * V = 1` is multiplicative:
`(V A Vᴴ)(V B Vᴴ) = V (A B) Vᴴ`. -/
theorem isometry_mul_conjTranspose_mul [Semiring R] [Star R] {V : Matrix m n R} [DecidableEq n]
    (hV : Vᴴ * V = 1) (A B : Matrix n n R) :
    (V * A * Vᴴ) * (V * B * Vᴴ) = V * (A * B) * Vᴴ := by
  calc
    (V * A * Vᴴ) * (V * B * Vᴴ)
      = V * A * (Vᴴ * V) * B * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (A * B) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Trace is invariant under conjugation by a left isometry `Vᴴ * V = 1`. -/
theorem trace_isometry_mul_conjTranspose [CommSemiring R] [Star R] {V : Matrix m n R}
    [DecidableEq n] (hV : Vᴴ * V = 1) (A : Matrix n n R) :
    (V * A * Vᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul]

end Isometry

/-! ### Hermitian symmetry, trace reality, and Frobenius Cauchy–Schwarz -/

section TraceAndFrobenius

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

omit [Fintype n] in
private theorem star_vecMul_eq_star_conjTranspose_mulVec (V : Matrix m n 𝕜) (v : m → 𝕜) :
    star v ᵥ* V = star (Vᴴ *ᵥ v) := by
  ext j
  simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply, star_sum, star_mul',
    star_star]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The real part of the Hermitian self-inner product `star v ⬝ᵥ v` equals
`∑ i, ‖v i‖ ^ 2`. -/
theorem re_star_dotProduct_self (v : m → 𝕜) :
    RCLike.re (star v ⬝ᵥ v) = ∑ i : m, ‖v i‖ ^ 2 := by
  rw [dotProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- A left isometry `Vᴴ * V = 1` preserves the Euclidean squared norm of vectors. -/
theorem sum_norm_sq_isometry_mulVec [DecidableEq n] {V : Matrix m n 𝕜} (hV : Vᴴ * V = 1)
    (v : n → 𝕜) :
    ∑ i : m, ‖(V *ᵥ v) i‖ ^ 2 = RCLike.re (star v ⬝ᵥ v) := by
  have h1 : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]
  rw [← re_star_dotProduct_self (V *ᵥ v), h1]

/-- The trace of a Hermitian matrix is real: `((RCLike.re A.trace : ℝ) : 𝕜) = A.trace`. -/
theorem IsHermitian.ofReal_re_trace {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ((RCLike.re A.trace : ℝ) : 𝕜) = A.trace := by
  have hstar : star A.trace = A.trace := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  exact RCLike.conj_eq_iff_re.mp (by simpa only [RCLike.star_def] using hstar)

/-- A Hermitian matrix with `RCLike.re (A * A).trace = 0` is zero. -/
theorem IsHermitian.eq_zero_of_re_trace_mul_self_eq_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (htr : RCLike.re (A * A).trace = 0) : A = 0 := by
  have hAA : (Aᴴ * A).trace = 0 := by
    have hHerm : (Aᴴ * A).IsHermitian := isHermitian_conjTranspose_mul_self A
    rw [← hHerm.ofReal_re_trace, hA.eq, htr, RCLike.ofReal_zero]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hAA

private theorem re_trace_mul_conjTranspose_eq_sum_norm_sq (A : Matrix m n 𝕜) :
    RCLike.re (A * Aᴴ).trace = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Frobenius Cauchy–Schwarz inequality for matrices over `𝕜`:
`(RCLike.re (A * Bᴴ).trace) ^ 2 ≤ RCLike.re (A * Aᴴ).trace * RCLike.re (B * Bᴴ).trace`. -/
theorem sq_re_trace_mul_conjTranspose_le (A B : Matrix m n 𝕜) :
    RCLike.re (A * Bᴴ).trace ^ 2 ≤
      RCLike.re (A * Aᴴ).trace * RCLike.re (B * Bᴴ).trace := by
  have habs : |RCLike.re (A * Bᴴ).trace| ≤ ∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
    rw [Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    exact (RCLike.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
  have hsq : RCLike.re (A * Bᴴ).trace ^ 2 ≤
      (∑ p : m × n, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  refine hsq.trans ?_
  rw [re_trace_mul_conjTranspose_eq_sum_norm_sq, re_trace_mul_conjTranspose_eq_sum_norm_sq,
    ← Fintype.sum_prod_type (fun p : m × n => ‖A p.1 p.2‖ ^ 2),
    ← Fintype.sum_prod_type (fun p : m × n => ‖B p.1 p.2‖ ^ 2)]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : m × n => ‖A p.1 p.2‖)
    (fun p : m × n => ‖B p.1 p.2‖)

end TraceAndFrobenius

/-! ### Spectral diagonalization and continuous functional calculus -/

section SpectralCFC

open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix)

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

private theorem IsHermitian.cfc_eq_mul_diagonal_conjTranspose (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  simpa only [IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    Function.comp_def] using hA.cfc_eq f

/-- Affine continuous functional calculus identity: `cfc (fun x => a + b * x) A = a • 1 + b • A`. -/
theorem IsHermitian.cfc_affine (hA : A.IsHermitian) (a b : ℝ) :
    cfc (fun x : ℝ => a + b * x) A = a • (1 : Matrix n n 𝕜) + b • A := by
  rw [cfc_const_add a (fun x : ℝ => b * x) A (continuousOn_spectrum_matrix A _) hA.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, cfc_const_mul_id b A hA.isSelfAdjoint]

private theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : n, (f (hA.eigenvalues i) : 𝕜) := by
  have hU : (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ * (hA.eigenvectorUnitary : Matrix n n 𝕜) = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hA.cfc_eq_mul_diagonal_conjTranspose f, trace_isometry_mul_conjTranspose hU, trace_diagonal]

/-- Real part of the trace of `cfc f A` equals `∑ i, f (hA.eigenvalues i)`. -/
theorem IsHermitian.re_trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (cfc f A).trace = ∑ i : n, f (hA.eigenvalues i) := by
  rw [hA.trace_cfc f, map_sum]
  exact Finset.sum_congr rfl fun i _ => RCLike.ofReal_re _

/-- For Hermitian `A`, `RCLike.re (A * A).trace = ∑ i, hA.eigenvalues i ^ 2`. -/
theorem IsHermitian.re_trace_mul_self_eq_sum_eigenvalues_sq (hA : A.IsHermitian) :
    RCLike.re (A * A).trace = ∑ i : n, hA.eigenvalues i ^ 2 := by
  have hsq : A * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [← sq, cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint]
  rw [hsq, hA.re_trace_cfc]

/-- Loewner inequality on `cfc` holds if and only if the scalar inequality holds on every
eigenvalue. -/
theorem IsHermitian.cfc_le_cfc_iff (hA : A.IsHermitian) {f g : ℝ → ℝ} :
    cfc f A ≤ cfc g A ↔ ∀ i : n, f (hA.eigenvalues i) ≤ g (hA.eigenvalues i) := by
  rw [cfc_le_iff f g A (ha := hA.isSelfAdjoint) (hf := continuousOn_spectrum_matrix A f)
    (hg := continuousOn_spectrum_matrix A g), hA.spectrum_real_eq_range_eigenvalues,
    Set.forall_mem_range]

/-- `cfc f A` is positive definite if and only if `f` is positive on every eigenvalue of `A`. -/
theorem IsHermitian.posDef_cfc_iff (hA : A.IsHermitian) {f : ℝ → ℝ} :
    (cfc f A).PosDef ↔ ∀ i : n, 0 < f (hA.eigenvalues i) := by
  rw [hA.cfc_eq_mul_diagonal_conjTranspose f, ← star_eq_conjTranspose,
    IsUnit.posDef_star_right_conjugate_iff (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)),
    posDef_diagonal_iff]
  exact forall_congr' fun i => RCLike.ofReal_pos

/-- Matrix inverse of `cfc f A` when `f` does not vanish on any eigenvalue of `A`. -/
theorem IsHermitian.inv_cfc (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i : n, f (hA.eigenvalues i) ≠ 0) :
    (cfc f A)⁻¹ = cfc (fun x : ℝ => (f x)⁻¹) A := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← cfc_mul f (fun x : ℝ => (f x)⁻¹) A (continuousOn_spectrum_matrix A _)
    (continuousOn_spectrum_matrix A _)]
  refine (cfc_congr fun x hx => ?_).trans (cfc_const_one ℝ A (ha := hA.isSelfAdjoint))
  obtain ⟨i, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ hx
  exact mul_inv_cancel₀ (hf i)

/-- A Hermitian matrix satisfies `A ≤ c • 1` if and only if every eigenvalue is at most `c`. -/
theorem IsHermitian.le_smul_one_iff_eigenvalues_le (hA : A.IsHermitian) {c : ℝ} :
    A ≤ c • (1 : Matrix n n 𝕜) ↔ ∀ i : n, hA.eigenvalues i ≤ c := by
  rw [← Algebra.algebraMap_eq_smul_one, le_algebraMap_iff_spectrum_le (ha := hA.isSelfAdjoint),
    hA.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

/-- A Hermitian matrix satisfies `c • 1 ≤ A` if and only if every eigenvalue is at least `c`. -/
theorem IsHermitian.smul_one_le_iff_le_eigenvalues (hA : A.IsHermitian) {c : ℝ} :
    c • (1 : Matrix n n 𝕜) ≤ A ↔ ∀ i : n, c ≤ hA.eigenvalues i := by
  rw [← Algebra.algebraMap_eq_smul_one, algebraMap_le_iff_le_spectrum (ha := hA.isSelfAdjoint),
    hA.spectrum_real_eq_range_eigenvalues, Set.forall_mem_range]

/-! ### Spectral quadratic forms and coercivity -/

/-- Spectral expansion of the quadratic form `RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v))` in the
eigenbasis of a Hermitian matrix `A`. -/
theorem IsHermitian.re_star_dotProduct_cfc_mulVec (hA : A.IsHermitian) (f : ℝ → ℝ) (v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ (cfc f A *ᵥ v)) =
      ∑ i : n, f (hA.eigenvalues i) *
        ‖((hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *ᵥ v) i‖ ^ 2 := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  rw [hA.cfc_eq_mul_diagonal_conjTranspose f]
  change RCLike.re (star v ⬝ᵥ ((U * diagonal (fun i => (f (hA.eigenvalues i) : 𝕜)) * Uᴴ) *ᵥ v)) =
    ∑ i : n, f (hA.eigenvalues i) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    star_vecMul_eq_star_conjTranspose_mulVec]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_mul,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- Coercivity of a positive definite matrix: there exists `m > 0` such that
`m * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v))` for all `v`. -/
theorem PosDef.exists_pos_mul_re_dotProduct_self_le {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.PosDef) :
    ∃ m > 0, ∀ v : n → 𝕜, m * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · exact ⟨1, one_pos, fun v => by simp [dotProduct]⟩
  · let m := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    have hm : 0 < m :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hA.eigenvalues_pos i
    have hle : m • (1 : Matrix n n 𝕜) ≤ A :=
      hA.isHermitian.smul_one_le_iff_le_eigenvalues.mpr fun i =>
        Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨m, hm, fun v => ?_⟩
    have hnn : 0 ≤ RCLike.re (star v ⬝ᵥ ((A - m • (1 : Matrix n n 𝕜)) *ᵥ v)) :=
      (RCLike.nonneg_iff.mp ((Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v)).1
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, map_sub,
      RCLike.smul_re] at hnn
    linarith

/-- A Hermitian matrix over an `RCLike` field whose real quadratic form is everywhere nonnegative
is positive semidefinite. -/
theorem PosSemidef.of_re_dotProduct_mulVec_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hquad : ∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x))) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA, fun x => RCLike.nonneg_iff.mpr ⟨hquad x, ?_⟩⟩
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    rw [← star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec]
  exact RCLike.conj_eq_iff_im.mp (by simpa only [RCLike.star_def] using hstar)

end SpectralCFC

/-! ### Gram realization -/

section Gram

variable {m n 𝕜 : Type*} [Fintype m] [RCLike 𝕜]

/-- Every positive semidefinite matrix `M` over `𝕜` is the Gram matrix of a family of vectors
in `EuclideanSpace 𝕜 m` for any equivalence `e : n ≃ m`: `⟪w i, w j⟫_𝕜 = M i j`. -/
theorem PosSemidef.exists_gram_vectors (e : n ≃ m) {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    ∃ w : n → EuclideanSpace 𝕜 m, ∀ i j, ⟪w i, w j⟫_𝕜 = M i j := by
  classical
  have : Fintype n := Fintype.ofEquiv m e.symm
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun i => WithLp.toLp 2 fun k => C (e.symm k) i, fun i j => ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← Equiv.sum_comp e, hC,
    Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.symm_apply_apply, Pi.star_apply, conjTranspose_apply, mul_comm]

/-- Entrywise Cauchy–Schwarz bound for any positive semidefinite matrix over an `RCLike` field:
`‖A i j‖ ≤ √(Re (A i i)) * √(Re (A j j))`. -/
theorem PosSemidef.norm_apply_le_sqrt_mul_sqrt {X 𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix X X 𝕜} (hA : A.PosSemidef) (i j : X) :
    ‖A i j‖ ≤ Real.sqrt (RCLike.re (A i i)) * Real.sqrt (RCLike.re (A j j)) := by
  have hB : (A.submatrix ![i, j] ![i, j]).PosSemidef := hA.submatrix ![i, j]
  have hdet : 0 ≤ (A.submatrix ![i, j] ![i, j]).det := hB.det_nonneg
  have hji : A j i = star (A i j) := by
    simpa only [conjTranspose_apply] using (congrFun (congrFun hA.isHermitian.eq j) i).symm
  have hdi := RCLike.nonneg_iff.mp (hA.diag_nonneg (i := i))
  have hdj := RCLike.nonneg_iff.mp (hA.diag_nonneg (i := j))
  have hdi_eq : ((RCLike.re (A i i) : ℝ) : 𝕜) = A i i :=
    RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr hdi.2)
  have hdj_eq : ((RCLike.re (A j j) : ℝ) : 𝕜) = A j j :=
    RCLike.conj_eq_iff_re.mp (RCLike.conj_eq_iff_im.mpr hdj.2)
  have hdet_eq : (A.submatrix ![i, j] ![i, j]).det =
      ((RCLike.re (A i i) * RCLike.re (A j j) - ‖A i j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [Matrix.det_fin_two]
    simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hji,
      RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow]
    rw [← hdi_eq, ← hdj_eq]
    push_cast
    rfl
  have hre : 0 ≤ RCLike.re (A i i) * RCLike.re (A j j) - ‖A i j‖ ^ 2 := by
    have h := (RCLike.nonneg_iff.mp (hdet_eq ▸ hdet)).1
    rwa [RCLike.ofReal_re] at h
  rw [← Real.sqrt_sq (norm_nonneg (A i j)), ← Real.sqrt_mul hdi.1]
  exact Real.sqrt_le_sqrt (sub_nonneg.mp hre)

end Gram

/-! ### Rectangular Rayleigh bounds -/

section SingularValue

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- For any matrix `M` over `𝕜` and vector `x`,
`∑ i, ‖(M *ᵥ x) i‖ ^ 2 = RCLike.re (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x))`. -/
theorem sum_norm_sq_mulVec_eq_re_dotProduct (M : Matrix m n 𝕜) (x : n → 𝕜) :
    ∑ i : m, ‖(M *ᵥ x) i‖ ^ 2 = RCLike.re (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)) := by
  rw [← re_star_dotProduct_self (M *ᵥ x), star_mulVec, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec]

/-- Rayleigh upper bound for rectangular matrices: `∑ i, ‖(M *ᵥ x) i‖ ^ 2` is at most
`λ_max(Mᴴ * M) * ∑ j, ‖x j‖ ^ 2`. -/
theorem sum_norm_sq_mulVec_le_sup_eigenvalues [Nonempty n] [DecidableEq n]
    (M : Matrix m n 𝕜) (x : n → 𝕜) :
    ∑ i : m, ‖(M *ᵥ x) i‖ ^ 2 ≤
      univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues *
        ∑ j : n, ‖x j‖ ^ 2 := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  let U : Matrix n n 𝕜 := hH.eigenvectorUnitary
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hexpand : RCLike.re (star x ⬝ᵥ ((Mᴴ * M) *ᵥ x)) =
      ∑ k : n, hH.eigenvalues k * ‖(Uᴴ *ᵥ x) k‖ ^ 2 := by
    have h := hH.re_star_dotProduct_cfc_mulVec id x
    rwa [cfc_id ℝ _ hH.isSelfAdjoint] at h
  have hparseval : ∑ k : n, ‖(Uᴴ *ᵥ x) k‖ ^ 2 = ∑ j : n, ‖x j‖ ^ 2 := by
    rw [Matrix.sum_norm_sq_isometry_mulVec hUU x, re_star_dotProduct_self]
  rw [sum_norm_sq_mulVec_eq_re_dotProduct, hexpand, ← hparseval, mul_sum]
  exact sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (le_sup' hH.eigenvalues (mem_univ k)) (sq_nonneg _)

/-- Attainment of `λ_max(Mᴴ * M)`: there exists a unit vector `x` with
`∑ i, ‖(M *ᵥ x) i‖ ^ 2 = λ_max(Mᴴ * M)`. -/
theorem exists_unit_sum_norm_sq_mulVec_eq_sup_eigenvalues [Nonempty n] [DecidableEq n]
    (M : Matrix m n 𝕜) :
    ∃ x : n → 𝕜, (∑ j : n, ‖x j‖ ^ 2) = 1 ∧
      ∑ i : m, ‖(M *ᵥ x) i‖ ^ 2 =
        univ.sup' univ_nonempty (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues := by
  have hH : (Mᴴ * M).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' univ_nonempty hH.eigenvalues
  let x : n → 𝕜 := ⇑(hH.eigenvectorBasis k)
  refine ⟨x, ?_, ?_⟩
  · have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [← sq_eq_one_iff.mpr (Or.inl h1), EuclideanSpace.norm_sq_eq]
  · rw [sum_norm_sq_mulVec_eq_re_dotProduct, hk, hH.eigenvalues_eq k]

end SingularValue

end Matrix

namespace Cslib.ForMathlib.Matrix

open scoped _root_.Matrix

/-! ### `toEuclideanCLM` spectral expansion and operator-norm characterization -/

section HermitianSpectral

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : _root_.Matrix n n 𝕜}

/-- `Matrix.toEuclideanCLM A` acts on each orthonormal eigenvector basis vector by scalar
multiplication by the corresponding real eigenvalue. -/
theorem IsHermitian.toEuclideanCLM_eigenvectorBasis (hA : A.IsHermitian) (i : n) :
    _root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  ext j
  simpa only [_root_.Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, Pi.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)] using congrFun (hA.mulVec_eigenvectorBasis i) j

/-- Spectral expansion of `Matrix.toEuclideanCLM A ψ` in the orthonormal eigenvector basis of a
Hermitian matrix `A`. -/
theorem IsHermitian.toEuclideanCLM_eq_sum_eigenvectorBasis (hA : A.IsHermitian)
    (ψ : EuclideanSpace 𝕜 n) :
    _root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A ψ =
      ∑ i : n, ((hA.eigenvalues i : 𝕜) * hA.eigenvectorBasis.repr ψ i) •
        hA.eigenvectorBasis i := by
  conv_lhs => rw [← hA.eigenvectorBasis.sum_repr ψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, IsHermitian.toEuclideanCLM_eigenvectorBasis hA, smul_smul, mul_comm]

/-- For a Hermitian matrix `A` over `𝕜` and `0 ≤ M`, its Euclidean operator norm is at most `M` if
and only if every eigenvalue satisfies `|hA.eigenvalues i| ≤ M`. -/
theorem IsHermitian.opNorm_toEuclideanCLM_le_iff (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) :
    ‖_root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ ≤ M ↔ ∀ i : n, |hA.eigenvalues i| ≤ M := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · have h1 := (_root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A).le_opNorm (hA.eigenvectorBasis i)
    rw [IsHermitian.toEuclideanCLM_eigenvectorBasis hA, norm_smul, RCLike.norm_ofReal,
      hA.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one] at h1
    exact h1.trans h
  · refine ContinuousLinearMap.opNorm_le_bound _ hM fun ψ => ?_
    have hsq : ‖_root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A ψ‖ ^ 2 ≤ (M * ‖ψ‖) ^ 2 := by
      rw [IsHermitian.toEuclideanCLM_eq_sum_eigenvectorBasis hA ψ,
        ← hA.eigenvectorBasis.repr.norm_map, ← hA.eigenvectorBasis.repr.norm_map ψ,
        mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hA.eigenvectorBasis.repr_apply_apply, inner_sum]
      simp only [inner_smul_right, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        norm_mul, RCLike.norm_ofReal, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg ψ))).mp hsq

/-- Every eigenvalue of a Hermitian matrix `A` over `𝕜` has magnitude at most
`‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖`. -/
theorem IsHermitian.abs_eigenvalues_le_opNorm (hA : A.IsHermitian) (i : n) :
    |hA.eigenvalues i| ≤ ‖_root_.Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖ :=
  (IsHermitian.opNorm_toEuclideanCLM_le_iff hA (norm_nonneg _)).mp le_rfl i

end HermitianSpectral

/-! ### Real symmetric diagonalization and Parseval -/

section RealSymmetric

variable {m' : Type*} [Fintype m'] [DecidableEq m'] {B : _root_.Matrix m' m' ℝ}

/-- For a real symmetric (Hermitian) matrix `B`, the orthogonal eigenvector matrix `U` satisfies
`Uᵀ * U = 1`. -/
@[simp]
theorem IsHermitian.eigenvectorUnitary_transpose_mul_self (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *
      (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ) = 1 := by
  simpa only [_root_.Matrix.star_eq_conjTranspose,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hB.eigenvectorUnitary

/-- For a real symmetric (Hermitian) matrix `B`, the orthogonal eigenvector matrix `U` satisfies
`U * Uᵀ = 1`. -/
@[simp]
theorem IsHermitian.eigenvectorUnitary_mul_transpose_self (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ) *
      (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ = 1 := by
  simpa only [Unitary.coe_star, _root_.Matrix.star_eq_conjTranspose,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hB.eigenvectorUnitary

/-- Real symmetric spectral diagonalization: `B = U * diagonal hB.eigenvalues * Uᵀ`. -/
theorem IsHermitian.eq_mul_diagonal_mul_transpose (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ) * _root_.Matrix.diagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, _root_.Matrix.star_eq_conjTranspose,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.id_comp] using hB.spectral_theorem

/-- Orthogonal Parseval norm identity in the real eigenbasis:
`∑ s, ((Uᵀ *ᵥ v) s) ^ 2 = ∑ x, v x ^ 2`. -/
@[simp]
theorem IsHermitian.sum_sq_transpose_mulVec_eigenvectorUnitary (hB : B.IsHermitian)
    (v : m' → ℝ) :
    ∑ s : m', ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) s ^ 2 =
      ∑ x : m', v x ^ 2 := by
  have hdot : ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) ⬝ᵥ
      ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) = v ⬝ᵥ v := by
    calc _ = (v ᵥ* (hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)) ⬝ᵥ
          ((hB.eigenvectorUnitary : _root_.Matrix m' m' ℝ)ᵀ *ᵥ v) := by
            rw [_root_.Matrix.mulVec_transpose]
      _ = v ⬝ᵥ v := by
            rw [← _root_.Matrix.dotProduct_mulVec, _root_.Matrix.mulVec_mulVec,
              IsHermitian.eigenvectorUnitary_mul_transpose_self hB, _root_.Matrix.one_mulVec]
  simpa only [dotProduct, sq] using hdot

end RealSymmetric

end Cslib.ForMathlib.Matrix

/-! ### Symmetric linear maps in their orthonormal eigenbasis -/

section LinearMapSpectral

/-- Spectral expansion of the real quadratic form `RCLike.re ⟪u, T u⟫_𝕜` in the orthonormal
eigenvector basis of a symmetric endomorphism `T`. -/
theorem LinearMap.IsSymmetric.re_inner_apply_self_eq_sum_eigenvalues
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T : Module.End 𝕜 E} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank 𝕜 E = n) (u : E) :
    RCLike.re ⟪u, T u⟫_𝕜 =
      ∑ i : Fin n, hT.eigenvalues hn i * ‖(hT.eigenvectorBasis hn).repr u i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.inner_map_map u (T u), PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn u i, RCLike.inner_apply, mul_assoc,
    RCLike.re_ofReal_mul, RCLike.mul_conj, ← map_pow, RCLike.ofReal_re]

end LinearMapSpectral
