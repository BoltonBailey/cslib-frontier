/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, singular-value variational bounds and Weyl inequalities)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith

/-!
# Singular-value variational bounds and Weyl's perturbation inequalities

This module defines the nonincreasing singular values `singularValues A : Fin (Fintype.card n) → ℝ`
of a finite-dimensional rectangular matrix `A : Matrix m n 𝕜` over any `[RCLike 𝕜]` (covering both
`ℝ` and `ℂ` simultaneously) as `√(λ_k(Aᴴ * A))` via Mathlib's descending eigenvalue enumeration
`Matrix.IsHermitian.eigenvalues₀`, and establishes the standard rectangular singular-value
variational and perturbation inequalities:

1. **Rectangular duality and trailing zeros** (`singularValues_eq_zero_of_card_le`,
   `singularValues_conjTranspose`): `σ_k(A) = 0` whenever `Fintype.card m ≤ k`, and
   `σ_k(Aᴴ) = σ_k(A)` for all `k < min (Fintype.card m) (Fintype.card n)`.
2. **Courant–Fischer–Weyl singular-value variational characterization**
   (`exists_ne_zero_norm_toEuclideanLin_le_singularValues`,
   `exists_finrank_eq_le_norm_toEuclideanLin`,
   `exists_ne_zero_singularValues_le_norm_toEuclideanLin`,
   `exists_finrank_eq_norm_toEuclideanLin_le`): obtained directly from the Hermitian
   Courant–Fischer–Weyl theorems in `CauchyInterlacing` applied to `Aᴴ * A` using
   `‖toEuclideanLin A v‖ ^ 2 = RCLike.re ⟪v, toEuclideanLin (Aᴴ * A) v⟫_𝕜`.
3. **Weyl's additive singular-value inequality** (`singularValues_add_le`): for rectangular
   `A, B : Matrix m n 𝕜` and `i + j < Fintype.card n`,
   `σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)`.
4. **Weyl's singular-value perturbation inequalities** (`abs_singularValues_sub_le`,
   `abs_singularValues_sub_le_frobenius`): if `‖toEuclideanLin E v‖ ≤ M * ‖v‖` for all `v`, then
   `|σ_k(A + E) - σ_k(A)| ≤ M`; in particular,
   `|σ_k(A + E) - σ_k(A)| ≤ √(∑ i, ∑ j, ‖E i j‖ ^ 2)`.

## Scope and attribution

[Weyl1912] (§ 1, unnumbered Lemma on pp. 444–445, Satz I on pp. 445–446, and the perturbation
remark on p. 447) proves the underlying subspace-orthogonality and additive eigenvalue inequalities
for symmetric integral kernels in terms of reciprocal eigenvalues (noting in footnote `*` on
pp. 446–447 that the approximation argument transfers to unsymmetric kernels). The rectangular
matrix singular-value theorems below are standard finite-dimensional corollaries deduced here via
`Aᴴ * A` and Grassmann dimension counting rather than direct transcriptions of a theorem stated in
[Weyl1912], and are not registered in `CslibFrontierResults/`. The definition `singularValues` is
`noncomputable` (inheriting noncomputability from `Matrix.IsHermitian.eigenvalues₀` and
`Real.sqrt`).

## Main definitions

* `Cslib.ForMathlib.Matrix.singularValues`: nonincreasing singular values
  `Fin (Fintype.card n) → ℝ` of `A : Matrix m n 𝕜`, defined as `√(λ_k(Aᴴ * A))`.

## Main results

* `Cslib.ForMathlib.Matrix.singularValues_eq`, `Cslib.ForMathlib.Matrix.singularValues_nonneg`,
  `Cslib.ForMathlib.Matrix.singularValues_sq`, `Cslib.ForMathlib.Matrix.singularValues_antitone`,
  `Cslib.ForMathlib.Matrix.singularValues_zero`, `Cslib.ForMathlib.Matrix.singularValues_neg`:
  interface and basic properties of `singularValues`.
* `Cslib.ForMathlib.Matrix.singularValues_eq_zero_of_card_le`,
  `Cslib.ForMathlib.Matrix.singularValues_conjTranspose`: vanishing past `Fintype.card m` and
  agreement of the first `min (Fintype.card m) (Fintype.card n)` singular values of `A` and `Aᴴ`.
* `Cslib.ForMathlib.Matrix.exists_ne_zero_norm_toEuclideanLin_le_singularValues`,
  `Cslib.ForMathlib.Matrix.exists_finrank_eq_le_norm_toEuclideanLin`,
  `Cslib.ForMathlib.Matrix.exists_ne_zero_singularValues_le_norm_toEuclideanLin`,
  `Cslib.ForMathlib.Matrix.exists_finrank_eq_norm_toEuclideanLin_le`: Courant–Fischer–Weyl
  variational bounds for rectangular singular values.
* `Cslib.ForMathlib.Matrix.singularValues_add_le`: Weyl's additive singular-value inequality
  `σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)`.
* `Cslib.ForMathlib.Matrix.abs_singularValues_sub_le`,
  `Cslib.ForMathlib.Matrix.abs_singularValues_sub_le_frobenius`: Weyl's operator-norm and
  Frobenius-norm singular-value perturbation inequalities.
* `Cslib.ForMathlib.Matrix.norm_toEuclideanLin_le_iff_singularValues_le`,
  `Cslib.ForMathlib.Matrix.posSemidef_sub_mul_transpose_of_singularValues_le`: operator-norm
  characterization and positive semidefinite quadratic bound `ξ ^ 2 • 1 - A * Aᵀ`.
* `Cslib.ForMathlib.Matrix.eigenvalues_conjTranspose_mul_self_pos`: strict positivity of all
  eigenvalues of `Aᴴ * A` when `v ↦ A *ᵥ v` is injective.
* `Matrix.sup_eigenvalues_mul_conjTranspose_eq`: largest eigenvalues of `M * Mᴴ` and `Mᴴ * M`
  coincide (top-index corollary of `singularValues_conjTranspose`).

## References

* [H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*][Weyl1912]
-/

public section

open _root_.Matrix
open scoped Matrix ComplexOrder InnerProductSpace

namespace Cslib.ForMathlib.Matrix

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The `k`-th singular value of a rectangular matrix `A : Matrix m n 𝕜` over `[RCLike 𝕜]`
(covering `ℝ` and `ℂ`), indexed in nonincreasing order `σ_0 ≥ σ_1 ≥ ⋯ ≥ 0` and defined as
`√(λ_k(Aᴴ * A))` using Mathlib's descending eigenvalue enumeration
`Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def singularValues (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) : ℝ :=
  Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀ k)

/-- Definitional equation for `singularValues` in terms of `Matrix.IsHermitian.eigenvalues₀`. -/
theorem singularValues_eq (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues A k = Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀ k) := by
  rfl

/-- Every singular value is nonnegative. -/
theorem singularValues_nonneg (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    0 ≤ singularValues A k := by
  exact Real.sqrt_nonneg _

private theorem eigenvalues₀_conjTranspose_mul_self_nonneg (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) :
    0 ≤ (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k := by
  have heq : (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k =
      (posSemidef_conjTranspose_mul_self A).isHermitian.eigenvalues
        (Fintype.equivOfCardEq (Fintype.card_fin _) k) := by
    simp [IsHermitian.eigenvalues]
  rw [heq]
  exact (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg _

/-- The square of `singularValues A k` equals the `k`-th largest eigenvalue of `Aᴴ * A`. -/
theorem singularValues_sq (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues A k ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k := by
  exact Real.sq_sqrt (eigenvalues₀_conjTranspose_mul_self_nonneg A k)

/-- Singular values are indexed in nonincreasing order. -/
theorem singularValues_antitone (A : Matrix m n 𝕜) : Antitone (singularValues A) := by
  intro _ _ h
  exact Real.sqrt_le_sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone h)

/-- Every singular value of the zero matrix is `0`. -/
@[simp]
theorem singularValues_zero (k : Fin (Fintype.card n)) :
    singularValues (0 : Matrix m n 𝕜) k = 0 := by
  rw [singularValues_eq]
  have h0 : ((isHermitian_conjTranspose_mul_self (0 : Matrix m n 𝕜)).eigenvalues₀ k) =
      (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues₀ k := by
    congr 1
    simp
  rw [h0]
  have heig : (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues₀ k = 0 := by
    have heq : (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues₀ k =
        (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues
          (Fintype.equivOfCardEq (Fintype.card_fin _) k) := by
      simp [IsHermitian.eigenvalues]
    rw [heq, IsHermitian.eigenvalues_eq]
    simp
  rw [heig, Real.sqrt_zero]

/-- Negating a matrix leaves its singular values unchanged. -/
@[simp]
theorem singularValues_neg (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues (-A) k = singularValues A k := by
  simp only [singularValues_eq]
  congr 2
  simp [Matrix.conjTranspose_neg]

end Basic

section Variational

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem norm_sq_toEuclideanLin_eq (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ^ 2 = RCLike.re ⟪v, toEuclideanLin (Aᴴ * A) v⟫_𝕜 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
    sum_norm_sq_mulVec_eq_re_dotProduct A v.ofLp

private theorem norm_toEuclideanLin_le_iff (A : Matrix m n 𝕜) (k : Fin (Fintype.card n))
    (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖ ↔
      RCLike.re ⟪v, toEuclideanLin (Aᴴ * A) v⟫_𝕜 ≤
        (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k * ‖v‖ ^ 2 := by
  rw [← norm_sq_toEuclideanLin_eq, ← singularValues_sq, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (singularValues_nonneg A k) (norm_nonneg v))).symm

private theorem singularValues_le_norm_toEuclideanLin_iff (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) (v : EuclideanSpace 𝕜 n) :
    singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖ ↔
      (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k * ‖v‖ ^ 2 ≤
        RCLike.re ⟪v, toEuclideanLin (Aᴴ * A) v⟫_𝕜 := by
  rw [← norm_sq_toEuclideanLin_eq, ← singularValues_sq, ← mul_pow]
  exact (sq_le_sq₀ (mul_nonneg (singularValues_nonneg A k) (norm_nonneg v)) (norm_nonneg _)).symm

/-- **Courant–Fischer–Weyl upper variational bound for singular values** (rectangular corollary
via `Aᴴ * A` of `Matrix.IsHermitian.exists_ne_zero_re_inner_le_eigenvalues₀`, after [Weyl1912],
§ 1): every subspace `W` of dimension at least `k + 1` contains a nonzero vector `v` with
`‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖`. -/
theorem exists_ne_zero_norm_toEuclideanLin_le_singularValues (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hW : k.val + 1 ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ ‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖ := by
  obtain ⟨v, hvW, hne, hle⟩ :=
    (isHermitian_conjTranspose_mul_self A).exists_ne_zero_re_inner_le_eigenvalues₀ k hW
  exact ⟨v, hvW, hne, (norm_toEuclideanLin_le_iff A k v).mpr hle⟩

/-- **Courant–Fischer–Weyl upper attainment for singular values** (rectangular corollary via
`Aᴴ * A` of `Matrix.IsHermitian.exists_finrank_eq_le_re_inner`, after [Weyl1912], § 1): there
exists a subspace `W` of dimension `k + 1` on which every vector satisfies
`singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖`. -/
theorem exists_finrank_eq_le_norm_toEuclideanLin (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = k.val + 1 ∧
        ∀ v ∈ W, singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
  obtain ⟨W, hdim, hge⟩ :=
    (isHermitian_conjTranspose_mul_self A).exists_finrank_eq_le_re_inner k
  exact ⟨W, hdim, fun v hv => (singularValues_le_norm_toEuclideanLin_iff A k v).mpr (hge v hv)⟩

/-- **Courant–Fischer–Weyl lower variational bound for singular values** (rectangular corollary
via `Aᴴ * A` of `Matrix.IsHermitian.exists_ne_zero_eigenvalues₀_le_re_inner`, after [Weyl1912],
§ 1): every subspace `W` of dimension at least `Fintype.card n - k` contains a nonzero vector `v`
with `singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖`. -/
theorem exists_ne_zero_singularValues_le_norm_toEuclideanLin (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hW : Fintype.card n - k.val ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
  obtain ⟨v, hvW, hne, hge⟩ :=
    (isHermitian_conjTranspose_mul_self A).exists_ne_zero_eigenvalues₀_le_re_inner k hW
  exact ⟨v, hvW, hne, (singularValues_le_norm_toEuclideanLin_iff A k v).mpr hge⟩

/-- **Courant–Fischer–Weyl lower attainment for singular values** (rectangular corollary via
`Aᴴ * A` of `Matrix.IsHermitian.exists_finrank_eq_re_inner_le`, after [Weyl1912], § 1): there
exists a subspace `W` of dimension `Fintype.card n - k` on which every vector satisfies
`‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖`. -/
theorem exists_finrank_eq_norm_toEuclideanLin_le (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = Fintype.card n - k.val ∧
        ∀ v ∈ W, ‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖ := by
  obtain ⟨W, hdim, hle⟩ :=
    (isHermitian_conjTranspose_mul_self A).exists_finrank_eq_re_inner_le k
  exact ⟨W, hdim, fun v hv => (norm_toEuclideanLin_le_iff A k v).mpr (hle v hv)⟩

/-- For a wide rectangular matrix (`Fintype.card m ≤ k`), the trailing singular value
`singularValues A k` is `0`. -/
theorem singularValues_eq_zero_of_card_le (A : Matrix m n 𝕜) {k : Fin (Fintype.card n)}
    (hk : Fintype.card m ≤ k.val) : singularValues A k = 0 := by
  classical
  set L := toEuclideanLin A
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank 𝕜 (LinearMap.range L) ≤ Fintype.card m :=
    (Submodule.finrank_le _).trans finrank_euclideanSpace.le
  rw [finrank_euclideanSpace] at hrn
  obtain ⟨v, hv_ker, hne, hle⟩ := exists_ne_zero_singularValues_le_norm_toEuclideanLin A k
    (W := LinearMap.ker L) (by omega)
  have hzero : toEuclideanLin A v = 0 := LinearMap.mem_ker.mp hv_ker
  rw [hzero, norm_zero] at hle
  exact le_antisymm (le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hne))
    (singularValues_nonneg A k)

private theorem singularValues_le_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) {k : ℕ}
    (hkm : k < Fintype.card m) (hkn : k < Fintype.card n) :
    singularValues A ⟨k, hkn⟩ ≤ singularValues Aᴴ ⟨k, hkm⟩ := by
  rcases eq_or_lt_of_le (singularValues_nonneg A ⟨k, hkn⟩) with h0 | hpos
  · exact h0 ▸ singularValues_nonneg Aᴴ ⟨k, hkm⟩
  · obtain ⟨W, hdim, hge⟩ := exists_finrank_eq_le_norm_toEuclideanLin A ⟨k, hkn⟩
    have hinj : Function.Injective ((toEuclideanLin A).comp W.subtype) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, hv⟩ hAv
      have hle := hge v hv
      change toEuclideanLin A v = 0 at hAv
      rw [hAv, norm_zero] at hle
      exact Subtype.ext (norm_eq_zero.mp (le_antisymm (by nlinarith) (norm_nonneg v)))
    have hmap : Module.finrank 𝕜 (W.map (toEuclideanLin A)) = k + 1 := by
      have hrange : W.map (toEuclideanLin A) =
          LinearMap.range ((toEuclideanLin A).comp W.subtype) := by
        rw [LinearMap.range_comp, Submodule.range_subtype]
      rw [hrange, LinearMap.finrank_range_of_inj hinj, hdim]
    obtain ⟨w, hw, hwne, hwle⟩ := exists_ne_zero_norm_toEuclideanLin_le_singularValues Aᴴ
      ⟨k, hkm⟩ (W := W.map (toEuclideanLin A)) hmap.ge
    obtain ⟨v, hvW, rfl⟩ := Submodule.mem_map.mp hw
    have hvne : v ≠ 0 := fun h => hwne (by simp [h])
    have hcomp : toEuclideanLin Aᴴ (toEuclideanLin A v) = toEuclideanLin (Aᴴ * A) v := by
      change toLpLin 2 2 Aᴴ (toLpLin 2 2 A v) = toLpLin 2 2 (Aᴴ * A) v
      rw [← LinearMap.comp_apply, ← toLpLin_mul_same]
    have hcs : ‖toEuclideanLin A v‖ ^ 2 ≤ ‖v‖ * ‖toEuclideanLin (Aᴴ * A) v‖ := by
      rw [norm_sq_toEuclideanLin_eq]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm v _)
    rw [hcomp] at hwle
    have hAv_le : ‖toEuclideanLin A v‖ ≤ singularValues Aᴴ ⟨k, hkm⟩ * ‖v‖ := by
      have hprod : ‖toEuclideanLin A v‖ * ‖toEuclideanLin A v‖ ≤
          (singularValues Aᴴ ⟨k, hkm⟩ * ‖v‖) * ‖toEuclideanLin A v‖ := by
        nlinarith [norm_nonneg v]
      exact le_of_mul_le_mul_right hprod (norm_pos_iff.mpr hwne)
    exact le_of_mul_le_mul_right ((hge v hvW).trans hAv_le) (norm_pos_iff.mpr hvne)

/-- The first `min (Fintype.card m) (Fintype.card n)` singular values of `Aᴴ` and `A` coincide. -/
theorem singularValues_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) {k : ℕ}
    (hkm : k < Fintype.card m) (hkn : k < Fintype.card n) :
    singularValues Aᴴ ⟨k, hkm⟩ = singularValues A ⟨k, hkn⟩ :=
  le_antisymm
    (by simpa only [Matrix.conjTranspose_conjTranspose] using
      singularValues_le_conjTranspose Aᴴ hkn hkm)
    (singularValues_le_conjTranspose A hkm hkn)

end Variational

section Perturbation

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Weyl's additive singular-value inequality** (rectangular singular-value corollary after
[Weyl1912], § 1, Satz I on pp. 445–446): for rectangular matrices `A, B : Matrix m n 𝕜` and
indices `i + j < Fintype.card n`,
`singularValues (A + B) ⟨i + j, hij⟩ ≤ singularValues A i + singularValues B j`. -/
theorem singularValues_add_le (A B : Matrix m n 𝕜) {i j : Fin (Fintype.card n)}
    (hij : i.val + j.val < Fintype.card n) :
    singularValues (A + B) ⟨i.val + j.val, hij⟩ ≤ singularValues A i + singularValues B j := by
  obtain ⟨WA, hWA, hleA⟩ := exists_finrank_eq_norm_toEuclideanLin_le A i
  obtain ⟨WB, hWB, hleB⟩ := exists_finrank_eq_norm_toEuclideanLin_le B j
  have hsup : Module.finrank 𝕜 (WA ⊔ WB : Submodule 𝕜 (EuclideanSpace 𝕜 n)) ≤ Fintype.card n :=
    (Submodule.finrank_le _).trans finrank_euclideanSpace.le
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq WA WB
  obtain ⟨v, ⟨hvA, hvB⟩, hne, hge⟩ := exists_ne_zero_singularValues_le_norm_toEuclideanLin (A + B)
    ⟨i.val + j.val, hij⟩ (W := WA ⊓ WB) (by
      dsimp only
      omega)
  have htri : ‖toEuclideanLin (A + B) v‖ ≤ ‖toEuclideanLin A v‖ + ‖toEuclideanLin B v‖ := by
    rw [map_add, LinearMap.add_apply]
    exact norm_add_le _ _
  exact le_of_mul_le_mul_right (by linarith [hleA v hvA, hleB v hvB]) (norm_pos_iff.mpr hne)

private theorem singularValues_zero_le_of_forall {E : Matrix m n 𝕜} {M : ℝ}
    (hn : 0 < Fintype.card n)
    (hE : ∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin E v‖ ≤ M * ‖v‖) :
    singularValues E ⟨0, hn⟩ ≤ M := by
  obtain ⟨W, hdim, hge⟩ := exists_finrank_eq_le_norm_toEuclideanLin E ⟨0, hn⟩
  have hne_bot : W ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨v, hvW, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact le_of_mul_le_mul_right ((hge v hvW).trans (hE v)) (norm_pos_iff.mpr hne)

/-- **Weyl's operator-norm singular-value perturbation inequality** (rectangular singular-value
corollary after [Weyl1912], § 1, Satz I and the perturbation remark on pp. 445–447): if
`‖toEuclideanLin E v‖ ≤ M * ‖v‖` for all `v`, then
`|singularValues (A + E) k - singularValues A k| ≤ M` for every `k`. -/
theorem abs_singularValues_sub_le (A E : Matrix m n 𝕜) {M : ℝ}
    (hE : ∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin E v‖ ≤ M * ‖v‖)
    (k : Fin (Fintype.card n)) :
    |singularValues (A + E) k - singularValues A k| ≤ M := by
  have hn : 0 < Fintype.card n := Nat.zero_lt_of_lt k.isLt
  have hσE : singularValues E ⟨0, hn⟩ ≤ M := singularValues_zero_le_of_forall hn hE
  have hup : singularValues (A + E) k ≤ singularValues A k + singularValues E ⟨0, hn⟩ :=
    singularValues_add_le A E (i := k) (j := ⟨0, hn⟩) (by simp)
  have hlo : singularValues A k ≤ singularValues (A + E) k + singularValues E ⟨0, hn⟩ := by
    have h := singularValues_add_le (A + E) (-E) (i := k) (j := ⟨0, hn⟩) (by simp)
    simpa only [add_neg_cancel_right, singularValues_neg, add_zero, Fin.eta] using h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Weyl's Frobenius-norm singular-value perturbation inequality** (corollary of
`abs_singularValues_sub_le` via `Matrix.l2_opNorm_le_frobenius_norm`):
`|singularValues (A + E) k - singularValues A k| ≤ √(∑ i, ∑ j, ‖E i j‖ ^ 2)` for every `k`. -/
theorem abs_singularValues_sub_le_frobenius (A E : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    |singularValues (A + E) k - singularValues A k| ≤
      Real.sqrt (∑ i : m, ∑ j : n, ‖E i j‖ ^ 2) := by
  refine abs_singularValues_sub_le A E (fun v => ?_) k
  have hop : ‖toEuclideanLin E v‖ ≤ (open scoped Matrix.Norms.L2Operator in ‖E‖) * ‖v‖ := by
    simpa only [Matrix.toLpLin_apply, WithLp.toLp_ofLp] using E.l2_opNorm_mulVec v.ofLp
  have hfrob : (open scoped Matrix.Norms.Frobenius in ‖E‖) =
      Real.sqrt (∑ i : m, ∑ j : n, ‖E i j‖ ^ 2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using
      (open scoped Matrix.Norms.Frobenius in Matrix.frobenius_norm_def E)
  exact hop.trans (mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_le_frobenius_norm E).trans_eq hfrob) (norm_nonneg v))

/-- An operator-norm bound `‖toEuclideanLin A v‖ ≤ ξ * ‖v‖` is equivalent to every singular
value of `A` being at most `ξ`. -/
theorem norm_toEuclideanLin_le_iff_singularValues_le (A : Matrix m n 𝕜) {ξ : ℝ} :
    (∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin A v‖ ≤ ξ * ‖v‖) ↔
      ∀ k : Fin (Fintype.card n), singularValues A k ≤ ξ := by
  constructor
  · intro h k
    exact (singularValues_antitone A (show ⟨0, Nat.zero_lt_of_lt k.isLt⟩ ≤ k from
        Nat.zero_le _)).trans (singularValues_zero_le_of_forall (Nat.zero_lt_of_lt k.isLt) h)
  · intro h v
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hn : 0 < Fintype.card n := Fintype.card_pos_iff.mpr
      (by by_contra hne; rw [not_nonempty_iff] at hne; exact hv0 (Subsingleton.elim _ _))
    let k0 : Fin (Fintype.card n) := ⟨0, hn⟩
    obtain ⟨w, hwW, hw0, hw_le⟩ := exists_ne_zero_norm_toEuclideanLin_le_singularValues A k0
      (W := Submodule.span 𝕜 {v}) (by rw [finrank_span_singleton hv0])
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hwW
    have hc : 0 < ‖c‖ := norm_pos_iff.mpr fun h0 => hw0 (by simp [h0])
    have h0_le : ‖c‖ * ‖toEuclideanLin A v‖ ≤ ‖c‖ * (ξ * ‖v‖) := by
      calc ‖c‖ * ‖toEuclideanLin A v‖ = ‖toEuclideanLin A (c • v)‖ := by rw [map_smul, norm_smul]
        _ ≤ singularValues A k0 * (‖c‖ * ‖v‖) := by simpa [norm_smul] using hw_le
        _ ≤ ξ * (‖c‖ * ‖v‖) := mul_le_mul_of_nonneg_right (h k0) (by positivity)
        _ = ‖c‖ * (ξ * ‖v‖) := by ring
    exact le_of_mul_le_mul_left h0_le hc

/-- If every singular value of `A : Matrix m n ℝ` is at most `ξ`, then `ξ ^ 2 • 1 - A * Aᵀ` is
positive semidefinite. -/
theorem posSemidef_sub_mul_transpose_of_singularValues_le [DecidableEq m] (A : Matrix m n ℝ)
    {ξ : ℝ} (hsv : ∀ k : Fin (Fintype.card n), singularValues A k ≤ ξ) :
    (ξ ^ 2 • (1 : Matrix m m ℝ) - A * Aᵀ).PosSemidef := by
  by_cases hn : IsEmpty n
  · rw [show A * Aᵀ = 0 from by ext i j; simp [Matrix.mul_apply], sub_zero]
    exact Matrix.PosSemidef.one.smul (sq_nonneg ξ)
  rw [not_isEmpty_iff] at hn
  obtain ⟨i0⟩ := hn
  let v0 : EuclideanSpace ℝ n := EuclideanSpace.single i0 1
  have hA := (norm_toEuclideanLin_le_iff_singularValues_le A).mpr hsv
  have hξ : 0 ≤ ξ := by simpa [v0] using (norm_nonneg (toEuclideanLin A v0)).trans (hA v0)
  have hsvT : ∀ k : Fin (Fintype.card m), singularValues Aᵀ k ≤ ξ := fun k => by
    by_cases hk : k.val < Fintype.card n
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        singularValues_conjTranspose A k.isLt hk]
      exact hsv ⟨k.val, hk⟩
    · rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        singularValues_eq_zero_of_card_le Aᴴ (by simpa using not_lt.mp hk)]
      exact hξ
  have hAT := (norm_toEuclideanLin_le_iff_singularValues_le Aᵀ).mpr hsvT
  have hHerm : (ξ ^ 2 • (1 : Matrix m m ℝ) - A * Aᵀ).IsHermitian :=
    ((Matrix.isHermitian_one).smul (rfl : IsSelfAdjoint (ξ ^ 2))).sub (by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_mul_conjTranspose_self A)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x => ?_
  let xv : EuclideanSpace ℝ m := WithLp.toLp 2 x
  have hnormx : ‖xv‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [xv, sq, dotProduct]
  have hquad : star x ⬝ᵥ (ξ ^ 2 • (1 : Matrix m m ℝ) - A * Aᵀ) *ᵥ x =
      ξ ^ 2 * ‖xv‖ ^ 2 - ‖toEuclideanLin Aᵀ xv‖ ^ 2 := by
    have hns : ‖toEuclideanLin Aᵀ xv‖ ^ 2 = x ⬝ᵥ (A * Aᵀ) *ᵥ x := by
      rw [norm_sq_toEuclideanLin_eq Aᵀ xv]
      simp [EuclideanSpace.inner_eq_star_dotProduct, xv, dotProduct_comm,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toLpLin_apply]
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hnormx, hns]
  rw [hquad, sub_nonneg]
  nlinarith [hAT xv, norm_nonneg (toEuclideanLin Aᵀ xv), mul_nonneg hξ (norm_nonneg xv)]

/-- If `v ↦ A *ᵥ v` is injective on `n → 𝕜`, every eigenvalue of `Aᴴ * A` is strictly
positive. -/
theorem eigenvalues_conjTranspose_mul_self_pos (A : Matrix m n 𝕜)
    (hinj : ∀ v : n → 𝕜, A *ᵥ v = 0 → v = 0) (k : n) :
    0 < (isHermitian_conjTranspose_mul_self A).eigenvalues k := by
  have hinj' : Function.Injective A.mulVec := fun u v huv =>
    sub_eq_zero.mp (hinj (u - v) (by simp [Matrix.mulVec_sub, huv]))
  exact (Matrix.PosDef.conjTranspose_mul_self A hinj').eigenvalues_pos k

end Perturbation

section Examples

private example :
    let A : Matrix (Fin 2) (Fin 3) ℝ := !![3, 0, 0; 0, 1, 0]
    let E : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0]
    singularValues A 0 = 3 ∧
      singularValues A 2 = 0 ∧
      singularValues Aᴴ 0 = 3 ∧
      |singularValues (A + E) 0 - singularValues A 0| ≤ 1 := by
  intro A E
  have hnormA (v : EuclideanSpace ℝ (Fin 3)) :
      ‖toEuclideanLin A v‖ ^ 2 = 9 * v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    simp [A, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mulVec,
      dotProduct]
    ring
  have hle3 : singularValues A 0 ≤ 3 := by
    refine singularValues_zero_le_of_forall (by decide) fun v => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, hnormA, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hge3 : 3 ≤ singularValues A 0 := by
    set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hdim : Module.finrank ℝ (Submodule.span ℝ ({e0} : Set _)) = 1 :=
      finrank_span_singleton (by simp [e0])
    obtain ⟨v, hv, hne, hle⟩ := exists_ne_zero_norm_toEuclideanLin_le_singularValues A 0
      (W := Submodule.span ℝ ({e0} : Set _)) (by
        rw [hdim]
        decide)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c ≠ 0 := fun h => hne (by simp [h])
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hAv : ‖toEuclideanLin A (c • e0)‖ = 3 * |c| := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hnormA, mul_pow, sq_abs]
      simp [e0]
      norm_num
    rw [hAv, norm_smul, he0, Real.norm_eq_abs, mul_one] at hle
    exact le_of_mul_le_mul_right hle (abs_pos.mpr hc)
  have hσ0 : singularValues A 0 = 3 := le_antisymm hle3 hge3
  have hpert := abs_singularValues_sub_le_frobenius A E 0
  have hsum : ∑ i : Fin 2, ∑ j : Fin 3, ‖E i j‖ ^ 2 = 1 := by
    simp [E, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hsum, Real.sqrt_one] at hpert
  exact ⟨hσ0, singularValues_eq_zero_of_card_le A (by decide),
    (singularValues_conjTranspose A (by decide) (by decide)).trans hσ0, hpert⟩

private example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![3 * Complex.I, 0; 0, 0]
    let E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, Complex.I]
    singularValues (A + E) 1 ≤ singularValues A 0 + singularValues E 1 ∧
      |singularValues (A + E) 0 - singularValues A 0| ≤ 1 := by
  intro A E
  have hpert := abs_singularValues_sub_le_frobenius A E 0
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖E i j‖ ^ 2 = 1 := by
    simp [E, Fin.sum_univ_two]
  rw [hsum, Real.sqrt_one] at hpert
  exact ⟨singularValues_add_le A E (i := 0) (j := 1) (by decide), hpert⟩

end Examples

end Cslib.ForMathlib.Matrix

namespace Matrix

private theorem sup'_eigenvalues_eq_eigenvalues₀_zero {n 𝕜 : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => hA.eigenvalues₀_antitone (Fin.zero_le _)) ?_
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩
  have hi₀ : hA.eigenvalues i₀ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    simp [IsHermitian.eigenvalues, i₀]
  exact hi₀ ▸ Finset.le_sup' hA.eigenvalues (Finset.mem_univ i₀)

/-- The largest eigenvalues of `M * Mᴴ` and `Mᴴ * M` coincide for any matrix `M` over `𝕜`. -/
theorem sup_eigenvalues_mul_conjTranspose_eq {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n] (M : Matrix m n 𝕜) :
    Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues =
      Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues := by
  rw [sup'_eigenvalues_eq_eigenvalues₀_zero, sup'_eigenvalues_eq_eigenvalues₀_zero]
  have h0 : (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      (Matrix.isHermitian_conjTranspose_mul_self Mᴴ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    congr 1
    simp only [Matrix.conjTranspose_conjTranspose]
  rw [h0, ← Cslib.ForMathlib.Matrix.singularValues_sq Mᴴ ⟨0, Fintype.card_pos⟩,
    ← Cslib.ForMathlib.Matrix.singularValues_sq M ⟨0, Fintype.card_pos⟩,
    Cslib.ForMathlib.Matrix.singularValues_conjTranspose M Fintype.card_pos Fintype.card_pos]

end Matrix
