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

open Cslib.ForMathlib.Matrix.IsHermitian
  (exists_ne_zero_re_inner_le_eigenvalues₀ exists_finrank_eq_le_re_inner
    exists_ne_zero_eigenvalues₀_le_re_inner exists_finrank_eq_re_inner_le)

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
  simpa [IsHermitian.eigenvalues] using (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg
    (Fintype.equivOfCardEq (Fintype.card_fin _) k)

/-- The square of `singularValues A k` equals the `k`-th largest eigenvalue of `Aᴴ * A`. -/
theorem singularValues_sq (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues A k ^ 2 = (isHermitian_conjTranspose_mul_self A).eigenvalues₀ k :=
  Real.sq_sqrt (eigenvalues₀_conjTranspose_mul_self_nonneg A k)

/-- Singular values are indexed in nonincreasing order. -/
theorem singularValues_antitone (A : Matrix m n 𝕜) : Antitone (singularValues A) :=
  fun _ _ h => Real.sqrt_le_sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues₀_antitone h)

/-- Every singular value of the zero matrix is `0`. -/
@[simp]
theorem singularValues_zero (k : Fin (Fintype.card n)) :
    singularValues (0 : Matrix m n 𝕜) k = 0 := by
  simpa [singularValues_eq, IsHermitian.eigenvalues] using congrArg Real.sqrt
    ((isHermitian_conjTranspose_mul_self (0 : Matrix m n 𝕜)).eigenvalues_eq
      (Fintype.equivOfCardEq (Fintype.card_fin _) k))

/-- Negating a matrix leaves its singular values unchanged. -/
@[simp]
theorem singularValues_neg (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues (-A) k = singularValues A k := by
  simp [singularValues_eq]

private theorem sup'_eigenvalues_eq_eigenvalues₀_zero [Nonempty n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => hA.eigenvalues₀_antitone (Fin.zero_le _)) ?_
  simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] using Finset.le_sup' hA.eigenvalues
    (Finset.mem_univ <| Fintype.equivOfCardEq (Fintype.card_fin _) ⟨0, Fintype.card_pos⟩)

end Basic

section Variational

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem norm_sq_toEuclideanLin_eq (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ^ 2 = RCLike.re ⟪v, toEuclideanLin (Aᴴ * A) v⟫_𝕜 := by
  simpa only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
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
via `Aᴴ * A` of `Cslib.ForMathlib.Matrix.IsHermitian.exists_ne_zero_re_inner_le_eigenvalues₀`, after
[Weyl1912],
§ 1): every subspace `W` of dimension at least `k + 1` contains a nonzero vector `v` with
`‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖`. -/
theorem exists_ne_zero_norm_toEuclideanLin_le_singularValues (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hW : k.val + 1 ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ ‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖ := by
  obtain ⟨v, hvW, hne, hle⟩ :=
    exists_ne_zero_re_inner_le_eigenvalues₀ (isHermitian_conjTranspose_mul_self A) k hW
  exact ⟨v, hvW, hne, (norm_toEuclideanLin_le_iff A k v).mpr hle⟩

/-- **Courant–Fischer–Weyl upper attainment for singular values** (rectangular corollary via
`Aᴴ * A` of `Cslib.ForMathlib.Matrix.IsHermitian.exists_finrank_eq_le_re_inner`, after [Weyl1912], §
1): there
exists a subspace `W` of dimension `k + 1` on which every vector satisfies
`singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖`. -/
theorem exists_finrank_eq_le_norm_toEuclideanLin (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = k.val + 1 ∧
        ∀ v ∈ W, singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
  obtain ⟨W, hdim, hge⟩ := exists_finrank_eq_le_re_inner (isHermitian_conjTranspose_mul_self A) k
  exact ⟨W, hdim, fun v hv => (singularValues_le_norm_toEuclideanLin_iff A k v).mpr (hge v hv)⟩

/-- **Courant–Fischer–Weyl lower variational bound for singular values** (rectangular corollary
via `Aᴴ * A` of `Cslib.ForMathlib.Matrix.IsHermitian.exists_ne_zero_eigenvalues₀_le_re_inner`, after
[Weyl1912],
§ 1): every subspace `W` of dimension at least `Fintype.card n - k` contains a nonzero vector `v`
with `singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖`. -/
theorem exists_ne_zero_singularValues_le_norm_toEuclideanLin (A : Matrix m n 𝕜)
    (k : Fin (Fintype.card n)) {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hW : Fintype.card n - k.val ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ singularValues A k * ‖v‖ ≤ ‖toEuclideanLin A v‖ := by
  obtain ⟨v, hvW, hne, hge⟩ :=
    exists_ne_zero_eigenvalues₀_le_re_inner (isHermitian_conjTranspose_mul_self A) k hW
  exact ⟨v, hvW, hne, (singularValues_le_norm_toEuclideanLin_iff A k v).mpr hge⟩

/-- **Courant–Fischer–Weyl lower attainment for singular values** (rectangular corollary via
`Aᴴ * A` of `Cslib.ForMathlib.Matrix.IsHermitian.exists_finrank_eq_re_inner_le`, after [Weyl1912], §
1): there
exists a subspace `W` of dimension `Fintype.card n - k` on which every vector satisfies
`‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖`. -/
theorem exists_finrank_eq_norm_toEuclideanLin_le (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = Fintype.card n - k.val ∧
        ∀ v ∈ W, ‖toEuclideanLin A v‖ ≤ singularValues A k * ‖v‖ := by
  obtain ⟨W, hdim, hle⟩ := exists_finrank_eq_re_inner_le (isHermitian_conjTranspose_mul_self A) k
  exact ⟨W, hdim, fun v hv => (norm_toEuclideanLin_le_iff A k v).mpr (hle v hv)⟩

/-- For a wide rectangular matrix (`Fintype.card m ≤ k`), the trailing singular value
`singularValues A k` is `0`. -/
theorem singularValues_eq_zero_of_card_le (A : Matrix m n 𝕜) {k : Fin (Fintype.card n)}
    (hk : Fintype.card m ≤ k.val) : singularValues A k = 0 := by
  have := (Submodule.finrank_le (toEuclideanLin A).range).trans finrank_euclideanSpace.le
  have := (LinearMap.finrank_range_add_finrank_ker (toEuclideanLin A)).trans finrank_euclideanSpace
  obtain ⟨v, hv, hne, hle⟩ := exists_ne_zero_singularValues_le_norm_toEuclideanLin A k
    (W := LinearMap.ker (toEuclideanLin A)) (by omega)
  rw [LinearMap.mem_ker.mp hv, norm_zero] at hle
  exact le_antisymm (le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hne))
    (singularValues_nonneg A k)

private theorem singularValues_le_conjTranspose [DecidableEq m] (A : Matrix m n 𝕜) {k : ℕ}
    (hkm : k < Fintype.card m) (hkn : k < Fintype.card n) :
    singularValues A ⟨k, hkn⟩ ≤ singularValues Aᴴ ⟨k, hkm⟩ := by
  rcases eq_or_lt_of_le (singularValues_nonneg A ⟨k, hkn⟩) with h0 | hpos
  · exact h0 ▸ singularValues_nonneg Aᴴ ⟨k, hkm⟩
  obtain ⟨W, hdim, hge⟩ := exists_finrank_eq_le_norm_toEuclideanLin A ⟨k, hkn⟩
  have hinj : Function.Injective ((toEuclideanLin A).comp W.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun ⟨v, hv⟩ hAv => Subtype.ext <| norm_eq_zero.mp <| by
      nlinarith [hge v hv, norm_nonneg v,
        show ‖toEuclideanLin A v‖ = 0 by simpa using congrArg norm hAv]
  obtain ⟨_, ⟨v, hvW, rfl⟩, hwne, hwle⟩ := exists_ne_zero_norm_toEuclideanLin_le_singularValues Aᴴ
    ⟨k, hkm⟩ (W := W.map (toEuclideanLin A)) (by
      rw [← Submodule.range_subtype W, ← LinearMap.range_comp,
        LinearMap.finrank_range_of_inj hinj, hdim])
  have hcs : ‖toEuclideanLin A v‖ ^ 2 ≤ ‖v‖ * ‖toEuclideanLin Aᴴ (toEuclideanLin A v)‖ :=
    (norm_sq_toEuclideanLin_eq A v).trans_le <| (RCLike.re_le_norm _).trans <| by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using
        norm_inner_le_norm v (toEuclideanLin (Aᴴ * A) v)
  exact le_of_mul_le_mul_right ((hge v hvW).trans <|
    le_of_mul_le_mul_right (by nlinarith [norm_nonneg v]) (norm_pos_iff.mpr hwne))
    (norm_pos_iff.mpr fun h => hwne (by simp [h]))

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
  have := (Submodule.finrank_le (WA ⊔ WB)).trans finrank_euclideanSpace.le
  have := Submodule.finrank_sup_add_finrank_inf_eq WA WB
  obtain ⟨v, ⟨hvA, hvB⟩, hne, hge⟩ := exists_ne_zero_singularValues_le_norm_toEuclideanLin (A + B)
    ⟨i.val + j.val, hij⟩ (W := WA ⊓ WB) (by dsimp; omega)
  rw [map_add, LinearMap.add_apply] at hge
  exact le_of_mul_le_mul_right
    (by linarith [hleA v hvA, hleB v hvB, norm_add_le (toEuclideanLin A v) (toEuclideanLin B v)])
    (norm_pos_iff.mpr hne)

private theorem singularValues_zero_le_of_forall {E : Matrix m n 𝕜} {M : ℝ}
    (hn : 0 < Fintype.card n)
    (hE : ∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin E v‖ ≤ M * ‖v‖) :
    singularValues E ⟨0, hn⟩ ≤ M := by
  obtain ⟨W, hdim, hge⟩ := exists_finrank_eq_le_norm_toEuclideanLin E ⟨0, hn⟩
  obtain ⟨⟨v, hvW⟩, hne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (by omega : 0 < Module.finrank 𝕜 ↥W)
  exact le_of_mul_le_mul_right ((hge v hvW).trans (hE v))
    (norm_pos_iff.mpr (Submodule.coe_eq_zero.not.mpr hne))

/-- **Weyl's operator-norm singular-value perturbation inequality** (rectangular singular-value
corollary after [Weyl1912], § 1, Satz I and the perturbation remark on pp. 445–447): if
`‖toEuclideanLin E v‖ ≤ M * ‖v‖` for all `v`, then
`|singularValues (A + E) k - singularValues A k| ≤ M` for every `k`. -/
theorem abs_singularValues_sub_le (A E : Matrix m n 𝕜) {M : ℝ}
    (hE : ∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin E v‖ ≤ M * ‖v‖)
    (k : Fin (Fintype.card n)) :
    |singularValues (A + E) k - singularValues A k| ≤ M := by
  have hup := singularValues_add_le A E (i := k) (j := ⟨0, k.pos⟩) (by simp)
  have hlo := singularValues_add_le (A + E) (-E) (i := k) (j := ⟨0, k.pos⟩) (by simp)
  simp only [add_neg_cancel_right, singularValues_neg, add_zero, Fin.eta] at hup hlo
  exact abs_le.mpr ⟨by linarith [singularValues_zero_le_of_forall k.pos hE],
    by linarith [singularValues_zero_le_of_forall k.pos hE]⟩

/-- **Weyl's Frobenius-norm singular-value perturbation inequality** (corollary of
`abs_singularValues_sub_le` via `Matrix.l2_opNorm_le_frobenius_norm`):
`|singularValues (A + E) k - singularValues A k| ≤ √(∑ i, ∑ j, ‖E i j‖ ^ 2)` for every `k`. -/
theorem abs_singularValues_sub_le_frobenius (A E : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    |singularValues (A + E) k - singularValues A k| ≤
      Real.sqrt (∑ i : m, ∑ j : n, ‖E i j‖ ^ 2) := by
  refine abs_singularValues_sub_le A E (fun v => le_trans
    (b := (open scoped Matrix.Norms.L2Operator in ‖E‖) * ‖v‖)
    (by simpa [Matrix.toLpLin_apply] using E.l2_opNorm_mulVec v.ofLp) ?_) k
  simpa [open scoped Matrix.Norms.Frobenius in Matrix.frobenius_norm_def E, Real.sqrt_eq_rpow] using
    mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_frobenius_norm E) (norm_nonneg v)

/-- An operator-norm bound `‖toEuclideanLin A v‖ ≤ ξ * ‖v‖` is equivalent to every singular
value of `A` being at most `ξ`. -/
theorem norm_toEuclideanLin_le_iff_singularValues_le (A : Matrix m n 𝕜) {ξ : ℝ} :
    (∀ v : EuclideanSpace 𝕜 n, ‖toEuclideanLin A v‖ ≤ ξ * ‖v‖) ↔
      ∀ k : Fin (Fintype.card n), singularValues A k ≤ ξ := by
  refine ⟨fun h k => (singularValues_antitone A (show ⟨0, k.pos⟩ ≤ k from Nat.zero_le _)).trans
      (singularValues_zero_le_of_forall k.pos h), fun h v => ?_⟩
  rcases isEmpty_or_nonempty n with _ | _
  · simp [Subsingleton.elim v 0]
  have h0 := singularValues_nonneg A ⟨0, Fintype.card_pos⟩
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (h0.trans (h _)) (norm_nonneg _))).mp ?_
  have hle : ‖toEuclideanLin A v‖ ^ 2 ≤ singularValues A ⟨0, Fintype.card_pos⟩ ^ 2 * ‖v‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply,
      sup'_eigenvalues_eq_eigenvalues₀_zero, singularValues_sq] using
      Matrix.sum_norm_sq_mulVec_le_sup_eigenvalues A v.ofLp
  rw [mul_pow]
  exact hle.trans <| mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (h _) 2) (sq_nonneg _)

/-- If every singular value of `A : Matrix m n ℝ` is at most `ξ`, then `ξ ^ 2 • 1 - A * Aᵀ` is
positive semidefinite. -/
theorem posSemidef_sub_mul_transpose_of_singularValues_le [DecidableEq m] (A : Matrix m n ℝ)
    {ξ : ℝ} (hsv : ∀ k : Fin (Fintype.card n), singularValues A k ≤ ξ) :
    (ξ ^ 2 • (1 : Matrix m m ℝ) - A * Aᵀ).PosSemidef := by
  refine Matrix.le_iff.mp ((isHermitian_mul_conjTranspose_self A).le_smul_one_iff_eigenvalues_le.mpr
    fun i => ?_)
  set k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))).symm i
  rw [show (isHermitian_mul_conjTranspose_self A).eigenvalues i = singularValues Aᴴ k ^ 2 from
    (singularValues_sq Aᴴ k).symm]
  by_cases hk : k.val < Fintype.card n
  · rw [singularValues_conjTranspose A k.isLt hk]
    nlinarith [singularValues_nonneg A ⟨k.val, hk⟩, hsv ⟨k.val, hk⟩]
  · simp [singularValues_eq_zero_of_card_le Aᵀ (Nat.le_of_not_lt hk), sq_nonneg]

/-- If `v ↦ A *ᵥ v` is injective on `n → 𝕜`, every eigenvalue of `Aᴴ * A` is strictly
positive. -/
theorem eigenvalues_conjTranspose_mul_self_pos (A : Matrix m n 𝕜)
    (hinj : ∀ v : n → 𝕜, A *ᵥ v = 0 → v = 0) (k : n) :
    0 < (isHermitian_conjTranspose_mul_self A).eigenvalues k :=
  (Matrix.PosDef.conjTranspose_mul_self A fun u v huv =>
    sub_eq_zero.mp (hinj (u - v) (by simp [Matrix.mulVec_sub, huv]))).eigenvalues_pos k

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

/-- The largest eigenvalues of `M * Mᴴ` and `Mᴴ * M` coincide for any matrix `M` over `𝕜`. -/
theorem sup_eigenvalues_mul_conjTranspose_eq {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]
    [Nonempty m] [Nonempty n] [DecidableEq m] [DecidableEq n] (M : Matrix m n 𝕜) :
    Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues =
      Finset.univ.sup' Finset.univ_nonempty
        (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues := by
  open Cslib.ForMathlib.Matrix in
  rw [sup'_eigenvalues_eq_eigenvalues₀_zero, sup'_eigenvalues_eq_eigenvalues₀_zero,
    ← singularValues_sq M, ← singularValues_conjTranspose M Fintype.card_pos Fintype.card_pos,
    singularValues_sq Mᴴ]
  congr 1
  simp only [Matrix.conjTranspose_conjTranspose]

end Matrix
