/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Linarith

/-!
# Courant–Fischer–Weyl min-max theorem, Cauchy interlacing, and Weyl's inequalities

This module formalizes the variational spectral theory of finite-dimensional Hermitian matrices
over any `[RCLike 𝕜]` (covering both `ℝ` and `ℂ` simultaneously) directly on Mathlib's descending
eigenvalue enumeration `Matrix.IsHermitian.eigenvalues₀`:

1. **Courant–Fischer–Weyl variational principle** ([Fischer1905], [Courant1920], [Weyl1912]):
   upper and lower Rayleigh-quotient bounds and attaining subspaces for every eigenvalue
   `hA.eigenvalues₀ k` (`exists_ne_zero_re_inner_le_eigenvalues₀`, `exists_finrank_eq_le_re_inner`,
   `exists_ne_zero_eigenvalues₀_le_re_inner`, `exists_finrank_eq_re_inner_le`).
2. **Cauchy interlacing theorem** ([Cauchy1829], [Fischer1905]): for any isometric compression
   `Vᴴ * A * V` with `Vᴴ * V = 1` (`cauchyInterlacing_isometry`) and, as an immediate corollary,
   any principal submatrix `A.submatrix f f` for an embedding `f : m ↪ n`
   (`cauchyInterlacing_submatrix`),
   `λ_{k + (|n| - |m|)}(A) ≤ λ_k(B) ≤ λ_k(A)`.
3. **Weyl's additive, monotonicity, and operator-norm perturbation inequalities** ([Weyl1912]):
   `λ_{i + j}(A + B) ≤ λ_i(A) + λ_j(B)` (`weyl_add_le`),
   `λ_i(A) + λ_j(B) ≤ λ_{i + j - (|n| - 1)}(A + B)` (`weyl_le_add`),
   Loewner monotonicity `λ_k(A) ≤ λ_k(B)` when `(B - A).PosSemidef` (`weyl_mono_of_posSemidef`),
   and spectral stability `|λ_k(A + B) - λ_k(A)| ≤ M` (`weyl_abs_sub_le`,
   `weyl_abs_sub_le_of_eigenvalues₀`).

This fills the spectral-interlacing gap noted in
`CslibFrontier.Foundations.BooleanAnalysis.Hypercube` (where Huang's sensitivity theorem had to
replace Cauchy interlacing by a manual dimension count).

## Scope

This module proves finite-dimensional variational eigenvalue characterizations, Cauchy interlacing
for isometric compressions and principal submatrices, and Weyl's additive/monotonicity/perturbation
inequalities for Hermitian matrices over `[RCLike 𝕜]`. It does not formalize Hoffman–Wielandt
Frobenius-norm matching or Lidskii–Wielandt majorization inequalities.

## Main results

* `Cslib.ForMathlib.Matrix.card_le_of_conjTranspose_mul_eq_one`: an isometry `V : Matrix n m 𝕜`
  (`Vᴴ * V = 1`)
  forces `Fintype.card m ≤ Fintype.card n`.
* `Cslib.ForMathlib.Matrix.IsHermitian.exists_ne_zero_re_inner_le_eigenvalues₀`,
  `Cslib.ForMathlib.Matrix.IsHermitian.exists_finrank_eq_le_re_inner`,
  `Cslib.ForMathlib.Matrix.IsHermitian.exists_ne_zero_eigenvalues₀_le_re_inner`,
  `Cslib.ForMathlib.Matrix.IsHermitian.exists_finrank_eq_re_inner_le`: Courant–Fischer–Weyl min-max
  principle.
* `Cslib.ForMathlib.Matrix.IsHermitian.cauchyInterlacing_isometry`,
  `Cslib.ForMathlib.Matrix.IsHermitian.cauchyInterlacing_submatrix`: Cauchy interlacing theorems.
* `Cslib.ForMathlib.Matrix.IsHermitian.weyl_add_le`,
  `Cslib.ForMathlib.Matrix.IsHermitian.weyl_le_add`,
  `Cslib.ForMathlib.Matrix.IsHermitian.weyl_mono_of_posSemidef`,
  `Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le`,
  `Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le_of_eigenvalues₀`: Weyl's eigenvalue
  inequalities.

## References

* [A.-L. Cauchy, *Sur l'équation à l'aide de laquelle on détermine les inégalités séculaires des
  mouvements des planètes*][Cauchy1829]
* [E. Fischer, *Über quadratische Formen mit reellen Koeffizienten*][Fischer1905]
* [H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*][Weyl1912]
* [R. Courant, *Über die Eigenwerte bei den Differentialgleichungen der mathematischen
  Physik*][Courant1920]
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace
open Finset Matrix

namespace Cslib.ForMathlib.Matrix

section IsometryCard

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- An isometric matrix `V : Matrix n m 𝕜` (`Vᴴ * V = 1`) induces an injective map on column
spaces, forcing `Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_conjTranspose_mul_eq_one {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) :
    Fintype.card m ≤ Fintype.card n := by
  simpa only [Module.finrank_fintype_fun_eq_card] using
    LinearMap.finrank_le_finrank_of_injective (f := V.mulVecLin) <|
      Function.LeftInverse.injective (g := Vᴴ.mulVecLin) fun u => by simp [Matrix.mulVec_mulVec, hV]

end IsometryCard

namespace IsHermitian

section Variational

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n 𝕜}

/-- The `Fin (Fintype.card n)`-indexed orthonormal eigenvector basis matching `hA.eigenvalues₀`. -/
private noncomputable def eigenBasis₀ (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

private theorem norm_sq_eq_sum_repr (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    ‖v‖ ^ 2 = ∑ j : Fin (Fintype.card n), ‖(eigenBasis₀ hA).repr v j‖ ^ 2 := by
  rw [← (eigenBasis₀ hA).repr.norm_map v, EuclideanSpace.norm_sq_eq]

private theorem re_inner_toEuclideanLin_eq_sum (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 =
      ∑ j : Fin (Fintype.card n),
        hA.eigenvalues₀ j * ‖(eigenBasis₀ hA).repr v j‖ ^ 2 :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).re_inner_apply_self_eq_sum_eigenvalues
    finrank_euclideanSpace v

/-- Eigenvector span selected by a `Finset` of indices in `Fin (Fintype.card n)`. -/
private noncomputable def eigSpan (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card n))) :
    Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  Submodule.span 𝕜 (Set.range fun j : s => eigenBasis₀ hA j.val)

@[local simp]
private theorem finrank_eigSpan (hA : A.IsHermitian) (s : Finset (Fin (Fintype.card n))) :
    Module.finrank 𝕜 (eigSpan hA s) = s.card :=
  (finrank_span_eq_card <| (eigenBasis₀ hA).toBasis.linearIndependent.comp _
    Subtype.val_injective).trans (Fintype.card_coe s)

private theorem repr_eigSpan_eq_zero (hA : A.IsHermitian) {s : Finset (Fin (Fintype.card n))}
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA s) {j : Fin (Fintype.card n)} (hj : j ∉ s) :
    (eigenBasis₀ hA).repr v j = 0 := by
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by simp [hx, hy])
    (fun _ _ _ hx => by simp [hx]) hv
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  simp [show j ≠ i from fun h => hj (h ▸ hi)]

private theorem re_inner_le_of_mem_eigSpan_ge (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA (Finset.Ici k)) :
    RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 := by
  rw [re_inner_toEuclideanLin_eq_sum hA, norm_sq_eq_sum_repr hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Ici k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Ici.mp hj)) (sq_nonneg _)
  · simp [repr_eigSpan_eq_zero hA hv hj]

private theorem le_re_inner_of_mem_eigSpan_le (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA (Finset.Iic k)) :
    hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_eq_sum hA, norm_sq_eq_sum_repr hA, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ Finset.Iic k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone (Finset.mem_Iic.mp hj)) (sq_nonneg _)
  · simp [repr_eigSpan_eq_zero hA hv hj]

omit [DecidableEq n] in
/-- Grassmann intersection lemma: two subspaces whose dimensions sum to more than `Fintype.card n`
intersect nontrivially. -/
private theorem exists_ne_zero_mem_inf {W₁ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : Fintype.card n < Module.finrank 𝕜 W₁ + Module.finrank 𝕜 W₂) :
    ∃ v : EuclideanSpace 𝕜 n, v ∈ W₁ ∧ v ∈ W₂ ∧ v ≠ 0 := by
  have := (Submodule.finrank_le (W₁ ⊔ W₂)).trans finrank_euclideanSpace.le
  have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  obtain ⟨⟨v, h1, h2⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by omega : 0 < Module.finrank 𝕜 ↥(W₁ ⊓ W₂))
  exact ⟨v, h1, h2, Submodule.coe_eq_zero.not.mpr hne⟩

omit [DecidableEq n] in
/-- Three-subspace Grassmann intersection lemma used in Weyl's inequalities. -/
private theorem exists_ne_zero_mem_inf_three {W₁ W₂ W₃ : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : 2 * Fintype.card n <
      Module.finrank 𝕜 W₁ + Module.finrank 𝕜 W₂ + Module.finrank 𝕜 W₃) :
    ∃ v : EuclideanSpace 𝕜 n, v ∈ W₁ ∧ v ∈ W₂ ∧ v ∈ W₃ ∧ v ≠ 0 := by
  have := (Submodule.finrank_le (W₁ ⊔ W₂)).trans finrank_euclideanSpace.le
  have := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  obtain ⟨v, ⟨h1, h2⟩, h3, hne⟩ := exists_ne_zero_mem_inf (W₁ := W₁ ⊓ W₂) (W₂ := W₃) (by omega)
  exact ⟨v, h1, h2, h3, hne⟩

/-- **Courant–Fischer–Weyl upper variational bound** ([Fischer1905], [Courant1920], [Weyl1912]):
every subspace `W` of dimension at least `k + 1` contains a nonzero vector `v` with Rayleigh
quotient at most `hA.eigenvalues₀ k`. -/
theorem exists_ne_zero_re_inner_le_eigenvalues₀ (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (hW : k.val + 1 ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 := by
  obtain ⟨v, hvW, hvU, hne⟩ := exists_ne_zero_mem_inf (W₁ := W) (W₂ := eigSpan hA (Finset.Ici k))
    (by simp [Fin.card_Ici]; omega)
  exact ⟨v, hvW, hne, re_inner_le_of_mem_eigSpan_ge hA k hvU⟩

/-- **Courant–Fischer–Weyl upper attainment** ([Fischer1905], [Courant1920], [Weyl1912]): there
exists a subspace `W` of dimension `k + 1` on which every vector has Rayleigh quotient at least
`hA.eigenvalues₀ k`. -/
theorem exists_finrank_eq_le_re_inner (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = k.val + 1 ∧
        ∀ v ∈ W, hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 :=
  ⟨eigSpan hA (Finset.Iic k), by simp [Fin.card_Iic], fun _ => le_re_inner_of_mem_eigSpan_le hA k⟩

/-- **Courant–Fischer–Weyl lower variational bound** ([Fischer1905], [Courant1920], [Weyl1912]):
every subspace `W` of dimension at least `Fintype.card n - k` contains a nonzero vector `v` with
Rayleigh quotient at least `hA.eigenvalues₀ k`. -/
theorem exists_ne_zero_eigenvalues₀_le_re_inner (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (hW : Fintype.card n - k.val ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 := by
  obtain ⟨v, hvW, hvU, hne⟩ := exists_ne_zero_mem_inf (W₁ := W) (W₂ := eigSpan hA (Finset.Iic k))
    (by simp [Fin.card_Iic]; omega)
  exact ⟨v, hvW, hne, le_re_inner_of_mem_eigSpan_le hA k hvU⟩

/-- **Courant–Fischer–Weyl lower attainment** ([Fischer1905], [Courant1920], [Weyl1912]): there
exists a subspace `W` of dimension `Fintype.card n - k` on which every vector has Rayleigh
quotient at most `hA.eigenvalues₀ k`. -/
theorem exists_finrank_eq_re_inner_le (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = Fintype.card n - k.val ∧
        ∀ v ∈ W, RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 :=
  ⟨eigSpan hA (Finset.Ici k), by simp [Fin.card_Ici], fun _ => re_inner_le_of_mem_eigSpan_ge hA k⟩

/-- **Weyl's upper additive eigenvalue inequality** ([Weyl1912]): for Hermitian matrices `A, B` and
indices `i + j < |n|`, `λ_{i + j}(A + B) ≤ λ_i(A) + λ_j(B)`. -/
theorem weyl_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : i.val + j.val < Fintype.card n) :
    (hA.add hB).eigenvalues₀ ⟨i.val + j.val, hij⟩ ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j := by
  obtain ⟨v, hvA, hvB, hvW, hne⟩ := exists_ne_zero_mem_inf_three
    (W₁ := eigSpan hA (Finset.Ici i)) (W₂ := eigSpan hB (Finset.Ici j))
    (W₃ := eigSpan (hA.add hB) (Finset.Iic ⟨i.val + j.val, hij⟩))
    (by simp [Fin.card_Ici, Fin.card_Iic]; omega)
  have h1 := le_re_inner_of_mem_eigSpan_le (hA.add hB) _ hvW
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add] at h1
  exact le_of_mul_le_mul_right
    (by linarith [re_inner_le_of_mem_eigSpan_ge hA i hvA, re_inner_le_of_mem_eigSpan_ge hB j hvB])
    (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- **Weyl's lower additive eigenvalue inequality** ([Weyl1912]): for Hermitian matrices `A, B` and
indices `|n| - 1 ≤ i + j`, `λ_i(A) + λ_j(B) ≤ λ_{i + j - (|n| - 1)}(A + B)`. -/
theorem weyl_le_add (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : Fintype.card n - 1 ≤ i.val + j.val) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤
      (hA.add hB).eigenvalues₀ ⟨i.val + j.val - (Fintype.card n - 1), by omega⟩ := by
  obtain ⟨v, hvA, hvB, hvW, hne⟩ := exists_ne_zero_mem_inf_three
    (W₁ := eigSpan hA (Finset.Iic i)) (W₂ := eigSpan hB (Finset.Iic j))
    (W₃ := eigSpan (hA.add hB) (Finset.Ici ⟨i.val + j.val - (Fintype.card n - 1), by omega⟩))
    (by simp [Fin.card_Ici, Fin.card_Iic]; omega)
  have h1 := re_inner_le_of_mem_eigSpan_ge (hA.add hB) _ hvW
  rw [map_add, LinearMap.add_apply, inner_add_right, map_add] at h1
  exact le_of_mul_le_mul_right
    (by linarith [le_re_inner_of_mem_eigSpan_le hA i hvA, le_re_inner_of_mem_eigSpan_le hB j hvB])
    (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- **Weyl's Loewner monotonicity theorem** ([Weyl1912]): if `B - A` is positive semidefinite,
then `λ_k(A) ≤ λ_k(B)` for every `k`. -/
theorem weyl_mono_of_posSemidef (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  obtain ⟨W, hdim, hW⟩ := exists_finrank_eq_le_re_inner hA k
  obtain ⟨v, hvW, hne, hvB⟩ := exists_ne_zero_re_inner_le_eigenvalues₀ hB k hdim.ge
  exact le_of_mul_le_mul_right ((hW v hvW).trans <| le_trans (by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      dotProduct_sub, dotProduct_comm, sub_nonneg] using
      (RCLike.nonneg_iff.mp (hBA.dotProduct_mulVec_nonneg v.ofLp)).1) hvB)
    (sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- **Weyl's eigenvalue perturbation inequality** ([Weyl1912]) from a bound on the eigenvalues of
`B`: if `|λ_j(B)| ≤ M` for all `j`, then `|λ_k(A + B) - λ_k(A)| ≤ M` for every `k`. -/
theorem weyl_abs_sub_le_of_eigenvalues₀ (hA : A.IsHermitian) (hB : B.IsHermitian) {M : ℝ}
    (hM : ∀ j : Fin (Fintype.card n), |hB.eigenvalues₀ j| ≤ M) (k : Fin (Fintype.card n)) :
    |(hA.add hB).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ M := by
  have hup := weyl_add_le hA hB (i := k) (j := ⟨0, k.pos⟩) (by simp)
  have hlo := weyl_le_add hA hB (i := k) (j := ⟨Fintype.card n - 1, Nat.sub_lt k.pos one_pos⟩)
    (by simp)
  simp only [add_zero, Fin.eta, add_tsub_cancel_right] at hup hlo
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (hM ⟨Fintype.card n - 1, Nat.sub_lt k.pos one_pos⟩)).1],
    by linarith [(abs_le.mp (hM ⟨0, k.pos⟩)).2]⟩

/-- **Weyl's operator-norm perturbation inequality** ([Weyl1912]): if `|Re ⟨v, B v⟩| ≤ M ‖v‖²` for
all `v`, then `|λ_k(A + B) - λ_k(A)| ≤ M` for every `k`. -/
theorem weyl_abs_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) {M : ℝ}
    (hM : ∀ v : EuclideanSpace 𝕜 n, |RCLike.re ⟪v, toEuclideanLin B v⟫_𝕜| ≤ M * ‖v‖ ^ 2)
    (k : Fin (Fintype.card n)) :
    |(hA.add hB).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ M := by
  refine weyl_abs_sub_le_of_eigenvalues₀ hA hB (fun r => ?_) k
  simpa [re_inner_toEuclideanLin_eq_sum hB, (eigenBasis₀ hB).orthonormal.1 r,
    PiLp.single_apply, apply_ite, Finset.sum_ite_eq'] using hM (eigenBasis₀ hB r)

end Variational

section Interlacing

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m]
variable [DecidableEq n] [DecidableEq m]
variable {A : Matrix n n 𝕜}

/-- **Cauchy interlacing theorem for arbitrary isometric compressions** ([Cauchy1829],
[Fischer1905]): if `A : Matrix n n 𝕜` is Hermitian and `V : Matrix n m 𝕜` satisfies `Vᴴ * V = 1`,
then for every `k : Fin (Fintype.card m)`,
`λ_{k + (|n| - |m|)}(A) ≤ λ_k(Vᴴ * A * V) ≤ λ_k(A)`. -/
theorem cauchyInterlacing_isometry (hA : A.IsHermitian) {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (k : Fin (Fintype.card m)) :
    let hmn : Fintype.card m ≤ Fintype.card n := card_le_of_conjTranspose_mul_eq_one hV
    hA.eigenvalues₀
        ⟨k.val + (Fintype.card n - Fintype.card m), by have := k.isLt; omega⟩ ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k ∧
    (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k ≤
      hA.eigenvalues₀ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  intro hmn
  let L : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n := toEuclideanLin V
  have hinner u : RCLike.re ⟪L u, toEuclideanLin A (L u)⟫_𝕜 =
      RCLike.re ⟪u, toEuclideanLin (Vᴴ * A * V) u⟫_𝕜 := congrArg RCLike.re <| by
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, star_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, dotProduct_comm]
  have hnorm (u : EuclideanSpace 𝕜 m) : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa [L, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.re_star_dotProduct_self] using
      Matrix.sum_norm_sq_isometry_mulVec hV u.ofLp
  have hfin (W : Submodule 𝕜 _) := (Submodule.equivMapOfInjective L
    ((injective_iff_map_eq_zero L).mpr fun u hu => by simpa [hu] using (hnorm u).symm)
    W).finrank_eq.symm
  have hB := isHermitian_conjTranspose_mul_mul V hA
  constructor
  · obtain ⟨W, hW_dim, hW_le⟩ := exists_finrank_eq_re_inner_le hB k
    obtain ⟨_, ⟨u, huW, rfl⟩, hne, hv⟩ := exists_ne_zero_eigenvalues₀_le_re_inner hA
      ⟨k.val + (Fintype.card n - Fintype.card m), by grind⟩ (W := W.map L)
      (by simp [hfin, hW_dim]; omega)
    exact le_of_mul_le_mul_right ((hnorm u ▸ hinner u ▸ hv).trans (hW_le u huW))
      (hnorm u ▸ sq_pos_of_pos (norm_pos_iff.mpr hne))
  · obtain ⟨W, hW_dim, hW_ge⟩ := exists_finrank_eq_le_re_inner hB k
    obtain ⟨_, ⟨u, huW, rfl⟩, hne, hv⟩ := exists_ne_zero_re_inner_le_eigenvalues₀ hA
      ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ (W := W.map L) (by simp [hfin, hW_dim])
    exact le_of_mul_le_mul_right ((hW_ge u huW).trans (hnorm u ▸ hinner u ▸ hv))
      (hnorm u ▸ sq_pos_of_pos (norm_pos_iff.mpr hne))

/-- **Cauchy interlacing theorem for principal submatrices** ([Cauchy1829], [Fischer1905]):
for any Hermitian matrix `A : Matrix n n 𝕜` and any injection `f : m ↪ n`,
`λ_{k + (|n| - |m|)}(A) ≤ λ_k(A.submatrix f f) ≤ λ_k(A)`. -/
theorem cauchyInterlacing_submatrix (hA : A.IsHermitian) (f : m ↪ n)
    (k : Fin (Fintype.card m)) :
    let hmn : Fintype.card m ≤ Fintype.card n := Fintype.card_le_of_injective f f.injective
    hA.eigenvalues₀
        ⟨k.val + (Fintype.card n - Fintype.card m), by have := k.isLt; omega⟩ ≤
      (hA.submatrix f).eigenvalues₀ k ∧
    (hA.submatrix f).eigenvalues₀ k ≤
      hA.eigenvalues₀ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  let V : Matrix n m 𝕜 := (1 : Matrix n n 𝕜).submatrix id f
  have hV : Vᴴ * V = 1 := Matrix.ext fun i j => by
    simp [V, Matrix.mul_apply, Matrix.one_apply, f.injective.eq_iff]
  have hsub : Vᴴ * A * V = A.submatrix f f := Matrix.ext fun i j => by
    simp [V, Matrix.mul_apply, Matrix.one_apply]
  simpa only [show (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k =
    (hA.submatrix f).eigenvalues₀ k by congr 1] using cauchyInterlacing_isometry hA hV k

end Interlacing

end IsHermitian

end Cslib.ForMathlib.Matrix
