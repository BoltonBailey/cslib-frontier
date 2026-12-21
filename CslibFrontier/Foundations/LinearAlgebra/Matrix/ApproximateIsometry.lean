/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SingularValueWeyl
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import Mathlib.Tactic.Linarith

/-!
# Matrix sphere-net bounds and approximate isometries

Deterministic `L²` operator-norm discretization lemmas for matrices on unit-sphere `ε`-nets
([Vershynin2012], Lemmas 5.3–5.4), together with Vershynin's approximate-isometry singular-value
equivalence (`‖Bᵀ * B - 1‖ ≤ max δ (δ ^ 2)` vs `σ_k(B) ∈ [1 - δ, 1 + δ]`, [Vershynin2012], Lemma
5.36) and its `N⁻¹ • (Aᵀ * A)` sample-gram scaling.

## Main results

* `Cslib.ForMathlib.Matrix.l2_opNorm_le_of_sphere_net`: rectangular matrix `L²` operator-norm
  discretization on a unit-sphere `ε`-net ([Vershynin2012], Lemma 5.3).
* `Cslib.ForMathlib.Matrix.l2_opNorm_le_of_quadratic_sphere_net`: quadratic-form discretization of
  the `L²` operator norm of a real symmetric matrix on a sphere `ε`-net ([Vershynin2012],
  Lemma 5.4).
* `Cslib.ForMathlib.Matrix.singularValues_smul`: scaling `σ_k(c • A) = ‖c‖ * σ_k(A)` over
  `[RCLike 𝕜]`.
* `Cslib.ForMathlib.Matrix.singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le`,
  `Cslib.ForMathlib.Matrix.l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc`:
  two-way approximate-isometry singular-value lemma ([Vershynin2012], Lemma 5.36).
* `Cslib.ForMathlib.Matrix.singularValues_mem_Icc_of_l2_opNorm_inv_smul_transpose_mul_sub_one_le`:
  scaled `‖N⁻¹ • (Aᵀ * A) - 1‖ ≤ max δ (δ ^ 2)` corollary.
-/

public section

open scoped BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

open Matrix

namespace Cslib.ForMathlib.Matrix

/-- Rectangular matrix `L²` operator-norm discretization on a unit-sphere `ε`-net for `ε < 1`
([Vershynin2012], Lemma 5.3). -/
theorem l2_opNorm_le_of_sphere_net {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (s : Finset (EuclideanSpace ℝ n))
    {ε C : ℝ} (hε' : ε < 1) (hC : 0 ≤ C)
    (hnet : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, √(∑ i : m, (A *ᵥ y.ofLp) i ^ 2) ≤ C) :
    ‖A‖ ≤ C / (1 - ε) := by
  rw [Matrix.l2_opNorm_def]
  refine Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_sphere_net _ s hε' hC hnet ?_
  intro y hy
  have hnorm : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A) y‖ = √(∑ i : m, (A *ᵥ y.ofLp) i ^ 2) := by
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  exact hnorm.symm ▸ hbound y hy

/-- Quadratic-form discretization of the `L²` operator norm of a real symmetric matrix on a
unit-sphere `ε`-net for `ε < 1 / 2` ([Vershynin2012], Lemma 5.4). -/
theorem l2_opNorm_le_of_quadratic_sphere_net {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (s : Finset (EuclideanSpace ℝ n))
    {ε C : ℝ} (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hnet : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)| ≤ C) :
    ‖A‖ ≤ C / (1 - 2 * ε) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net _
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) s hε' hC hnet ?_
  intro y hy
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  exact hbound y hy

private theorem singularValues_smul_le {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (c : 𝕜) (B : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues (c • B) k ≤ ‖c‖ * singularValues B k := by
  obtain ⟨W₁, hW₁, hge⟩ := exists_finrank_eq_le_norm_toEuclideanLin (c • B) k
  obtain ⟨W₂, hW₂, hle⟩ := exists_finrank_eq_norm_toEuclideanLin_le B k
  have hsup : Module.finrank 𝕜 (W₁ ⊔ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) ≤ Fintype.card n :=
    (Submodule.finrank_le _).trans finrank_euclideanSpace.le
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hinf_pos : 0 < Module.finrank 𝕜 ↥(W₁ ⊓ W₂) := by omega
  obtain ⟨⟨v, hv₁, hv₂⟩, hne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := 𝕜)).mp hinf_pos
  have hv_ne : v ≠ 0 := fun hv => hne (Subtype.ext hv)
  have hnorm_smul : ‖toEuclideanLin (c • B) v‖ = ‖c‖ * ‖toEuclideanLin B v‖ := by
    rw [map_smul, LinearMap.smul_apply, norm_smul]
  have h1 := hge v hv₁
  have h2 := mul_le_mul_of_nonneg_left (hle v hv₂) (norm_nonneg c)
  exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.mpr hv_ne)

/-- Scaling of singular values under scalar multiplication over `[RCLike 𝕜]`:
`σ_k(c • A) = ‖c‖ * σ_k(A)`. -/
theorem singularValues_smul {𝕜 : Type*} [RCLike 𝕜] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (c : 𝕜) (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    singularValues (c • A) k = ‖c‖ * singularValues A k := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, singularValues_zero, norm_zero, zero_mul]
  refine le_antisymm (singularValues_smul_le c A k) ?_
  have h := singularValues_smul_le c⁻¹ (c • A) k
  rw [inv_smul_smul₀ hc A, norm_inv] at h
  have hmul := mul_le_mul_of_nonneg_left h (norm_nonneg c)
  rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul

private theorem l2_opNorm_hermitian_sub_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    ‖H - 1‖ = ‖fun i : n => hH.eigenvalues i - 1‖ := by
  have hdiff : H - 1 = Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hH.eigenvectorUnitary
      (Matrix.diagonal fun i : n => hH.eigenvalues i - 1) := by
    have hdiag : (Matrix.diagonal fun i : n => hH.eigenvalues i - 1) =
        Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_sub, map_one, ← hH.spectral_theorem]
  rw [hdiff, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- Forward direction of Vershynin's approximate-isometry lemma ([Vershynin2012], Lemma 5.36):
if `‖Bᵀ * B - 1‖ ≤ max δ (δ ^ 2)` for `δ ≥ 0`, then every singular value of `B` lies in
`[1 - δ, 1 + δ]`. -/
theorem singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hB : ‖Bᵀ * B - 1‖ ≤ max δ (δ ^ 2))
    (k : Fin (Fintype.card n)) :
    1 - δ ≤ singularValues B k ∧ singularValues B k ≤ 1 + δ := by
  set H := Bᴴ * B
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hH_norm : ‖H - 1‖ ≤ max δ (δ ^ 2) := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) k
  have heig : singularValues B k ^ 2 = hH.eigenvalues i₀ := by
    rw [singularValues_sq B k]
    dsimp only [Matrix.IsHermitian.eigenvalues]
    simp only [H, i₀, Equiv.symm_apply_apply]
  have habs : |singularValues B k ^ 2 - 1| ≤ max δ (δ ^ 2) := by
    rw [heig]
    have hle : |hH.eigenvalues i₀ - 1| ≤ ‖fun i : n => hH.eigenvalues i - 1‖ :=
      Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun i : n => hH.eigenvalues i - 1) i₀
    exact hle.trans (l2_opNorm_hermitian_sub_one_eq hH ▸ hH_norm)
  have hs_nn : 0 ≤ singularValues B k := singularValues_nonneg B k
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp habs
  have hmax : max δ (δ ^ 2) ≤ 2 * δ + δ ^ 2 :=
    max_le (by nlinarith [sq_nonneg δ]) (by nlinarith)
  refine ⟨?_, ?_⟩
  · by_cases hδ1 : 1 ≤ δ
    · linarith
    · have hmax_eq : max δ (δ ^ 2) = δ := max_eq_left (by nlinarith)
      have hsq : (1 - δ) ^ 2 ≤ singularValues B k ^ 2 := by nlinarith [sq_nonneg δ]
      exact (sq_le_sq₀ (by linarith) hs_nn).mp hsq
  · have hsq : singularValues B k ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
    exact (sq_le_sq₀ hs_nn (by linarith)).mp hsq

/-- Scaled approximate-isometry singular-value bound: if `0 < N`, `0 ≤ δ`, and
`‖N⁻¹ • (Aᵀ * A) - 1‖ ≤ max δ (δ ^ 2)`, then every singular value of `A` lies in
`[√N * (1 - δ), √N * (1 + δ)]`. -/
theorem singularValues_mem_Icc_of_l2_opNorm_inv_smul_transpose_mul_sub_one_le
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {N δ : ℝ} (hN : 0 < N) (hδ : 0 ≤ δ)
    (hA : ‖N⁻¹ • (Aᵀ * A) - 1‖ ≤ max δ (δ ^ 2)) (k : Fin (Fintype.card n)) :
    √N * (1 - δ) ≤ singularValues A k ∧ singularValues A k ≤ √N * (1 + δ) := by
  have hsqrtN : 0 < √N := Real.sqrt_pos.mpr hN
  let B : Matrix m n ℝ := (√N)⁻¹ • A
  have hBB : Bᵀ * B = N⁻¹ • (Aᵀ * A) := by
    simp only [B, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← mul_inv, Real.mul_self_sqrt hN.le]
  obtain ⟨hlo, hhi⟩ :=
    singularValues_mem_Icc_of_l2_opNorm_transpose_mul_sub_one_le B hδ (hBB ▸ hA) k
  have hsig : singularValues B k = (√N)⁻¹ * singularValues A k := by
    dsimp only [B]
    rw [singularValues_smul (√N)⁻¹ A k, Real.norm_of_nonneg (inv_pos.mpr hsqrtN).le]
  have hlo' := mul_le_mul_of_nonneg_left hlo hsqrtN.le
  have hhi' := mul_le_mul_of_nonneg_left hhi hsqrtN.le
  rw [hsig, ← mul_assoc, mul_inv_cancel₀ hsqrtN.ne', one_mul] at hlo' hhi'
  exact ⟨hlo', hhi'⟩

/-- Converse direction of Vershynin's approximate-isometry lemma ([Vershynin2012], Lemma 5.36):
if every singular value of `B` lies in `[1 - δ, 1 + δ]`, then
`‖Bᵀ * B - 1‖ ≤ 3 * max δ (δ ^ 2)`. -/
theorem l2_opNorm_transpose_mul_sub_one_le_of_singularValues_mem_Icc
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {δ : ℝ}
    (hB : ∀ k : Fin (Fintype.card n),
      1 - δ ≤ singularValues B k ∧ singularValues B k ≤ 1 + δ) :
    ‖Bᵀ * B - 1‖ ≤ 3 * max δ (δ ^ 2) := by
  set H := Bᴴ * B
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self B
  have hH_eq : H - 1 = Bᵀ * B - 1 := by
    simp only [H, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hmax_nn : 0 ≤ 3 * max δ (δ ^ 2) :=
    mul_nonneg (by norm_num) (le_max_of_le_right (sq_nonneg δ))
  rw [← hH_eq, l2_opNorm_hermitian_sub_one_eq hH, pi_norm_le_iff_of_nonneg hmax_nn]
  intro i
  let k : Fin (Fintype.card n) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i
  have heig : hH.eigenvalues i = singularValues B k ^ 2 := by
    rw [singularValues_sq B k]
    rfl
  rw [heig, Real.norm_eq_abs, abs_sub_le_iff]
  obtain ⟨hlo, hhi⟩ := hB k
  have hs_nn : 0 ≤ singularValues B k := singularValues_nonneg B k
  have hδ : 0 ≤ δ := by linarith
  have hhi_sq : singularValues B k ^ 2 ≤ (1 + δ) ^ 2 := by nlinarith
  by_cases hδ1 : δ ≤ 1
  · have hmax : δ ≤ max δ (δ ^ 2) := le_max_left _ _
    have hlo_sq : (1 - δ) ^ 2 ≤ singularValues B k ^ 2 := by nlinarith
    constructor <;> nlinarith [sq_nonneg δ]
  · have hgt : 1 < δ := lt_of_not_ge hδ1
    have hmax : δ ^ 2 ≤ max δ (δ ^ 2) := le_max_right _ _
    constructor <;> nlinarith [sq_nonneg (singularValues B k)]

end Cslib.ForMathlib.Matrix
