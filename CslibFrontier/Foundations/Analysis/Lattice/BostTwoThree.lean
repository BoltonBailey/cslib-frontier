/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho -- shake: keep
import CslibFrontier.Foundations.Analysis.Lattice.BostLowRank
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Bost `(2, 3)` tensor-product semistability theorem

This module proves Bost's `(2, 3)` tensor-product semistability equality (the `(2, 3)` case of
Bost's conjecture, [Andre2011] Conjecture 0.1 eq. (2), p. 631; semistable case
in [deShalitParzanchevski2012] Corollary 1.4, `arXiv:1211.3454v1`, p. 7) for discrete Euclidean
lattices, written in multiplicative coordinates `nd L = exp (-μ(L))`, `nd_min L = exp (-μ_max(L))`:

* `Cslib.ForMathlib.ZLattice.bost_tensor_two_three`: for arbitrary discrete lattices `L₁` of
  rank `2` and `L₂` of rank `3`, `nd_min(L₁ ⊗ L₂) = nd_min(L₁) · nd_min(L₂)`.
* `Cslib.ForMathlib.ZLattice.bost_tensor_two_three_of_semistable`: if both `L₁` and `L₂` are
  semistable, then `L₁ ⊗ L₂` is semistable, `nd_min(L₁ ⊗ L₂) = nd(L₁ ⊗ L₂)`.

For unit-determinant semistable `(2, 3)`, ranks `1, 2, 4, 5, 6` reduce directly to the minimum
bound, the rank-2 bound, duality, and determinant monotonicity. For rank-3 sublattices `U`, the
matrix pencil `(M₀, M₁)` evaluated against a dual basis of `L₁*` gives a binary cubic form whose
normalized real Gram-pencil discriminant is bounded by `1 / 2` (`abs_discCubic_pencil_le_half`);
when the discriminant vanishes, a primitive integral root `(p', q')` produces a destabilizing dual
line `ℝ ∙ u₀` and a two-sided filtration argument cancels `‖u₀‖` and `det I_sat` cleanly.

## References

* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012], author preprint `arXiv:1211.3454v1`: Theorem 0.1 (p. 1, rank-`≤ 3`
  sublattices of `L ⊗ M` for arbitrary-rank semistable `L, M`), §1.5 eq. (1.32) (pp. 6–7, corank
  duality), and Corollary 1.4 (p. 7, semistability of `L ⊗ M` in ranks `(2, 2)` and `(2, 3)`).
  Whereas [deShalitParzanchevski2012] §1.4 Lemma 1.3 (pp. 4–6) handles the rank-3 step via an
  18-term decomposable-tensor identity, this module proves the `(2, 3)` rank-3 step via the
  binary-cubic matrix-pencil discriminant bound `abs_discCubic_pencil_le_half` and dual-line
  filtration above.
* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor product*
  [Andre2011], *Tohoku Math. J.* (2) 63(4): §0.3 Conjecture 0.1 eq. (2) (p. 631, Bost's conjecture
  `μ_max(Ē₁ ⊗ Ē₂) = μ_max(Ē₁) + μ_max(Ē₂)` and equivalence with semistability preservation).
* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994], published *Invent. Math.* 118(2)
  GDZ scan: §2.1 Proposition 2.2 (p. 237, eq. (2.3)) and §4.1 Proposition 4.1 / eq. (4.2)
  (pp. 244–245, `SL(N)_ℤ`-invariant polynomials and hypersurface discriminants as background; the
  explicit `(2, 3)` pencil bound `|disc| ≤ 1 / 2` and dual-line filtration are not in [Bost1994]).
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields* [Bost2001], published
  *Publ. Math. IHÉS* 93 (Numdam PDF): §4.1.1 eq. (4.2) and Lemma 4.2(i)–(ii) eqs. (4.4)–(4.5)
  (pp. 195–196) and §4.1.4 Propositions 4.5–4.6 eqs. (4.11), (4.14) (pp. 199–201, injective-map
  and filtered slope inequalities used for saturated-factor descent).
-/

public section

noncomputable section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section EvalAndOrthoHelpers

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private def evalAt (z : E₁) : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] E₂ where
  toFun w := tensorEval w z
  map_add' u v := by simp only [map_add, LinearMap.add_apply]
  map_smul' r u := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

@[simp]
private theorem evalAt_apply (z : E₁) (w : E₁ ⊗[ℝ] E₂) : evalAt (E₂ := E₂) z w = tensorEval w z :=
  rfl

private def evalPencilMat (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU : U ≤ tensorLattice L₁ L₂)
    (bU : Basis (Fin 3) ℤ U) (b₂ : Basis (Fin 3) ℤ L₂)
    {z : E₁} (hz : z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    b₂.repr ⟨tensorEval (bU j : E₁ ⊗[ℝ] E₂) z,
      tensorEval_mem_of_mem_dual L₁ L₂ (hU (bU j).property) hz⟩ i

private theorem tensorEval_eq_sum_evalPencilMat
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU : U ≤ tensorLattice L₁ L₂)
    (bU : Basis (Fin 3) ℤ U) (b₂ : Basis (Fin 3) ℤ L₂)
    {z : E₁} (hz : z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁) (j : Fin 3) :
    tensorEval (bU j : E₁ ⊗[ℝ] E₂) z =
      ∑ i : Fin 3, (evalPencilMat L₁ L₂ hU bU b₂ hz i j : ℝ) • (b₂ i : E₂) := by
  have hc := congrArg (fun x : L₂ => (x : E₂)) (b₂.sum_repr ⟨tensorEval (bU j : E₁ ⊗[ℝ] E₂) z,
    tensorEval_mem_of_mem_dual L₁ L₂ (hU (bU j).property) hz⟩).symm
  simpa only [evalPencilMat, Matrix.of_apply, Submodule.coe_sum, Submodule.coe_smul,
    ← Int.cast_smul_eq_zsmul ℝ] using hc

omit [FiniteDimensional ℝ E] in
private theorem det_gram_eq_sq_of_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) (v : ι → E) :
    (Matrix.gram ℝ v).det = (e.toBasis.toMatrix v).det ^ 2 := by
  let M := e.toBasis.toMatrix v
  have hv (j : ι) : v j = ∑ i, M i j • e i := (e.toBasis.sum_toMatrix_smul_self v j).symm
  have hId : Matrix.gram ℝ (fun i => (e i : E)) = 1 := by
    ext i j
    exact (Matrix.gram_apply ..).trans <|
      (orthonormal_iff_ite.mp e.orthonormal i j).trans (Matrix.one_apply ..).symm
  have hgram : Matrix.gram ℝ v = Mᵀ * M := by
    simpa only [funext hv, hId, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Cslib.ForMathlib.Matrix.gram_linearCombination (fun i => (e i : E)) M
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, sq]

private theorem norm_evalAt_le_of_orth_pair {u₀ k₁ : E₁} [FiniteDimensional ℝ E₁]
    (hdim : finrank ℝ E₁ = 2) (hu₀ : u₀ ≠ 0) (hk₁ : k₁ ≠ 0) (h0 : ⟪k₁, u₀⟫_ℝ = 0)
    (w : E₁ ⊗[ℝ] E₂) : ‖evalAt u₀ w‖ ≤ ‖u₀‖ * ‖w‖ := by
  let v : Fin 2 → E₁ := ![‖u₀‖⁻¹ • u₀, ‖k₁‖⁻¹ • k₁]
  have horth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j => by
    fin_cases i <;> fin_cases j
    · change ⟪‖u₀‖⁻¹ • u₀, ‖u₀‖⁻¹ • u₀⟫_ℝ = 1
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hu₀]
    · change ⟪‖u₀‖⁻¹ • u₀, ‖k₁‖⁻¹ • k₁⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, h0, mul_zero, mul_zero]
    · change ⟪‖k₁‖⁻¹ • k₁, ‖u₀‖⁻¹ • u₀⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, h0, mul_zero, mul_zero]
    · change ⟪‖k₁‖⁻¹ • k₁, ‖k₁‖⁻¹ • k₁⟫_ℝ = 1
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hk₁]
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card horth.linearIndependent).trans (by simp [hdim]))).ge
  let e := OrthonormalBasis.mk horth htop
  have he0 : e 0 = ‖u₀‖⁻¹ • u₀ := by simp [e, v]
  have hu₀_eq : u₀ = ‖u₀‖ • e 0 := by
    rw [he0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu₀), one_smul]
  have hsum := sum_norm_sq_tensorEval_eq e w
  rw [Fin.sum_univ_two] at hsum
  have hsq : ‖tensorEval w (e 0)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [sq_nonneg ‖tensorEval w (e 1)‖]
  have hle : ‖tensorEval w (e 0)‖ ≤ ‖w‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heval : evalAt u₀ w = ‖u₀‖ • tensorEval w (e 0) := by
    change tensorEval w u₀ = _
    conv_lhs => rw [hu₀_eq, map_smul]
  rw [heval, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

end EvalAndOrthoHelpers

section DualPrimitiveLine

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]

private theorem finrank_dualSubmodule_eq (L : Submodule ℤ E₁) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    finrank ℤ (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L) = finrank ℝ E₁ := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  exact ZLattice.rank ℝ D

private theorem dual_pair_basis_and_split (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (hL₁ : finrank ℤ L₁ = 2) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
    have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
    have hd1_rk : finrank ℤ D₁ = 2 := by
      rw [finrank_dualSubmodule_eq L₁, ← ZLattice.rank ℝ L₁, hL₁]
    let d₁ := (Module.finBasis ℤ D₁).reindex (finCongr hd1_rk)
    ∃ bStar : Fin 2 → E₁, (∀ i, bStar i ∈ L₁) ∧
      (∀ i j, ⟪bStar i, (d₁ j : E₁)⟫_ℝ = if i = j then 1 else 0) ∧
      (L₁ = Submodule.span ℤ (Set.range bStar)) := by
  intro D₁ _ _ hd1_rk d₁
  have hD₁_span_v : Submodule.span ℤ (Set.range fun i => (d₁ i : E₁)) = D₁ := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ => hi ▸ (d₁ i).property)
      fun x hx => ?_
    have hsum : x = ∑ i, (d₁.repr ⟨x, hx⟩ i) • (d₁ i : E₁) := by
      have hc := congrArg (fun z : D₁ => (z : E₁)) (d₁.sum_repr ⟨x, hx⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsp : Submodule.span ℝ (Set.range fun i => (d₁ i : E₁)) = ⊤ := by
    rw [← Submodule.span_span_of_tower ℤ ℝ, hD₁_span_v, IsZLattice.span_top]
  have hli : LinearIndependent ℝ (fun i => (d₁ i : E₁)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge
      (by rw [Fintype.card_fin, ← ZLattice.rank ℝ D₁, hd1_rk])
  let B₁ : Basis (Fin 2) ℝ E₁ := Basis.mk hli hsp.ge
  have hB₁_eq (i : Fin 2) : B₁ i = (d₁ i : E₁) := Basis.coe_mk hli hsp.ge ▸ rfl
  let bStar : Basis (Fin 2) ℝ E₁ :=
    LinearMap.BilinForm.dualBasis (innerₗ E₁) innerₗ_nondegenerate B₁
  have hL₁_span : Submodule.span ℤ (Set.range bStar) = L₁ := by
    have hdual : LinearMap.BilinForm.dualSubmodule (innerₗ E₁) (Submodule.span ℤ (Set.range B₁)) =
        Submodule.span ℤ (Set.range bStar) :=
      LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E₁) innerₗ_nondegenerate B₁
    have hrangeB : Set.range B₁ = Set.range (fun i => (d₁ i : E₁)) := by
      ext y; simp only [Set.mem_range, hB₁_eq]
    rw [hrangeB, hD₁_span_v, dualSubmodule_dualSubmodule L₁] at hdual
    exact hdual.symm
  refine ⟨bStar, fun i => hL₁_span ▸ Submodule.subset_span ⟨i, rfl⟩, fun i j => ?_, hL₁_span.symm⟩
  simpa only [innerₗ_apply_apply, hB₁_eq, eq_comm] using
    LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate B₁ i j

omit [FiniteDimensional ℝ E₁] in
private theorem ker_line_split_of_coprime {L₁ : Submodule ℤ E₁}
    {d₁₀ d₁₁ b₀ b₁ : E₁} (hb₀ : b₀ ∈ L₁) (hb₁ : b₁ ∈ L₁)
    (h00 : ⟪b₀, d₁₀⟫_ℝ = 1) (h01 : ⟪b₀, d₁₁⟫_ℝ = 0)
    (h10 : ⟪b₁, d₁₀⟫_ℝ = 0) (h11 : ⟪b₁, d₁₁⟫_ℝ = 1)
    (hspan : L₁ = Submodule.span ℤ (Set.range ![b₀, b₁]))
    {p' q' a' b' : ℤ} (hbez : a' * p' + b' * q' = 1) :
    let u₀ : E₁ := (p' : ℝ) • d₁₀ + (q' : ℝ) • d₁₁
    let eStar : E₁ := a' • b₀ + b' • b₁
    let k₁ : E₁ := (-q') • b₀ + p' • b₁
    u₀ ≠ 0 ∧ eStar ∈ L₁ ∧ k₁ ∈ L₁ ∧ ⟪eStar, u₀⟫_ℝ = 1 ∧ ⟪k₁, u₀⟫_ℝ = 0 ∧ k₁ ≠ 0 ∧
      (∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁) := by
  intro u₀ eStar k₁
  have heStar_mem : eStar ∈ L₁ := L₁.add_mem (L₁.smul_mem a' hb₀) (L₁.smul_mem b' hb₁)
  have hk₁_mem : k₁ ∈ L₁ := L₁.add_mem (L₁.smul_mem (-q') hb₀) (L₁.smul_mem p' hb₁)
  have he_u : ⟪eStar, u₀⟫_ℝ = 1 := by
    calc ⟪eStar, u₀⟫_ℝ = (((a' * p' + b' * q' : ℤ) : ℝ)) := by
          simp only [eStar, u₀, ← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11]
          push_cast
          ring
      _ = 1 := by rw [hbez, Int.cast_one]
  have hk_u : ⟪k₁, u₀⟫_ℝ = 0 := by
    simp only [k₁, u₀, ← Int.cast_smul_eq_zsmul ℝ, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h00, h01, h10, h11]
    push_cast
    ring
  have hu₀0 : u₀ ≠ 0 := fun h => by
    rw [h, inner_zero_right] at he_u
    exact zero_ne_one he_u
  have hk₁0 : k₁ ≠ 0 := fun h => by
    have h0' : ⟪k₁, d₁₀⟫_ℝ = (-q' : ℝ) ∧ ⟪k₁, d₁₁⟫_ℝ = (p' : ℝ) := by
      simp only [k₁, ← Int.cast_smul_eq_zsmul ℝ, inner_add_left, real_inner_smul_left,
        h00, h01, h10, h11]
      push_cast
      exact ⟨by ring, by ring⟩
    simp only [h, inner_zero_left] at h0'
    have hq0 : q' = 0 := by
      have hqn : (-q' : ℤ) = 0 :=
        Int.cast_injective (α := ℝ) (by simpa only [Int.cast_neg, Int.cast_zero] using h0'.1.symm)
      omega
    have hp0 : p' = 0 :=
      Int.cast_injective (α := ℝ) (by simpa only [Int.cast_zero] using h0'.2.symm)
    rw [hq0, hp0] at hbez
    omega
  have hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁ := fun x hx => by
    have hpair : Set.range ![b₀, b₁] = {b₀, b₁} := by
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [hspan, hpair] at hx
    obtain ⟨c₀, c₁, hcx⟩ := Submodule.mem_span_pair.mp hx
    rw [← hcx]
    refine ⟨c₀ * p' + c₁ * q', c₁ * a' - c₀ * b', ?_⟩
    have h1r : ((a' * p' + b' * q' : ℤ) : ℝ) = 1 := by rw [hbez, Int.cast_one]
    simp only [eStar, k₁, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    calc (c₀ : ℝ) • b₀ + (c₁ : ℝ) • b₁
        = (((a' * p' + b' * q' : ℤ) : ℝ)) • ((c₀ : ℝ) • b₀ + (c₁ : ℝ) • b₁) := by
          rw [h1r, one_smul]
      _ = ((c₀ : ℝ) * p' + c₁ * q') • ((a' : ℝ) • b₀ + (b' : ℝ) • b₁) +
            ((c₁ : ℝ) * a' - c₀ * b') • ((-q' : ℝ) • b₀ + (p' : ℝ) • b₁) := by
          push_cast
          module
  exact ⟨hu₀0, heStar_mem, hk₁_mem, he_u, hk_u, hk₁0, hsplit⟩

omit [FiniteDimensional ℝ E₁] in
private theorem ker_line_eq_span {L₁ : Submodule ℤ E₁}
    {u₀ eStar k₁ : E₁} (hk₁ : k₁ ∈ L₁) (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0)
    (hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁) :
    L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ = Submodule.span ℤ {k₁} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨hk₁, (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr hk_u⟩))
  obtain ⟨c₁, c₂, rfl⟩ := hsplit x hx.1
  have horth := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hx.2
  have hc1 : (c₁ : ℝ) = 0 := by
    simpa only [inner_add_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      he_u, hk_u, mul_one, mul_zero, add_zero] using horth
  have hc1_z : c₁ = 0 := Int.cast_injective (by simpa only [Int.cast_zero] using hc1)
  rw [hc1_z, zero_smul, zero_add]
  exact Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩

private theorem proj_eStar_ker_line {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (hdimE : finrank ℝ E₁ = 2) {u₀ eStar k₁ : E₁}
    (hu₀0 : u₀ ≠ 0) (hk₁0 : k₁ ≠ 0) (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0) :
    (ℝ ∙ k₁)ᗮ.starProjection eStar = (‖u₀‖ ^ 2)⁻¹ • u₀ := by
  have hdim_orth : finrank ℝ ((ℝ ∙ k₁)ᗮ : Submodule ℝ E₁) = 1 := by
    have hadd := (ℝ ∙ k₁).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hk₁0, hdimE] at hadd
    omega
  have hu₀_orth : u₀ ∈ (ℝ ∙ k₁)ᗮ := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hk_u
  have hsp_eq : (ℝ ∙ k₁)ᗮ = ℝ ∙ u₀ := (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu₀_orth))
    (by rw [finrank_span_singleton hu₀0, hdim_orth])).symm
  have hpr_mem : (ℝ ∙ k₁)ᗮ.starProjection eStar ∈ ℝ ∙ u₀ := by
    rw [← hsp_eq]
    exact Submodule.starProjection_apply_mem (ℝ ∙ k₁)ᗮ eStar
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hpr_mem
  have hdiff : eStar - (ℝ ∙ k₁)ᗮ.starProjection eStar ∈ ℝ ∙ k₁ := by
    have hs := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ k₁) eStar
    rw [sub_eq_of_eq_add hs.symm]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
  have hin : ⟪eStar - (ℝ ∙ k₁)ᗮ.starProjection eStar, u₀⟫_ℝ = 0 := by
    rw [← ht, real_inner_smul_left, hk_u, mul_zero]
  rw [inner_sub_left, he_u, ← hr, real_inner_smul_left, real_inner_self_eq_norm_sq] at hin
  have hr_eq : r = (‖u₀‖ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by linarith)
  rw [← hr, hr_eq]

private theorem latticeDet_ker_line_and_quotient {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (hL₁ : finrank ℤ L₁ = 2) (hDet₁ : latticeDet L₁ = 1)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁) {u₀ eStar k₁ : E₁}
    (hu₀0 : u₀ ≠ 0) (heStar : eStar ∈ L₁) (hk₁ : k₁ ∈ L₁) (hk₁0 : k₁ ≠ 0)
    (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0)
    (hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁)
    (hK₁ : L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ = Submodule.span ℤ {k₁}) :
    let K₁ := L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ
    IsSaturated K₁ L₁ ∧ finrank ℤ K₁ = 1 ∧ 1 ≤ ‖u₀‖ ∧ latticeDet K₁ = ‖u₀‖ := by
  intro K₁
  have : DiscreteTopology K₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hK₁_sat : IsSaturated K₁ L₁ := isSaturated_inf L₁ (ℝ ∙ u₀)ᗮ
  have hK₁_sp : K₁ = Submodule.span ℤ {k₁} := hK₁
  have hK₁_rk : finrank ℤ K₁ = 1 := by
    rw [finrank_eq_finrank_span K₁, hK₁_sp, Submodule.span_span_of_tower,
      finrank_span_singleton hk₁0]
  have hdetK₁ : latticeDet K₁ = ‖k₁‖ := by
    have hnd := normalizedDet_span_singleton hk₁0
    rw [← hK₁_sp, normalizedDet_eq, hK₁_rk, Nat.cast_one, inv_one, Real.rpow_one] at hnd
    exact hnd
  let P₁ : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ k₁)ᗮ.starProjection
  have hQ₁_eq : quotientLattice K₁ L₁ = L₁.map (P₁.restrictScalars ℤ) := by
    change L₁.map (((Submodule.span ℝ (K₁ : Set E₁))ᗮ.starProjection :
      E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = _
    rw [show Submodule.span ℝ (K₁ : Set E₁) = ℝ ∙ k₁ by
      rw [hK₁_sp, Submodule.span_span_of_tower]]
  have hdimE : finrank ℝ E₁ = 2 := by rw [← ZLattice.rank ℝ L₁, hL₁]
  have he_proj : P₁ eStar = (‖u₀‖ ^ 2)⁻¹ • u₀ := proj_eStar_ker_line hdimE hu₀0 hk₁0 he_u hk_u
  have hk₁_proj : P₁ k₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.mem_span_singleton_self k₁)
  have hQ₁_span : quotientLattice K₁ L₁ = Submodule.span ℤ {((‖u₀‖ ^ 2)⁻¹ • u₀)} := by
    rw [hQ₁_eq]
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ⟨eStar, heStar, he_proj⟩))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c₁, c₂, rfl⟩ := hsplit x hx
    change P₁ (c₁ • eStar + c₂ • k₁) ∈ _
    rw [map_add, map_zsmul, map_zsmul, he_proj, hk₁_proj, smul_zero, add_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩
  have hdetQ₁ : latticeDet (quotientLattice K₁ L₁) = ‖u₀‖⁻¹ := by
    have hgen0 : (‖u₀‖ ^ 2)⁻¹ • u₀ ≠ 0 :=
      smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu₀0))) hu₀0
    have hnd := normalizedDet_span_singleton hgen0
    have : DiscreteTopology (quotientLattice K₁ L₁) := discreteTopology_quotientLattice hK₁_sat.1
    have hrkQ : finrank ℤ (quotientLattice K₁ L₁) = 1 := by
      rw [finrank_eq_finrank_span (quotientLattice K₁ L₁), hQ₁_span,
        Submodule.span_span_of_tower, finrank_span_singleton hgen0]
    rw [← hQ₁_span, normalizedDet_eq, hrkQ, Nat.cast_one, inv_one, Real.rpow_one] at hnd
    rw [hnd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)), sq, mul_inv,
      mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀0), mul_one]
  have hk₁_eq_u₀ : ‖k₁‖ = ‖u₀‖ := by
    have hmul := latticeDet_eq_mul_of_isSaturated hK₁_sat
    rw [hDet₁, hdetK₁, hdetQ₁] at hmul
    have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
    calc ‖k₁‖ = (‖k₁‖ * ‖u₀‖⁻¹) * ‖u₀‖ := by field_simp [hu0_pos.ne']
      _ = 1 * ‖u₀‖ := by rw [← hmul]
      _ = ‖u₀‖ := one_mul _
  have hmin1 : 1 ≤ ‖u₀‖ := by
    have hnd_L₁ : normalizedDet L₁ = 1 := by rw [normalizedDet_eq, hDet₁, Real.one_rpow]
    have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
    have hle := minNormalizedDet_le_minimum hL₁0
    rw [hss₁, hnd_L₁] at hle
    exact hle.trans ((minimum_le_norm hk₁ hk₁0).trans_eq hk₁_eq_u₀)
  exact ⟨hK₁_sat, hK₁_rk, hmin1, by rwa [hk₁_eq_u₀] at hdetK₁⟩

end DualPrimitiveLine

section TwoThreeRootCases

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem exists_int_mulVec_eq_zero {M : Matrix (Fin 3) (Fin 3) ℤ} (hdet0 : M.det = 0) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ M *ᵥ v = 0 := by
  have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det = 0 :=
    ((Int.castRingHom ℚ).map_det M).symm.trans (by simp [hdet0])
  obtain ⟨vQ, hvQ0, hAvQ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  let D : ℤ := ∏ j : Fin 3, ((vQ j).den : ℤ)
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    Int.natCast_ne_zero.mpr (vQ j).den_nz
  let v : Fin 3 → ℤ := fun j => ((D : ℚ) * vQ j).num
  have hvQ_eq (j : Fin 3) : (v j : ℚ) = (D : ℚ) * vQ j := by
    obtain ⟨m, hm⟩ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j) : ((vQ j).den : ℤ) ∣ D)
    have hmQ : (D : ℚ) = ((vQ j).den : ℚ) * (m : ℚ) := by exact_mod_cast hm
    have hmul : (D : ℚ) * vQ j = ((m * (vQ j).num : ℤ) : ℚ) := calc
      (D : ℚ) * vQ j = (m : ℚ) * (vQ j * ((vQ j).den : ℚ)) := by
          rw [hmQ]
          ring
      _ = ((m * (vQ j).num : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num, Int.cast_mul]
    have hnum : v j = m * (vQ j).num := by
      have hn := congrArg Rat.num hmul
      simpa only [v, Rat.num_intCast] using hn
    rw [hnum, hmul]
  have hv0 : v ≠ 0 := fun h => hvQ0 (funext fun j => by
    have hq := (hvQ_eq j).symm
    rw [congrFun h j, Pi.zero_apply, Int.cast_zero, mul_eq_zero] at hq
    exact hq.resolve_left (Int.cast_ne_zero.mpr hD0))
  refine ⟨v, hv0, funext fun i => Int.cast_injective (α := ℚ) ?_⟩
  have hrow := congrFun hAvQ i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, Int.cast_sum,
    Int.cast_mul] at hrow ⊢
  calc ∑ j, (M i j : ℚ) * (v j : ℚ)
      = (D : ℚ) * ∑ j, (M i j : ℚ) * vQ j := by
        simp only [hvQ_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [hrow, mul_zero]

private theorem kernel_image_rank_of_dual_root
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {u₀ : E₁} (hu₀_mem : u₀ ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)
    {eStar k₁ : E₁} (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0)
    (hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁)
    (hK₁ : L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ = Submodule.span ℤ {k₁})
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU : U ≤ tensorLattice L₁ L₂) (hU3 : finrank ℤ U = 3)
    (bU : Basis (Fin 3) ℤ U) (b₂ : Basis (Fin 3) ℤ L₂)
    {d₁ : Fin 2 → E₁} {p' q' : ℤ} (hu₀_eq : u₀ = (p' : ℝ) • d₁ 0 + (q' : ℝ) • d₁ 1)
    (hd₁_mem : ∀ i, d₁ i ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)
    (hdet0 : (p' • evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 0) +
      q' • evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 1)).det = 0) :
    let K₁ := L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ
    let ev := evalAt (E₂ := E₂) u₀
    let K := U ⊓ (LinearMap.ker ev).restrictScalars ℤ
    let I := U.map (ev.restrictScalars ℤ)
    I ≤ L₂ ∧ K ≤ tensorLattice K₁ L₂ ∧ IsSaturated K U ∧ 1 ≤ finrank ℤ K ∧
      finrank ℤ K + finrank ℤ I = 3 := by
  intro K₁ ev K I
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hI_le : I ≤ L₂ :=
    fun _ ⟨w, hwU, hw⟩ => hw ▸ tensorEval_mem_of_mem_dual L₁ L₂ (hU hwU) hu₀_mem
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have hK_le : K ≤ tensorLattice K₁ L₂ := fun w hw => by
    obtain ⟨y₁, hy₁, y₂, hy₂, hw_eq⟩ := mem_tensorLattice_pair_span hsplit (hU hw.1)
    have h0 : tensorEval w u₀ = 0 := hw.2
    rw [hw_eq, map_add, LinearMap.add_apply, tensorEval_tmul, tensorEval_tmul, he_u, hk_u,
      one_smul, zero_smul, add_zero] at h0
    rw [hw_eq, h0, tmul_zero, zero_add]
    have hk₁_mem : k₁ ∈ K₁ := by
      rw [show K₁ = Submodule.span ℤ {k₁} from hK₁]
      exact Submodule.mem_span_singleton_self k₁
    exact tmul_mem_tensorLattice hk₁_mem hy₂
  let M₀ := evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 0)
  let M₁ := evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 1)
  obtain ⟨v, hv0, hMv⟩ := exists_int_mulVec_eq_zero hdet0
  let w : E₁ ⊗[ℝ] E₂ := ∑ j, v j • (bU j : E₁ ⊗[ℝ] E₂)
  have hwU : w ∈ U := U.sum_mem fun j _ => U.smul_mem _ (bU j).property
  have hw0 : w ≠ 0 := fun hwz => hv0 (funext fun j =>
    Fintype.linearIndependent_iff.mp bU.linearIndependent v
      (Subtype.ext (by simpa [w] using hwz)) j)
  have hev_w : ev w = 0 := by
    have hsum_ev : ev w = ∑ i : Fin 3, (((p' • M₀ + q' • M₁) *ᵥ v) i : ℝ) • (b₂ i : E₂) := by
      change tensorEval (∑ j, v j • (bU j : E₁ ⊗[ℝ] E₂)) u₀ = _
      simp only [← Int.cast_smul_eq_zsmul ℝ, map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, hu₀_eq, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_add, Int.cast_mul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
        tensorEval_eq_sum_evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 0) j,
        tensorEval_eq_sum_evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 1) j,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [M₀, M₁, smul_smul, ← add_smul]
      exact congrArg (· • (b₂ i : E₂)) (by ring)
    rw [hsum_ev, hMv]
    simp only [Pi.zero_apply, Int.cast_zero, zero_smul, Finset.sum_const_zero]
  have hK0 : K ≠ ⊥ := fun h => hw0 ((Submodule.mem_bot ℤ).mp (h ▸ ⟨hwU, hev_w⟩))
  have : Module.Finite ℤ U := Module.Finite.of_basis bU
  have hrk_sum := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker
    (ev.restrictScalars ℤ) U
  rw [add_comm] at hrk_sum
  change finrank ℤ K + finrank ℤ I = finrank ℤ U at hrk_sum
  rw [hU3] at hrk_sum
  exact ⟨hI_le, hK_le, isSaturated_inf U (LinearMap.ker ev),
    finrank_pos_of_ne_bot hK0, hrk_sum⟩

private theorem latticeDet_eval_image_le_pow_quotient
    (hdim₁ : finrank ℝ E₁ = 2) {u₀ k₁ : E₁} (hu₀0 : u₀ ≠ 0) (hk₁0 : k₁ ≠ 0) (h0 : ⟪k₁, u₀⟫_ℝ = 0)
    {L₂ : Submodule ℤ E₂} [DiscreteTopology L₂]
    (U : Submodule ℤ (E₁ ⊗[ℝ] E₂)) [DiscreteTopology U]
    (hI_le : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) ≤ L₂) :
    let ev := evalAt (E₂ := E₂) u₀
    let K := U ⊓ (LinearMap.ker ev).restrictScalars ℤ
    let I := U.map (ev.restrictScalars ℤ)
    latticeDet I ≤ ‖u₀‖ ^ finrank ℤ I * latticeDet (quotientLattice K U) := by
  intro ev K I
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  let Q_U := quotientLattice K U
  have : DiscreteTopology Q_U := discreteTopology_quotientLattice inf_le_left
  let f : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] E₂ := ‖u₀‖⁻¹ • ev
  let W_K := Submodule.span ℝ (K : Set (E₁ ⊗[ℝ] E₂))
  have hWK_ker : W_K ≤ LinearMap.ker ev := Submodule.span_le.mpr fun _ hx => hx.2
  have hev_proj (w : E₁ ⊗[ℝ] E₂) : ev (W_Kᗮ.starProjection w) = ev w := by
    have hs := Submodule.starProjection_add_starProjection_orthogonal (K := W_K) w
    have hk0 : ev (W_K.starProjection w) = 0 := hWK_ker (Submodule.starProjection_apply_mem _ _)
    have h2 := congrArg ev hs
    rwa [map_add, hk0, zero_add] at h2
  have hQ_map : Q_U.map (f.restrictScalars ℤ) = ‖u₀‖⁻¹ • I := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨w, hwU, rfl⟩, rfl⟩
      change ‖u₀‖⁻¹ • ev (W_Kᗮ.starProjection w) ∈ (‖u₀‖⁻¹ • I : Submodule ℤ E₂)
      rw [hev_proj]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨ev w, ⟨w, hwU, rfl⟩, rfl⟩
    · intro z hz
      obtain ⟨_, ⟨w, hwU, rfl⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
      exact ⟨W_Kᗮ.starProjection w, ⟨w, hwU, rfl⟩, by
        change ‖u₀‖⁻¹ • ev (W_Kᗮ.starProjection w) = ‖u₀‖⁻¹ • ev w
        rw [hev_proj]⟩
  have hinj : ∀ y ∈ Q_U, f y = 0 → y = 0 := fun y ⟨w, hwU, hwy⟩ hy0 => by
    have hev0 : ev w = 0 := by
      rw [← hwy, LinearMap.smul_apply, smul_eq_zero] at hy0
      exact hev_proj w ▸ hy0.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu₀0))
    rw [← hwy]
    exact (Submodule.starProjection_apply_eq_zero_iff W_Kᗮ).mpr
      (W_K.le_orthogonal_orthogonal (Submodule.subset_span ⟨hwU, hev0⟩))
  have hnorm : ∀ y ∈ Submodule.span ℝ (Q_U : Set (E₁ ⊗[ℝ] E₂)), ‖f y‖ ≤ ‖y‖ := fun y _ => by
    change ‖‖u₀‖⁻¹ • ev y‖ ≤ ‖y‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hu₀0)]
    exact norm_evalAt_le_of_orth_pair hdim₁ hu₀0 hk₁0 h0 y
  have : DiscreteTopology (‖u₀‖⁻¹ • I : Submodule ℤ E₂) := discreteTopology_smul I _
  have hdet_map : latticeDet (‖u₀‖⁻¹ • I) ≤ latticeDet Q_U := by
    rw [← hQ_map]
    exact latticeDet_map_le_of_norm_le Q_U f hnorm hinj
  rw [latticeDet_smul I (inv_ne_zero (norm_ne_zero_iff.mpr hu₀0)),
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_pow] at hdet_map
  have hpow_pos : 0 < ‖u₀‖ ^ finrank ℤ I := pow_pos (norm_pos_iff.mpr hu₀0) _
  rwa [← div_eq_inv_mul, div_le_iff₀ hpow_pos, mul_comm] at hdet_map

private theorem latticeDet_ge_u0_pow
    {u₀ : E₁} {K₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂} {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)}
    [DiscreteTopology K₁] [DiscreteTopology L₂] [DiscreteTopology U]
    (hK₁_rk : finrank ℤ K₁ = 1) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) (hDet₂ : latticeDet L₂ = 1)
    (hU_le : U ≤ tensorLattice K₁ L₂) (hU0 : U ≠ ⊥) :
    ‖u₀‖ ^ finrank ℤ U ≤ latticeDet U := by
  have : DiscreteTopology (tensorLattice K₁ L₂) := discreteTopology_tensorLattice K₁ L₂
  have hminKL : minNormalizedDet (tensorLattice K₁ L₂) = ‖u₀‖ := by
    rw [minNormalizedDet_tensorLattice_rank_one_left K₁ L₂ hK₁_rk,
      minNormalizedDet_eq_latticeDet_of_finrank_eq_one hK₁_rk, hdetK₁, hss₂,
      normalizedDet_eq, hDet₂, Real.one_rpow, mul_one]
  have hle : ‖u₀‖ ≤ normalizedDet U :=
    hminKL ▸ minNormalizedDet_le_normalizedDet hU_le hU0
  have hpos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hpow := pow_le_pow_left₀ (norm_nonneg u₀) hle (finrank ℤ U)
  rwa [normalizedDet_pow_finrank hpos] at hpow

private theorem bost_two_three_root_rk3
    {u₀ : E₁} {K₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂} {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)}
    [DiscreteTopology K₁] [DiscreteTopology L₂]
    (hK₁_rk : finrank ℤ K₁ = 1) (hL₂_rk : finrank ℤ L₂ = 3) (hDet₂ : latticeDet L₂ = 1)
    (hu₀_ge : 1 ≤ ‖u₀‖) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    (hK_le : U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ ≤ tensorLattice K₁ L₂)
    (hU3 : finrank ℤ U = 3) (hI_le : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) ≤ L₂)
    (hI0 : finrank ℤ (U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)) = 0) :
    1 ≤ latticeDet U := by
  have : DiscreteTopology (tensorLattice K₁ L₂) := discreteTopology_tensorLattice K₁ L₂
  have : DiscreteTopology (U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)) :=
    DiscreteTopology.of_subset inferInstance hI_le
  have hrkKL : finrank ℤ (tensorLattice K₁ L₂) = 3 := by
    rw [finrank_tensorLattice, hK₁_rk, hL₂_rk]
  have hdetKL : latticeDet (tensorLattice K₁ L₂) = ‖u₀‖ ^ 3 := by
    rw [latticeDet_tensorLattice, hK₁_rk, hL₂_rk, hdetK₁, hDet₂, one_pow, mul_one]
  have hU_le_KL : U ≤ tensorLattice K₁ L₂ := fun w hw => hK_le ⟨hw, by
    change evalAt u₀ w = 0
    have hmem : evalAt u₀ w ∈ U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) := ⟨w, hw, rfl⟩
    have hI_bot : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) = ⊥ :=
      by_contra fun h => (finrank_pos_of_ne_bot h).ne' hI0
    rw [hI_bot, Submodule.mem_bot] at hmem
    exact hmem⟩
  have h1 : (1 : ℝ) ≤ latticeDet (tensorLattice K₁ L₂) := by
    rw [hdetKL]
    exact one_le_pow₀ hu₀_ge
  exact h1.trans (latticeDet_le_of_le_of_finrank_eq hU_le_KL (hU3.trans hrkKL.symm))

private theorem bost_two_three_root_rk2
    (hdim₁ : finrank ℝ E₁ = 2) {u₀ k₁ : E₁} (hu₀0 : u₀ ≠ 0) (hk₁0 : k₁ ≠ 0)
    (hu₀_ge : 1 ≤ ‖u₀‖) (h0 : ⟪k₁, u₀⟫_ℝ = 0)
    {K₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂} [DiscreteTopology K₁] [DiscreteTopology L₂]
    (hK₁_rk : finrank ℤ K₁ = 1) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) (hDet₂ : latticeDet L₂ = 1)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hK_le : U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ ≤ tensorLattice K₁ L₂)
    (hK_sat : IsSaturated (U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) U)
    (hK2 : finrank ℤ ↥(U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) = 2)
    (hI_le : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) ≤ L₂)
    (hI1 : finrank ℤ (U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)) = 1) :
    1 ≤ latticeDet U := by
  let ev := evalAt (E₂ := E₂) u₀
  let K := U ⊓ (LinearMap.ker ev).restrictScalars ℤ
  let I := U.map (ev.restrictScalars ℤ)
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have hK0 : K ≠ ⊥ := fun h => by
    have hk := hK2
    change finrank ℤ K = 2 at hk
    rw [h, finrank_bot] at hk
    omega
  have hI0 : I ≠ ⊥ := fun h => by
    have hi := hI1
    change finrank ℤ I = 1 at hi
    rw [h, finrank_bot] at hi
    omega
  have hdetK : ‖u₀‖ ^ 2 ≤ latticeDet K := by
    rw [← show finrank ℤ K = 2 from hK2]
    exact latticeDet_ge_u0_pow hK₁_rk hdetK₁ hss₂ hDet₂ hK_le hK0
  have hdetI : 1 ≤ latticeDet I := by
    have hnd := minNormalizedDet_le_normalizedDet hI_le hI0
    rwa [hss₂, normalizedDet_eq L₂, hDet₂, Real.one_rpow, normalizedDet_eq I,
      show finrank ℤ I = 1 from hI1, Nat.cast_one, inv_one, Real.rpow_one] at hnd
  have hq := latticeDet_eval_image_le_pow_quotient hdim₁ hu₀0 hk₁0 h0 U hI_le
  change latticeDet I ≤ ‖u₀‖ ^ finrank ℤ I * latticeDet (quotientLattice K U) at hq
  rw [show finrank ℤ I = 1 from hI1, pow_one] at hq
  have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
  have hmul : ‖u₀‖ ≤ latticeDet U := calc
    ‖u₀‖ ≤ ‖u₀‖ * latticeDet I := le_mul_of_one_le_right hu0_pos.le hdetI
    _ ≤ ‖u₀‖ * (‖u₀‖ * latticeDet (quotientLattice K U)) :=
        mul_le_mul_of_nonneg_left hq hu0_pos.le
    _ = ‖u₀‖ ^ 2 * latticeDet (quotientLattice K U) := by ring
    _ ≤ latticeDet K * latticeDet (quotientLattice K U) :=
        mul_le_mul_of_nonneg_right hdetK (latticeDet_nonneg _)
    _ = latticeDet U := (latticeDet_eq_mul_of_isSaturated hK_sat).symm
  exact hu₀_ge.trans hmul

private theorem bost_two_three_root_rk1_left
    (hdim₁ : finrank ℝ E₁ = 2) {u₀ k₁ : E₁} (hu₀0 : u₀ ≠ 0) (hk₁0 : k₁ ≠ 0)
    (h0 : ⟪k₁, u₀⟫_ℝ = 0)
    {K₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂} [DiscreteTopology K₁] [DiscreteTopology L₂]
    (hK₁_rk : finrank ℤ K₁ = 1) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) (hDet₂ : latticeDet L₂ = 1)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hK_le : U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ ≤ tensorLattice K₁ L₂)
    (hK_sat : IsSaturated (U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) U)
    (hK1 : finrank ℤ ↥(U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) = 1)
    (hI_le : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) ≤ L₂)
    (hI2 : finrank ℤ (U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)) = 2) :
    let I := U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)
    let I_sat := L₂ ⊓ (Submodule.span ℝ (I : Set E₂)).restrictScalars ℤ
    finrank ℤ I_sat = 2 ∧ latticeDet I_sat ≤ ‖u₀‖ * latticeDet U := by
  intro I I_sat
  let ev := evalAt (E₂ := E₂) u₀
  let K := U ⊓ (LinearMap.ker ev).restrictScalars ℤ
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have : DiscreteTopology I_sat := DiscreteTopology.of_subset inferInstance inf_le_left
  have hK0 : K ≠ ⊥ := fun h => by
    have hk := hK1
    change finrank ℤ K = 1 at hk
    rw [h, finrank_bot] at hk
    omega
  have hdetK : ‖u₀‖ ≤ latticeDet K := by
    have hpow := latticeDet_ge_u0_pow hK₁_rk hdetK₁ hss₂ hDet₂ hK_le hK0
    rwa [show finrank ℤ K = 1 from hK1, pow_one] at hpow
  have hI_Isat : I ≤ I_sat := le_inf hI_le fun _ hx => Submodule.subset_span hx
  have hIsat_rk : finrank ℤ I_sat = 2 := by
    have hsp : Submodule.span ℝ (I_sat : Set E₂) = Submodule.span ℝ (I : Set E₂) :=
      le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) (Submodule.span_mono hI_Isat)
    rw [finrank_eq_finrank_span, hsp, ← finrank_eq_finrank_span, hI2]
  have hdet_Isat : latticeDet I_sat ≤ latticeDet I :=
    latticeDet_le_of_le_of_finrank_eq hI_Isat (hI2.trans hIsat_rk.symm)
  have hq := latticeDet_eval_image_le_pow_quotient hdim₁ hu₀0 hk₁0 h0 U hI_le
  change latticeDet I ≤ ‖u₀‖ ^ finrank ℤ I * latticeDet (quotientLattice K U) at hq
  rw [show finrank ℤ I = 2 from hI2] at hq
  have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
  have hmul : ‖u₀‖ * latticeDet I_sat ≤ ‖u₀‖ ^ 2 * latticeDet U := calc
    ‖u₀‖ * latticeDet I_sat ≤ ‖u₀‖ * latticeDet I :=
        mul_le_mul_of_nonneg_left hdet_Isat hu0_pos.le
    _ ≤ ‖u₀‖ * (‖u₀‖ ^ 2 * latticeDet (quotientLattice K U)) :=
        mul_le_mul_of_nonneg_left hq hu0_pos.le
    _ = ‖u₀‖ ^ 2 * (‖u₀‖ * latticeDet (quotientLattice K U)) := by ring
    _ ≤ ‖u₀‖ ^ 2 * (latticeDet K * latticeDet (quotientLattice K U)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdetK (latticeDet_nonneg _)) (sq_nonneg _)
    _ = ‖u₀‖ ^ 2 * latticeDet U := by rw [← latticeDet_eq_mul_of_isSaturated hK_sat]
  rw [sq, mul_assoc] at hmul
  exact ⟨hIsat_rk, le_of_mul_le_mul_left hmul hu0_pos⟩

private theorem bost_two_three_rk1_proj_le
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    {u₀ eStar k₁ : E₁} (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0)
    (hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁)
    {K₁ : Submodule ℤ E₁} (hK₁_mem : k₁ ∈ K₁)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU : U ≤ tensorLattice L₁ L₂) :
    let I := U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)
    let I_sat := L₂ ⊓ (Submodule.span ℝ (I : Set E₂)).restrictScalars ℤ
    let Q₂ := quotientLattice I_sat L₂
    let V₁ := Submodule.span ℝ (tensorLattice L₁ I_sat : Set (E₁ ⊗[ℝ] E₂))
    U.map ((V₁ᗮ.starProjection : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] (E₁ ⊗[ℝ] E₂)).restrictScalars ℤ) ≤
      tensorLattice K₁ Q₂ := by
  intro I I_sat Q₂ V₁
  rintro _ ⟨w, hwU, rfl⟩
  obtain ⟨y₁, hy₁_L₂, y₂, hy₂, hw_eq⟩ := mem_tensorLattice_pair_span hsplit (hU hwU)
  have hy₁_I : y₁ ∈ I := ⟨w, hwU, by
    change tensorEval w u₀ = y₁
    rw [hw_eq, map_add, LinearMap.add_apply, tensorEval_tmul, tensorEval_tmul, he_u, hk_u,
      one_smul, zero_smul, add_zero]⟩
  have hy₁_Isat : y₁ ∈ I_sat := ⟨hy₁_L₂, Submodule.subset_span hy₁_I⟩
  let P₂perp : E₂ →ₗ[ℝ] E₂ := (Submodule.span ℝ (I_sat : Set E₂))ᗮ.starProjection
  have hy₁_kill : P₂perp y₁ = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.subset_span hy₁_Isat)
  have hproj := tensorLattice_lTensor_proj_eq L₁ I_sat w
  change (Submodule.span ℝ (tensorLattice L₁ I_sat : Set (E₁ ⊗[ℝ] E₂)))ᗮ.starProjection w ∈
    tensorLattice K₁ Q₂
  rw [hproj, hw_eq, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hy₁_kill,
    tmul_zero, zero_add]
  exact tmul_mem_tensorLattice hK₁_mem (show P₂perp y₂ ∈ Q₂ from ⟨y₂, hy₂, rfl⟩)

private theorem bost_two_three_rk1_rkM2
    {u₀ : E₁} (hu₀0 : u₀ ≠ 0)
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁) (hDet₁ : latticeDet L₁ = 1)
    (hDet₂ : latticeDet L₂ = 1)
    {K₁ : Submodule ℤ E₁} {I_sat Q₂ : Submodule ℤ E₂}
    {M₁ Mq U : Submodule ℤ (E₁ ⊗[ℝ] E₂)}
    [DiscreteTopology K₁] [DiscreteTopology I_sat] [DiscreteTopology Q₂]
    (hK₁_rk : finrank ℤ K₁ = 1) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    (hIsat_sat : IsSaturated I_sat L₂) (hQ₂_eq : Q₂ = quotientLattice I_sat L₂)
    (hQ₂_rk : finrank ℤ Q₂ = 1) (hmin_Isat : 1 ≤ minNormalizedDet I_sat)
    (hleft : latticeDet I_sat ≤ ‖u₀‖ * latticeDet U)
    (hM₁_le : M₁ ≤ tensorLattice L₁ I_sat) (hM1_2 : finrank ℤ M₁ = 2)
    (hMq_le : Mq ≤ tensorLattice K₁ Q₂) (hMq_1 : finrank ℤ Mq = 1)
    (hfilt_det : latticeDet M₁ * latticeDet Mq ≤ latticeDet U) :
    1 ≤ latticeDet U := by
  have : DiscreteTopology (tensorLattice L₁ I_sat) := discreteTopology_tensorLattice L₁ I_sat
  have : DiscreteTopology (tensorLattice K₁ Q₂) := discreteTopology_tensorLattice K₁ Q₂
  have hmin₁ : minNormalizedDet L₁ = 1 := by rw [hss₁, normalizedDet_eq, hDet₁, Real.one_rpow]
  have hM₁_nd := normalizedDet_ge_of_finrank_eq_two L₁ I_sat hM₁_le hM1_2
  rw [hmin₁, one_mul] at hM₁_nd
  have hdetM₁ : minNormalizedDet I_sat ^ 2 ≤ latticeDet M₁ := by
    have hsq := pow_le_pow_left₀ (minNormalizedDet_nonneg _) hM₁_nd 2
    conv_rhs at hsq => rw [← hM1_2, normalizedDet_pow_finrank (by omega)]
    exact hsq
  have hdetMq : ‖u₀‖ * latticeDet Q₂ ≤ latticeDet Mq := by
    have hKL_rk : finrank ℤ (tensorLattice K₁ Q₂) = 1 := by
      rw [finrank_tensorLattice, hK₁_rk, hQ₂_rk]
    have hdetKQ : latticeDet (tensorLattice K₁ Q₂) = ‖u₀‖ * latticeDet Q₂ := by
      rw [latticeDet_tensorLattice, hK₁_rk, hQ₂_rk, hdetK₁, pow_one, pow_one]
    rw [← hdetKQ]
    exact latticeDet_le_of_le_of_finrank_eq hMq_le (hMq_1.trans hKL_rk.symm)
  have hprod_L2 : latticeDet I_sat * latticeDet Q₂ = 1 := by
    rw [hQ₂_eq, ← latticeDet_eq_mul_of_isSaturated hIsat_sat, hDet₂]
  have hu0_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
  have h1_min : (1 : ℝ) ≤ minNormalizedDet I_sat ^ 2 := by nlinarith [hmin_Isat]
  have hsq_U : ‖u₀‖ * 1 ≤ ‖u₀‖ * latticeDet U ^ 2 := calc
    ‖u₀‖ * 1 = 1 * ‖u₀‖ := mul_comm _ _
    _ ≤ minNormalizedDet I_sat ^ 2 * ‖u₀‖ := mul_le_mul_of_nonneg_right h1_min hu0_pos.le
    _ = latticeDet I_sat * (minNormalizedDet I_sat ^ 2 * (‖u₀‖ * latticeDet Q₂)) := by
        linear_combination -minNormalizedDet I_sat ^ 2 * ‖u₀‖ * hprod_L2
    _ ≤ (‖u₀‖ * latticeDet U) * (latticeDet M₁ * latticeDet Mq) :=
        mul_le_mul hleft (mul_le_mul hdetM₁ hdetMq
          (mul_nonneg hu0_pos.le (latticeDet_nonneg _)) (latticeDet_nonneg _))
          (mul_nonneg (sq_nonneg _) (mul_nonneg hu0_pos.le (latticeDet_nonneg _)))
          (mul_nonneg hu0_pos.le (latticeDet_nonneg _))
    _ ≤ (‖u₀‖ * latticeDet U) * latticeDet U :=
        mul_le_mul_of_nonneg_left hfilt_det (mul_nonneg hu0_pos.le (latticeDet_nonneg _))
    _ = ‖u₀‖ * latticeDet U ^ 2 := by ring
  have h1_sq : (1 : ℝ) ≤ latticeDet U ^ 2 := le_of_mul_le_mul_left hsq_U hu0_pos
  nlinarith [latticeDet_nonneg U]

private theorem bost_two_three_rk1_M1_only
    (L₁ : Submodule ℤ E₁) (I_sat : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology I_sat]
    (hL₁ : finrank ℤ L₁ = 2) (hIsat_rk : finrank ℤ I_sat = 2)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁) (hDet₁ : latticeDet L₁ = 1)
    (hmin_Isat : 1 ≤ minNormalizedDet I_sat)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU3 : finrank ℤ U = 3)
    (hU_le_T : U ≤ tensorLattice L₁ I_sat) : 1 ≤ latticeDet U := by
  have : DiscreteTopology (tensorLattice L₁ I_sat) := discreteTopology_tensorLattice L₁ I_sat
  have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU3; omega
  have hnd := (bost_tensor_two_two L₁ I_sat hL₁ hIsat_rk).ge.trans
    (minNormalizedDet_le_normalizedDet hU_le_T hU0)
  have hmin₁ : minNormalizedDet L₁ = 1 := by rw [hss₁, normalizedDet_eq, hDet₁, Real.one_rpow]
  rw [hmin₁, one_mul] at hnd
  have hp := pow_le_pow_left₀ zero_le_one (hmin_Isat.trans hnd) 3
  rwa [one_pow, ← hU3, normalizedDet_pow_finrank (by omega)] at hp

private theorem bost_two_three_root_rk1
    (hdim₁ : finrank ℝ E₁ = 2)
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁) (hDet₁ : latticeDet L₁ = 1)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) (hDet₂ : latticeDet L₂ = 1)
    {u₀ eStar k₁ : E₁} (hu₀0 : u₀ ≠ 0) (hk₁0 : k₁ ≠ 0)
    (he_u : ⟪eStar, u₀⟫_ℝ = 1) (hk_u : ⟪k₁, u₀⟫_ℝ = 0)
    (hsplit : ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁)
    {K₁ : Submodule ℤ E₁} [DiscreteTopology K₁]
    (hK₁_mem : k₁ ∈ K₁) (hK₁_rk : finrank ℤ K₁ = 1) (hdetK₁ : latticeDet K₁ = ‖u₀‖)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hU : U ≤ tensorLattice L₁ L₂) (hU3 : finrank ℤ U = 3)
    (hK_le : U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ ≤ tensorLattice K₁ L₂)
    (hK_sat : IsSaturated (U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) U)
    (hK1 : finrank ℤ ↥(U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ) = 1)
    (hI_le : U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ) ≤ L₂)
    (hI2 : finrank ℤ (U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)) = 2) :
    1 ≤ latticeDet U := by
  let ev := evalAt (E₂ := E₂) u₀
  let I := U.map (ev.restrictScalars ℤ)
  let I_sat := L₂ ⊓ (Submodule.span ℝ (I : Set E₂)).restrictScalars ℤ
  obtain ⟨hIsat_rk, hleft⟩ :=
    bost_two_three_root_rk1_left hdim₁ hu₀0 hk₁0 hk_u hK₁_rk hdetK₁ hss₂ hDet₂ hK_le hK_sat
      hK1 hI_le hI2
  change finrank ℤ I_sat = 2 at hIsat_rk
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have : DiscreteTopology I_sat := DiscreteTopology.of_subset inferInstance inf_le_left
  have hIsat_sat : IsSaturated I_sat L₂ := isSaturated_inf L₂ (Submodule.span ℝ (I : Set E₂))
  let Q₂ := quotientLattice I_sat L₂
  have : DiscreteTopology Q₂ := discreteTopology_quotientLattice hIsat_sat.1
  have hQ₂_rk : finrank ℤ Q₂ = 1 := by
    have hadd := finrank_add_quotientLattice hIsat_sat.1
    change finrank ℤ I_sat + finrank ℤ Q₂ = finrank ℤ L₂ at hadd
    omega
  have hmin_Isat : 1 ≤ minNormalizedDet I_sat := by
    have hIsat0 : I_sat ≠ ⊥ :=
      fun h => (by decide : (2 : ℕ) ≠ 0) (by rw [← hIsat_rk, h, finrank_bot])
    have hmin_L₂ : minNormalizedDet L₂ = 1 := by
      rw [hss₂, normalizedDet_eq, hDet₂, Real.one_rpow]
    exact hmin_L₂ ▸ minNormalizedDet_anti hIsat_sat.1 hIsat0
  obtain ⟨hT_sat, _⟩ := tensorLattice_lTensor_isSaturated L₁ hIsat_sat
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology (tensorLattice L₁ I_sat) := discreteTopology_tensorLattice L₁ I_sat
  have : DiscreteTopology (tensorLattice K₁ Q₂) := discreteTopology_tensorLattice K₁ Q₂
  let V₁ := Submodule.span ℝ (tensorLattice L₁ I_sat : Set (E₁ ⊗[ℝ] E₂))
  obtain ⟨hrk_sum, hfilt_det⟩ := latticeDet_filtration_le V₁ U
  let M₁ := U ⊓ V₁.restrictScalars ℤ
  let Mq := U.map ((V₁ᗮ.starProjection : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] (E₁ ⊗[ℝ] E₂)).restrictScalars ℤ)
  have hM₁_le : M₁ ≤ tensorLattice L₁ I_sat := fun w hw => hT_sat.2 w (hU hw.1) hw.2
  have hMq_le : Mq ≤ tensorLattice K₁ Q₂ :=
    bost_two_three_rk1_proj_le L₁ L₂ he_u hk_u hsplit hK₁_mem hU
  have : DiscreteTopology M₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Mq := DiscreteTopology.of_subset inferInstance hMq_le
  have hMq_rk_le : finrank ℤ Mq ≤ 1 := by
    rw [finrank_eq_finrank_span Mq,
      ← (by rw [finrank_tensorLattice, hK₁_rk, hQ₂_rk] : finrank ℤ (tensorLattice K₁ Q₂) = 1),
      finrank_eq_finrank_span (tensorLattice K₁ Q₂)]
    exact Submodule.finrank_mono (Submodule.span_mono hMq_le)
  change finrank ℤ M₁ + finrank ℤ Mq = finrank ℤ U at hrk_sum
  rw [hU3] at hrk_sum
  rcases (by omega : finrank ℤ M₁ = 3 ∨ (finrank ℤ M₁ = 2 ∧ finrank ℤ Mq = 1)) with
    hM1_3 | ⟨hM1_2, hMq_1⟩
  · have hMq_bot : Mq = ⊥ := by_contra fun h => (finrank_pos_of_ne_bot h).ne' (by omega)
    have hU_le_M₁ : U ≤ M₁ := fun w hw => ⟨hw, by
      have hpr0 : V₁ᗮ.starProjection w = 0 :=
        (Submodule.mem_bot ℤ).mp (hMq_bot ▸ (⟨w, hw, rfl⟩ : _ ∈ Mq))
      exact (Submodule.orthogonal_orthogonal V₁).symm ▸
        (Submodule.starProjection_apply_eq_zero_iff V₁ᗮ).mp hpr0⟩
    exact bost_two_three_rk1_M1_only L₁ I_sat hL₁ hIsat_rk hss₁ hDet₁ hmin_Isat hU3
      (hU_le_M₁.trans hM₁_le)
  · exact bost_two_three_rk1_rkM2 hu₀0 L₁ L₂ hss₁ hDet₁ hDet₂ hK₁_rk hdetK₁ hIsat_sat rfl hQ₂_rk
      hmin_Isat hleft hM₁_le hM1_2 hMq_le hMq_1 hfilt_det

end TwoThreeRootCases

section TwoThreeDiscAndUnit

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem det_toMatrix_sq_eq_latticeDet_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : OrthonormalBasis ι ℝ F) {M : Submodule ℤ F} (b : Basis ι ℤ M) :
    (e.toBasis.toMatrix fun i => (b i : F)).det ^ 2 = latticeDet M ^ 2 := by
  have hg := (det_gram_eq_sq_of_orthonormalBasis e (fun i => (b i : F))).symm
  have hdet := latticeDet_eq_sqrt_det_gram b
  rw [hdet, Real.sq_sqrt (hg ▸ sq_nonneg _), hg]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem pencil_AB_gram_eq_one
    (e₁ : OrthonormalBasis (Fin 2) ℝ E₁) (e₂ : OrthonormalBasis (Fin 3) ℝ E₂)
    {VU : Submodule ℝ (E₁ ⊗[ℝ] E₂)} (eU : OrthonormalBasis (Fin 3) ℝ VU) :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 0)) r
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 1)) r
    Aᵀ * A + Bᵀ * B = 1 := by
  intro A B
  have hinner_rep (v w : E₂) : ∑ r : Fin 3, e₂.repr v r * e₂.repr w r = ⟪v, w⟫_ℝ := by
    have h := e₂.repr.inner_map_map v w
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
    exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h
  ext j₁ j₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, A, B, Matrix.of_apply,
    hinner_rep, Matrix.one_apply]
  rw [← Fin.sum_univ_two (fun a =>
    ⟪tensorEval (eU j₁ : E₁ ⊗[ℝ] E₂) (e₁ a), tensorEval (eU j₂ : E₁ ⊗[ℝ] E₂) (e₁ a)⟫_ℝ)]
  rw [sum_inner_tensorEval_eq e₁]
  exact (orthonormal_iff_ite.mp eU.orthonormal j₁ j₂)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem pencil_matrix_subst
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    (e₁ : OrthonormalBasis (Fin 2) ℝ E₁) (e₂ : OrthonormalBasis (Fin 3) ℝ E₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU : U ≤ tensorLattice L₁ L₂)
    {VU : Submodule ℝ (E₁ ⊗[ℝ] E₂)} (hVU : VU = Submodule.span ℝ (U : Set (E₁ ⊗[ℝ] E₂)))
    (eU : OrthonormalBasis (Fin 3) ℝ VU) (bU : Basis (Fin 3) ℤ U)
    {D₁ : Submodule ℤ E₁} (d₁ : Basis (Fin 2) ℤ D₁)
    (hd₁_mem : ∀ i, (d₁ i : E₁) ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)
    (b₂ : Basis (Fin 3) ℤ L₂) (x y : ℝ) :
    let M₀ := evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 0)
    let M₁ := evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 1)
    let C₁ : Matrix (Fin 2) (Fin 2) ℝ := e₁.toBasis.toMatrix (fun i => (d₁ i : E₁))
    let C₂ : Matrix (Fin 3) (Fin 3) ℝ := e₂.toBasis.toMatrix (fun i => (b₂ i : E₂))
    let CU : Matrix (Fin 3) (Fin 3) ℝ :=
      eU.toBasis.toMatrix
        (fun j => ⟨(bU j : E₁ ⊗[ℝ] E₂), hVU ▸ Submodule.subset_span (bU j).property⟩)
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 0)) r
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 1)) r
    C₂ * (x • M₀.map (Int.cast : ℤ → ℝ) + y • M₁.map (Int.cast : ℤ → ℝ)) =
      ((C₁ 0 0 * x + C₁ 0 1 * y) • A + (C₁ 1 0 * x + C₁ 1 1 * y) • B) * CU := by
  intro M₀ M₁ C₁ C₂ CU A B
  have hcol_d (k : Fin 2) : (d₁ k : E₁) = C₁ 0 k • e₁ 0 + C₁ 1 k • e₁ 1 := by
    have hsum := (e₁.toBasis.sum_toMatrix_smul_self (fun i => (d₁ i : E₁)) k).symm
    rwa [Fin.sum_univ_two] at hsum
  have hcol_U (j : Fin 3) :
      (bU j : E₁ ⊗[ℝ] E₂) = ∑ j', CU j' j • (eU j' : E₁ ⊗[ℝ] E₂) := by
    have hsum := congrArg VU.subtype
      (eU.toBasis.sum_toMatrix_smul_self
        (fun j => ⟨(bU j : E₁ ⊗[ℝ] E₂), hVU ▸ Submodule.subset_span (bU j).property⟩) j).symm
    simpa only [Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul,
      OrthonormalBasis.coe_toBasis] using hsum
  ext r j
  have hC₂_rep (i : Fin 3) : C₂ r i = ⟪e₂ r, (b₂ i : E₂)⟫_ℝ :=
    (e₂.toBasis.toMatrix_apply _ r i).trans (OrthonormalBasis.repr_apply_apply e₂ _ r)
  have hLHS : (C₂ * (x • M₀.map (Int.cast : ℤ → ℝ) + y • M₁.map (Int.cast : ℤ → ℝ))) r j =
      ⟪e₂ r, tensorEval (bU j : E₁ ⊗[ℝ] E₂) (x • (d₁ 0 : E₁) + y • (d₁ 1 : E₁))⟫_ℝ := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, hC₂_rep, mul_add, Finset.sum_add_distrib,
      map_add, map_smul, inner_add_right, real_inner_smul_right]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_rhs =>
        rw [tensorEval_eq_sum_evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 0) j, inner_sum,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      ring
    · conv_rhs =>
        rw [tensorEval_eq_sum_evalPencilMat L₁ L₂ hU bU b₂ (hd₁_mem 1) j, inner_sum,
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right]
      ring
  rw [hLHS, hcol_U j, hcol_d 0, hcol_d 1]
  have hd_xy : x • (C₁ 0 0 • e₁ 0 + C₁ 1 0 • e₁ 1) + y • (C₁ 0 1 • e₁ 0 + C₁ 1 1 • e₁ 1) =
      (C₁ 0 0 * x + C₁ 0 1 * y) • e₁ 0 + (C₁ 1 0 * x + C₁ 1 1 * y) • e₁ 1 := by
    module
  rw [hd_xy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_add, inner_sum,
    inner_add_right, real_inner_smul_right, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, A, B, Matrix.of_apply, OrthonormalBasis.repr_apply_apply]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  ring

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem abs_discCubic_of_subst_gram
    (M₀ M₁ : Matrix (Fin 3) (Fin 3) ℤ) (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (C₁ : Matrix (Fin 2) (Fin 2) ℝ) {c detU : ℝ} (hdetU0 : 0 ≤ detU)
    (hC₁_sq : C₁.det ^ 2 = 1) (hc_sq : c ^ 4 = detU ^ 4)
    (hgram : Aᵀ * A + Bᵀ * B = 1)
    (hsubst : ∀ x y : ℝ, (x • M₀.map (Int.cast : ℤ → ℝ) + y • M₁.map Int.cast).det =
      c * ((C₁ 0 0 * x + C₁ 0 1 * y) • A + (C₁ 1 0 * x + C₁ 1 1 * y) • B).det) :
    |((discCubic (pencilA M₀ M₁) (pencilB M₀ M₁) (pencilC M₀ M₁) (pencilD M₀ M₁) : ℤ) : ℝ)| ≤
      (1 / 2 : ℝ) * detU ^ 4 := by
  have hdisc := discCubic_of_pencil_subst hsubst
  have hp_sq : (C₁ 0 0 * C₁ 1 1 - C₁ 0 1 * C₁ 1 0) ^ 2 = 1 := by
    have hd : C₁ 0 0 * C₁ 1 1 - C₁ 0 1 * C₁ 1 0 = C₁.det := (Matrix.det_fin_two C₁).symm
    rwa [hd]
  have hpow6 : (C₁ 0 0 * C₁ 1 1 - C₁ 0 1 * C₁ 1 0) ^ 6 = 1 := by
    calc (C₁ 0 0 * C₁ 1 1 - C₁ 0 1 * C₁ 1 0) ^ 6
        = ((C₁ 0 0 * C₁ 1 1 - C₁ 0 1 * C₁ 1 0) ^ 2) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hp_sq]
      _ = 1 := one_pow 3
  rw [hc_sq, hpow6, mul_one] at hdisc
  have hcast := pencil_map_intCast M₀ M₁
  have hdisc_cast : ((discCubic (pencilA M₀ M₁) (pencilB M₀ M₁) (pencilC M₀ M₁)
      (pencilD M₀ M₁) : ℤ) : ℝ) =
      discCubic (pencilA (M₀.map Int.cast) (M₁.map Int.cast))
        (pencilB (M₀.map Int.cast) (M₁.map Int.cast))
        (pencilC (M₀.map Int.cast) (M₁.map Int.cast))
        (pencilD (M₀.map Int.cast) (M₁.map Int.cast)) := by
    rw [discCubic_intCast, hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
  rw [hdisc_cast, hdisc, abs_mul, abs_of_nonneg (pow_nonneg hdetU0 4)]
  have hAB := abs_discCubic_pencil_le_half A B hgram
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hAB (pow_nonneg hdetU0 4)

private theorem abs_discCubic_pencil_le_det_pow_four
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hDet₁ : latticeDet L₁ = 1)
    (hL₂ : finrank ℤ L₂ = 3) (hDet₂ : latticeDet L₂ = 1)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hU : U ≤ tensorLattice L₁ L₂) (hU3 : finrank ℤ U = 3)
    (bU : Basis (Fin 3) ℤ U) (b₂ : Basis (Fin 3) ℤ L₂)
    (d₁ : Basis (Fin 2) ℤ (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)) :
    let M₀ := evalPencilMat L₁ L₂ hU bU b₂ (d₁ 0).property
    let M₁ := evalPencilMat L₁ L₂ hU bU b₂ (d₁ 1).property
    |((discCubic (pencilA M₀ M₁) (pencilB M₀ M₁) (pencilC M₀ M₁) (pencilD M₀ M₁) : ℤ) : ℝ)| ≤
      (1 / 2 : ℝ) * latticeDet U ^ 4 := by
  intro M₀ M₁
  have hdim₁ : finrank ℝ E₁ = 2 := by rw [← ZLattice.rank ℝ L₁, hL₁]
  have hdim₂ : finrank ℝ E₂ = 3 := by rw [← ZLattice.rank ℝ L₂, hL₂]
  let VU := Submodule.span ℝ (U : Set (E₁ ⊗[ℝ] E₂))
  have hdimU : finrank ℝ VU = 3 := by rw [← finrank_eq_finrank_span U, hU3]
  let e₁ := (stdOrthonormalBasis ℝ E₁).reindex (finCongr hdim₁)
  let e₂ := (stdOrthonormalBasis ℝ E₂).reindex (finCongr hdim₂)
  let eU := (stdOrthonormalBasis ℝ VU).reindex (finCongr hdimU)
  let C₁ := e₁.toBasis.toMatrix (fun i => (d₁ i : E₁))
  let C₂ := e₂.toBasis.toMatrix (fun i => (b₂ i : E₂))
  let CU := eU.toBasis.toMatrix
    (fun j => ⟨(bU j : E₁ ⊗[ℝ] E₂), Submodule.subset_span (bU j).property⟩)
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 0)) r
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun r j => e₂.repr (tensorEval (eU j : E₁ ⊗[ℝ] E₂) (e₁ 1)) r
  have hC₁_sq : C₁.det ^ 2 = 1 := by
    rw [show C₁ = e₁.toBasis.toMatrix (fun i => (d₁ i : E₁)) from rfl,
      det_toMatrix_sq_eq_latticeDet_sq e₁ d₁, latticeDet_dualSubmodule L₁, hDet₁,
      inv_one, one_pow]
  have hC₂_sq : C₂.det ^ 2 = 1 := by
    rw [show C₂ = e₂.toBasis.toMatrix (fun i => (b₂ i : E₂)) from rfl,
      det_toMatrix_sq_eq_latticeDet_sq e₂ b₂, hDet₂, one_pow]
  have hCU_sq : CU.det ^ 2 = latticeDet U ^ 2 := by
    have hg := (det_gram_eq_sq_of_orthonormalBasis eU
      (fun j => (⟨(bU j : E₁ ⊗[ℝ] E₂), Submodule.subset_span (bU j).property⟩ : VU))).symm
    have hdet := latticeDet_eq_sqrt_det_gram bU
    have hgr : Matrix.gram ℝ (fun j =>
        (⟨(bU j : E₁ ⊗[ℝ] E₂), Submodule.subset_span (bU j).property⟩ : VU)) =
        Matrix.gram ℝ (fun j => (bU j : E₁ ⊗[ℝ] E₂)) := rfl
    rw [hgr] at hg
    rw [hdet, Real.sq_sqrt (hg ▸ sq_nonneg CU.det), hg]
  have hC₂_ne : C₂.det ≠ 0 :=
    fun h => by rw [h, zero_pow two_ne_zero] at hC₂_sq; exact zero_ne_one hC₂_sq
  have hsubst (x y : ℝ) : (x • M₀.map (Int.cast : ℤ → ℝ) + y • M₁.map Int.cast).det =
      (CU.det / C₂.det) *
        ((C₁ 0 0 * x + C₁ 0 1 * y) • A + (C₁ 1 0 * x + C₁ 1 1 * y) • B).det := by
    have hm := congrArg Matrix.det (pencil_matrix_subst L₁ L₂ e₁ e₂ hU rfl eU bU d₁
      (fun i => (d₁ i).property) b₂ x y)
    rw [Matrix.det_mul, Matrix.det_mul] at hm
    change C₂.det * (x • M₀.map (Int.cast : ℤ → ℝ) + y • M₁.map Int.cast).det =
      ((C₁ 0 0 * x + C₁ 0 1 * y) • A + (C₁ 1 0 * x + C₁ 1 1 * y) • B).det * CU.det at hm
    rw [div_mul_eq_mul_div, eq_div_iff hC₂_ne, mul_comm _ C₂.det, mul_comm CU.det _]
    exact hm
  have hc4 : (CU.det / C₂.det) ^ 4 = latticeDet U ^ 4 := by
    calc (CU.det / C₂.det) ^ 4 = (CU.det ^ 2) ^ 2 / (C₂.det ^ 2) ^ 2 := by ring
      _ = (latticeDet U ^ 2) ^ 2 / 1 ^ 2 := by rw [hCU_sq, hC₂_sq]
      _ = latticeDet U ^ 4 := by ring
  exact abs_discCubic_of_subst_gram M₀ M₁ A B C₁ (latticeDet_nonneg U) hC₁_sq hc4
    (pencil_AB_gram_eq_one e₁ e₂ eU) hsubst

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem coprime_gcd_part (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    ∃ p' q' a' b' g : ℤ, 0 < g ∧ p = g * p' ∧ q = g * q' ∧ a' * p' + b' * q' = 1 := by
  let g : ℤ := (Int.gcd p q : ℤ)
  have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_iff.mpr hpq)
  let p' := p / g
  let q' := q / g
  have hp_eq : p = g * p' := (Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)).symm
  have hq_eq : q = g * q' := (Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)).symm
  refine ⟨p', q', Int.gcdA p q, Int.gcdB p q, g, hg_pos, hp_eq, hq_eq, ?_⟩
  have hab := Int.gcd_eq_gcd_ab p q
  have hmul : g * 1 = g * (Int.gcdA p q * p' + Int.gcdB p q * q') := calc
    g * 1 = g := mul_one g
    _ = p * Int.gcdA p q + q * Int.gcdB p q := hab
    _ = (g * p') * Int.gcdA p q + (g * q') * Int.gcdB p q := by rw [← hp_eq, ← hq_eq]
    _ = g * (Int.gcdA p q * p' + Int.gcdB p q * q') := by ring
  exact (mul_left_cancel₀ hg_pos.ne' hmul).symm

private theorem bost_two_three_unit_rk3_det_zero
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    [DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)]
    (hL₁ : finrank ℤ L₁ = 2) (hDet₁ : latticeDet L₁ = 1)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hL₂ : finrank ℤ L₂ = 3) (hDet₂ : latticeDet L₂ = 1)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hU : U ≤ tensorLattice L₁ L₂) (hU3 : finrank ℤ U = 3)
    (bU : Basis (Fin 3) ℤ U) (b₂ : Basis (Fin 3) ℤ L₂)
    (hd1_rk : finrank ℤ (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁) = 2)
    {p' q' a' b' : ℤ} (hbez : a' * p' + b' * q' = 1)
    (hdet0 :
      let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
      let d₁ := (Module.finBasis ℤ D₁).reindex (finCongr hd1_rk)
      (p' • evalPencilMat L₁ L₂ hU bU b₂ (d₁ 0).property +
        q' • evalPencilMat L₁ L₂ hU bU b₂ (d₁ 1).property).det = 0) : 1 ≤ latticeDet U := by
  let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  let d₁ := (Module.finBasis ℤ D₁).reindex (finCongr hd1_rk)
  have hdim₁ : finrank ℝ E₁ = 2 := by rw [← ZLattice.rank ℝ L₁, hL₁]
  obtain ⟨bStar, hb_mem, hb_pair, hL₁_sp⟩ := dual_pair_basis_and_split L₁ hL₁
  have hsp_pair : L₁ = Submodule.span ℤ (Set.range ![bStar 0, bStar 1]) := hL₁_sp.trans <|
    congrArg (Submodule.span ℤ) (by
      ext y
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one])
  let u₀ : E₁ := (p' : ℝ) • (d₁ 0 : E₁) + (q' : ℝ) • (d₁ 1 : E₁)
  let eStar := a' • bStar 0 + b' • bStar 1
  let k₁ := (-q') • bStar 0 + p' • bStar 1
  obtain ⟨hu₀0, heStar_mem, hk₁_mem, he_u, hk_u, hk₁0, hsplit⟩ := ker_line_split_of_coprime
    (hb_mem 0) (hb_mem 1) (hb_pair 0 0) (by simpa using hb_pair 0 1)
    (by simpa using hb_pair 1 0) (hb_pair 1 1) hsp_pair hbez
  change u₀ ≠ 0 at hu₀0
  change eStar ∈ L₁ at heStar_mem
  change k₁ ∈ L₁ at hk₁_mem
  change ⟪eStar, u₀⟫_ℝ = 1 at he_u
  change ⟪k₁, u₀⟫_ℝ = 0 at hk_u
  change k₁ ≠ 0 at hk₁0
  change ∀ x ∈ L₁, ∃ c₁ c₂ : ℤ, x = c₁ • eStar + c₂ • k₁ at hsplit
  have hK₁_sp := ker_line_eq_span hk₁_mem he_u hk_u hsplit
  obtain ⟨hK₁_sat, hK₁_rk, hu₀_ge, hdetK₁⟩ := latticeDet_ker_line_and_quotient hL₁ hDet₁ hss₁
    hu₀0 heStar_mem hk₁_mem hk₁0 he_u hk_u hsplit hK₁_sp
  have hu₀_mem : u₀ ∈ D₁ := by
    simpa only [u₀, ← Int.cast_smul_eq_zsmul ℝ] using
      D₁.add_mem (D₁.smul_mem p' (d₁ 0).property) (D₁.smul_mem q' (d₁ 1).property)
  obtain ⟨hI_le, hK_le, hK_sat, hK_pos, hrk_sum⟩ := kernel_image_rank_of_dual_root L₁ L₂ hu₀_mem
    he_u hk_u hsplit hK₁_sp hU hU3 bU b₂ rfl (fun i => (d₁ i).property) hdet0
  let K := U ⊓ (LinearMap.ker (evalAt (E₂ := E₂) u₀)).restrictScalars ℤ
  let I := U.map ((evalAt (E₂ := E₂) u₀).restrictScalars ℤ)
  have : DiscreteTopology ↥(L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ) :=
    DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  change 1 ≤ finrank ℤ K at hK_pos
  change finrank ℤ K + finrank ℤ I = 3 at hrk_sum
  rcases (by omega : (finrank ℤ K = 3 ∧ finrank ℤ I = 0) ∨
      (finrank ℤ K = 2 ∧ finrank ℤ I = 1) ∨ (finrank ℤ K = 1 ∧ finrank ℤ I = 2)) with
    ⟨_, hI0⟩ | ⟨hK2, hI1⟩ | ⟨hK1, hI2⟩
  · exact bost_two_three_root_rk3 hK₁_rk hL₂ hDet₂ hu₀_ge hdetK₁ hK_le hU3 hI_le hI0
  · exact bost_two_three_root_rk2 hdim₁ hu₀0 hk₁0 hu₀_ge hk_u hK₁_rk hdetK₁ hss₂ hDet₂
      hK_le hK_sat hK2 hI_le hI1
  · have hk₁_K₁ : k₁ ∈ L₁ ⊓ (ℝ ∙ u₀)ᗮ.restrictScalars ℤ :=
      hK₁_sp.symm ▸ Submodule.mem_span_singleton_self k₁
    exact bost_two_three_root_rk1 hdim₁ L₁ L₂ hL₁ hL₂ hss₁ hDet₁ hss₂ hDet₂ hu₀0 hk₁0
      he_u hk_u hsplit hk₁_K₁ hK₁_rk hdetK₁ hU hU3 hK_le hK_sat hK1 hI_le hI2

private theorem bost_two_three_unit_rk3
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hDet₁ : latticeDet L₁ = 1)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hL₂ : finrank ℤ L₂ = 3) (hDet₂ : latticeDet L₂ = 1)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology U]
    (hU : U ≤ tensorLattice L₁ L₂) (hU3 : finrank ℤ U = 3) : 1 ≤ latticeDet U := by
  let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have hdim₁ : finrank ℝ E₁ = 2 := by rw [← ZLattice.rank ℝ L₁, hL₁]
  have hd1_rk : finrank ℤ D₁ = 2 := by rw [finrank_dualSubmodule_eq L₁, hdim₁]
  let d₁ := (Module.finBasis ℤ D₁).reindex (finCongr hd1_rk)
  let b₂ := (Module.finBasis ℤ L₂).reindex (finCongr hL₂)
  let bU := (Module.finBasis ℤ U).reindex (finCongr hU3)
  let M₀ := evalPencilMat L₁ L₂ hU bU b₂ (d₁ 0).property
  let M₁ := evalPencilMat L₁ L₂ hU bU b₂ (d₁ 1).property
  by_cases hdisc0 : discCubic (pencilA M₀ M₁) (pencilB M₀ M₁) (pencilC M₀ M₁) (pencilD M₀ M₁) = 0
  · obtain ⟨p, q, hpq, hroot⟩ := exists_int_root_of_discCubic_eq_zero hdisc0
    obtain ⟨p', q', a', b', g, hg_pos, hp_eq, hq_eq, hbez⟩ := coprime_gcd_part p q hpq
    have hdet_pq : (p • M₀ + q • M₁).det = 0 := (det_smul_add_smul M₀ M₁ p q).trans hroot
    have hdet0 : (p' • M₀ + q' • M₁).det = 0 := by
      have hm : p • M₀ + q • M₁ = g • (p' • M₀ + q' • M₁) := by
        rw [hp_eq, hq_eq, smul_add, smul_smul, smul_smul]
      rw [hm, Matrix.det_smul, Fintype.card_fin, mul_eq_zero] at hdet_pq
      exact hdet_pq.resolve_left (pow_ne_zero 3 hg_pos.ne')
    exact bost_two_three_unit_rk3_det_zero L₁ L₂ hL₁ hDet₁ hss₁ hL₂ hDet₂ hss₂ hU hU3
      bU b₂ hd1_rk hbez hdet0
  · have h1_int : (1 : ℝ) ≤ |((discCubic (pencilA M₀ M₁) (pencilB M₀ M₁) (pencilC M₀ M₁)
        (pencilD M₀ M₁) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hdisc0
    have hle := h1_int.trans (abs_discCubic_pencil_le_det_pow_four L₁ L₂ hL₁ hDet₁ hL₂ hDet₂
      hU hU3 bU b₂ d₁)
    have hdet4 : (1 : ℝ) ≤ latticeDet U ^ 4 := by linarith
    have hsq : (1 : ℝ) ≤ latticeDet U ^ 2 := by nlinarith [latticeDet_nonneg U]
    nlinarith [latticeDet_nonneg U]

private theorem bost_tensor_two_three_corank_le_two
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁) (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)}
    (hU : U ≤ tensorLattice L₁ L₂) (hU0 : U ≠ ⊥)
    (hrk : finrank ℤ U = 4 ∨ finrank ℤ U = 5) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet U := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ (tensorLattice L₁ L₂) := isZLattice_tensorLattice L₁ L₂
  have hrkT : finrank ℤ (tensorLattice L₁ L₂) = 6 := by rw [finrank_tensorLattice, hL₁, hL₂]
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  refine le_normalizedDet_of_corank (tensorLattice L₁ L₂) hU hU0 (by omega) fun W hW hWrk => ?_
  rw [dualSubmodule_tensorLattice L₁ L₂] at hW
  have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos
    (by rw [← ZLattice.rank ℝ L₁, hL₁]; omega)
  have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos
    (by rw [← ZLattice.rank ℝ L₂, hL₂]; omega)
  let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  let D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : DiscreteTopology D₂ := discreteTopology_dualSubmodule L₂
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have : IsZLattice ℝ D₂ := isZLattice_dualSubmodule L₂
  have : DiscreteTopology (tensorLattice D₁ D₂) := discreteTopology_tensorLattice D₁ D₂
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have hlow : minNormalizedDet D₁ * minNormalizedDet D₂ ≤ normalizedDet W := by
    rcases hrk with h4 | h5
    · exact normalizedDet_ge_of_finrank_eq_two D₁ D₂ hW (by rw [hrkT, h4] at hWrk; omega)
    · have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot, hrkT, h5] at hWrk; omega
      obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hW0
      exact (minNormalizedDet_mul_le_minimum_tensorLattice D₁ D₂
        (ZLattice.ne_bot D₁) (ZLattice.ne_bot D₂)).trans
        ((hmv ▸ minimum_le_norm (hW hv) hv0).trans_eq
          (normalizedDet_eq_minimum_of_finrank_eq_one (by rw [hrkT, h5] at hWrk; omega)).1.symm)
  rwa [minNormalizedDet_dualSubmodule_eq_inv L₁ hss₁,
    minNormalizedDet_dualSubmodule_eq_inv L₂ hss₂, ← mul_inv,
    ← normalizedDet_tensorLattice hL₁0 hL₂0] at hlow

private theorem bost_tensor_two_three_unit
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hDet₁ : latticeDet L₁ = 1)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hL₂ : finrank ℤ L₂ = 3) (hDet₂ : latticeDet L₂ = 1)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) :
    1 ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ (tensorLattice L₁ L₂) := isZLattice_tensorLattice L₁ L₂
  have hrkT : finrank ℤ (tensorLattice L₁ L₂) = 6 := by rw [finrank_tensorLattice, hL₁, hL₂]
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  have hndT : normalizedDet (tensorLattice L₁ L₂) = 1 := by
    rw [normalizedDet_tensorLattice hL₁0 hL₂0, normalizedDet_eq L₁, hDet₁, Real.one_rpow,
      normalizedDet_eq L₂, hDet₂, Real.one_rpow, mul_one]
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := tensorLattice_ne_bot hL₁0 hL₂0
  have hnd₁ : normalizedDet L₁ = 1 := by rw [normalizedDet_eq, hDet₁, Real.one_rpow]
  have hnd₂ : normalizedDet L₂ = 1 := by rw [normalizedDet_eq, hDet₂, Real.one_rpow]
  rw [le_minNormalizedDet_iff hT0]
  intro U hU hU0
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU
  have hUrk_pos : 0 < finrank ℤ U := finrank_pos_of_ne_bot hU0
  have hUrk_le : finrank ℤ U ≤ 6 := by
    rw [← hrkT, finrank_eq_finrank_span U, finrank_eq_finrank_span (tensorLattice L₁ L₂)]
    exact Submodule.finrank_mono (Submodule.span_mono hU)
  rcases (by omega : finrank ℤ U = 1 ∨ finrank ℤ U = 2 ∨ finrank ℤ U = 3 ∨
      finrank ℤ U = 4 ∨ finrank ℤ U = 5 ∨ finrank ℤ U = 6) with
    h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hU0
    have hlow := (minNormalizedDet_mul_le_minimum_tensorLattice L₁ L₂ hL₁0 hL₂0).trans
      ((hmv ▸ minimum_le_norm (hU hv) hv0).trans_eq
        (normalizedDet_eq_minimum_of_finrank_eq_one h1).1.symm)
    rwa [hss₁, hss₂, hnd₁, hnd₂, mul_one] at hlow
  · have hlow := normalizedDet_ge_of_finrank_eq_two L₁ L₂ hU h2
    rwa [hss₁, hss₂, hnd₁, hnd₂, mul_one] at hlow
  · have hdetU := bost_two_three_unit_rk3 L₁ L₂ hL₁ hDet₁ hss₁ hL₂ hDet₂ hss₂ hU h3
    rw [normalizedDet_eq]
    exact Real.one_le_rpow hdetU (by positivity)
  · rw [← hndT]
    exact bost_tensor_two_three_corank_le_two L₁ L₂ hL₁ hL₂ hss₁ hss₂ hU hU0 (Or.inl h4)
  · rw [← hndT]
    exact bost_tensor_two_three_corank_le_two L₁ L₂ hL₁ hL₂ hss₁ hss₂ hU hU0 (Or.inr h5)
  · rw [← hndT, normalizedDet_eq, normalizedDet_eq, h6, hrkT]
    exact Real.rpow_le_rpow (latticeDet_nonneg _)
      (latticeDet_le_of_le_of_finrank_eq hU (h6.trans hrkT.symm)) (by norm_num)

end TwoThreeDiscAndUnit

section PublicBostTwoThree

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem latticeDet_unitScale (L : Submodule ℤ E) [DiscreteTopology L]
    {r : ℕ} (hr : finrank ℤ L = r) (hr0 : r ≠ 0) :
    latticeDet (latticeDet L ^ (-(1 / (r : ℝ))) • L) = 1 := by
  have hd : 0 < latticeDet L := latticeDet_pos L
  have hc : 0 < latticeDet L ^ (-(1 / (r : ℝ))) := Real.rpow_pos_of_pos hd _
  rw [latticeDet_smul L hc.ne', hr, abs_of_nonneg hc.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hd.le]
  have hmul : -(1 / (r : ℝ)) * (r : ℝ) = -1 := by field_simp
  rw [hmul, ← Real.rpow_add_one hd.ne', neg_add_cancel, Real.rpow_zero]

private theorem bost_tensor_two_three_semistable
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  have hd₁_pos : 0 < latticeDet L₁ := latticeDet_pos L₁
  have hd₂_pos : 0 < latticeDet L₂ := latticeDet_pos L₂
  let c₁ : ℝ := latticeDet L₁ ^ (-(1 / 2 : ℝ))
  let c₂ : ℝ := latticeDet L₂ ^ (-(1 / 3 : ℝ))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hd₁_pos _
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos hd₂_pos _
  have : DiscreteTopology (c₁ • L₁ : Submodule ℤ E₁) := discreteTopology_smul L₁ c₁
  have : IsZLattice ℝ (c₁ • L₁ : Submodule ℤ E₁) := isZLattice_smul L₁ hc₁_pos.ne'
  have : DiscreteTopology (c₂ • L₂ : Submodule ℤ E₂) := discreteTopology_smul L₂ c₂
  have : IsZLattice ℝ (c₂ • L₂ : Submodule ℤ E₂) := isZLattice_smul L₂ hc₂_pos.ne'
  have hc₁_det : latticeDet (c₁ • L₁ : Submodule ℤ E₁) = 1 := by
    simpa [c₁] using latticeDet_unitScale L₁ hL₁ (by omega)
  have hc₂_det : latticeDet (c₂ • L₂ : Submodule ℤ E₂) = 1 := by
    simpa [c₂] using latticeDet_unitScale L₂ hL₂ (by omega)
  have hunit := bost_tensor_two_three_unit (c₁ • L₁ : Submodule ℤ E₁) (c₂ • L₂ : Submodule ℤ E₂)
    ((finrank_smul L₁ hc₁_pos.ne').trans hL₁) hc₁_det
    (by rw [minNormalizedDet_smul L₁ hc₁_pos.ne', normalizedDet_smul L₁ hL₁0 hc₁_pos.ne', hss₁])
    ((finrank_smul L₂ hc₂_pos.ne').trans hL₂) hc₂_det
    (by rw [minNormalizedDet_smul L₂ hc₂_pos.ne', normalizedDet_smul L₂ hL₂0 hc₂_pos.ne', hss₂])
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  rw [tensorLattice_smul_left, tensorLattice_smul_right, smul_smul,
    minNormalizedDet_smul (tensorLattice L₁ L₂) (mul_ne_zero hc₁_pos.ne' hc₂_pos.ne'),
    abs_mul, abs_of_nonneg hc₁_pos.le, abs_of_nonneg hc₂_pos.le] at hunit
  have hc₁_inv : c₁⁻¹ = minNormalizedDet L₁ := by
    dsimp only [c₁]
    rw [Real.rpow_neg hd₁_pos.le, inv_inv, hss₁, normalizedDet_eq, hL₁]
    norm_num
  have hc₂_inv : c₂⁻¹ = minNormalizedDet L₂ := by
    dsimp only [c₂]
    rw [Real.rpow_neg hd₂_pos.le, inv_inv, hss₂, normalizedDet_eq, hL₂]
    norm_num
  rw [← hc₁_inv, ← hc₂_inv]
  calc c₁⁻¹ * c₂⁻¹ = c₁⁻¹ * c₂⁻¹ * 1 := (mul_one _).symm
    _ ≤ c₁⁻¹ * c₂⁻¹ * (c₁ * c₂ * minNormalizedDet (tensorLattice L₁ L₂)) :=
        mul_le_mul_of_nonneg_left hunit (mul_nonneg (inv_nonneg.mpr hc₁_pos.le)
          (inv_nonneg.mpr hc₂_pos.le))
    _ = minNormalizedDet (tensorLattice L₁ L₂) := by field_simp [hc₁_pos.ne', hc₂_pos.ne']

private theorem minNormalizedDet_le_quotient_of_attaining
    {K L : Submodule ℤ E} [DiscreteTopology L] (hL : L ≠ ⊥) (hK0 : K ≠ ⊥)
    (hK_sat : IsSaturated K L) (hK_eq : normalizedDet K = minNormalizedDet L)
    (hQ0 : quotientLattice K L ≠ ⊥) :
    minNormalizedDet L ≤ minNormalizedDet (quotientLattice K L) := by
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance hK_sat.1
  have : DiscreteTopology (quotientLattice K L) := discreteTopology_quotientLattice hK_sat.1
  have hmin_pos : 0 < minNormalizedDet L := minNormalizedDet_pos hL
  have hK_pos : 0 < finrank ℤ K := finrank_pos_of_ne_bot hK0
  refine (le_minNormalizedDet_iff hQ0).mpr fun I hIQ hI0 => ?_
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hIQ
  obtain ⟨M, hML, _, _, hrkM, hdetM⟩ := exists_lift_of_le_quotient hK_sat.1 hIQ
  have : DiscreteTopology M := DiscreteTopology.of_subset inferInstance hML
  have hI_pos : 0 < finrank ℤ I := finrank_pos_of_ne_bot hI0
  have hM0 : M ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrkM; omega
  have hM_le := pow_le_pow_left₀ hmin_pos.le
    (minNormalizedDet_le_normalizedDet hML hM0) (finrank ℤ M)
  rw [normalizedDet_pow_finrank (by omega), hdetM, hrkM, pow_add,
    ← normalizedDet_pow_finrank hK_pos, hK_eq] at hM_le
  have hI_pow : minNormalizedDet L ^ finrank ℤ I ≤ latticeDet I :=
    le_of_mul_le_mul_left hM_le (pow_pos hmin_pos _)
  rw [← normalizedDet_pow_finrank hI_pos] at hI_pow
  exact (pow_le_pow_iff_left₀ hmin_pos.le (normalizedDet_nonneg I) hI_pos.ne').mp hI_pow

private theorem bost_tensor_two_three_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  by_cases hss₁ : minNormalizedDet L₁ < normalizedDet L₁
  · exact (minNormalizedDet_tensorLattice_rank_two_of_lt L₁ L₂ hL₁ hL₂0 hss₁).ge
  · by_cases hss₂ : minNormalizedDet L₂ < normalizedDet L₂
    · obtain ⟨K₂, hK₂_le, hK₂0, hK₂_sat, hK₂_eq⟩ :=
        exists_isSaturated_normalizedDet_eq_minNormalizedDet L₂ hL₂0
      have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance hK₂_le
      let Q₂ := quotientLattice K₂ L₂
      have : DiscreteTopology Q₂ := discreteTopology_quotientLattice hK₂_sat.1
      have hrk_sum : finrank ℤ K₂ + finrank ℤ Q₂ = 3 := by
        have hadd := finrank_add_quotientLattice hK₂_sat.1
        change finrank ℤ K₂ + finrank ℤ Q₂ = finrank ℤ L₂ at hadd
        exact hL₂ ▸ hadd
      have hK₂_lt : finrank ℤ K₂ < 3 := by
        by_contra! hge
        have hK₂_le3 : finrank ℤ K₂ ≤ 3 := by
          rw [← hL₂, finrank_eq_finrank_span K₂, finrank_eq_finrank_span L₂]
          exact Submodule.finrank_mono (Submodule.span_mono hK₂_le)
        have hK₂_eq3 : finrank ℤ K₂ = 3 := le_antisymm hK₂_le3 hge
        have hK₂_eq_L₂ : K₂ = L₂ := by
          have hsp_eq : Submodule.span ℝ (K₂ : Set E₂) = Submodule.span ℝ (L₂ : Set E₂) :=
            Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono hK₂_le) (by
              rw [← finrank_eq_finrank_span K₂, ← finrank_eq_finrank_span L₂, hK₂_eq3, hL₂])
          exact le_antisymm hK₂_le fun x hx =>
            hK₂_sat.2 x hx (hsp_eq ▸ Submodule.subset_span hx)
        rw [hK₂_eq_L₂] at hK₂_eq
        exact hss₂.ne hK₂_eq.symm
      have hK₂_pos : 0 < finrank ℤ K₂ := finrank_pos_of_ne_bot hK₂0
      have hQ₂_pos : 0 < finrank ℤ Q₂ := by omega
      have hQ₂0 : Q₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hQ₂_pos; omega
      have hmin_K₂ : minNormalizedDet L₂ ≤ minNormalizedDet K₂ :=
        minNormalizedDet_anti hK₂_le hK₂0
      have hmin_Q₂ : minNormalizedDet L₂ ≤ minNormalizedDet Q₂ :=
        minNormalizedDet_le_quotient_of_attaining hL₂0 hK₂0 hK₂_sat hK₂_eq hQ₂0
      refine bost_tensor_of_destabilizing_right L₁ hK₂_sat (fun _ => ?_) (fun _ => ?_)
      · rcases (by omega : finrank ℤ K₂ = 1 ∨ finrank ℤ K₂ = 2) with hK1 | hK2
        · rw [minNormalizedDet_tensorLattice_rank_one_right L₁ K₂ hK1]
          exact mul_le_mul_of_nonneg_left hmin_K₂ (minNormalizedDet_nonneg L₁)
        · exact (mul_le_mul_of_nonneg_left hmin_K₂ (minNormalizedDet_nonneg L₁)).trans
            (bost_tensor_two_two L₁ K₂ hL₁ hK2).ge
      · rcases (by omega : finrank ℤ Q₂ = 1 ∨ finrank ℤ Q₂ = 2) with hQ1 | hQ2
        · rw [minNormalizedDet_tensorLattice_rank_one_right L₁ Q₂ hQ1]
          exact mul_le_mul_of_nonneg_left hmin_Q₂ (minNormalizedDet_nonneg L₁)
        · exact (mul_le_mul_of_nonneg_left hmin_Q₂ (minNormalizedDet_nonneg L₁)).trans
            (bost_tensor_two_two L₁ Q₂ hL₁ hQ2).ge
    · exact bost_tensor_two_three_semistable L₁ L₂ hL₁ hL₂
        (le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₁0) (le_of_not_gt hss₁))
        (le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₂0) (le_of_not_gt hss₂))

/-- **Bost `(2, 3)` tensor-product semistability theorem** (the `(2, 3)` case of Bost's conjecture,
[Andre2011] Conjecture 0.1 eq. (2), p. 631; semistable case in
[deShalitParzanchevski2012] Corollary 1.4, `arXiv:1211.3454v1`, p. 7, extended here to arbitrary
discrete rank-`(2, 3)` lattices via saturated-factor descent): for arbitrary discrete rank-2
Euclidean lattice `L₁` and rank-3 Euclidean lattice `L₂`,
`nd_min(L₁ ⊗ L₂) = nd_min(L₁) · nd_min(L₂)`. -/
theorem bost_tensor_two_three (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁0 hL₂0) ?_
  have : DiscreteTopology (restrictToSpan L₁) := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ (restrictToSpan L₁) := isZLattice_restrictToSpan L₁
  have : DiscreteTopology (restrictToSpan L₂) := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ (restrictToSpan L₂) := isZLattice_restrictToSpan L₂
  rw [← minNormalizedDet_tensorLattice_restrictToSpan L₁ L₂,
    ← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂]
  exact bost_tensor_two_three_isZLattice (restrictToSpan L₁) (restrictToSpan L₂)
    ((finrank_restrictToSpan L₁).trans hL₁) ((finrank_restrictToSpan L₂).trans hL₂)

/-- Semistable tensor product of a semistable rank-2 and a semistable rank-3 discrete lattice
([deShalitParzanchevski2012] Corollary 1.4, `arXiv:1211.3454v1`, p. 7, under
`μ(L) = -log (nd L)`): `nd_min(L₁ ⊗ L₂) = nd(L₁ ⊗ L₂) = nd(L₁) · nd(L₂)`. -/
theorem bost_tensor_two_three_of_semistable (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : finrank ℤ L₂ = 3)
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂) :
    minNormalizedDet (tensorLattice L₁ L₂) = normalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hL₂0 : L₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₂; omega
  rw [bost_tensor_two_three L₁ L₂ hL₁ hL₂, hss₁, hss₂, normalizedDet_tensorLattice hL₁0 hL₂0]

end PublicBostTwoThree

end Cslib.ForMathlib.ZLattice
