/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import CslibFrontier.Foundations.Analysis.InnerProductSpace.GramSchmidtOrtho -- shake: keep
import CslibFrontier.Foundations.Analysis.Lattice.BostLowRank
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo
import Mathlib.Analysis.Matrix.PosDef

/-!
# Low-rank sublattices of tensor products (de Shalit–Parzanchevski Theorem 0.1)

This module proves de Shalit and Parzanchevski's low-rank sublattice bound
([deShalitParzanchevski2012], `arXiv:1211.3454v1`, Theorem 0.1 eq. (0.3), p. 1) and its
corank-`≤ 3` duality corollary (§1.5 eq. (1.32), pp. 6–7) for discrete Euclidean lattices
`L₁, L₂` of arbitrary finite ranks, together with the general non-semistable `minNormalizedDet`
extensions:

1. **Hadamard Gram identity (Lemma 1.3):** for any two `3 × 3` matrices `G, H` over a
   commutative ring with at least one symmetric (`G.IsSymm ∨ H.IsSymm`),
   `Cslib.ForMathlib.ZLattice.two_mul_det_hadamard_fin_three` establishes the 18-term relation
   ([deShalitParzanchevski2012] §1.4 eq. (1.21), pp. 4–5).
2. **Rank-`≤ 3` sublattice theorem:**
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three` proves
   `nd_min L₁ * nd_min L₂ ≤ nd S` for every nonzero sublattice `S ≤ tensorLattice L₁ L₂` of
   `ℤ`-rank at most `3`, combining rank `1` (`TensorProduct.lean`), rank `2`
   (`TensorProductRankTwo.lean`), and rank `3` (basis reduction, Proposition 1.1 via `evalRank`,
   and the three decomposable Gram cases of §1.4).
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_finrank_le_three` specializes to
   semistable factors (`nd_min Lᵢ = nd Lᵢ`), matching [deShalitParzanchevski2012] Theorem 0.1
   eq. (0.3) (`μ(S) ≤ μ(L₁ ⊗ L₂)` in multiplicative coordinates `nd L = exp (-μ(L))`).
3. **Corank-`≤ 3` duality theorem:**
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_corank_le_three` and its general
   arbitrary-lattice extension
   `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_corank_le_three` prove
   the symmetric lower bound for every nonzero sublattice `S ≤ tensorLattice L₁ L₂` of corank
   `rk(L₁ ⊗ L₂) - rk S ≤ 3` (including all saturated torsion-free-quotient sublattices of
   corank `≤ 3`, [deShalitParzanchevski2012] §1.5 eq. (1.32), pp. 6–7).

## Main results

* `Cslib.ForMathlib.ZLattice.two_mul_det_hadamard_fin_three`: Lemma 1.3 (18-term `3 × 3`
  Hadamard determinant relation when `G.IsSymm ∨ H.IsSymm`).
* `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three` and
  `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_finrank_le_three`: rank-`≤ 3`
  tensor sublattice lower bounds ([deShalitParzanchevski2012] Theorem 0.1).
* `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_sublattice_le_of_corank_le_three` and
  `Cslib.ForMathlib.ZLattice.normalizedDet_tensorLattice_le_of_corank_le_three`: corank-`≤ 3`
  duality lower bounds ([deShalitParzanchevski2012] §1.5 eq. (1.32)).

## References

* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012], author preprint `arXiv:1211.3454v1`: §0 Theorem 0.1 eq. (0.3)
  (p. 1), §1.2 Proposition 1.1 eq. (1.8) (p. 3), §1.3 (pp. 3–4), §1.4 Lemma 1.3 eqs. (1.16)–(1.29)
  (pp. 4–6), and §1.5 eqs. (1.30)–(1.32) (pp. 6–7).
-/

public section

noncomputable section

open Module InnerProductSpace TensorProduct
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. `3 × 3` Hadamard Gram identities (Lemma 1.3) -/

section HadamardFinThree

private theorem sum_erase_fin_three {R : Type*} [AddCommGroup R] (f : Fin 3 → Fin 3 → R) :
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j =
      f 0 1 + f 0 2 + f 1 0 + f 1 2 + f 2 0 + f 2 1 := by
  have h : ∀ i : Fin 3, ∑ j ∈ Finset.univ.erase i, f i j = (∑ j : Fin 3, f i j) - f i i :=
    fun i => Finset.sum_erase_eq_sub (Finset.mem_univ i)
  simp only [h, Fin.sum_univ_three]
  abel

private lemma succAbove_fin3_vals :
    ((0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2) ∧
      ((1 : Fin 3).succAbove 0 = 0 ∧ (1 : Fin 3).succAbove 1 = 2) ∧
      ((2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1) := by
  decide

private theorem minor2_fin3_vals {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    (A.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
        A 1 1 * A 2 2 - A 1 2 * A 2 1 ∧
      (A.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det =
        A 0 0 * A 2 2 - A 0 2 * A 2 0 ∧
      (A.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det =
        A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, succAbove_fin3_vals, and_self]

/-- Explicit 18-term relation for the Hadamard product `G ⊙ H` of two `3 × 3` matrices over a
commutative ring when at least one of `G` or `H` is symmetric
([deShalitParzanchevski2012] §1.4 Lemma 1.3, eq. (1.21), `arXiv:1211.3454v1`, pp. 4–5, cleared
of the factor `1 / 2`; in general `LHS - RHS` equals the product of the cyclic antisymmetric
differences of `G` and `H`). -/
theorem two_mul_det_hadamard_fin_three {R : Type*} [CommRing R]
    {G H : Matrix (Fin 3) (Fin 3) R} (h : G.IsSymm ∨ H.IsSymm) :
    2 * (G ⊙ H).det =
      2 * (∏ i, G i i) * H.det + 2 * G.det * (∏ i, H i i)
        - ∑ i : Fin 3, G i i * (G.submatrix i.succAbove i.succAbove).det *
            (H i i * (H.submatrix i.succAbove i.succAbove).det)
        + ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
            G i i * (G.submatrix i.succAbove i.succAbove).det *
              (H j j * (H.submatrix j.succAbove j.succAbove).det)
        - (∑ i : Fin 3, G i i * (G.submatrix i.succAbove i.succAbove).det) * H.det
        - G.det * (∑ i : Fin 3, H i i * (H.submatrix i.succAbove i.succAbove).det)
        + G.det * H.det := by
  have symm_zero {A : Matrix (Fin 3) (Fin 3) R} (hA : A.IsSymm) :
      A 0 1 * A 1 2 * A 2 0 - A 0 2 * A 1 0 * A 2 1 = 0 := by
    rw [hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
    ring
  have hcyc :
      (G 0 1 * G 1 2 * G 2 0 - G 0 2 * G 1 0 * G 2 1) *
        (H 0 1 * H 1 2 * H 2 0 - H 0 2 * H 1 0 * H 2 1) = 0 :=
    h.elim (fun hG => by rw [symm_zero hG, zero_mul])
      (fun hH => by rw [symm_zero hH, mul_zero])
  rw [sum_erase_fin_three]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Matrix.det_fin_three,
    Matrix.hadamard_apply, minor2_fin3_vals]
  linear_combination hcyc

private theorem coplanar_gram_minor_identity {R : Type*} [CommRing R]
    {G : Matrix (Fin 3) (Fin 3) R} (hG : G.IsSymm) :
    let m : Fin 3 → R := fun i => (G.submatrix i.succAbove i.succAbove).det
    let L : Fin 3 → R := fun i => G i i * m i
    4 * L 0 * L 1 - (L 0 + L 1 - L 2) ^ 2 =
      4 * m 0 * m 1 * m 2 +
        G.det * (4 * G 0 0 * G 1 1 * G 2 2 + G.det - 2 * (L 0 + L 1 + L 2)) := by
  have hG10 : G 1 0 = G 0 1 := hG.apply 0 1
  have hG20 : G 2 0 = G 0 2 := hG.apply 0 2
  have hG21 : G 2 1 = G 1 2 := hG.apply 1 2
  simp only [Matrix.det_fin_three, minor2_fin3_vals, hG10, hG20, hG21]
  ring

private theorem det_hadamard_of_det_zero_eq {R : Type*} [CommRing R]
    {G H : Matrix (Fin 3) (Fin 3) R} (h : G.IsSymm ∨ H.IsSymm)
    (hG0 : G.det = 0) (hH0 : H.det = 0) :
    let L : Fin 3 → R := fun i => G i i * (G.submatrix i.succAbove i.succAbove).det
    let M : Fin 3 → R := fun i => H i i * (H.submatrix i.succAbove i.succAbove).det
    2 * (G ⊙ H).det =
      (-L 0 + L 1 + L 2) * M 0 + (L 0 - L 1 + L 2) * M 1 + (L 0 + L 1 - L 2) * M 2 := by
  have hGH := two_mul_det_hadamard_fin_three h
  rw [hG0, hH0, sum_erase_fin_three] at hGH
  simp only [Fin.sum_univ_three] at hGH
  linear_combination hGH

private theorem det_hadamard_coplanar_ge_two {G H : Matrix (Fin 3) (Fin 3) ℝ}
    (hG : G.IsSymm) (hH : H.IsSymm) (hG0 : G.det = 0) (hH0 : H.det = 0)
    (hGdiag : ∀ i : Fin 3, 1 ≤ G i i) (hHdiag : ∀ i : Fin 3, 1 ≤ H i i)
    (hmG : ∀ i : Fin 3, 1 ≤ (G.submatrix i.succAbove i.succAbove).det)
    (hmH : ∀ i : Fin 3, 1 ≤ (H.submatrix i.succAbove i.succAbove).det) :
    2 ≤ (G ⊙ H).det := by
  let mG : Fin 3 → ℝ := fun i => (G.submatrix i.succAbove i.succAbove).det
  let mH : Fin 3 → ℝ := fun i => (H.submatrix i.succAbove i.succAbove).det
  let L : Fin 3 → ℝ := fun i => G i i * mG i
  let M : Fin 3 → ℝ := fun i => H i i * mH i
  have hGH := det_hadamard_of_det_zero_eq (Or.inl hG) hG0 hH0
  have hcG := coplanar_gram_minor_identity hG
  have hcH := coplanar_gram_minor_identity hH
  rw [hG0] at hcG
  rw [hH0] at hcH
  have hkey : 4 * L 1 * M 1 * (G ⊙ H).det =
      (M 1 * (L 0 + L 1 - L 2) - L 1 * (M 0 + M 1 - M 2)) ^ 2 +
        4 * M 1 ^ 2 * (mG 0 * mG 1 * mG 2) + 4 * L 1 ^ 2 * (mH 0 * mH 1 * mH 2) := by
    linear_combination (2 * L 1 * M 1) * hGH + (M 1 ^ 2) * hcG + (L 1 ^ 2) * hcH
  have hmG1 : 0 ≤ mG 1 := by linarith [hmG 1]
  have hmH1 : 0 ≤ mH 1 := by linarith [hmH 1]
  have hmG02 : 1 ≤ mG 0 * mG 2 := one_le_mul_of_one_le_of_one_le (hmG 0) (hmG 2)
  have hmH02 : 1 ≤ mH 0 * mH 2 := one_le_mul_of_one_le_of_one_le (hmH 0) (hmH 2)
  have hterm1 : 4 * (H 1 1 ^ 2 * mH 1 ^ 2 * mG 1) ≤ 4 * M 1 ^ 2 * (mG 0 * mG 1 * mG 2) := by
    have hmul := mul_le_mul_of_nonneg_left hmG02 (by positivity : 0 ≤ H 1 1 ^ 2 * mH 1 ^ 2 * mG 1)
    dsimp only [M]
    nlinarith
  have hterm2 : 4 * (G 1 1 ^ 2 * mG 1 ^ 2 * mH 1) ≤ 4 * L 1 ^ 2 * (mH 0 * mH 1 * mH 2) := by
    have hmul := mul_le_mul_of_nonneg_left hmH02 (by positivity : 0 ≤ G 1 1 ^ 2 * mG 1 ^ 2 * mH 1)
    dsimp only [L]
    nlinarith
  have hprod_ge : 8 * L 1 * M 1 ≤
      4 * (H 1 1 ^ 2 * mH 1 ^ 2 * mG 1) + 4 * (G 1 1 ^ 2 * mG 1 ^ 2 * mH 1) := by
    have h1 : 0 ≤ mG 1 * mH 1 * ((H 1 1 ^ 2 * (mH 1 - 1) + G 1 1 ^ 2 * (mG 1 - 1)) +
        (H 1 1 - G 1 1) ^ 2) := by
      have hsubG : 0 ≤ mG 1 - 1 := sub_nonneg.mpr (hmG 1)
      have hsubH : 0 ≤ mH 1 - 1 := sub_nonneg.mpr (hmH 1)
      positivity
    dsimp only [L, M]
    linarith
  have hpos : 0 < 4 * L 1 * M 1 := by
    have hL1 : 1 ≤ L 1 := one_le_mul_of_one_le_of_one_le (hGdiag 1) (hmG 1)
    have hM1 : 1 ≤ M 1 := one_le_mul_of_one_le_of_one_le (hHdiag 1) (hmH 1)
    positivity
  have htot : 4 * L 1 * M 1 * 2 ≤ 4 * L 1 * M 1 * (G ⊙ H).det := by
    nlinarith [sq_nonneg (M 1 * (L 0 + L 1 - L 2) - L 1 * (M 0 + M 1 - M 2))]
  exact le_of_mul_le_mul_left htot hpos

end HadamardFinThree

/-! ### 2. Rank-3 basis reduction -/

section RankThreeReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem linearIndependent_pair_of_not_smul {u₀ u₁ : E}
    (hu₀ : u₀ ≠ 0) (hno : ∀ r : ℝ, u₁ ≠ r • u₀) : LinearIndependent ℝ ![u₀, u₁] := by
  refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
  by_cases hb : b = 0
  · simp only [hb, zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu₀, hb⟩
  · exfalso
    apply hno (-a / b)
    have h1 : b • u₁ = (-a) • u₀ := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
    calc u₁ = b⁻¹ • (b • u₁) := (inv_smul_smul₀ hb _).symm
      _ = b⁻¹ • ((-a) • u₀) := by rw [h1]
      _ = (-a / b) • u₀ := by rw [smul_smul]; ring_nf

private theorem exists_second_minimum_not_mem_line {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) {α : E} (hαS : α ∈ S) (hα0 : α ≠ 0) (hαmin : ‖α‖ = minimum S) :
    ∃ β ∈ S, β ∉ (ℝ ∙ α) ∧ ‖α‖ ≤ ‖β‖ ∧ LinearIndependent ℝ ![α, β] ∧
      2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 ∧ ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖ := by
  have hne : ∃ w₀ ∈ S, w₀ ∉ (ℝ ∙ α) := by
    by_contra! hall
    have hrk : finrank ℝ (Submodule.span ℝ (S : Set E)) ≤ finrank ℝ (ℝ ∙ α) :=
      Submodule.finrank_mono (Submodule.span_le.mpr hall)
    have h1 : finrank ℝ (ℝ ∙ α) ≤ 1 := (finrank_span_singleton hα0).le
    rw [← finrank_eq_finrank_span S, hS] at hrk
    omega
  obtain ⟨w₀, hw₀S, hw₀_not⟩ := hne
  let T : Set E := {v : E | v ∈ S ∧ v ∉ (ℝ ∙ α) ∧ ‖v‖ ≤ ‖w₀‖}
  have hT_fin : T.Finite :=
    (finite_mem_and_norm_le S ‖w₀‖).subset fun _ hv => ⟨hv.1, hv.2.2⟩
  obtain ⟨β, ⟨hβS, hβ_not, _⟩, hβ_min⟩ := Set.exists_min_image T norm hT_fin
    ⟨w₀, hw₀S, hw₀_not, le_rfl⟩
  have hβ_le : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖ := fun v hvS hv_not =>
    if hv_le : ‖v‖ ≤ ‖w₀‖ then hβ_min v ⟨hvS, hv_not, hv_le⟩
    else (hβ_min w₀ ⟨hw₀S, hw₀_not, le_rfl⟩).trans (le_of_not_ge hv_le)
  have hβ0 : β ≠ 0 := fun h => hβ_not (h ▸ Submodule.zero_mem _)
  have hli : LinearIndependent ℝ ![α, β] := linearIndependent_pair_of_not_smul hα0 fun r hr =>
    hβ_not (Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩)
  have hinner_bd : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 := by
    have hstep (m : ℤ) : ‖β‖ ^ 2 ≤ ‖β - m • α‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (hβ_le _ (S.sub_mem hβS (S.smul_mem m hαS)) fun h => hβ_not <| by
        rw [show β = (β - m • α) + (m : ℝ) • α by rw [Int.cast_smul_eq_zsmul]; abel]
        exact (ℝ ∙ α).add_mem h
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)))
    have hpos1 := hstep 1
    have hneg1 := hstep (-1)
    simp only [one_zsmul, neg_one_zsmul, sub_neg_eq_add, norm_sub_sq_real, norm_add_sq_real]
      at hpos1 hneg1
    have habs : |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2 / 2 := by
      rw [real_inner_comm]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ⟨β, hβS, hβ_not, hαmin ▸ minimum_le_norm hβS hβ0, hli, hinner_bd, hβ_le⟩

private theorem sq_sub_round_le (r : ℝ) : (r - round r) ^ 2 ≤ (1 / 4 : ℝ) := by
  have h := (sq_le_sq₀ (abs_nonneg (r - round r)) (by norm_num)).mpr (abs_sub_round r)
  rw [sq_abs] at h
  linarith

omit [FiniteDimensional ℝ E] in
private theorem inf_span_pair_eq_of_reduced {S : Submodule ℤ E}
    {α β : E} (hαS : α ∈ S) (hβS : β ∈ S) (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (hαmin : ‖α‖ = minimum S) (hαβ : ‖α‖ ≤ ‖β‖) (hli : LinearIndependent ℝ ![α, β])
    (hinner : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2) (hβmin : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖) :
    S ⊓ (ℝ ∙ α ⊔ ℝ ∙ β).restrictScalars ℤ = Submodule.span ℤ {α, β} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.insert_subset
    ⟨hαS, Submodule.mem_sup_left (Submodule.mem_span_singleton_self α)⟩
    (Set.singleton_subset_iff.mpr
      ⟨hβS, Submodule.mem_sup_right (Submodule.mem_span_singleton_self β)⟩)))
  intro x ⟨hxS, hxR⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hxR
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  let m₁ : ℤ := round r₁
  let m₂ : ℤ := round r₂
  let s₁ : ℝ := r₁ - m₁
  let s₂ : ℝ := r₂ - m₂
  let y : E := (r₁ • α + r₂ • β) - (m₁ • α + m₂ • β)
  have hyS : y ∈ S := S.sub_mem hxS (S.add_mem (S.smul_mem m₁ hαS) (S.smul_mem m₂ hβS))
  have hy_eq : y = s₁ • α + s₂ • β := by
    simp only [y, s₁, s₂, ← Int.cast_smul_eq_zsmul ℝ]
    module
  by_cases hs₂ : s₂ = 0
  · have hy_mem : y ∈ S ⊓ (ℝ ∙ α).restrictScalars ℤ :=
      ⟨hyS, by
        rw [hy_eq, hs₂, zero_smul, add_zero]
        exact Submodule.smul_mem _ s₁ (Submodule.mem_span_singleton_self α)⟩
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp
      ((inf_span_singleton_eq_of_minimum S hαS hα0 hαmin).le hy_mem)
    rw [show r₁ • α + r₂ • β = (m₁ + k) • α + m₂ • β by
      rw [add_zsmul, hk]; dsimp only [y]; abel]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · exfalso
    have hy_not : y ∉ (ℝ ∙ α) := fun h => by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
      have hzero : (s₁ - c) • α + s₂ • β = 0 := by rw [sub_smul, hc, hy_eq]; abel
      exact hs₂ (LinearIndependent.pair_iff.mp hli (s₁ - c) s₂ hzero).2
    have hy_ge : ‖β‖ ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hβmin y hyS hy_not)
    have hs₁_sq : s₁ ^ 2 ≤ (1 / 4 : ℝ) := sq_sub_round_le r₁
    have hs₂_sq : s₂ ^ 2 ≤ (1 / 4 : ℝ) := sq_sub_round_le r₂
    have hαβ_sq : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hαβ
    have hcross : 2 * s₁ * s₂ * ⟪α, β⟫_ℝ ≤ ‖α‖ ^ 2 / 4 := by
      have h1 : |2 * s₁ * s₂ * ⟪α, β⟫_ℝ| = |s₁| * |s₂| * (2 * |⟪α, β⟫_ℝ|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have h2 := mul_le_mul (mul_le_mul (abs_sub_round r₁) (abs_sub_round r₂) (abs_nonneg _)
        (by norm_num)) hinner (by positivity) (by norm_num)
      linarith [(le_abs_self (2 * s₁ * s₂ * ⟪α, β⟫_ℝ)).trans (h1 ▸ h2)]
    have hny : ‖y‖ ^ 2 = s₁ ^ 2 * ‖α‖ ^ 2 + 2 * s₁ * s₂ * ⟪α, β⟫_ℝ + s₂ ^ 2 * ‖β‖ ^ 2 := by
      rw [hy_eq, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        mul_pow, sq_abs]
      ring
    have hβ_pos : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ0)
    nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖]

private def shiftLastEquiv (m₁ m₂ : ℤ) : (Fin 3 → ℤ) ≃ₗ[ℤ] (Fin 3 → ℤ) where
  toFun x := ![x 0 - m₁ * x 2, x 1 - m₂ * x 2, x 2]
  invFun y := ![y 0 + m₁ * y 2, y 1 + m₂ * y 2, y 2]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp

omit [FiniteDimensional ℝ E] in
private theorem gramSchmidt_castAdd_one {f : Fin 2 → E} {g : Fin 3 → E}
    (h : ∀ j : Fin 2, f j = g (j.castAdd 1)) (j : Fin 2) :
    gramSchmidt ℝ f j = gramSchmidt ℝ g (j.castAdd 1) := by
  have hlow : IsLowerSet (Set.range (Fin.castAdd 1 : Fin 2 → Fin 3)) := by
    rintro _ m hm ⟨l, rfl⟩
    exact ⟨⟨m, lt_of_le_of_lt (show (m : ℕ) ≤ l from hm) l.isLt⟩, rfl⟩
  exact (congrArg (fun u => gramSchmidt ℝ u j) (funext h)).trans
    (gramSchmidt_comp (𝕜 := ℝ) (e := Fin.castAdd 1) g (fun _ _ hle => hle) hlow j)

omit [FiniteDimensional ℝ E] in
private theorem gramSchmidt_last_sq_ge_half {b : Fin 3 → E}
    (hb01 : ‖b 0‖ ≤ ‖b 1‖) (hb12 : ‖b 1‖ ≤ ‖b 2‖)
    (hb0_ne : b 0 ≠ 0) (hgs1_ne : gramSchmidt ℝ b 1 ≠ 0)
    (hbd0 : 2 * |⟪b 0, b 2⟫_ℝ| ≤ ‖b 0‖ ^ 2)
    (hbd1 : 2 * |⟪gramSchmidt ℝ b 1, b 2⟫_ℝ| ≤ ‖gramSchmidt ℝ b 1‖ ^ 2) :
    ‖b 2‖ ^ 2 / 2 ≤ ‖gramSchmidt ℝ b 2‖ ^ 2 := by
  have hgs0 : gramSchmidt ℝ b 0 = b 0 := gramSchmidt_bot ℝ b
  have hterm (j : Fin 3) (hjne : gramSchmidt ℝ b j ≠ 0)
      (hbd : 2 * |⟪gramSchmidt ℝ b j, b 2⟫_ℝ| ≤ ‖gramSchmidt ℝ b j‖ ^ 2)
      (hlen : ‖gramSchmidt ℝ b j‖ ≤ ‖b 2‖) :
      gramSchmidtCoeff ℝ b 2 j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖b 2‖ ^ 2 / 4 := by
    have hpos : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hjne)
    have hμ : gramSchmidtCoeff ℝ b 2 j ^ 2 ≤ 1 / 4 := by
      have habs : |gramSchmidtCoeff ℝ b 2 j| ≤ 1 / 2 := by
        rw [gramSchmidtCoeff, RCLike.ofReal_real_eq_id, id_eq, abs_div,
          abs_of_pos hpos, div_le_iff₀ hpos]
        linarith
      nlinarith [sq_abs (gramSchmidtCoeff ℝ b 2 j), abs_nonneg (gramSchmidtCoeff ℝ b 2 j)]
    have hlen2 : ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖b 2‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlen
    exact (mul_le_mul hμ hlen2 (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht0 := hterm 0 (hgs0 ▸ hb0_ne) (hgs0 ▸ hbd0) (hgs0 ▸ hb01.trans hb12)
  have ht1 := hterm 1 hgs1_ne hbd1 ((norm_gramSchmidt_le ℝ b 1).trans hb12)
  have hpyth := Cslib.ForMathlib.InnerProductSpace.norm_sq_eq_gramSchmidt_add_sum b 2
  rw [show Finset.Iio (2 : Fin 3) = {0, 1} from rfl, Finset.sum_pair (by decide)] at hpyth
  linarith

private theorem exists_basis_extend_pair {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) {α β : E} (hαS : α ∈ S) (hβS : β ∈ S) (hα0 : α ≠ 0)
    (hβ_not : β ∉ (ℝ ∙ α)) (hαmin : ‖α‖ = minimum S) (hαβ : ‖α‖ ≤ ‖β‖)
    (hli_αβ : LinearIndependent ℝ ![α, β]) (hinner_αβ : 2 * |⟪α, β⟫_ℝ| ≤ ‖α‖ ^ 2)
    (hβmin : ∀ v ∈ S, v ∉ (ℝ ∙ α) → ‖β‖ ≤ ‖v‖) :
    ∃ b₀ : Basis (Fin 3) ℤ S, (b₀ 0 : E) = α ∧ (b₀ 1 : E) = β := by
  have hβ0 : β ≠ 0 := fun h => hβ_not (h ▸ Submodule.zero_mem _)
  have hsp_αβ : Submodule.span ℤ (Set.range ![α, β]) =
      S ⊓ (ℝ ∙ α ⊔ ℝ ∙ β).restrictScalars ℤ := by
    rw [inf_span_pair_eq_of_reduced hαS hβS hα0 hβ0 hαmin hαβ hli_αβ hinner_αβ hβmin]
    congr 1; ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
      Set.mem_singleton_iff, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  obtain ⟨k₂, c, hk₂, hli_ext, hsp_ext, _, _⟩ :=
    exists_basis_extend_of_isSaturated (isSaturated_inf S _) ![α, β] hli_αβ hsp_αβ
  rw [hS] at hk₂
  obtain rfl : k₂ = 1 := by omega
  let b₀ : Basis (Fin 3) ℤ S :=
    (Basis.span (hli_ext.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hsp_ext)
  have hb₀_val (i : Fin 3) : (b₀ i : E) = Fin.append ![α, β] c i := by
    change ((Basis.span (hli_ext.restrict_scalars' ℤ) i : _) : E) = _; rw [Basis.span_apply]
  refine ⟨b₀, ?_, ?_⟩
  · rw [hb₀_val, show (0 : Fin 3) = Fin.castAdd 1 0 from rfl, Fin.append_left]; rfl
  · rw [hb₀_val, show (1 : Fin 3) = Fin.castAdd 1 1 from rfl, Fin.append_left]; rfl

private theorem exists_reduced_basis_of_finrank_eq_three {S : Submodule ℤ E} [DiscreteTopology S]
    (hS : finrank ℤ S = 3) :
    ∃ b : Basis (Fin 3) ℤ S,
      ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ ∧ ‖(b 1 : E)‖ ≤ ‖(b 2 : E)‖ ∧
      ‖(b 2 : E)‖ ^ 2 / 2 ≤ ‖gramSchmidt ℝ (fun i => (b i : E)) 2‖ ^ 2 := by
  have hS0 : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS; omega
  obtain ⟨α, hαS, hα0, hαmin⟩ := exists_norm_eq_minimum hS0
  obtain ⟨β, hβS, hβ_not, hαβ, hli_αβ, hinner_αβ, hβmin⟩ :=
    exists_second_minimum_not_mem_line hS hαS hα0 hαmin
  obtain ⟨b₀, hb₀0, hb₀1⟩ :=
    exists_basis_extend_pair hS hαS hβS hα0 hβ_not hαmin hαβ hli_αβ hinner_αβ hβmin
  let f : Fin 2 → E := ![α, β]
  let gs1 : E := gramSchmidt ℝ f 1
  have hgs1_orth : ⟪α, gs1⟫_ℝ = 0 :=
    (real_inner_comm gs1 α).symm ▸ gramSchmidt_inv_triangular ℝ f (by decide : (0 : Fin 2) < 1)
  have hgs1_ne : gs1 ≠ 0 := fun h0 => hβ_not <| by
    have hsum := gramSchmidt_add_sum_coeff (𝕜 := ℝ) f 1
    rw [show Finset.Iio (1 : Fin 2) = {0} from rfl, Finset.sum_singleton,
      show gramSchmidt ℝ f 0 = α from gramSchmidt_bot ℝ f,
      show f 1 = β from rfl, show gramSchmidt ℝ f 1 = gs1 from rfl, h0, zero_add] at hsum
    exact hsum ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self α)
  let m₂ : ℤ := round (⟪(b₀ 2 : E), gs1⟫_ℝ / ‖gs1‖ ^ 2)
  let γ₁ : E := (b₀ 2 : E) - m₂ • β
  let m₁ : ℤ := round (⟪γ₁, α⟫_ℝ / ‖α‖ ^ 2)
  let b : Basis (Fin 3) ℤ S :=
    b₀.map ((b₀.equivFun.trans (shiftLastEquiv m₁ m₂)).trans b₀.equivFun.symm)
  have hb0 : (b 0 : E) = α := by
    change ((b₀.equivFun.symm (shiftLastEquiv m₁ m₂ (b₀.equivFun (b₀ 0))) : S) : E) = α
    simpa [Fin.sum_univ_three, shiftLastEquiv] using hb₀0
  have hb1 : (b 1 : E) = β := by
    change ((b₀.equivFun.symm (shiftLastEquiv m₁ m₂ (b₀.equivFun (b₀ 1))) : S) : E) = β
    simpa [Fin.sum_univ_three, shiftLastEquiv] using hb₀1
  have hb2 : (b 2 : E) = γ₁ - m₁ • α := by
    have h : b 2 = b₀ 2 - m₂ • b₀ 1 - m₁ • b₀ 0 := by
      change b₀.equivFun.symm (shiftLastEquiv m₁ m₂ (b₀.equivFun (b₀ 2))) = _
      simp only [Fin.isValue, Basis.equivFun_apply, Basis.repr_self, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, ne_eq, Fin.reduceEq, not_false_eq_true,
        Finsupp.single_eq_of_ne, Finsupp.single_eq_same, mul_one, zero_sub,
        Basis.equivFun_symm_apply, Fin.sum_univ_three, Matrix.cons_val_zero, neg_smul,
        Matrix.cons_val_one, Matrix.cons_val, shiftLastEquiv]
      abel
    simp only [h, Submodule.coe_sub, Submodule.coe_smul, hb₀0, hb₀1, γ₁]
  have hγ_not_α : (b 2 : E) ∉ (ℝ ∙ α) := fun h => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    have h0 := Fintype.linearIndependent_iff.mp (linearIndependent_coe_of_discrete b)
      ![t, 0, -1] (by simp [Fin.sum_univ_three, hb0, ← ht]) 2
    norm_num at h0
  have hbd_α : 2 * |⟪α, (b 2 : E)⟫_ℝ| ≤ ‖α‖ ^ 2 := by
    rw [real_inner_comm, hb2]
    exact round_inner_div_norm_sq_le (u := γ₁) hα0
  have hbd_gs1 : 2 * |⟪gs1, (b 2 : E)⟫_ℝ| ≤ ‖gs1‖ ^ 2 := by
    have hβ_gs1 : ⟪β, gs1⟫_ℝ = ‖gs1‖ ^ 2 := (real_inner_comm gs1 β).trans
      (inner_gramSchmidt_self_right ℝ f 1)
    rw [show ⟪gs1, (b 2 : E)⟫_ℝ = ⟪(b₀ 2 : E) - m₂ • gs1, gs1⟫_ℝ by
      rw [real_inner_comm]
      simp only [hb2, γ₁, inner_sub_left, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
        hgs1_orth, mul_zero, sub_zero, hβ_gs1, real_inner_self_eq_norm_sq]]
    exact round_inner_div_norm_sq_le (u := (b₀ 2 : E)) hgs1_ne
  have hb01 : ‖(b 0 : E)‖ ≤ ‖(b 1 : E)‖ := (hb0.symm ▸ hb1.symm ▸ hαβ)
  have hb12 : ‖(b 1 : E)‖ ≤ ‖(b 2 : E)‖ := hb1.symm ▸ hβmin _ (b 2).property hγ_not_α
  have hgs1_eq : gramSchmidt ℝ (fun i => (b i : E)) 1 = gs1 :=
    (gramSchmidt_castAdd_one (fun j => by fin_cases j <;> simp [f, hb0, hb1]) 1).symm
  refine ⟨b, hb01, hb12, gramSchmidt_last_sq_ge_half hb01 hb12 (hb0.symm ▸ hα0)
    (hgs1_eq ▸ hgs1_ne) (hb0.symm ▸ hbd_α) (hgs1_eq ▸ hbd_gs1)⟩

end RankThreeReduction

/-! ### 3. Rank-3 decomposable and general rank-`≤ 3` bounds -/

section RankThreeTensor

section Helpers
variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

omit [FiniteDimensional ℝ E] in
private theorem gram_isSymm {k : ℕ} (v : Fin k → E) : (Matrix.gram ℝ v).IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [Matrix.gram_apply, real_inner_comm]

private theorem gram_hadamard_tmul {k : ℕ} (v : Fin k → E₁) (w : Fin k → E₂) :
    Matrix.gram ℝ (fun i => v i ⊗ₜ[ℝ] w i) = Matrix.gram ℝ v ⊙ Matrix.gram ℝ w := by
  ext i j
  simp only [Matrix.gram_apply, Matrix.hadamard_apply, TensorProduct.inner_tmul]

private theorem gram_det_span_ge_one {L : Submodule ℤ E} [DiscreteTopology L]
    (hmin : minNormalizedDet L = 1) {k : ℕ} (hk : 0 < k) {v : Fin k → E}
    (hvL : ∀ i, v i ∈ L) (hv_li : LinearIndependent ℝ v) :
    1 ≤ (Matrix.gram ℝ v).det := by
  let U := Submodule.span ℤ (Set.range v)
  have hUL : U ≤ L := Submodule.span_le.mpr (Set.range_subset_iff.mpr hvL)
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hUL
  let bU : Basis (Fin k) ℤ U := Basis.span (hv_li.restrict_scalars' ℤ)
  have hbU (i : Fin k) : (bU i : E) = v i := congrArg Subtype.val (Basis.span_apply _ i)
  have hUrk : finrank ℤ U = k := by rw [finrank_eq_card_basis bU, Fintype.card_fin]
  have hU0 : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hUrk; omega
  have hnd : 1 ≤ normalizedDet U := hmin ▸ minNormalizedDet_le_normalizedDet hUL hU0
  have hdet : 1 ≤ latticeDet U := by
    have hpow := pow_finrank_le_latticeDet hU0 zero_le_one hnd
    rwa [one_pow] at hpow
  have hsq : 1 ≤ latticeDet U ^ 2 := by nlinarith
  have hgram : (Matrix.gram ℝ v).det = latticeDet U ^ 2 := by
    rw [latticeDet_eq_sqrt_det_gram bU,
      Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _))]
    congr 1; ext i j; simp only [Matrix.gram_apply, hbU]
  linarith

private theorem det_gram_succAbove_ge_one {L : Submodule ℤ E} [DiscreteTopology L]
    (hmin : minNormalizedDet L = 1) {u : Fin 3 → E} (huL : ∀ j, u j ∈ L)
    {i : Fin 3} (hli : LinearIndependent ℝ (u ∘ i.succAbove)) :
    1 ≤ ((Matrix.gram ℝ u).submatrix i.succAbove i.succAbove).det := by
  have heq : (Matrix.gram ℝ u).submatrix i.succAbove i.succAbove =
      Matrix.gram ℝ (u ∘ i.succAbove) := by ext a b; simp [Matrix.gram_apply]
  rw [heq]
  exact gram_det_span_ge_one hmin (by decide : 0 < 2) (fun j => huL _) hli

omit [FiniteDimensional ℝ E] in
private theorem norm_ge_one_of_minNormalizedDet_eq_one {L : Submodule ℤ E}
    (hmin : minNormalizedDet L = 1) {v : E} (hv : v ∈ L) (hv0 : v ≠ 0) : 1 ≤ ‖v‖ := by
  have hL0 : L ≠ ⊥ := fun h => hv0 ((Submodule.mem_bot ℤ).mp (h ▸ hv))
  exact hmin ▸ (minNormalizedDet_le_minimum hL0).trans (minimum_le_norm hv hv0)

omit [FiniteDimensional ℝ E] in
private theorem gram_det_zero_of_not_li {n : ℕ} {v : Fin n → E}
    (hdep : ¬ LinearIndependent ℝ v) : (Matrix.gram ℝ v).det = 0 := by
  by_contra hne
  exact hdep (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)

omit [FiniteDimensional ℝ E] in
private theorem gram_diag_ge_one {L : Submodule ℤ E} (hmin : minNormalizedDet L = 1)
    {n : ℕ} {v : Fin n → E} (i : Fin n) (hv : v i ∈ L) (hv0 : v i ≠ 0) :
    1 ≤ Matrix.gram ℝ v i i := by
  have h := norm_ge_one_of_minNormalizedDet_eq_one hmin hv hv0
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq]
  nlinarith

end Helpers

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₂] in
private theorem latticeDet_tmul_ge_of_linearIndependent
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (b : Basis (Fin 3) ℤ S)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hw0 : ∀ i, w i ≠ 0)
    (hv_li : LinearIndependent ℝ v) (hb : ∀ i, (b i : E₁ ⊗[ℝ] E₂) = v i ⊗ₜ[ℝ] w i) :
    1 ≤ latticeDet S := by
  rw [latticeDet_eq_prod_norm_gramSchmidt b]
  have hgs_le (k : Fin 3) :
      ‖gramSchmidt ℝ v k‖ * ‖w k‖ ≤ ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := by
    let g := gramSchmidt ℝ v k
    let π : E₁ →L[ℝ] E₁ := (ℝ ∙ g).starProjection
    let P : (E₁ ⊗[ℝ] E₂) →L[ℝ] (E₁ ⊗[ℝ] E₂) := π.rTensor E₂
    have hπ_zero : ∀ y : E₁, ⟪g, y⟫_ℝ = 0 → π y = 0 := fun y hy =>
      Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := ℝ ∙ g) (zero_mem _) fun z hz => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [sub_zero, real_inner_smul_right, real_inner_comm, hy, mul_zero]
    have hP_ker : ∀ u ∈ Submodule.span ℝ ((fun i => (b i : E₁ ⊗[ℝ] E₂)) '' Set.Iio k), P u = 0 :=
      fun u hu => Submodule.span_induction (fun _ ⟨j, hj, hx⟩ => by
        rw [← hx]; dsimp only; rw [hb j]
        change π.rTensor E₂ (v j ⊗ₜ[ℝ] w j) = 0
        rw [ContinuousLinearMap.rTensor_tmul,
          hπ_zero (v j) (gramSchmidt_inv_triangular ℝ v hj), TensorProduct.zero_tmul])
        (map_zero P) (fun _ _ _ _ ha hb' => by rw [map_add, ha, hb', add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hu
    have hπ_span : ∀ x ∈ Submodule.span ℝ (v '' Set.Iio k), π x = 0 :=
      fun x hx => Submodule.span_induction
        (fun _ ⟨j, hj, hx'⟩ => hx' ▸ hπ_zero (v j) (gramSchmidt_inv_triangular ℝ v hj))
        (map_zero π) (fun _ _ _ _ ha hb' => by rw [map_add, ha, hb', add_zero])
        (fun r _ _ ha => by rw [map_smul, ha, smul_zero]) hx
    have hπ_vk : π (v k) = g := by
      have hsub := neg_mem (gramSchmidt_sub_mem_span_Iio ℝ v k)
      rw [neg_sub] at hsub
      have hπ_sub := hπ_span _ hsub
      have hπg : π g = g := (Submodule.starProjection_eq_self_iff (K := ℝ ∙ g)).mpr
        (Submodule.mem_span_singleton_self g)
      rwa [map_sub, hπg, sub_eq_zero] at hπ_sub
    have hP_gs : P (gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k) = g ⊗ₜ[ℝ] w k := by
      have h0 := hP_ker _ (gramSchmidt_sub_mem_span_Iio ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k)
      rw [map_sub, sub_eq_zero] at h0
      rw [h0, hb k]; change π.rTensor E₂ (v k ⊗ₜ[ℝ] w k) = g ⊗ₜ[ℝ] w k
      rw [ContinuousLinearMap.rTensor_tmul, hπ_vk]
    calc ‖g‖ * ‖w k‖ = ‖g ⊗ₜ[ℝ] w k‖ := (TensorProduct.norm_tmul g (w k)).symm
      _ = ‖P (gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k)‖ := by rw [hP_gs]
      _ ≤ ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := (P.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((π.norm_rTensor_le (G := E₂)).trans (Submodule.starProjection_norm_le _)))
  have hprod_le : (∏ k : Fin 3, ‖gramSchmidt ℝ v k‖) * (∏ k : Fin 3, ‖w k‖) ≤
      ∏ k : Fin 3, ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) k‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun k _ => hgs_le k
  have hgs_prod_sq : (∏ k : Fin 3, ‖gramSchmidt ℝ v k‖) ^ 2 = (Matrix.gram ℝ v).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq (𝕜 := ℝ) v]
    simp only [RCLike.ofReal_real_eq_id, id_eq, Finset.prod_pow]
  have hgs_ge : 1 ≤ ∏ k : Fin 3, ‖gramSchmidt ℝ v k‖ := by
    have hdet := gram_det_span_ge_one hmin₁ (by decide : 0 < 3) hvL hv_li
    nlinarith [Finset.prod_nonneg (s := (Finset.univ : Finset (Fin 3)))
      (fun k _ => norm_nonneg (gramSchmidt ℝ v k))]
  have hw_ge : 1 ≤ ∏ k : Fin 3, ‖w k‖ :=
    Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun _ _ ha hb' => one_le_mul_of_one_le_of_one_le ha hb') le_rfl
      fun k _ => norm_ge_one_of_minNormalizedDet_eq_one hmin₂ (hwL k) (hw0 k)
  exact (one_le_mul_of_one_le_of_one_le hgs_ge hw_ge).trans hprod_le

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem proportional_pair_forces_rank_two {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hli : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i))
    (hdep_w : ¬ LinearIndependent ℝ w) {r : ℝ} (hr0 : r ≠ 0) (hv1 : v 1 = r • v 0) :
    LinearIndependent ℝ (w ∘ (2 : Fin 3).succAbove) ∧
      LinearIndependent ℝ (v ∘ (0 : Fin 3).succAbove) := by
  have hw_pair : w ∘ (2 : Fin 3).succAbove = ![w 0, w 1] := by ext i; fin_cases i <;> rfl
  have hv_pair : v ∘ (0 : Fin 3).succAbove = ![v 1, v 2] := by ext i; fin_cases i <;> rfl
  have hli_w01 : LinearIndependent ℝ (w ∘ (2 : Fin 3).succAbove) := by
    rw [hw_pair]
    refine linearIndependent_pair_of_not_smul (hw0 0) fun c hc => ?_
    have htmul : (r * c) • (v 0 ⊗ₜ[ℝ] w 0) + (-1 : ℝ) • (v 1 ⊗ₜ[ℝ] w 1) = 0 := by
      rw [hv1, hc]
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      module
    have h0 := Fintype.linearIndependent_iff.mp hli ![r * c, -1, 0]
      (by simpa [Fin.sum_univ_three] using htmul) 1
    norm_num at h0
  refine ⟨hli_w01, ?_⟩
  rw [hv_pair]
  refine linearIndependent_pair_of_not_smul (hv0 1) fun t ht => ?_
  have hv2 : v 2 = (t * r) • v 0 := by rw [ht, hv1, smul_smul]
  have htr0 : t * r ≠ 0 := fun hz => hv0 2 (by rw [hv2, hz, zero_smul])
  let s : Fin 3 → ℝ := ![1, r, t * r]
  have hs0 (i : Fin 3) : s i ≠ 0 := by fin_cases i <;> simp [s, hr0, htr0]
  have hvs (i : Fin 3) : v i = s i • v 0 := by
    fin_cases i <;> simp [s, hv1, hv2]
  obtain ⟨c, hc0, hcw⟩ : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ ∑ i, c i • w i = 0 := by
    by_contra! hall
    exact hdep_w (Fintype.linearIndependent_iff.mpr fun c hc =>
      by_contra fun hc0 => hall c (fun h => hc0 (congrFun h)) hc)
  let d : Fin 3 → ℝ := fun i => c i * (s i)⁻¹
  have hd_sum : ∑ i : Fin 3, d i • (v i ⊗ₜ[ℝ] w i) = 0 := by
    have hterm (i : Fin 3) : d i • (v i ⊗ₜ[ℝ] w i) = v 0 ⊗ₜ[ℝ] (c i • w i) := by
      rw [hvs i, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
        show d i * s i = c i from by dsimp [d]; field_simp [hs0 i]]
    simp_rw [hterm, ← TensorProduct.tmul_sum, hcw, TensorProduct.tmul_zero]
  have hd0 : ∀ i, d i = 0 := Fintype.linearIndependent_iff.mp hli d hd_sum
  apply hc0; ext i
  exact (mul_eq_zero.mp (hd0 i)).resolve_right (inv_ne_zero (hs0 i))

private theorem det_hadamard_proportional_pair_ge_one
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hli : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i))
    (hdep_v : ¬ LinearIndependent ℝ v) (hdep_w : ¬ LinearIndependent ℝ w)
    (hdep01 : ¬ LinearIndependent ℝ (v ∘ (2 : Fin 3).succAbove)) :
    1 ≤ (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
  obtain ⟨r, hr0, hv1⟩ : ∃ r : ℝ, r ≠ 0 ∧ v 1 = r • v 0 := by
    by_contra! hno
    refine hdep01 ((show v ∘ (2 : Fin 3).succAbove = ![v 0, v 1] by
      ext i; fin_cases i <;> rfl) ▸ linearIndependent_pair_of_not_smul (hv0 0) fun r hr =>
        hno r (fun hr0 => hv0 1 (by rw [hr, hr0, zero_smul])) hr)
  obtain ⟨hli_w01, hli_v12⟩ := proportional_pair_forces_rank_two hv0 hw0 hli hdep_w hr0 hv1
  let G := Matrix.gram ℝ v
  let H := Matrix.gram ℝ w
  have hG0 : G.det = 0 := gram_det_zero_of_not_li hdep_v
  have hH0 : H.det = 0 := gram_det_zero_of_not_li hdep_w
  have hGH := det_hadamard_of_det_zero_eq (Or.inl (gram_isSymm v)) hG0 hH0
  have hG11 : G 1 1 = r ^ 2 * G 0 0 := by
    simp only [G, Matrix.gram_apply, hv1, real_inner_smul_left, real_inner_smul_right]
    ring
  have hG01 : G 0 1 = r * G 0 0 := by simp only [G, Matrix.gram_apply, hv1, real_inner_smul_right]
  have hG12 : G 1 2 = r * G 0 2 := by simp only [G, Matrix.gram_apply, hv1, real_inner_smul_left]
  have hmG2 : (G.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det = 0 := by
    rw [(minor2_fin3_vals G).2.2, show G 1 0 = G 0 1 from (gram_isSymm v).apply 0 1,
      hG11, hG01]
    ring
  have hL01 : G 0 0 * (G.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det =
      G 1 1 * (G.submatrix (1 : Fin 3).succAbove (1 : Fin 3).succAbove).det := by
    rw [(minor2_fin3_vals G).1, (minor2_fin3_vals G).2.1, hG11, hG12,
      show G 2 1 = G 1 2 from (gram_isSymm v).apply 1 2, hG12,
      show G 2 0 = G 0 2 from (gram_isSymm v).apply 0 2]
    ring
  have hprod_eq : (G ⊙ H).det =
      (G 0 0 * (G.submatrix (0 : Fin 3).succAbove (0 : Fin 3).succAbove).det) *
        (H 2 2 * (H.submatrix (2 : Fin 3).succAbove (2 : Fin 3).succAbove).det) := by
    dsimp only at hGH
    rw [hmG2, mul_zero, ← hL01] at hGH
    linarith
  rw [hprod_eq]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (gram_diag_ge_one hmin₁ 0 (hvL 0) (hv0 0))
      (det_gram_succAbove_ge_one hmin₁ hvL hli_v12))
    (one_le_mul_of_one_le_of_one_le (gram_diag_ge_one hmin₂ 2 (hwL 2) (hw0 2))
      (det_gram_succAbove_ge_one hmin₂ hwL hli_w01))

private theorem det_hadamard_ge_one_of_pair_dep
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (M₁ : Submodule ℤ F₁) (M₂ : Submodule ℤ F₂) [DiscreteTopology M₁] [DiscreteTopology M₂]
    (hm1 : minNormalizedDet M₁ = 1) (hm2 : minNormalizedDet M₂ = 1)
    {u₁ : Fin 3 → F₁} {u₂ : Fin 3 → F₂}
    (hu1 : ∀ j, u₁ j ∈ M₁) (hu2 : ∀ j, u₂ j ∈ M₂)
    (hu10 : ∀ j, u₁ j ≠ 0) (hu20 : ∀ j, u₂ j ≠ 0)
    (hliu : LinearIndependent ℝ (fun j => u₁ j ⊗ₜ[ℝ] u₂ j))
    (hdu1 : ¬ LinearIndependent ℝ u₁) (hdu2 : ¬ LinearIndependent ℝ u₂)
    (hpair : ∃ i : Fin 3, ¬ LinearIndependent ℝ (u₁ ∘ i.succAbove)) :
    1 ≤ (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).det := by
  obtain ⟨i, hi⟩ := hpair
  let π := Equiv.swap i (2 : Fin 3)
  have hperm_det : (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).det =
      (Matrix.gram ℝ (u₁ ∘ π) ⊙ Matrix.gram ℝ (u₂ ∘ π)).det := by
    have heq : Matrix.gram ℝ (u₁ ∘ π) ⊙ Matrix.gram ℝ (u₂ ∘ π) =
        (Matrix.gram ℝ u₁ ⊙ Matrix.gram ℝ u₂).submatrix π π :=
      Matrix.ext fun _ _ => rfl
    rw [heq, Matrix.det_submatrix_equiv_self π]
  have hdep01' : ¬ LinearIndependent ℝ ((u₁ ∘ π) ∘ (2 : Fin 3).succAbove) := by
    intro hli2
    apply hi
    let e2 : Fin 2 ≃ Fin 2 := if i = 0 then Equiv.swap 0 1 else Equiv.refl (Fin 2)
    have hcomp : u₁ ∘ i.succAbove = ((u₁ ∘ π) ∘ (2 : Fin 3).succAbove) ∘ e2 :=
      funext fun k => congrArg u₁ (by fin_cases i <;> fin_cases k <;> decide)
    rw [hcomp]
    exact hli2.comp e2 e2.injective
  rw [hperm_det]
  exact det_hadamard_proportional_pair_ge_one M₁ M₂ hm1 hm2 (fun j => hu1 _) (fun j => hu2 _)
    (fun j => hu10 _) (fun j => hu20 _) (hliu.comp π π.injective)
    (fun h => hdu1 ((linearIndependent_equiv π).mp h))
    (fun h => hdu2 ((linearIndependent_equiv π).mp h)) hdep01'

private theorem latticeDet_tmul_ge_one_of_dep
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology S] (b : Basis (Fin 3) ℤ S)
    {v : Fin 3 → E₁} {w : Fin 3 → E₂}
    (hvL : ∀ i, v i ∈ L₁) (hwL : ∀ i, w i ∈ L₂) (hv0 : ∀ i, v i ≠ 0) (hw0 : ∀ i, w i ≠ 0)
    (hdep_v : ¬ LinearIndependent ℝ v) (hdep_w : ¬ LinearIndependent ℝ w)
    (hb : ∀ i, (b i : E₁ ⊗[ℝ] E₂) = v i ⊗ₜ[ℝ] w i) :
    1 ≤ latticeDet S := by
  have hli_b : LinearIndependent ℝ (fun i => v i ⊗ₜ[ℝ] w i) := by
    have h := linearIndependent_coe_of_discrete b
    simpa only [hb] using h
  have hdet_eq : latticeDet S ^ 2 = (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
    rw [latticeDet_eq_sqrt_det_gram b,
      Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)),
      ← gram_hadamard_tmul]
    congr 1
    exact Matrix.ext fun i j => by simp only [Matrix.gram_apply, hb]
  have hsq_ge : 1 ≤ (Matrix.gram ℝ v ⊙ Matrix.gram ℝ w).det := by
    by_cases hpairs :
        (∀ i : Fin 3, LinearIndependent ℝ (v ∘ i.succAbove)) ∧
          (∀ i : Fin 3, LinearIndependent ℝ (w ∘ i.succAbove))
    · have hG0 : (Matrix.gram ℝ v).det = 0 := gram_det_zero_of_not_li hdep_v
      have hH0 : (Matrix.gram ℝ w).det = 0 := gram_det_zero_of_not_li hdep_w
      have hGdiag (i : Fin 3) : 1 ≤ Matrix.gram ℝ v i i := gram_diag_ge_one hmin₁ i (hvL i) (hv0 i)
      have hHdiag (i : Fin 3) : 1 ≤ Matrix.gram ℝ w i i := gram_diag_ge_one hmin₂ i (hwL i) (hw0 i)
      have hmG (i : Fin 3) := det_gram_succAbove_ge_one hmin₁ hvL (hpairs.1 i)
      have hmH (i : Fin 3) := det_gram_succAbove_ge_one hmin₂ hwL (hpairs.2 i)
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (det_hadamard_coplanar_ge_two (gram_isSymm v) (gram_isSymm w) hG0 hH0
          hGdiag hHdiag hmG hmH)
    · rw [not_and_or] at hpairs
      rcases hpairs with hv_not | hw_not
      · push Not at hv_not
        exact det_hadamard_ge_one_of_pair_dep L₁ L₂ hmin₁ hmin₂ hvL hwL hv0 hw0 hli_b
          hdep_v hdep_w hv_not
      · push Not at hw_not
        rw [Matrix.hadamard_comm]
        let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
        have hli_c : LinearIndependent ℝ (fun j => w j ⊗ₜ[ℝ] v j) := by
          have hcomp : (fun j => w j ⊗ₜ[ℝ] v j) = c.toLinearMap ∘ (fun j => v j ⊗ₜ[ℝ] w j) :=
            funext fun j => rfl
          rw [hcomp]
          exact hli_b.map' c.toLinearMap (LinearMap.ker_eq_bot.mpr c.injective)
        exact det_hadamard_ge_one_of_pair_dep L₂ L₁ hmin₂ hmin₁ hwL hvL hw0 hv0 hli_c
          hdep_w hdep_v hw_not
  nlinarith [latticeDet_nonneg S]

private theorem latticeDet_ge_one_of_evalRank_ge_two
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} [DiscreteTopology S] (hS : S ≤ tensorLattice L₁ L₂)
    (b : Basis (Fin 3) ℤ S) (hb01 : ‖(b 0 : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 1 : E₁ ⊗[ℝ] E₂)‖)
    (hb12 : ‖(b 1 : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖)
    (hgs2 : ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 / 2 ≤
      ‖gramSchmidt ℝ (fun i => (b i : E₁ ⊗[ℝ] E₂)) 2‖ ^ 2)
    {i : Fin 3} (hi : 2 ≤ evalRank (b i : E₁ ⊗[ℝ] E₂)) :
    1 ≤ latticeDet S := by
  have hbi_mem : (b i : E₁ ⊗[ℝ] E₂) ∈ tensorLattice L₁ L₂ := hS (b i).property
  have hbi_ne : (b i : E₁ ⊗[ℝ] E₂) ≠ 0 := fun h => b.ne_zero i (Subtype.ext h)
  have hbd := norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice L₁ L₂ hbi_mem hbi_ne
  rw [hmin₁, hmin₂, mul_one, mul_one] at hbd
  have hi_le : ‖(b i : E₁ ⊗[ℝ] E₂)‖ ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ := by
    fin_cases i
    · exact hb01.trans hb12
    · exact hb12
    · exact le_rfl
  have h2_le : (2 : ℝ) ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 := by
    have hsq : √(evalRank (b i : E₁ ⊗[ℝ] E₂) : ℝ) ^ 2 ≤ ‖(b 2 : E₁ ⊗[ℝ] E₂)‖ ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr (hbd.trans hi_le)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact (Nat.cast_le (α := ℝ).mpr hi).trans hsq
  let b₂_raw : Fin 2 → E₁ ⊗[ℝ] E₂ := (fun j : Fin 3 => (b j : E₁ ⊗[ℝ] E₂)) ∘ Fin.castAdd 1
  let S₂ := Submodule.span ℤ (Set.range b₂_raw)
  have hS₂_le : S₂ ≤ tensorLattice L₁ L₂ :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ => hj ▸ hS (b (Fin.castAdd 1 j)).property
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S₂ := DiscreteTopology.of_subset inferInstance hS₂_le
  have hli₂ : LinearIndependent ℝ b₂_raw :=
    (linearIndependent_coe_of_discrete b).comp _ (Fin.castAdd_injective 2 1)
  let b₂ : Basis (Fin 2) ℤ S₂ := Basis.span (hli₂.restrict_scalars' ℤ)
  have hS₂_rk : finrank ℤ S₂ = 2 := (finrank_eq_card_basis b₂).trans (Fintype.card_fin 2)
  have hnd₂ := normalizedDet_ge_of_finrank_eq_two L₁ L₂ hS₂_le hS₂_rk
  rw [hmin₁, hmin₂, mul_one] at hnd₂
  have hdet₂ : 1 ≤ latticeDet S₂ := by
    have hpow := pow_finrank_le_latticeDet (fun h => by rw [h, finrank_bot] at hS₂_rk; omega)
      zero_le_one hnd₂
    rwa [one_pow] at hpow
  have hcomp (j : Fin 2) : (b₂ j : E₁ ⊗[ℝ] E₂) = (b (j.castAdd 1) : E₁ ⊗[ℝ] E₂) :=
    congrArg Subtype.val (Basis.span_apply (hli₂.restrict_scalars' ℤ) j)
  have hgs (j : Fin 2) : gramSchmidt ℝ (fun k => (b₂ k : E₁ ⊗[ℝ] E₂)) j =
      gramSchmidt ℝ (fun k => (b k : E₁ ⊗[ℝ] E₂)) (j.castAdd 1) :=
    gramSchmidt_castAdd_one hcomp j
  have hdet_sq : latticeDet S ^ 2 =
      latticeDet S₂ ^ 2 * ‖gramSchmidt ℝ (fun j => (b j : E₁ ⊗[ℝ] E₂)) 2‖ ^ 2 := by
    rw [latticeDet_eq_prod_norm_gramSchmidt b, Fin.prod_univ_three,
      show (0 : Fin 3) = Fin.castAdd 1 0 from rfl, ← hgs 0,
      show (1 : Fin 3) = Fin.castAdd 1 1 from rfl, ← hgs 1,
      latticeDet_eq_prod_norm_gramSchmidt b₂, Fin.prod_univ_two]
    ring
  have htot : 1 ≤ latticeDet S ^ 2 := by
    rw [hdet_sq]
    exact one_le_mul_of_one_le_of_one_le (by nlinarith [latticeDet_nonneg S₂]) (by linarith)
  nlinarith [latticeDet_nonneg S]

private theorem latticeDet_ge_one_of_finrank_eq_three_unit
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hmin₁ : minNormalizedDet L₁ = 1) (hmin₂ : minNormalizedDet L₂ = 1)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) (hS3 : finrank ℤ S = 3) :
    1 ≤ latticeDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  obtain ⟨b, hb01, hb12, hgs2⟩ := exists_reduced_basis_of_finrank_eq_three hS3
  by_cases hnondec : ∃ i : Fin 3, 2 ≤ evalRank (b i : E₁ ⊗[ℝ] E₂)
  · obtain ⟨i, hi⟩ := hnondec
    exact latticeDet_ge_one_of_evalRank_ge_two L₁ L₂ hmin₁ hmin₂ hS b hb01 hb12 hgs2 hi
  · push Not at hnondec
    have hrk1 (i : Fin 3) : evalRank (b i : E₁ ⊗[ℝ] E₂) = 1 := by
      have hpos : 0 < evalRank (b i : E₁ ⊗[ℝ] E₂) := Nat.pos_of_ne_zero fun h0 =>
        tensorEval_ne_zero (fun h => b.ne_zero i (Subtype.ext h))
          (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
      have hlt2 : evalRank (b i : E₁ ⊗[ℝ] E₂) < 2 := hnondec i
      omega
    have hdecomp (i : Fin 3) := pure_tensor_of_evalRank_eq_one L₁ L₂ (hS (b i).property) (hrk1 i)
    choose v hvL w hwL hv0 hw0 hb_eq using hdecomp
    by_cases hv_li : LinearIndependent ℝ v
    · exact latticeDet_tmul_ge_of_linearIndependent L₁ L₂ hmin₁ hmin₂ b hvL hwL hw0 hv_li hb_eq
    · by_cases hw_li : LinearIndependent ℝ w
      · let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
        let S' := S.map (c.toLinearMap.restrictScalars ℤ)
        have hS' : S' ≤ tensorLattice L₂ L₁ := by
          rw [← map_tensorLattice_commIsometry L₁ L₂]; exact Submodule.map_mono hS
        have : DiscreteTopology (tensorLattice L₂ L₁) := discreteTopology_tensorLattice L₂ L₁
        have : DiscreteTopology S' := DiscreteTopology.of_subset inferInstance hS'
        let b' : Basis (Fin 3) ℤ S' := b.map
          (Submodule.equivMapOfInjective (c.toLinearMap.restrictScalars ℤ) c.injective S)
        have hb' (i : Fin 3) : (b' i : E₂ ⊗[ℝ] E₁) = w i ⊗ₜ[ℝ] v i := by
          change c (b i : E₁ ⊗[ℝ] E₂) = w i ⊗ₜ[ℝ] v i
          rw [hb_eq i]
          rfl
        rw [← latticeDet_map_isometry c S]
        exact latticeDet_tmul_ge_of_linearIndependent L₂ L₁ hmin₂ hmin₁ b' hwL hvL hv0 hw_li hb'
      · exact latticeDet_tmul_ge_one_of_dep L₁ L₂ hmin₁ hmin₂ b hvL hwL hv0 hw0
          hv_li hw_li hb_eq

private theorem normalizedDet_ge_of_finrank_eq_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) (hS3 : finrank ℤ S = 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have hS0 : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS3; omega
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  set c₁ := minNormalizedDet L₁
  set c₂ := minNormalizedDet L₂
  have hc₁_pos : 0 < c₁ := minNormalizedDet_pos hL₁0
  have hc₂_pos : 0 < c₂ := minNormalizedDet_pos hL₂0
  have hc₁₂_pos : 0 < c₁ * c₂ := mul_pos hc₁_pos hc₂_pos
  let M₁ := c₁⁻¹ • L₁
  let M₂ := c₂⁻¹ • L₂
  let U := (c₁ * c₂)⁻¹ • S
  have : DiscreteTopology M₁ := discreteTopology_smul L₁ c₁⁻¹
  have : DiscreteTopology M₂ := discreteTopology_smul L₂ c₂⁻¹
  have hminM₁ : minNormalizedDet M₁ = 1 := by
    rw [minNormalizedDet_smul L₁ (inv_ne_zero hc₁_pos.ne'), abs_of_pos (inv_pos.mpr hc₁_pos),
      inv_mul_cancel₀ hc₁_pos.ne']
  have hminM₂ : minNormalizedDet M₂ = 1 := by
    rw [minNormalizedDet_smul L₂ (inv_ne_zero hc₂_pos.ne'), abs_of_pos (inv_pos.mpr hc₂_pos),
      inv_mul_cancel₀ hc₂_pos.ne']
  have htensorM : tensorLattice M₁ M₂ = (c₁ * c₂)⁻¹ • tensorLattice L₁ L₂ := by
    rw [show M₁ = c₁⁻¹ • L₁ from rfl, show M₂ = c₂⁻¹ • L₂ from rfl,
      tensorLattice_smul_left, tensorLattice_smul_right, smul_smul, mul_inv]
  have hU_le : U ≤ tensorLattice M₁ M₂ := by
    rw [htensorM]
    rintro x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hS hy, rfl⟩
  have hU_rk : finrank ℤ U = 3 := by
    rw [finrank_smul S (inv_ne_zero hc₁₂_pos.ne'), hS3]
  have : DiscreteTopology U := discreteTopology_smul S _
  have hdetU : 1 ≤ latticeDet U :=
    latticeDet_ge_one_of_finrank_eq_three_unit M₁ M₂ hminM₁ hminM₂ hU_le hU_rk
  have hndU : 1 ≤ normalizedDet U := by
    have hpow := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)
    rw [hU_rk] at hpow
    exact (pow_le_pow_iff_left₀ zero_le_one (normalizedDet_nonneg U)
      (by decide : (3 : ℕ) ≠ 0)).mp (by linarith)
  rw [normalizedDet_smul S hS0 (inv_ne_zero hc₁₂_pos.ne'),
    abs_of_pos (inv_pos.mpr hc₁₂_pos), inv_mul_eq_div, le_div_iff₀ hc₁₂_pos, one_mul] at hndU
  exact hndU

/-- General rank-`≤ 3` tensor-product sublattice lower bound (arbitrary-rank extension of
[deShalitParzanchevski2012] Theorem 0.1, `arXiv:1211.3454v1`, p. 1): for any discrete lattices
`L₁, L₂` of arbitrary finite ranks and any nonzero sublattice `S ≤ tensorLattice L₁ L₂` of
`ℤ`-rank at most `3`, `minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S`. -/
theorem normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_rk : finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have hS_pos : 0 < finrank ℤ S := finrank_pos_of_ne_bot hS0
  rcases (by omega : finrank ℤ S = 1 ∨ finrank ℤ S = 2 ∨ finrank ℤ S = 3) with h1 | h2 | h3
  · have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
    have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
    have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
    obtain ⟨v, hv, hv0, hmv⟩ := exists_norm_eq_minimum hS0
    exact (minNormalizedDet_mul_le_minimum_tensorLattice L₁ L₂ hL₁0 hL₂0).trans
      ((hmv ▸ minimum_le_norm (hS hv) hv0).trans_eq
        (normalizedDet_eq_minimum_of_finrank_eq_one h1).1.symm)
  · exact normalizedDet_ge_of_finrank_eq_two L₁ L₂ hS h2
  · exact normalizedDet_ge_of_finrank_eq_three L₁ L₂ hS h3

/-- **de Shalit–Parzanchevski Theorem 0.1** ([deShalitParzanchevski2012], `arXiv:1211.3454v1`,
§0 Theorem 0.1 eq. (0.3), p. 1, written in multiplicative slope coordinates
`nd L = exp (-μ(L))`): if `L₁, L₂` are semistable discrete lattices of arbitrary finite ranks
(`minNormalizedDet Lᵢ = normalizedDet Lᵢ`) and `S ≤ tensorLattice L₁ L₂` is a nonzero sublattice
of `ℤ`-rank at most `3`, then `normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S` (equivalently
`μ(S) ≤ μ(L₁ ⊗ L₂)`). -/
theorem normalizedDet_tensorLattice_le_of_finrank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_rk : finrank ℤ S ≤ 3) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  rw [normalizedDet_tensorLattice hL₁0 hL₂0, ← hss₁, ← hss₂]
  exact normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three L₁ L₂ hS hS0 hS_rk

end RankThreeTensor

/-! ### 4. Corank-`≤ 3` duality bounds ([deShalitParzanchevski2012] §1.5 eq. (1.32)) -/

section CorankDuality

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem corank_semistable_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  rw [hss₁, hss₂, ← normalizedDet_tensorLattice hL₁0 hL₂0]
  exact le_normalizedDet_tensorLattice_of_corank L₁ L₂ hss₁ hss₂ hS hS0
    fun W hW hW0 hWrk =>
      normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three _ _ hW hW0
        (by omega : finrank ℤ W ≤ 3)

private theorem exists_destabilizing_split {L : Submodule ℤ E} [DiscreteTopology L]
    (hL : L ≠ ⊥) (hlt : minNormalizedDet L < normalizedDet L) :
    ∃ K ≤ L, K ≠ ⊥ ∧ IsSaturated K L ∧ quotientLattice K L ≠ ⊥ ∧
      finrank ℤ K < finrank ℤ L ∧ finrank ℤ (quotientLattice K L) < finrank ℤ L ∧
      minNormalizedDet L ≤ minNormalizedDet K ∧
      minNormalizedDet L ≤ minNormalizedDet (quotientLattice K L) := by
  obtain ⟨K, hKL, hK0, hKsat, hKeq⟩ := exists_isSaturated_normalizedDet_eq_minNormalizedDet L hL
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance hKL
  have : DiscreteTopology (quotientLattice K L) := discreteTopology_quotientLattice hKL
  have hK_lt : finrank ℤ K < finrank ℤ L := by
    by_contra! hge
    exact hlt.ne (congrArg normalizedDet (hKsat.eq_of_finrank_span_le <| by
      rwa [← finrank_eq_finrank_span K, ← finrank_eq_finrank_span L]) ▸ hKeq).symm
  have hrk_add : finrank ℤ K + finrank ℤ (quotientLattice K L) = finrank ℤ L :=
    finrank_add_quotientLattice hKL
  have hQ0 : quotientLattice K L ≠ ⊥ := fun h => by
    rw [h, finrank_bot, add_zero] at hrk_add
    exact hK_lt.ne hrk_add
  have hK_pos : 0 < finrank ℤ K := finrank_pos_of_ne_bot hK0
  exact ⟨K, hKL, hK0, hKsat, hQ0, hK_lt, by omega, minNormalizedDet_anti hKL hK0,
    minNormalizedDet_le_quotient_of_attaining hK0 hKL hKeq hQ0⟩

private theorem corank_filtration_branch_pow
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    (hIH : ∀ {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
      (_ : M ≤ tensorLattice (restrictToSpan L₁) K), M ≠ ⊥ →
      finrank ℤ K < finrank ℤ L₂ →
      finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3 →
      minNormalizedDet (restrictToSpan L₁) * minNormalizedDet K ≤ normalizedDet M)
    {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
    (hMK : M ≤ tensorLattice (restrictToSpan L₁) K) [DiscreteTopology M]
    (hKlt : finrank ℤ K < finrank ℤ L₂) (hminK : minNormalizedDet L₂ ≤ minNormalizedDet K)
    (hMcork : finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3) :
    (minNormalizedDet L₁ * minNormalizedDet L₂) ^ finrank ℤ M ≤ latticeDet M := by
  by_cases hM0 : M = ⊥
  · rw [hM0, finrank_bot, pow_zero, latticeDet_bot]
  · refine pow_finrank_le_latticeDet hM0
      (mul_nonneg (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)) ?_
    exact (mul_le_mul (minNormalizedDet_restrictToSpan L₁).ge hminK
      (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)).trans
      (hIH hMK hM0 hKlt hMcork)

private theorem corank_filtration_step_right
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₂0 : L₂ ≠ ⊥) (hlt : minNormalizedDet L₂ < normalizedDet L₂)
    {S : Submodule ℤ (F₁ ⊗[ℝ] F₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3)
    (hIH : ∀ {K : Submodule ℤ F₂} [DiscreteTopology K] {M}
      (_ : M ≤ tensorLattice (restrictToSpan L₁) K), M ≠ ⊥ →
      finrank ℤ K < finrank ℤ L₂ →
      finrank ℤ (tensorLattice (restrictToSpan L₁) K) - finrank ℤ M ≤ 3 →
      minNormalizedDet (restrictToSpan L₁) * minNormalizedDet K ≤ normalizedDet M) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S := by
  obtain ⟨K₂, hK₂_le, _, hK₂_sat, _, hK₂_lt, hQ₂_lt, hminK₂, hminQ₂⟩ :=
    exists_destabilizing_split hL₂0 hlt
  let R₁ := restrictToSpan L₁
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology (tensorLattice R₁ L₂) := discreteTopology_tensorLattice R₁ L₂
  obtain ⟨S', hS'_le, _, _, hS'_rk, hS'_nd, _⟩ := exists_pullback_isometry
    (tensorLattice R₁ L₂) ((Submodule.span ℝ (L₁ : Set F₁)).subtypeₗᵢ.rTensor F₂)
    (map_tensorLattice_restrictToSpan_left L₁ L₂) hS
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance hK₂_le
  have : DiscreteTopology (quotientLattice K₂ L₂) := discreteTopology_quotientLattice hK₂_le
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have : DiscreteTopology (tensorLattice R₁ K₂) := discreteTopology_tensorLattice R₁ K₂
  have : DiscreteTopology (tensorLattice R₁ (quotientLattice K₂ L₂)) :=
    discreteTopology_tensorLattice R₁ _
  obtain ⟨hsat, hquot⟩ := tensorLattice_lTensor_isSaturated R₁ hK₂_sat
  let Λ₁ := tensorLattice R₁ K₂
  let Λ₂ := tensorLattice R₁ (quotientLattice K₂ L₂)
  let V₁ := Submodule.span ℝ (Λ₁ : Set (↥(Submodule.span ℝ (L₁ : Set F₁)) ⊗[ℝ] F₂))
  obtain ⟨hrk_add, hdet_mul⟩ := latticeDet_filtration_le V₁ S'
  set S₁ := S' ⊓ V₁.restrictScalars ℤ
  let Sq := S'.map (V₁ᗮ.starProjection.toLinearMap.restrictScalars ℤ)
  have hrk_add' : finrank ℤ S₁ + finrank ℤ Sq = finrank ℤ S' := hrk_add
  have : DiscreteTopology S₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hS₁_le : S₁ ≤ Λ₁ := fun x ⟨hxS', hxV⟩ => hsat.2 x (hS'_le hxS') hxV
  have hSq_le : Sq ≤ Λ₂ := (Submodule.map_mono hS'_le).trans hquot.le
  have : DiscreteTopology Sq := DiscreteTopology.of_subset inferInstance hSq_le
  have hrk_all : finrank ℤ (tensorLattice L₁ L₂) = finrank ℤ Λ₁ + finrank ℤ Λ₂ := by
    rw [finrank_tensorLattice, finrank_tensorLattice, finrank_tensorLattice,
      finrank_restrictToSpan, ← finrank_add_quotientLattice hK₂_le, mul_add]
  have hS₁_ub : finrank ℤ S₁ ≤ finrank ℤ Λ₁ := Submodule.finrank_mono hS₁_le
  have hSq_ub : finrank ℤ Sq ≤ finrank ℤ Λ₂ := Submodule.finrank_mono hSq_le
  set c := minNormalizedDet L₁ * minNormalizedDet L₂
  have hc_nn : 0 ≤ c := mul_nonneg (minNormalizedDet_nonneg _) (minNormalizedDet_nonneg _)
  have hcork₁ : finrank ℤ Λ₁ - finrank ℤ S₁ ≤ 3 := by omega
  have hcorkq : finrank ℤ Λ₂ - finrank ℤ Sq ≤ 3 := by omega
  have hpowS' : c ^ finrank ℤ S' ≤ latticeDet S' := by
    rw [← hrk_add', pow_add]
    exact (mul_le_mul (corank_filtration_branch_pow L₁ L₂ hIH hS₁_le hK₂_lt hminK₂ hcork₁)
      (corank_filtration_branch_pow L₁ L₂ hIH hSq_le hQ₂_lt hminQ₂ hcorkq)
      (pow_nonneg hc_nn _) (latticeDet_nonneg _)).trans hdet_mul
  have hS'_pos : 0 < finrank ℤ S' := hS'_rk ▸ finrank_pos_of_ne_bot hS0
  rw [← normalizedDet_pow_finrank hS'_pos] at hpowS'
  exact hS'_nd ▸ (pow_le_pow_iff_left₀ hc_nn (normalizedDet_nonneg S') hS'_pos.ne').mp hpowS'

private abbrev CorankBound.{u, v} (n : ℕ) : Prop :=
  ∀ {F₁ : Type u} {F₂ : Type v} [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    [FiniteDimensional ℝ F₂] (L₁ : Submodule ℤ F₁) (L₂ : Submodule ℤ F₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂],
    finrank ℤ L₁ + finrank ℤ L₂ ≤ n →
    ∀ {S : Submodule ℤ (F₁ ⊗[ℝ] F₂)}, S ≤ tensorLattice L₁ L₂ → S ≠ ⊥ →
      finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3 →
      minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S

private theorem corank_zero_step.{u, v} : CorankBound.{u, v} 0 := by
  intro F₁ F₂ _ _ _ _ _ _ L₁ L₂ _ _ hn S hS hS0 _
  have hL₁ : L₁ = ⊥ := by_contra fun h => by have := finrank_pos_of_ne_bot h; omega
  exfalso; exact hS0 (le_bot_iff.mp (by rw [hL₁, tensorLattice_bot_left] at hS; exact hS))

private theorem corank_succ_step.{u, v} (n : ℕ)
    (ih1 : CorankBound.{u, v} n) (ih2 : CorankBound.{v, u} n) : CorankBound.{u, v} (n + 1) := by
  intro F₁ F₂ _ _ _ _ _ _ L₁ L₂ _ _ hn S hS hS0 hS_cork
  have : DiscreteTopology S := by
    have := discreteTopology_tensorLattice L₁ L₂
    exact DiscreteTopology.of_subset inferInstance hS
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  by_cases hss₂ : minNormalizedDet L₂ < normalizedDet L₂
  · have : DiscreteTopology (restrictToSpan L₁) := discreteTopology_restrictToSpan L₁
    exact corank_filtration_step_right L₁ L₂ hL₂0 hss₂ hS hS0 hS_cork
      fun {K} _ _ hMK hM0 hKlt hMcork => ih1 (restrictToSpan L₁) K (by
        rw [finrank_restrictToSpan]
        omega) hMK hM0 hMcork
  · by_cases hss₁ : minNormalizedDet L₁ < normalizedDet L₁
    · let c := (TensorProduct.commIsometry ℝ F₁ F₂).toLinearIsometry
      have : DiscreteTopology (tensorLattice L₂ L₁) := discreteTopology_tensorLattice L₂ L₁
      let S_map := S.map (c.toLinearMap.restrictScalars ℤ)
      have hS' : S_map ≤ tensorLattice L₂ L₁ :=
        map_tensorLattice_commIsometry L₁ L₂ ▸ Submodule.map_mono hS
      have hS'0 : S_map ≠ ⊥ := fun h => by
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
        exact hx0 (c.injective (by simpa using (Submodule.mem_bot ℤ).mp (h ▸ ⟨x, hx, rfl⟩)))
      have : DiscreteTopology S_map := DiscreteTopology.of_subset inferInstance hS'
      have hS'_cork : finrank ℤ (tensorLattice L₂ L₁) - finrank ℤ S_map ≤ 3 := by
        rw [finrank_tensorLattice, mul_comm, finrank_map_isometry c S]
        rw [finrank_tensorLattice] at hS_cork
        exact hS_cork
      have : DiscreteTopology (restrictToSpan L₂) := discreteTopology_restrictToSpan L₂
      rw [mul_comm, ← normalizedDet_map_isometry c S]
      exact corank_filtration_step_right L₂ L₁ hL₁0 hss₁ hS' hS'0 hS'_cork
        fun {K} _ _ hMK hM0 hKlt hMcork => ih2 (restrictToSpan L₂) K (by
          rw [finrank_restrictToSpan]
          omega) hMK hM0 hMcork
    · let R₁ := restrictToSpan L₁
      let R₂ := restrictToSpan L₂
      have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
      have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
      have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
      have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
      have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
      obtain ⟨S', hS'_le, _, _, hS'_rk, hS'_nd, hS'_bot⟩ := exists_pullback_isometry
        (tensorLattice R₁ R₂) (TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set F₁))
          (Submodule.span ℝ (L₂ : Set F₂))) (map_tensorLattice_restrictToSpan L₁ L₂) hS
      have hT_rk : finrank ℤ (tensorLattice R₁ R₂) = finrank ℤ (tensorLattice L₁ L₂) := by
        rw [finrank_tensorLattice, finrank_tensorLattice, finrank_restrictToSpan,
          finrank_restrictToSpan]
      rw [← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂, ← hS'_nd]
      exact corank_semistable_isZLattice R₁ R₂
        (by
          rw [minNormalizedDet_restrictToSpan, normalizedDet_restrictToSpan]
          exact le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₁0) (le_of_not_gt hss₁))
        (by
          rw [minNormalizedDet_restrictToSpan, normalizedDet_restrictToSpan]
          exact le_antisymm (minNormalizedDet_le_normalizedDet le_rfl hL₂0) (le_of_not_gt hss₂))
        hS'_le (mt hS'_bot.mp hS0) (by omega)

private theorem corank_le_three_strong_ind.{u, v} : ∀ n : ℕ, CorankBound.{u, v} n := by
  have h : ∀ n : ℕ, CorankBound.{u, v} n ∧ CorankBound.{v, u} n := by
    intro n
    induction n with
    | zero => exact ⟨corank_zero_step, corank_zero_step⟩
    | succ n ih => exact ⟨corank_succ_step n ih.1 ih.2, corank_succ_step n ih.2 ih.1⟩
  exact fun n => (h n).1

/-- General corank-`≤ 3` tensor-product sublattice lower bound (arbitrary-rank extension of
[deShalitParzanchevski2012] §1.5 eq. (1.32), `arXiv:1211.3454v1`, pp. 6–7): for any discrete
lattices `L₁, L₂` of arbitrary finite ranks and any nonzero sublattice `S ≤ tensorLattice L₁ L₂`
of corank `finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3` (including every saturated
torsion-free-quotient sublattice of corank `≤ 3`),
`minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S`. -/
theorem normalizedDet_tensorLattice_sublattice_le_of_corank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet S :=
  corank_le_three_strong_ind (finrank ℤ L₁ + finrank ℤ L₂) L₁ L₂ le_rfl hS hS0 hS_cork

/-- Corank-`≤ 3` duality corollary for semistable tensor products
([deShalitParzanchevski2012] §1.5 eq. (1.32), `arXiv:1211.3454v1`, pp. 6–7, in multiplicative
slope coordinates `nd L = exp (-μ(L))`): if `L₁, L₂` are semistable discrete lattices of
arbitrary finite ranks (`minNormalizedDet Lᵢ = normalizedDet Lᵢ`) and `S ≤ tensorLattice L₁ L₂`
is a nonzero sublattice of corank `finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3` (in
particular any saturated sublattice whose quotient is torsion-free of rank `≤ 3`), then
`normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S` (equivalently `μ(S) ≤ μ(L₁ ⊗ L₂)`). -/
theorem normalizedDet_tensorLattice_le_of_corank_le_three
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂)
    (hS0 : S ≠ ⊥) (hS_cork : finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S ≤ 3) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  rw [normalizedDet_tensorLattice hL₁0 hL₂0, ← hss₁, ← hss₂]
  exact normalizedDet_tensorLattice_sublattice_le_of_corank_le_three L₁ L₂ hS hS0 hS_cork

end CorankDuality

section Examples

private example :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let L := Submodule.span ℤ (Set.range e)
    let S := Submodule.span ℤ
      (Set.range ![e 0 ⊗ₜ[ℝ] e 0, e 0 ⊗ₜ[ℝ] e 1, e 1 ⊗ₜ[ℝ] e 0])
    minNormalizedDet L * minNormalizedDet L ≤ normalizedDet S ∧
      normalizedDet (tensorLattice L L) ≤ normalizedDet S ∧
      finrank ℤ S = 3 ∧ finrank ℤ (tensorLattice L L) - finrank ℤ S = 1 := by
  intro e L S
  have : DiscreteTopology L := discreteTopology_span_int e.linearIndependent
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ![e 0 ⊗ₜ[ℝ] e 0, e 0 ⊗ₜ[ℝ] e 1, e 1 ⊗ₜ[ℝ] e 0]
  have hu_li : LinearIndependent ℝ u := by
    have hli_all := (e.tensorProduct e).linearIndependent
    have hmap : u = (e.tensorProduct e) ∘ ![(0, 0), (0, 1), (1, 0)] := by
      ext i; fin_cases i <;> simp [u, Basis.tensorProduct_apply]
    rw [hmap]
    exact hli_all.comp _ fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  have hS_le : S ≤ tensorLattice L L := Submodule.span_le.mpr fun _ ⟨i, hi⟩ => by
    subst hi; fin_cases i <;> exact tmul_mem_tensorLattice
      (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have : DiscreteTopology (tensorLattice L L) := discreteTopology_tensorLattice L L
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS_le
  let bL : Basis (Fin 2) ℤ L := Basis.span (e.linearIndependent.restrict_scalars' ℤ)
  have hL_rk : finrank ℤ L = 2 := by rw [finrank_eq_card_basis bL, Fintype.card_fin]
  have hL0 : L ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL_rk; omega
  have hbL (i : Fin 2) : (bL i : EuclideanSpace ℝ (Fin 2)) = e i :=
    congrArg Subtype.val (Basis.span_apply _ i)
  have hgs (i : Fin 2) :
      ‖gramSchmidt ℝ (fun j => (bL j : EuclideanSpace ℝ (Fin 2))) i‖ = 1 := by
    have horth : Pairwise fun a b : Fin 2 =>
        ⟪(bL a : EuclideanSpace ℝ (Fin 2)), (bL b : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
      intro a b hab
      rw [hbL, hbL]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 hab
    rw [gramSchmidt_of_orthogonal ℝ horth]
    change ‖(bL i : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [hbL]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i
  have hndL : normalizedDet L = 1 := by
    have hdetL : latticeDet L = 1 := by rw [latticeDet_eq_prod_norm_gramSchmidt bL]; simp [hgs]
    rw [normalizedDet_eq, hdetL, Real.one_rpow]
  have hss : minNormalizedDet L = normalizedDet L := le_antisymm
    (minNormalizedDet_le_normalizedDet le_rfl hL0)
    (hndL.symm ▸ ((le_ciInf fun i => (hgs i).ge).trans
      (iInf_norm_gramSchmidt_le_minNormalizedDet bL)))
  let bS : Basis (Fin 3) ℤ S := Basis.span (hu_li.restrict_scalars' ℤ)
  have hS_rk : finrank ℤ S = 3 := by rw [finrank_eq_card_basis bS, Fintype.card_fin]
  have hS0 : S ≠ ⊥ := fun h => by rw [h, finrank_bot] at hS_rk; omega
  have h_rk := normalizedDet_tensorLattice_sublattice_le_of_finrank_le_three L L hS_le hS0
    (by omega)
  have h_cork := normalizedDet_tensorLattice_le_of_corank_le_three L L hss hss hS_le hS0
    (by rw [finrank_tensorLattice, hL_rk]; omega)
  exact ⟨h_rk, h_cork, hS_rk, by rw [finrank_tensorLattice, hL_rk, hS_rk]⟩

end Examples

end Cslib.ForMathlib.ZLattice
