/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Basic

import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Internal
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.LinearAlgebra.HermiteNormalForm.HermiteAndSmith
import Mathlib.Tactic.Ring

/-!
# Künneth Logical Dimension Formula and Tillich–Zémor Minimum Distance

Using a binary rank normal form derived from `smith_normal_form_pid`, proves the exact `𝔽₂`
Künneth logical dimension formula ([TillichZemor2014], Proposition 14) and Tillich–Zémor's minimum
X- and Z-logical weight bounds ([TillichZemor2014], Theorem 15), together with their `Fin`-indexed
and full-row-rank self-product specializations.

## Main results

* `Cslib.Code.hgp_kunneth_finrank`, `Cslib.Code.hgpFin_kunneth_finrank`: exact `𝔽₂` Künneth
  logical dimension formula `dim (ker H_Z) - rank H_X = k₁ k₂ + k₁ᵀ k₂ᵀ`.
* `Cslib.Code.hgp_distZ`, `Cslib.Code.hgp_distX`, `Cslib.Code.hgpFin_distZ`,
  `Cslib.Code.hgpFin_distX`: Tillich–Zémor Theorem 15 on X- and Z-logical minimum weights.
* `Cslib.Code.hgpFin_self_distZ`, `Cslib.Code.hgpFin_self_distX`: full-row-rank self-product
  distance specializations.

## References

* [J.-P. Tillich, G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*][TillichZemor2014]
-/

public section

namespace Cslib.Code

open Matrix Finset HypergraphProduct.Internal

/-! ### Binary rank normal form -/

section RankNormalForm

private def rankDiag (r n k : ℕ) : Matrix (Fin r) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < k then 1 else 0

private def unitsTranspose {n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    (Matrix (Fin n) (Fin n) (ZMod 2))ˣ where
  val := U.valᵀ
  inv := (U⁻¹).valᵀ
  val_inv := by rw [← Matrix.transpose_mul, U.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, U.mul_inv, Matrix.transpose_one]

private theorem unitsTranspose_val {n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    (unitsTranspose U).val = U.valᵀ := rfl

private theorem unitsTranspose_inv_val {n : ℕ} (U : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ) :
    ((unitsTranspose U)⁻¹).val = (U⁻¹).valᵀ := rfl

private theorem mul_inv_mul_cancel {a b : ℕ}
    (U : (Matrix (Fin a) (Fin a) (ZMod 2))ˣ) (M : Matrix (Fin a) (Fin b) (ZMod 2)) :
    U.val * (U⁻¹.val * M) = M := by
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

private theorem matrix_conj_cancel {a b : ℕ}
    (U : (Matrix (Fin a) (Fin a) (ZMod 2))ˣ) (V : (Matrix (Fin b) (Fin b) (ZMod 2))ˣ)
    (M : Matrix (Fin a) (Fin b) (ZMod 2)) :
    U.val * (U⁻¹.val * M * V.val) * V⁻¹.val = M := by
  calc U.val * (U⁻¹.val * M * V.val) * V⁻¹.val
      = (U.val * U⁻¹.val) * M * (V.val * V⁻¹.val) := by simp only [Matrix.mul_assoc]
    _ = M := by simp only [Units.mul_inv, Matrix.one_mul, Matrix.mul_one]

private theorem rankDiag_transpose (r n ρ : ℕ) : (rankDiag r n ρ)ᵀ = rankDiag n r ρ := by
  ext j i
  simp only [Matrix.transpose_apply, rankDiag, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

private theorem rankDiag_transpose_mul_apply {r n m ρ : ℕ} (hρr : ρ ≤ r)
    (M : Matrix (Fin r) (Fin m) (ZMod 2)) (j : Fin n) (l : Fin m) :
    ((rankDiag r n ρ)ᵀ * M) j l = if h : j.val < ρ then M ⟨j.val, by omega⟩ l else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankDiag, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin r)]
    · simp only [h, and_self, ↓reduceIte, one_mul]
    · intro i _ hi
      simp only [show i.val ≠ j.val from fun hv => hi (Fin.ext hv), false_and, ↓reduceIte, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [show ¬ (i.val = j.val ∧ i.val < ρ) from fun ⟨hv, hl⟩ => h (hv ▸ hl),
        ↓reduceIte, zero_mul]

private theorem mul_rankDiag_transpose_apply {m r n ρ : ℕ} (hρn : ρ ≤ n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (l : Fin m) (i : Fin r) :
    (M * (rankDiag r n ρ)ᵀ) l i = if h : i.val < ρ then M l ⟨i.val, by omega⟩ else 0 := by
  have htr : (M * (rankDiag r n ρ)ᵀ)ᵀ = (rankDiag n r ρ)ᵀ * Mᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, rankDiag_transpose]
  rw [show (M * (rankDiag r n ρ)ᵀ) l i = ((rankDiag n r ρ)ᵀ * Mᵀ) i l from
    congrFun (congrFun htr i) l, rankDiag_transpose_mul_apply hρn Mᵀ i l]
  split_ifs <;> rfl

private theorem rankDiag_rank {r n k : ℕ} (hkr : k ≤ r) (hkn : k ≤ n) :
    (rankDiag r n k).rank = k := by
  refine le_antisymm ?_ ?_
  · have hfac : rankDiag r n k = rankDiag r k k * rankDiag k n k := by
      ext i j
      rw [← rankDiag_transpose k r k, rankDiag_transpose_mul_apply (le_refl k)]
      simp only [rankDiag, Matrix.of_apply]
      split_ifs <;> first | rfl | omega
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width (rankDiag r k k))
  · have hsub : (rankDiag r n k).submatrix (Fin.castLE hkr) (Fin.castLE hkn) = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, rankDiag, Matrix.of_apply, Fin.val_castLE, i.isLt,
        and_true, Matrix.one_apply, Fin.ext_iff]
    simpa only [hsub, Matrix.rank_one, Fintype.card_fin] using
      Matrix.rank_submatrix_le (rankDiag r n k) (Fin.castLE hkr) (Fin.castLE hkn)

/-- Two-sided invertible binary rank normal form `P * H * Q = rankDiag r n H.rank`. -/
private structure RankNormalForm {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) where
  P : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ
  Q : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ
  mul_eq : P.val * H * Q.val = rankDiag r n H.rank

private def RankNormalForm.PT {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (nf : RankNormalForm H) : (Matrix (Fin r) (Fin r) (ZMod 2))ˣ :=
  unitsTranspose nf.P

private def RankNormalForm.QT {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (nf : RankNormalForm H) : (Matrix (Fin n) (Fin n) (ZMod 2))ˣ :=
  unitsTranspose nf.Q

private theorem exists_rankNormalForm {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Nonempty (RankNormalForm H) := by
  obtain ⟨k, d, hd, U, V, hUV⟩ :=
    Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.smith_normal_form_pid H
  have hdiag : Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.smithDiagMatrix r n k d =
      rankDiag r n k := by
    ext i j
    simp only [Cslib.LinearAlgebra.HermitePIDAndJordanChevalley.smithDiagMatrix, rankDiag,
      Matrix.of_apply]
    split_ifs with h
    · exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (hd.ne_zero ⟨i.val, h.2⟩)
    · rfl
  rw [hdiag] at hUV
  have hk_eq : H.rank = k := by
    have hrk : (U.val * H * V.val).rank = H.rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit)]
    rw [← hrk, hUV]
    exact rankDiag_rank (hd.rank_le.trans (min_le_left _ _)) (hd.rank_le.trans (min_le_right _ _))
  exact ⟨⟨U, V, hk_eq.symm ▸ hUV⟩⟩

private theorem RankNormalForm.rank_le_height {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (_ : RankNormalForm H) : H.rank ≤ r := by
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_height H

private theorem RankNormalForm.rank_le_width {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (_ : RankNormalForm H) : H.rank ≤ n := by
  simpa only [Fintype.card_fin] using Matrix.rank_le_card_width H

private def RankNormalForm.transpose {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (nf : RankNormalForm H) : RankNormalForm Hᵀ where
  P := nf.QT
  Q := nf.PT
  mul_eq := by
    change nf.Q.valᵀ * Hᵀ * nf.P.valᵀ = rankDiag n r Hᵀ.rank
    rw [Matrix.rank_transpose, ← rankDiag_transpose, ← nf.mul_eq, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]

private theorem RankNormalForm.transpose_eq {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (nf : RankNormalForm H) :
    Hᵀ = nf.QT⁻¹.val * (rankDiag r n H.rank)ᵀ * nf.PT⁻¹.val := by
  have hH : H = (nf.P⁻¹).val * rankDiag r n H.rank * (nf.Q⁻¹).val := by
    rw [← nf.mul_eq]
    simpa only [inv_inv] using (matrix_conj_cancel nf.P⁻¹ nf.Q H).symm
  conv_lhs => rw [hH]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rfl

private theorem RankNormalForm.col_ker {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (nf : RankNormalForm H) {j : Fin n} (hj : H.rank ≤ j.val) :
    H *ᵥ (fun a => nf.Q.val a j) = 0 := by
  have hHQ : H * nf.Q.val = (nf.P⁻¹).val * rankDiag r n H.rank := by
    rw [← nf.mul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hcol : (H * nf.Q.val) *ᵥ Pi.single j (1 : ZMod 2) = 0 := by
    rw [hHQ, ← Matrix.mulVec_mulVec, show rankDiag r n H.rank *ᵥ Pi.single j (1 : ZMod 2) = 0 from
      funext fun i => by
        simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, rankDiag,
          Matrix.of_apply, Pi.zero_apply]
        split_ifs <;> first | omega | rfl, Matrix.mulVec_zero]
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hcol
  exact hcol

end RankNormalForm

/-! ### Künneth projection and distance analysis -/

section KunnethAndDistance

variable {r₁ n₁ r₂ n₂ : ℕ}

/-- Linear equivalence transforming qubit vectors into normal-form matrix-pair coordinates
`(A', B') = (nf₁.QT * A * nf₂.QT⁻¹, nf₁.PT⁻¹ * B * nf₂.PT)`. -/
private def nfEquiv {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂) :
    (((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) → ZMod 2) ≃ₗ[ZMod 2]
      Matrix (Fin n₁) (Fin n₂) (ZMod 2) × Matrix (Fin r₁) (Fin r₂) (ZMod 2) :=
  (hgpVecEquiv r₁ n₁ r₂ n₂).trans
    { toFun := fun p => (nf₁.QT.val * p.1 * nf₂.QT⁻¹.val, nf₁.PT⁻¹.val * p.2 * nf₂.PT.val)
      invFun := fun p => (nf₁.QT⁻¹.val * p.1 * nf₂.QT.val, nf₁.PT.val * p.2 * nf₂.PT⁻¹.val)
      left_inv := fun ⟨A, B⟩ => Prod.ext
        (by simpa only [inv_inv] using matrix_conj_cancel nf₁.QT⁻¹ nf₂.QT⁻¹ A)
        (matrix_conj_cancel nf₁.PT nf₂.PT B)
      right_inv := fun ⟨A', B'⟩ => Prod.ext
        (matrix_conj_cancel nf₁.QT nf₂.QT A')
        (by simpa only [inv_inv] using matrix_conj_cancel nf₁.PT⁻¹ nf₂.PT⁻¹ B')
      map_add' := fun _ _ => by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by
        apply Prod.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul,
            RingHom.id_apply] }

private theorem nfEquiv_fst {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂)
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    (nfEquiv nf₁ nf₂ v).1 = nf₁.QT.val * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * nf₂.QT⁻¹.val := rfl

private theorem nfEquiv_snd {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂)
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    (nfEquiv nf₁ nf₂ v).2 = nf₁.PT⁻¹.val * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * nf₂.PT.val := rfl

private theorem mem_range_hgpHX_transpose_rankDiag_iff {ρ₁ ρ₂ : ℕ}
    (hρ₁r : ρ₁ ≤ r₁) (hρ₁n : ρ₁ ≤ n₁) (hρ₂r : ρ₂ ≤ r₂) (hρ₂n : ρ₂ ≤ n₂)
    (A' : Matrix (Fin n₁) (Fin n₂) (ZMod 2)) (B' : Matrix (Fin r₁) (Fin r₂) (ZMod 2))
    (hker : A' * (rankDiag r₂ n₂ ρ₂)ᵀ + (rankDiag r₁ n₁ ρ₁)ᵀ * B' = 0) :
    (∃ C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
        A' = (rankDiag r₁ n₁ ρ₁)ᵀ * C' ∧ B' = C' * (rankDiag r₂ n₂ ρ₂)ᵀ) ↔
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂), ρ₁ ≤ j₁.val → ρ₂ ≤ j₂.val → A' j₁ j₂ = 0) ∧
      (∀ (i₁ : Fin r₁) (i₂ : Fin r₂), ρ₁ ≤ i₁.val → ρ₂ ≤ i₂.val → B' i₁ i₂ = 0) := by
  constructor
  · rintro ⟨C', rfl, rfl⟩
    refine ⟨fun j₁ j₂ hj₁ _ => ?_, fun i₁ i₂ _ hi₂ => ?_⟩
    · rw [rankDiag_transpose_mul_apply hρ₁r]
      simp only [not_lt.mpr hj₁, ↓reduceDIte]
    · rw [mul_rankDiag_transpose_apply hρ₂n]
      simp only [not_lt.mpr hi₂, ↓reduceDIte]
  · rintro ⟨hA22, hB22⟩
    let C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2) := Matrix.of fun i₁ j₂ =>
      if hi : i₁.val < ρ₁ then A' ⟨i₁.val, by omega⟩ j₂
      else if hj : j₂.val < ρ₂ then B' i₁ ⟨j₂.val, by omega⟩
      else 0
    have hker_pt (j₁ : Fin n₁) (i₂ : Fin r₂) :
        (if h : i₂.val < ρ₂ then A' j₁ ⟨i₂.val, by omega⟩ else 0) +
          (if h : j₁.val < ρ₁ then B' ⟨j₁.val, by omega⟩ i₂ else 0) = 0 := by
      simpa only [Matrix.add_apply, Matrix.zero_apply, mul_rankDiag_transpose_apply hρ₂n,
        rankDiag_transpose_mul_apply hρ₁r] using congrFun (congrFun hker j₁) i₂
    refine ⟨C', ?_, ?_⟩
    · ext j₁ j₂
      rw [rankDiag_transpose_mul_apply hρ₁r]
      split_ifs with hj₁
      · simp only [C', Matrix.of_apply, hj₁, ↓reduceDIte]
      · by_cases hj₂ : j₂.val < ρ₂
        · simpa only [hj₂, hj₁, ↓reduceDIte, add_zero] using hker_pt j₁ ⟨j₂.val, by omega⟩
        · exact hA22 j₁ j₂ (not_lt.mp hj₁) (not_lt.mp hj₂)
    · ext i₁ i₂
      rw [mul_rankDiag_transpose_apply hρ₂n]
      split_ifs with hi₂
      · simp only [C', Matrix.of_apply]
        split_ifs with hi₁
        · exact (CharTwo.add_eq_zero.mp (by
            simpa only [hi₂, hi₁, ↓reduceDIte] using hker_pt ⟨i₁.val, by omega⟩ i₂)).symm
        · rfl
      · by_cases hi₁ : i₁.val < ρ₁
        · simpa only [hi₂, hi₁, ↓reduceDIte, zero_add] using hker_pt ⟨i₁.val, by omega⟩ i₂
        · exact hB22 i₁ i₂ (not_lt.mp hi₁) (not_lt.mp hi₂)

private theorem hgp_nf_ker_iff {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂)
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ parityCheckCode (hgpHZ H₁ H₂) ↔
      (nfEquiv nf₁ nf₂ v).1 * (rankDiag r₂ n₂ H₂.rank)ᵀ +
        (rankDiag r₁ n₁ H₁.rank)ᵀ * (nfEquiv nf₁ nf₂ v).2 = 0 := by
  set p := hgpVecEquiv r₁ n₁ r₂ n₂ v
  have hconj : nf₁.QT.val * (p.1 * H₂ᵀ + H₁ᵀ * p.2) * nf₂.PT.val =
      (nfEquiv nf₁ nf₂ v).1 * (rankDiag r₂ n₂ H₂.rank)ᵀ +
        (rankDiag r₁ n₁ H₁.rank)ᵀ * (nfEquiv nf₁ nf₂ v).2 := by
    rw [Matrix.mul_add, Matrix.add_mul, nf₁.transpose_eq, nf₂.transpose_eq]
    congr 1
    · simp only [p, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, nfEquiv_fst]
    · simp only [p, Matrix.mul_assoc, mul_inv_mul_cancel, nfEquiv_snd]
  rw [mem_parityCheckCode_hgpHZ_iff]
  refine ⟨fun h => by rw [← hconj, h, Matrix.mul_zero, Matrix.zero_mul], fun h => ?_⟩
  rw [← matrix_conj_cancel nf₁.QT⁻¹ nf₂.PT (p.1 * H₂ᵀ + H₁ᵀ * p.2), inv_inv, hconj, h,
    Matrix.mul_zero, Matrix.zero_mul]

private theorem mem_range_hgpHX_transpose_nf_iff {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂)
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZ H₁ H₂)) :
    v ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ↔
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂), H₁.rank ≤ j₁.val → H₂.rank ≤ j₂.val →
        (nfEquiv nf₁ nf₂ v).1 j₁ j₂ = 0) ∧
      (∀ (i₁ : Fin r₁) (i₂ : Fin r₂), H₁.rank ≤ i₁.val → H₂.rank ≤ i₂.val →
        (nfEquiv nf₁ nf₂ v).2 i₁ i₂ = 0) := by
  have hC_map (C : Matrix (Fin r₁) (Fin n₂) (ZMod 2)) :
      nfEquiv nf₁ nf₂ ((hgpVecEquiv r₁ n₁ r₂ n₂).symm (H₁ᵀ * C, C * H₂ᵀ)) =
        ((rankDiag r₁ n₁ H₁.rank)ᵀ * (nf₁.PT⁻¹.val * C * nf₂.QT⁻¹.val),
          (nf₁.PT⁻¹.val * C * nf₂.QT⁻¹.val) * (rankDiag r₂ n₂ H₂.rank)ᵀ) := by
    refine Prod.ext ?_ ?_
    · simp only [nfEquiv_fst, LinearEquiv.apply_symm_apply, nf₁.transpose_eq, Matrix.mul_assoc,
        mul_inv_mul_cancel]
    · simp only [nfEquiv_snd, LinearEquiv.apply_symm_apply, nf₂.transpose_eq, Matrix.mul_assoc,
        Units.inv_mul, Matrix.mul_one]
  rw [← mem_range_hgpHX_transpose_rankDiag_iff nf₁.rank_le_height nf₁.rank_le_width
    nf₂.rank_le_height nf₂.rank_le_width _ _ ((hgp_nf_ker_iff nf₁ nf₂ v).mp hv),
    mem_range_hgpHX_transpose_iff]
  constructor
  · rintro ⟨C, hC⟩
    have hvC : v = (hgpVecEquiv r₁ n₁ r₂ n₂).symm (H₁ᵀ * C, C * H₂ᵀ) :=
      (hgpVecEquiv r₁ n₁ r₂ n₂).injective (by simpa only [LinearEquiv.apply_symm_apply] using hC)
    exact ⟨nf₁.PT⁻¹.val * C * nf₂.QT⁻¹.val, Prod.ext_iff.mp (hvC ▸ hC_map C)⟩
  · rintro ⟨C', hA', hB'⟩
    refine ⟨nf₁.PT.val * C' * nf₂.QT.val, ?_⟩
    have hback : nf₁.PT⁻¹.val * (nf₁.PT.val * C' * nf₂.QT.val) * nf₂.QT⁻¹.val = C' := by
      simpa only [inv_inv] using matrix_conj_cancel nf₁.PT⁻¹ nf₂.QT C'
    have hEq := (nfEquiv nf₁ nf₂).injective
      ((Prod.ext hA' hB').trans (hback ▸ (hC_map (nf₁.PT.val * C' * nf₂.QT.val)).symm))
    simpa only [LinearEquiv.apply_symm_apply] using congrArg (hgpVecEquiv r₁ n₁ r₂ n₂) hEq

private noncomputable def hgpKunnethProj {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂) :
    parityCheckCode (hgpHZ H₁ H₂) →ₗ[ZMod 2]
      ((Fin (n₁ - H₁.rank) × Fin (n₂ - H₂.rank)) → ZMod 2) ×
        ((Fin (r₁ - H₁.rank) × Fin (r₂ - H₂.rank)) → ZMod 2) where
  toFun := fun ⟨v, _⟩ =>
    (fun a => (nfEquiv nf₁ nf₂ v).1 ⟨H₁.rank + a.1.val, by omega⟩ ⟨H₂.rank + a.2.val, by omega⟩,
     fun b => (nfEquiv nf₁ nf₂ v).2 ⟨H₁.rank + b.1.val, by omega⟩ ⟨H₂.rank + b.2.val, by omega⟩)
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by
    apply Prod.ext <;> funext x <;>
      simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Pi.add_apply]
  map_smul' := fun _ ⟨_, _⟩ => by
    apply Prod.ext <;> funext x <;>
      simp only [Submodule.coe_smul_of_tower, map_smul, Prod.smul_fst, Prod.smul_snd,
        Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

private def padLowerBlock {m n ρ₁ ρ₂ : ℕ}
    (X : Fin (m - ρ₁) × Fin (n - ρ₂) → ZMod 2) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : ρ₁ ≤ i.val ∧ ρ₂ ≤ j.val then X (⟨i.val - ρ₁, by omega⟩, ⟨j.val - ρ₂, by omega⟩) else 0

private theorem lowerBlock_eq_zero_iff {m n ρ₁ ρ₂ : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (∀ a : Fin (m - ρ₁) × Fin (n - ρ₂),
        M ⟨ρ₁ + a.1.val, by omega⟩ ⟨ρ₂ + a.2.val, by omega⟩ = 0) ↔
      ∀ (i : Fin m) (j : Fin n), ρ₁ ≤ i.val → ρ₂ ≤ j.val → M i j = 0 := by
  refine ⟨fun h i j hi hj => ?_, fun h ⟨a, b⟩ =>
    h ⟨ρ₁ + a.val, by omega⟩ ⟨ρ₂ + b.val, by omega⟩ (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩
  have h' := h (⟨i.val - ρ₁, by omega⟩, ⟨j.val - ρ₂, by omega⟩)
  have hi' : (⟨ρ₁ + (i.val - ρ₁), by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_of_le hi)
  have hj' : (⟨ρ₂ + (j.val - ρ₂), by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_of_le hj)
  simpa only [hi', hj'] using h'

private theorem hgpKunnethProj_surjective {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (nf₁ : RankNormalForm H₁) (nf₂ : RankNormalForm H₂) :
    Function.Surjective (hgpKunnethProj nf₁ nf₂) := by
  rintro ⟨X, Y⟩
  let v := (nfEquiv nf₁ nf₂).symm (padLowerBlock X, padLowerBlock Y)
  have hv_ker : v ∈ parityCheckCode (hgpHZ H₁ H₂) := by
    rw [hgp_nf_ker_iff nf₁ nf₂, LinearEquiv.apply_symm_apply]
    ext j₁ i₂
    rw [Matrix.add_apply, mul_rankDiag_transpose_apply nf₂.rank_le_width,
      rankDiag_transpose_mul_apply nf₁.rank_le_height, Matrix.zero_apply]
    simp only [padLowerBlock, Matrix.of_apply]
    split_ifs <;> first | omega | simp only [add_zero]
  refine ⟨⟨v, hv_ker⟩, Prod.ext ?_ ?_⟩ <;>
    exact funext fun ⟨_, _⟩ => by
      simp only [hgpKunnethProj, LinearMap.coe_mk, AddHom.coe_mk, v, LinearEquiv.apply_symm_apply,
        padLowerBlock, Matrix.of_apply, Nat.le_add_right, and_self, ↓reduceDIte,
        Nat.add_sub_cancel_left]

private theorem finrank_parityCheckCode_eq_sub {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    Module.finrank (ZMod 2) (parityCheckCode H) = n - H.rank := by
  have h := finrank_parityCheckCode_add_rank H
  rw [Fintype.card_fin] at h
  omega

/-- **Exact `𝔽₂` Künneth logical dimension formula** for the Tillich–Zémor hypergraph product
([TillichZemor2014], Proposition 14):
`dim (ker H_Z) - rank H_X = k₁ k₂ + k₁ᵀ k₂ᵀ`. -/
theorem hgp_kunneth_finrank (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) - (hgpHX H₁ H₂).rank =
      Module.finrank (ZMod 2) (parityCheckCode H₁) *
        Module.finrank (ZMod 2) (parityCheckCode H₂) +
      Module.finrank (ZMod 2) (parityCheckCode H₁ᵀ) *
        Module.finrank (ZMod 2) (parityCheckCode H₂ᵀ) := by
  obtain ⟨nf₁⟩ := exists_rankNormalForm H₁
  obtain ⟨nf₂⟩ := exists_rankNormalForm H₂
  let π := hgpKunnethProj nf₁ nf₂
  have hmem_ker (x : parityCheckCode (hgpHZ H₁ H₂)) :
      x ∈ LinearMap.ker π ↔ x.val ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin := by
    rcases x with ⟨v, hv⟩
    rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff, funext_iff,
      mem_range_hgpHX_transpose_nf_iff nf₁ nf₂ hv]
    exact and_congr (lowerBlock_eq_zero_iff (nfEquiv nf₁ nf₂ v).1)
      (lowerBlock_eq_zero_iff (nfEquiv nf₁ nf₂ v).2)
  let eKer : LinearMap.ker π ≃ₗ[ZMod 2] LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.val, (hmem_ker x).mp hx⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨⟨v, range_hgpHX_transpose_le_parityCheckCode_hgpHZ H₁ H₂ hv⟩, (hmem_ker ⟨v, _⟩).mpr hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_ker : Module.finrank (ZMod 2) (LinearMap.ker π) = (hgpHX H₁ H₂).rank := by
    rw [eKer.finrank_eq, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hfin_range : Module.finrank (ZMod 2) (LinearMap.range π) =
      (n₁ - H₁.rank) * (n₂ - H₂.rank) + (r₁ - H₁.rank) * (r₂ - H₂.rank) := by
    rw [LinearMap.range_eq_top.mpr (hgpKunnethProj_surjective nf₁ nf₂), finrank_top,
      Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hfin_range, hfin_ker] at hrn
  rw [finrank_parityCheckCode_eq_sub H₁, finrank_parityCheckCode_eq_sub H₂,
    finrank_parityCheckCode_eq_sub H₁ᵀ, finrank_parityCheckCode_eq_sub H₂ᵀ,
    Matrix.rank_transpose, Matrix.rank_transpose]
  omega

/-- Unified codeword extraction for Tillich–Zémor Theorem 15: given `M * K₂ᵀ = K₁ᵀ * N` and
`x ∈ ker K₁` with `(x ᵥ* M) ⬝ᵥ y ≠ 0`, `u := x ᵥ* M` is a nonzero codeword of `K₂` with
`hammingNorm u ≤ hammingNorm (fun p => M p.1 p.2)`. -/
private theorem exists_codeword_of_mul_ne_zero {a b c d : ℕ}
    {K₁ : Matrix (Fin a) (Fin b) (ZMod 2)} {K₂ : Matrix (Fin c) (Fin d) (ZMod 2)}
    {M : Matrix (Fin b) (Fin d) (ZMod 2)} {N : Matrix (Fin a) (Fin c) (ZMod 2)}
    (hEq : M * K₂ᵀ = K₁ᵀ * N) {x : Fin b → ZMod 2} (hx : K₁ *ᵥ x = 0)
    {y : Fin d → ZMod 2} (hxy : (x ᵥ* M) ⬝ᵥ y ≠ 0) :
    ∃ u ∈ parityCheckCode K₂, u ≠ 0 ∧
      hammingNorm u ≤ hammingNorm (fun p : Fin b × Fin d => M p.1 p.2) := by
  let u : Fin d → ZMod 2 := x ᵥ* M
  have hu_ne : u ≠ 0 := fun h0 => hxy (by rw [show x ᵥ* M = u from rfl, h0, zero_dotProduct])
  have hu_mem : u ∈ parityCheckCode K₂ := by
    rw [mem_parityCheckCode]
    funext i
    have hstep : (K₂ *ᵥ u) i = (x ᵥ* (M * K₂ᵀ)) i := by
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, u, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hstep, hEq, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hx, Matrix.zero_vecMul]
  refine ⟨u, hu_mem, hu_ne, ?_⟩
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with huj
  · have hcol : (fun i => M i j) ≠ 0 := fun h0 => huj (by
      change ∑ i : Fin b, x i * M i j = 0
      exact Finset.sum_eq_zero fun i _ => by simp only [congrFun h0 i, Pi.zero_apply, mul_zero])
    exact Nat.succ_le_of_lt
      (by simpa only [hammingNorm, Finset.card_filter] using hammingNorm_pos_iff.mpr hcol)
  · exact Nat.zero_le _

/-- **Tillich–Zémor Theorem 15 (`Z`-check / `X`-logical distance)** ([TillichZemor2014],
Theorem 15): every nontrivial `X`-type logical vector `v ∈ ker H_Z \ im H_Xᵀ` (commuting with all
`Z`-checks `H_Z`; denoted `distZ` by check-matrix subscript) has Hamming weight at least the weight
of some nonzero codeword in either `parityCheckCode H₂` or `parityCheckCode H₁ᵀ`. -/
theorem hgp_distZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZ H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₂, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₁ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  obtain ⟨nf₁⟩ := exists_rankNormalForm H₁
  obtain ⟨nf₂⟩ := exists_rankNormalForm H₂
  set A := (hgpVecEquiv r₁ n₁ r₂ n₂ v).1
  set B := (hgpVecEquiv r₁ n₁ r₂ n₂ v).2
  have hkerAB : A * H₂ᵀ = H₁ᵀ * B := by
    have h0 := (mem_parityCheckCode_hgpHZ_iff H₁ H₂ v).mp hv
    ext i j
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun h0 i) j)
  have hnot := mt (mem_range_hgpHX_transpose_nf_iff nf₁ nf₂ hv).mpr hnt
  push Not at hnot
  by_cases hA22 : ∃ (j₁ : Fin n₁) (j₂ : Fin n₂), H₁.rank ≤ j₁.val ∧ H₂.rank ≤ j₂.val ∧
      (nfEquiv nf₁ nf₂ v).1 j₁ j₂ ≠ 0
  · rcases hA22 with ⟨j₁, j₂, hj₁, _, hne⟩
    have hxy : ((fun a => nf₁.Q.val a j₁) ᵥ* A) ⬝ᵥ (fun b => (nf₂.Q⁻¹).val j₂ b) ≠ 0 := by
      simpa only [nfEquiv_fst, Matrix.mul_apply, RankNormalForm.QT, unitsTranspose_val,
        unitsTranspose_inv_val, Matrix.transpose_apply, Matrix.vecMul, dotProduct] using hne
    obtain ⟨u, hu, hu0, hle⟩ := exists_codeword_of_mul_ne_zero hkerAB (nf₁.col_ker hj₁) hxy
    have hAwt : hammingNorm (fun p : Fin n₁ × Fin n₂ => A p.1 p.2) ≤ hammingNorm v := by
      have hAe : (fun p : Fin n₁ × Fin n₂ => A p.1 p.2) = fun p => v (.inl p) :=
        funext fun _ => hgpVecEquiv_apply_fst v _ _
      rw [hAe, hammingNorm_sum_type]
      exact Nat.le_add_right _ _
    exact Or.inl ⟨u, hu, hu0, hle.trans hAwt⟩
  · push Not at hA22
    rcases hnot hA22 with ⟨i₁, i₂, _, hi₂, hne⟩
    have hkerBA : Bᵀ * (H₁ᵀ)ᵀ = (H₂ᵀ)ᵀ * Aᵀ := by
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrArg Matrix.transpose hkerAB.symm
    have htr : (nfEquiv nf₁ nf₂ v).2 i₁ i₂ =
        ((fun b => nf₂.P.val i₂ b) ᵥ* Bᵀ) ⬝ᵥ (fun a => (nf₁.P⁻¹).val a i₁) := by
      simp only [nfEquiv_snd, Matrix.mul_apply, RankNormalForm.PT, unitsTranspose_val,
        unitsTranspose_inv_val, Matrix.transpose_apply, Matrix.vecMul, dotProduct, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    obtain ⟨w, hw, hw0, hle⟩ := exists_codeword_of_mul_ne_zero hkerBA
      (nf₂.transpose.col_ker (by simpa only [Matrix.rank_transpose] using hi₂)) (htr ▸ hne)
    have hBwt : hammingNorm (fun p : Fin r₂ × Fin r₁ => Bᵀ p.1 p.2) ≤ hammingNorm v := by
      have hBe : (fun p : Fin r₂ × Fin r₁ => Bᵀ p.1 p.2) =
          (fun p : Fin r₁ × Fin r₂ => v (.inr p)) ∘ Equiv.prodComm _ _ :=
        funext fun _ => hgpVecEquiv_apply_snd v _ _
      rw [hBe, hammingNorm_comp_equiv, hammingNorm_sum_type]
      exact Nat.le_add_left _ _
    exact Or.inr ⟨w, hw, hw0, hle.trans hBwt⟩

/-- **Tillich–Zémor Theorem 15 (`X`-check / `Z`-logical distance)** ([TillichZemor2014],
Theorem 15): every nontrivial `Z`-type logical vector `v ∈ ker H_X \ im H_Zᵀ` (commuting with all
`X`-checks `H_X`; denoted `distX` by check-matrix subscript) has Hamming weight at least the weight
of some nonzero codeword in either `parityCheckCode H₁` or `parityCheckCode H₂ᵀ`. -/
theorem hgp_distX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHX H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHZ H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₁, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₂ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  rw [hgpHX_eq_submatrix_hgpHZ, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHZ_eq_submatrix_hgpHX, mem_range_transpose_submatrix_equiv] at hnt
  simpa only [hammingNorm_comp_equiv] using hgp_distZ H₂ H₁ hv hnt

/-- Exact `𝔽₂` Künneth logical dimension formula for the `Fin`-indexed hypergraph product
([TillichZemor2014], Proposition 14). -/
theorem hgpFin_kunneth_finrank (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) - (hgpHXFin H₁ H₂).rank =
      Module.finrank (ZMod 2) (parityCheckCode H₁) *
        Module.finrank (ZMod 2) (parityCheckCode H₂) +
      Module.finrank (ZMod 2) (parityCheckCode H₁ᵀ) *
        Module.finrank (ZMod 2) (parityCheckCode H₂ᵀ) := by
  have hrankX : (hgpHXFin H₁ H₂).rank = (hgpHX H₁ H₂).rank :=
    Matrix.rank_submatrix (hgpHX H₁ H₂) finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm
  have hrankZ : (hgpHZFin H₁ H₂).rank = (hgpHZ H₁ H₂).rank :=
    Matrix.rank_submatrix (hgpHZ H₁ H₂) finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm
  have hker : Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) =
      Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) := by
    have h1 := finrank_parityCheckCode_add_rank (hgpHZFin H₁ H₂)
    have h2 := finrank_parityCheckCode_add_rank (hgpHZ H₁ H₂)
    rw [hrankZ, Fintype.card_fin] at h1
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin] at h2
    omega
  rw [hker, hrankX]
  exact hgp_kunneth_finrank H₁ H₂

/-- **Tillich–Zémor Theorem 15 (`Z`-check / `X`-logical distance, `Fin`-indexed)**
([TillichZemor2014], Theorem 15). -/
theorem hgpFin_distZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : Fin (n₁ * n₂ + r₁ * r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZFin H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHXFin H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₂, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₁ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  rw [hgpHZFin, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHXFin, mem_range_transpose_submatrix_equiv] at hnt
  simpa only [Equiv.symm_symm, hammingNorm_comp_equiv] using hgp_distZ H₁ H₂ hv hnt

/-- **Tillich–Zémor Theorem 15 (`X`-check / `Z`-logical distance, `Fin`-indexed)**
([TillichZemor2014], Theorem 15). -/
theorem hgpFin_distX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : Fin (n₁ * n₂ + r₁ * r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHXFin H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHZFin H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₁, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₂ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  rw [hgpHXFin, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHZFin, mem_range_transpose_submatrix_equiv] at hnt
  simpa only [Equiv.symm_symm, hammingNorm_comp_equiv] using hgp_distX H₁ H₂ hv hnt

/-- Full-row-rank self-product `Z`-check (`X`-logical) distance specialization: when
`parityCheckCode Hᵀ = ⊥` and every nonzero codeword of `parityCheckCode H` has weight at least `d`,
every nontrivial `X`-type logical `v ∈ ker H_Z \ im H_Xᵀ` of `(hgpHXFin H H, hgpHZFin H H)` has
weight at least `d`. -/
theorem hgpFin_self_distZ {r n d : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hfull : parityCheckCode Hᵀ = ⊥)
    (hd : ∀ u ∈ parityCheckCode H, u ≠ 0 → d ≤ hammingNorm u)
    {v : Fin (n * n + r * r) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZFin H H))
    (hnt : v ∉ LinearMap.range (hgpHXFin H H)ᵀ.mulVecLin) :
    d ≤ hammingNorm v := by
  rcases hgpFin_distZ H H hv hnt with ⟨u, hu, hu0, hle⟩ | ⟨w, hw, hw0, _⟩
  · exact (hd u hu hu0).trans hle
  · rw [hfull, Submodule.mem_bot] at hw
    exact absurd hw hw0

/-- Full-row-rank self-product `X`-check (`Z`-logical) distance specialization: when
`parityCheckCode Hᵀ = ⊥` and every nonzero codeword of `parityCheckCode H` has weight at least `d`,
every nontrivial `Z`-type logical `v ∈ ker H_X \ im H_Zᵀ` of `(hgpHXFin H H, hgpHZFin H H)` has
weight at least `d`. -/
theorem hgpFin_self_distX {r n d : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hfull : parityCheckCode Hᵀ = ⊥)
    (hd : ∀ u ∈ parityCheckCode H, u ≠ 0 → d ≤ hammingNorm u)
    {v : Fin (n * n + r * r) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHXFin H H))
    (hnt : v ∉ LinearMap.range (hgpHZFin H H)ᵀ.mulVecLin) :
    d ≤ hammingNorm v := by
  rcases hgpFin_distX H H hv hnt with ⟨u, hu, hu0, hle⟩ | ⟨w, hw, hw0, _⟩
  · exact (hd u hu hu0).trans hle
  · rw [hfull, Submodule.mem_bot] at hw
    exact absurd hw hw0

end KunnethAndDistance

end Cslib.Code
