/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.HypergraphProduct.Basic

/-!
# Internal Matrix-Pair and Submatrix Transport Helpers for Hypergraph Products

Internal infrastructure shared privately by the Künneth/distance analysis and the concrete
Tillich–Zémor family construction: Hamming-weight invariance under equivalences, submatrix
transport of parity-check codes and row spaces, matrix-pair coordinates `(A, B)`, and factor-swap
symmetry between `hgpHX` and `hgpHZ`.
-/

public section

namespace Cslib.Code.HypergraphProduct.Internal

open Matrix Finset Cslib.Code

/-- Reindexing coordinates by an equivalence preserves Hamming weight. -/
theorem hammingNorm_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [Zero α] [DecidableEq α] (e : ι' ≃ ι) (v : ι → α) :
    hammingNorm (v ∘ e) = hammingNorm v :=
  Finset.card_equiv e (fun _ => by simp)

/-- Transport of `parityCheckCode` across row/column reindexing equivalences. -/
theorem mem_parityCheckCode_submatrix_equiv {α β α' β' R : Type*}
    [Fintype β] [Fintype β'] [CommRing R] (M : Matrix α β R) (eR : α' ≃ α) (eC : β' ≃ β)
    (v : β' → R) :
    v ∈ parityCheckCode (M.submatrix eR eC) ↔ v ∘ eC.symm ∈ parityCheckCode M := by
  simp only [mem_parityCheckCode, Matrix.submatrix_mulVec_equiv]
  refine ⟨fun h => funext fun i => ?_, fun h => funext fun i' => ?_⟩
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun h (eR.symm i)
  · simp only [Function.comp_apply, h, Pi.zero_apply]

/-- Transport of `LinearMap.range Mᵀ.mulVecLin` across row/column reindexing equivalences. -/
theorem mem_range_transpose_submatrix_equiv {α β α' β' R : Type*}
    [Fintype α] [Fintype α'] [CommRing R] (M : Matrix α β R) (eR : α' ≃ α) (eC : β' ≃ β)
    (v : β' → R) :
    v ∈ LinearMap.range (M.submatrix eR eC)ᵀ.mulVecLin ↔
      v ∘ eC.symm ∈ LinearMap.range Mᵀ.mulVecLin := by
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mulVec_equiv]
  refine ⟨fun ⟨c, hc⟩ => ⟨c ∘ eR.symm, ?_⟩, fun ⟨c, hc⟩ => ⟨c ∘ eR, ?_⟩⟩
  · rw [← hc, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, hc, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]

section MatrixPair

variable {r₁ n₁ r₂ n₂ : ℕ}

/-- Linear equivalence identifying qubit vectors of a hypergraph product with pairs of binary
matrices `(A, B)`. -/
def hgpVecEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) → ZMod 2) ≃ₗ[ZMod 2]
      Matrix (Fin n₁) (Fin n₂) (ZMod 2) × Matrix (Fin r₁) (Fin r₂) (ZMod 2) where
  toFun v := (Matrix.of fun j₁ j₂ => v (.inl (j₁, j₂)), Matrix.of fun i₁ i₂ => v (.inr (i₁, i₂)))
  invFun p
    | .inl (j₁, j₂) => p.1 j₁ j₂
    | .inr (i₁, i₂) => p.2 i₁ i₂
  left_inv v := funext fun q => by rcases q with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨_, _⟩
    ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First block entry of `hgpVecEquiv`. -/
theorem hgpVecEquiv_apply_fst (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 j₁ j₂ = v (.inl (j₁, j₂)) := by rfl

/-- Second block entry of `hgpVecEquiv`. -/
theorem hgpVecEquiv_apply_snd (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (i₁ : Fin r₁) (i₂ : Fin r₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 i₁ i₂ = v (.inr (i₁, i₂)) := by rfl

/-- Left-block evaluation of `(hgpVecEquiv ...).symm`. -/
theorem hgpVecEquiv_symm_inl (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (B : Matrix (Fin r₁) (Fin r₂) (ZMod 2)) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, B) (.inl (j₁, j₂)) = A j₁ j₂ := by rfl

/-- Right-block evaluation of `(hgpVecEquiv ...).symm`. -/
theorem hgpVecEquiv_symm_inr (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (B : Matrix (Fin r₁) (Fin r₂) (ZMod 2)) (i₁ : Fin r₁) (i₂ : Fin r₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, B) (.inr (i₁, i₂)) = B i₁ i₂ := by rfl

/-- Characterization of `parityCheckCode (hgpHZ H₁ H₂)` in matrix-pair coordinates. -/
theorem mem_parityCheckCode_hgpHZ_iff (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ parityCheckCode (hgpHZ H₁ H₂) ↔
      (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 = 0 := by
  have heq (j₁ : Fin n₁) (i₂ : Fin r₂) :
      (hgpHZ H₁ H₂ *ᵥ v) (j₁, i₂) =
        ((hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2) j₁ i₂ := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHZ,
      Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hgpVecEquiv_apply_fst, hgpVecEquiv_apply_snd, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [mem_parityCheckCode, funext_iff, Prod.forall]
  simp only [Pi.zero_apply, heq]
  exact Matrix.ext_iff

/-- Characterization of `LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin` in matrix-pair coordinates. -/
theorem mem_range_hgpHX_transpose_iff (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ↔
      ∃ C : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
        hgpVecEquiv r₁ n₁ r₂ n₂ v = (H₁ᵀ * C, C * H₂ᵀ) := by
  have heq (C : Matrix (Fin r₁) (Fin n₂) (ZMod 2)) :
      hgpVecEquiv r₁ n₁ r₂ n₂ ((hgpHX H₁ H₂)ᵀ *ᵥ fun p => C p.1 p.2) = (H₁ᵀ * C, C * H₂ᵀ) := by
    apply Prod.ext
    · ext j₁ j₂
      simp only [hgpVecEquiv_apply_fst, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.transpose_apply, hgpHX, Matrix.of_apply, Matrix.mul_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · ext i₁ i₂
      simp only [hgpVecEquiv_apply_snd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.transpose_apply, hgpHX, Matrix.of_apply, Matrix.mul_apply, ite_mul, zero_mul,
        Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun ⟨c, hc⟩ => ⟨Matrix.of fun i j => c (i, j), ?_⟩,
    fun ⟨C, hC⟩ => ⟨fun p => C p.1 p.2, (hgpVecEquiv r₁ n₁ r₂ n₂).injective (hC ▸ heq C)⟩⟩
  rw [← hc]
  exact heq (Matrix.of fun i j => c (i, j))

/-- Qubit reindexing that swaps the two factors of a hypergraph product. -/
def hgpSwapEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) ≃ ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) :=
  Equiv.sumCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)

/-- Factor-swap identity expressing `hgpHX H₁ H₂` as a reindexing of `hgpHZ H₂ H₁`. -/
theorem hgpHX_eq_submatrix_hgpHZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHX H₁ H₂ =
      (hgpHZ H₂ H₁).submatrix (Equiv.prodComm _ _) (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨i₁, j₂'⟩ q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁', i₂⟩ <;>
    simp only [hgpHX, hgpHZ, hgpSwapEquiv, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- Factor-swap identity expressing `hgpHZ H₁ H₂` as a reindexing of `hgpHX H₂ H₁`. -/
theorem hgpHZ_eq_submatrix_hgpHX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHZ H₁ H₂ =
      (hgpHX H₂ H₁).submatrix (Equiv.prodComm _ _) (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨j₁', i₂⟩ q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂'⟩ <;>
    simp only [hgpHX, hgpHZ, hgpSwapEquiv, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

end MatrixPair

end Cslib.Code.HypergraphProduct.Internal
