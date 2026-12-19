/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.Data.Hamming

/-!
# Hypergraph product parity-check matrices, CSS orthogonality, and LDPC weight bounds

Defines the Tillich–Zémor hypergraph product CSS parity-check matrices [TillichZemor2014]
[CalderbankShor1996] [Steane1996] (`Cslib.Code.hgpHX`, `Cslib.Code.hgpHZ`) and their `Fin`-indexed
realizations (`Cslib.Code.hgpHXFin`, `Cslib.Code.hgpHZFin`), and proves CSS orthogonality, row and
column LDPC weight bounds, and non-truncation rank inequalities.

## Main definitions

* `Cslib.Code.hgpHX`, `Cslib.Code.hgpHZ`: block-indexed hypergraph product parity-check matrices.
* `Cslib.Code.hgpQubitEquiv`, `Cslib.Code.hgpHXFin`, `Cslib.Code.hgpHZFin`: `Fin`-indexed
  hypergraph product matrices.

## Main results

* `Cslib.Code.hgpHX_mul_hgpHZ_transpose`, `Cslib.Code.hgpHXFin_mul_hgpHZFin_transpose`:
  CSS orthogonality `H_X * H_Zᵀ = 0`.
* `Cslib.Code.hammingNorm_hgpHX_row`, `Cslib.Code.hammingNorm_hgpHZ_row`,
  `Cslib.Code.hammingNorm_hgpHX_row_le`, `Cslib.Code.hammingNorm_hgpHZ_row_le`,
  `Cslib.Code.hammingNorm_hgpHX_col_le`, `Cslib.Code.hammingNorm_hgpHZ_col_le`,
  `Cslib.Code.hammingNorm_hgpHXFin_row_le`, `Cslib.Code.hammingNorm_hgpHZFin_row_le`,
  `Cslib.Code.hammingNorm_hgpHXFin_col_le`, `Cslib.Code.hammingNorm_hgpHZFin_col_le`:
  row and column LDPC weight bounds.
* `Cslib.Code.range_hgpHX_transpose_le_parityCheckCode_hgpHZ`,
  `Cslib.Code.hgp_rank_le_finrank_parityCheckCode`,
  `Cslib.Code.hgpFin_rank_le_finrank_parityCheckCode`: CSS containment and non-truncation bounds.

## References

* [J.-P. Tillich, G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*][TillichZemor2014]
* [A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
-/

public section

namespace Cslib.Code

open Matrix Finset

variable {r₁ n₁ r₂ n₂ : ℕ}

private theorem hammingNorm_prod_ite_left {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [Zero R] [DecidableEq R] (a₀ : α) (f : β → R) :
    hammingNorm (fun p : α × β => if p.1 = a₀ then f p.2 else 0) = hammingNorm f := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₀ (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (by simp)]
  simp only [↓reduceIte]

private theorem hammingNorm_prod_ite_right {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Zero R] [DecidableEq R] (b₀ : β) (f : α → R) :
    hammingNorm (fun p : α × β => if p.2 = b₀ then f p.1 else 0) = hammingNorm f := by
  rw [← hammingNorm_prod_ite_left b₀ f]
  exact Finset.card_equiv (Equiv.prodComm α β) (fun _ => by simp)

private theorem range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero
    {α β γ : Type*} [Fintype α] [Fintype γ]
    {HX : Matrix α γ (ZMod 2)} {HZ : Matrix β γ (ZMod 2)} (h : HX * HZᵀ = 0) :
    LinearMap.range HXᵀ.mulVecLin ≤ parityCheckCode HZ := by
  rintro v ⟨c, rfl⟩
  rw [mem_parityCheckCode]
  change HZ *ᵥ (HXᵀ *ᵥ c) = 0
  have h0 : HZ * HXᵀ = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose h
  rw [Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]

private theorem rank_le_finrank_parityCheckCode_of_mul_transpose_eq_zero
    {α β γ : Type*} [Finite α] [Fintype γ]
    {HX : Matrix α γ (ZMod 2)} {HZ : Matrix β γ (ZMod 2)} (h : HX * HZᵀ = 0) :
    HX.rank ≤ Module.finrank (ZMod 2) (parityCheckCode HZ) := by
  have := Fintype.ofFinite α
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  exact Submodule.finrank_mono (range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero h)

/-- X-check matrix `H_X = [H₁ ⊗ I_{n₂} | I_{r₁} ⊗ H₂ᵀ]` of the Tillich–Zémor hypergraph product
[TillichZemor2014]. -/
@[expose]
def hgpHX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin r₁ × Fin n₂) ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) (ZMod 2) :=
  Matrix.of fun (i₁, j₂') q =>
    match q with
    | .inl (j₁, j₂) => if j₂' = j₂ then H₁ i₁ j₁ else 0
    | .inr (i₁', i₂) => if i₁ = i₁' then H₂ i₂ j₂' else 0

/-- Z-check matrix `H_Z = [I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{r₂}]` of the Tillich–Zémor hypergraph product
[TillichZemor2014]. -/
@[expose]
def hgpHZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin n₁ × Fin r₂) ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) (ZMod 2) :=
  Matrix.of fun (j₁', i₂) q =>
    match q with
    | .inl (j₁, j₂) => if j₁' = j₁ then H₂ i₂ j₂ else 0
    | .inr (i₁, i₂') => if i₂ = i₂' then H₁ i₁ j₁' else 0

/-- Explicit `Fin`-reindexing of hypergraph product qubit coordinates. -/
@[expose]
def hgpQubitEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) ≃ Fin (n₁ * n₂ + r₁ * r₂) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- `Fin`-indexed X-check matrix of the Tillich–Zémor hypergraph product. -/
@[expose]
def hgpHXFin (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin (r₁ * n₂)) (Fin (n₁ * n₂ + r₁ * r₂)) (ZMod 2) :=
  (hgpHX H₁ H₂).submatrix finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm

/-- `Fin`-indexed Z-check matrix of the Tillich–Zémor hypergraph product. -/
@[expose]
def hgpHZFin (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin (n₁ * r₂)) (Fin (n₁ * n₂ + r₁ * r₂)) (ZMod 2) :=
  (hgpHZ H₁ H₂).submatrix finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm

/-- **CSS orthogonality** of the hypergraph product: `H_X * H_Zᵀ = 0` over `ZMod 2`. -/
theorem hgpHX_mul_hgpHZ_transpose (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0 := by
  ext ⟨i₁, j₂'⟩ ⟨j₁', i₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpHX, hgpHZ, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (H₂ i₂ j₂') (H₁ i₁ j₁')]
  exact CharTwo.add_eq_zero.mpr rfl

/-- **CSS orthogonality** of the `Fin`-indexed hypergraph product: `H_X * H_Zᵀ = 0`. -/
theorem hgpHXFin_mul_hgpHZFin_transpose (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHXFin H₁ H₂ * (hgpHZFin H₁ H₂)ᵀ = 0 := by
  rw [hgpHXFin, hgpHZFin, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    hgpHX_mul_hgpHZ_transpose]
  rfl

/-- Row weight of `hgpHX H₁ H₂` at `(i₁, j₂')` is
`hammingNorm (H₁ i₁) + hammingNorm (fun i₂ => H₂ i₂ j₂')`. -/
theorem hammingNorm_hgpHX_row (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (i₁ : Fin r₁) (j₂' : Fin n₂) :
    hammingNorm (hgpHX H₁ H₂ (i₁, j₂')) =
      hammingNorm (H₁ i₁) + hammingNorm (fun i₂ => H₂ i₂ j₂') := by
  rw [hammingNorm_sum_type]
  congr 1
  · simpa only [hgpHX, Matrix.of_apply, eq_comm] using hammingNorm_prod_ite_right j₂' (H₁ i₁)
  · simpa only [hgpHX, Matrix.of_apply, eq_comm] using
      hammingNorm_prod_ite_left i₁ (fun i₂ => H₂ i₂ j₂')

/-- Row weight bound for `hgpHX H₁ H₂`: `≤ w₁r + w₂c`. -/
theorem hammingNorm_hgpHX_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁r w₂c : ℕ}
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c) (i : Fin r₁ × Fin n₂) :
    hammingNorm (hgpHX H₁ H₂ i) ≤ w₁r + w₂c := by
  rw [hammingNorm_hgpHX_row]
  exact Nat.add_le_add (h₁ i.1) (h₂ i.2)

/-- Row weight of `hgpHZ H₁ H₂` at `(j₁', i₂)` is
`hammingNorm (H₂ i₂) + hammingNorm (fun i₁ => H₁ i₁ j₁')`. -/
theorem hammingNorm_hgpHZ_row (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (j₁' : Fin n₁) (i₂ : Fin r₂) :
    hammingNorm (hgpHZ H₁ H₂ (j₁', i₂)) =
      hammingNorm (H₂ i₂) + hammingNorm (fun i₁ => H₁ i₁ j₁') := by
  rw [hammingNorm_sum_type]
  congr 1
  · simpa only [hgpHZ, Matrix.of_apply, eq_comm] using hammingNorm_prod_ite_left j₁' (H₂ i₂)
  · simpa only [hgpHZ, Matrix.of_apply, eq_comm] using
      hammingNorm_prod_ite_right i₂ (fun i₁ => H₁ i₁ j₁')

/-- Row weight bound for `hgpHZ H₁ H₂`: `≤ w₂r + w₁c`. -/
theorem hammingNorm_hgpHZ_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂r w₁c : ℕ}
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c) (j : Fin n₁ × Fin r₂) :
    hammingNorm (hgpHZ H₁ H₂ j) ≤ w₂r + w₁c := by
  rw [hammingNorm_hgpHZ_row]
  exact Nat.add_le_add (h₂ j.2) (h₁ j.1)

/-- Column weight bound for `hgpHX H₁ H₂`: `≤ max w₁c w₂r`. -/
theorem hammingNorm_hgpHX_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁c w₂r : ℕ}
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c)
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (q : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) :
    hammingNorm (fun i => hgpHX H₁ H₂ i q) ≤ max w₁c w₂r := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁', i₂⟩
  · simpa only [hgpHX, Matrix.of_apply, hammingNorm_prod_ite_right j₂ (fun i₁ => H₁ i₁ j₁)] using
      (h₁ j₁).trans (le_max_left _ _)
  · simpa only [hgpHX, Matrix.of_apply, hammingNorm_prod_ite_left i₁' (H₂ i₂)] using
      (h₂ i₂).trans (le_max_right _ _)

/-- Column weight bound for `hgpHZ H₁ H₂`: `≤ max w₂c w₁r`. -/
theorem hammingNorm_hgpHZ_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂c w₁r : ℕ}
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c)
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (q : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) :
    hammingNorm (fun j => hgpHZ H₁ H₂ j q) ≤ max w₂c w₁r := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂'⟩
  · simpa only [hgpHZ, Matrix.of_apply, hammingNorm_prod_ite_left j₁ (fun i₂ => H₂ i₂ j₂)] using
      (h₂ j₂).trans (le_max_left _ _)
  · simpa only [hgpHZ, Matrix.of_apply, hammingNorm_prod_ite_right i₂' (H₁ i₁)] using
      (h₁ i₁).trans (le_max_right _ _)

/-- Row weight bound for `hgpHXFin H₁ H₂`: `≤ w₁r + w₂c`. -/
theorem hammingNorm_hgpHXFin_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁r w₂c : ℕ}
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c) (i : Fin (r₁ * n₂)) :
    hammingNorm (hgpHXFin H₁ H₂ i) ≤ w₁r + w₂c :=
  (Finset.card_equiv (hgpQubitEquiv r₁ n₁ r₂ n₂).symm (fun _ => by simp [hgpHXFin])).trans_le
    (hammingNorm_hgpHX_row_le H₁ H₂ h₁ h₂ (finProdFinEquiv.symm i))

/-- Row weight bound for `hgpHZFin H₁ H₂`: `≤ w₂r + w₁c`. -/
theorem hammingNorm_hgpHZFin_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂r w₁c : ℕ}
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c) (j : Fin (n₁ * r₂)) :
    hammingNorm (hgpHZFin H₁ H₂ j) ≤ w₂r + w₁c :=
  (Finset.card_equiv (hgpQubitEquiv r₁ n₁ r₂ n₂).symm (fun _ => by simp [hgpHZFin])).trans_le
    (hammingNorm_hgpHZ_row_le H₁ H₂ h₂ h₁ (finProdFinEquiv.symm j))

/-- Column weight bound for `hgpHXFin H₁ H₂`: `≤ max w₁c w₂r`. -/
theorem hammingNorm_hgpHXFin_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁c w₂r : ℕ}
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c)
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r) (q : Fin (n₁ * n₂ + r₁ * r₂)) :
    hammingNorm (fun i => hgpHXFin H₁ H₂ i q) ≤ max w₁c w₂r :=
  (Finset.card_equiv finProdFinEquiv.symm (fun _ => by simp [hgpHXFin])).trans_le
    (hammingNorm_hgpHX_col_le H₁ H₂ h₁ h₂ ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q))

/-- Column weight bound for `hgpHZFin H₁ H₂`: `≤ max w₂c w₁r`. -/
theorem hammingNorm_hgpHZFin_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂c w₁r : ℕ}
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c)
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r) (q : Fin (n₁ * n₂ + r₁ * r₂)) :
    hammingNorm (fun j => hgpHZFin H₁ H₂ j q) ≤ max w₂c w₁r :=
  (Finset.card_equiv finProdFinEquiv.symm (fun _ => by simp [hgpHZFin])).trans_le
    (hammingNorm_hgpHZ_col_le H₁ H₂ h₂ h₁ ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q))

/-- The X-check row space `range (hgpHX H₁ H₂)ᵀ.mulVecLin` is contained in
`parityCheckCode (hgpHZ H₁ H₂)`. -/
theorem range_hgpHX_transpose_le_parityCheckCode_hgpHZ
    (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ≤ parityCheckCode (hgpHZ H₁ H₂) :=
  range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero (hgpHX_mul_hgpHZ_transpose H₁ H₂)

/-- Non-truncation bound for the hypergraph product Künneth dimension:
`(hgpHX H₁ H₂).rank ≤ finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂))`. -/
theorem hgp_rank_le_finrank_parityCheckCode (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    (hgpHX H₁ H₂).rank ≤ Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) :=
  rank_le_finrank_parityCheckCode_of_mul_transpose_eq_zero (hgpHX_mul_hgpHZ_transpose H₁ H₂)

/-- Non-truncation bound for `Fin`-indexed hypergraph product Künneth dimension. -/
theorem hgpFin_rank_le_finrank_parityCheckCode (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    (hgpHXFin H₁ H₂).rank ≤ Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) :=
  rank_le_finrank_parityCheckCode_of_mul_transpose_eq_zero (hgpHXFin_mul_hgpHZFin_transpose H₁ H₂)

end Cslib.Code
