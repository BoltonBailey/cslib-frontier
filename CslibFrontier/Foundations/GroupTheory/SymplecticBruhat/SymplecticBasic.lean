/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup

import CslibFrontier.Tactic.SumRing

/-!
# Alternating Matrices, the Darboux Symplectic Form, `Sp_{2m}(K)`, and Transvections

Foundational definitions and basic algebraic identities for alternating matrices, the standard
`2m × 2m` Darboux symplectic form `darbouxSympForm m K`, the symplectic matrix group
`SympMatGroup m K` on contiguous `Fin (2 * m)` coordinates, and symplectic transvections
`sympTransvec`.

## Main definitions

* `IsAlternatingMat`: structure asserting zero diagonal and skew-symmetry (`Ω j i = -Ω i j`),
  valid in all characteristics including characteristic `2`.
* `darbouxSympForm`: standard `2m × 2m` Darboux symplectic matrix `[[0, I_m], [-I_m, 0]]`.
* `darbouxNormalMat`: canonical rank-`2r` degenerate Darboux normal-form matrix on `Fin n`.
* `sympFormPair`: alternating bilinear pairing `u ⬝ᵥ (darbouxSympForm m K *ᵥ v)`.
* `IsSympMatrix`: symplectic preservation predicate `Mᵀ * J * M = J`.
* `SympMatGroup`: symplectic group `Sp_{2m}(K)` as a subgroup of `GL_{2m}(K)`, together with its
  computable `Fintype` instance `instFintypeSympMatGroup`.
* `sympTransvecMat`, `sympTransvec`: symplectic transvection matrices and group elements.

## Main results

* `isSympMatrix_det_eq_one`: Cartan–Liouville theorem `M.det = 1` for every symplectic matrix over
  a commutative ring.
* `darbouxSympForm_isAlternating`, `darbouxSympForm_mul_self`, `darbouxSympForm_det`: core
  identities for the Darboux form.
* `sympTransvecMat_mulVec`, `sympTransvecMat_det`, `sympTransvec_add`, `sympTransvec_conj`:
  fundamental action, determinant, additivity, and conjugation laws for symplectic transvections.

## Implementation notes

The public symplectic API indexes `2m × 2m` matrices over contiguous `Fin (2 * m)` coordinates for
direct compatibility with `darbouxNormalMat`, `ProjSp`, and `Sp_4(𝔽_2) ≃* S_6`, bridging internally
to `Mathlib.LinearAlgebra.SymplecticGroup` via `darbouxEquiv : Fin m ⊕ Fin m ≃ Fin (2 * m)`.
All constructions are computable and avoid `Real`, `Complex`, and `noncomputable`.

## References

* G. Darboux, *Sur le problème de Pfaff*, Bull. Sci. Math. Astron. (1882).
* J. Dieudonné, *Sur les groupes classiques*, Hermann (1948).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators Matrix

universe u

/-- A square matrix `Ω` is alternating if its diagonal vanishes and `Ω j i = -Ω i j`.
Using an explicit zero-diagonal condition separates alternating from skew-symmetric matrices in
characteristic `2`. -/
structure IsAlternatingMat {n : ℕ} {K : Type u} [Ring K]
    (Ω : Matrix (Fin n) (Fin n) K) : Prop where
  /-- Every diagonal entry vanishes. -/
  diag_zero : ∀ i : Fin n, Ω i i = 0
  /-- Off-diagonal entries are skew-symmetric: `Ω j i = -Ω i j`. -/
  skew : ∀ i j : Fin n, Ω j i = -Ω i j

/-- Standard `2m × 2m` Darboux symplectic matrix `[[0, I_m], [-I_m, 0]]` over `K`. -/
@[expose] def darbouxSympForm (m : ℕ) (K : Type u) [Ring K] :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  Matrix.of fun i j =>
    if i.val + m = j.val then 1 else if j.val + m = i.val then -1 else 0

/-- Canonical degenerate Darboux normal-form matrix of rank `2 * r ≤ n`. -/
@[expose] def darbouxNormalMat (n r : ℕ) (K : Type u) [Ring K] :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if h : i.val < 2 * r ∧ j.val < 2 * r then
      darbouxSympForm r K ⟨i.val, h.left⟩ ⟨j.val, h.right⟩
    else 0

/-- Index equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)` bridging contiguous Darboux coordinates to
Mathlib's block `Matrix.symplecticGroup`. -/
@[expose] def darbouxEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  finSumFinEquiv.trans (finCongr (Nat.two_mul m).symm)

@[simp]
lemma darbouxEquiv_inl {m : ℕ} (i : Fin m) :
    darbouxEquiv m (Sum.inl i) = ⟨i.val, by omega⟩ :=
  Fin.ext (by
    simp only [darbouxEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd])

@[simp]
lemma darbouxEquiv_inr {m : ℕ} (i : Fin m) :
    darbouxEquiv m (Sum.inr i) = ⟨m + i.val, by omega⟩ :=
  Fin.ext (by
    simp only [darbouxEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd])

/-- Split a sum over `Fin (2 * m)` into lower and upper halves of length `m`. -/
lemma fin_two_mul_sum {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (2 * m) → M) :
    ∑ i : Fin (2 * m), f i =
      ∑ j : Fin m, (f ⟨j.val, by omega⟩ + f ⟨j.val + m, by omega⟩) := by
  have h2m : 2 * m = m + m := Nat.two_mul m
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => congrArg f (Fin.ext ?_)
  simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, add_comm]

/-- The Darboux symplectic matrix `darbouxSympForm m K` is alternating over every ring `K`. -/
theorem darbouxSympForm_isAlternating (m : ℕ) (K : Type u) [Ring K] :
    IsAlternatingMat (darbouxSympForm m K) where
  diag_zero i := by
    have := i.isLt
    simp only [darbouxSympForm, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  skew i j := by
    simp only [darbouxSympForm, Matrix.of_apply]
    split_ifs <;> first | simp | omega

section BlockReindex

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  {K : Type u} [NonUnitalNonAssocSemiring K]

/-- Multiplying two block-diagonal matrices reindexed along `e : α ⊕ β ≃ γ` multiplies their
diagonal blocks independently. -/
theorem reindex_blockDiag_mul (e : α ⊕ β ≃ γ)
    (A₁ A₂ : Matrix α α K) (D₁ D₂ : Matrix β β K) :
    (Matrix.fromBlocks A₁ 0 0 D₁).submatrix e.symm e.symm *
      (Matrix.fromBlocks A₂ 0 0 D₂).submatrix e.symm e.symm =
      (Matrix.fromBlocks (A₁ * A₂) 0 0 (D₁ * D₂)).submatrix e.symm e.symm := by
  simp [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

/-- Congruence of a reindexed block-diagonal bilinear form by a reindexed block-diagonal matrix
acts independently on the two diagonal blocks. -/
theorem reindex_blockDiag_congr (e : α ⊕ β ≃ γ)
    (P : Matrix α α K) (Q : Matrix β β K) (J : Matrix α α K) (Ω : Matrix β β K) :
    ((Matrix.fromBlocks P 0 0 Q).submatrix e.symm e.symm).transpose *
      (Matrix.fromBlocks J 0 0 Ω).submatrix e.symm e.symm *
      (Matrix.fromBlocks P 0 0 Q).submatrix e.symm e.symm =
      (Matrix.fromBlocks (P.transpose * J * P) 0 0 (Q.transpose * Ω * Q)).submatrix
        e.symm e.symm := by
  simp only [Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    reindex_blockDiag_mul]

/-- Action of a reindexed block-diagonal matrix on a vector decomposes along `e : α ⊕ β ≃ γ`. -/
theorem reindex_blockDiag_mulVec (e : α ⊕ β ≃ γ)
    (A : Matrix α α K) (D : Matrix β β K) (v : γ → K) :
    (Matrix.fromBlocks A 0 0 D).submatrix e.symm e.symm *ᵥ v =
      Sum.elim (A *ᵥ (v ∘ e ∘ Sum.inl)) (D *ᵥ (v ∘ e ∘ Sum.inr)) ∘ e.symm := by
  rw [Matrix.submatrix_mulVec_equiv (Matrix.fromBlocks A 0 0 D) v e.symm e.symm, Equiv.symm_symm,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  rfl

end BlockReindex

section CommRing

variable {m : ℕ} {K : Type u} [CommRing K]

/-- Standard alternating bilinear pairing `u ⬝ᵥ (darbouxSympForm m K *ᵥ v)` on `Fin (2 * m) → K`. -/
@[expose] def sympFormPair (u v : Fin (2 * m) → K) : K :=
  u ⬝ᵥ (darbouxSympForm m K *ᵥ v)

/-- Symplectic matrix predicate `Mᵀ * darbouxSympForm m K * M = darbouxSympForm m K`. -/
@[expose] def IsSympMatrix (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Prop :=
  M.transpose * darbouxSympForm m K * M = darbouxSympForm m K

private lemma darbouxSympForm_submatrix (m : ℕ) (K : Type u) [CommRing K] :
    (darbouxSympForm m K).submatrix (darbouxEquiv m) (darbouxEquiv m) = -Matrix.J (Fin m) K := by
  ext (i | i) (j | j) <;> (
    have := i.isLt
    have := j.isLt
    simp only [Matrix.submatrix_apply, darbouxEquiv_inl, darbouxEquiv_inr, darbouxSympForm,
      Matrix.of_apply, Matrix.neg_apply, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp)

/-- Membership in `IsSympMatrix` corresponds to Mathlib's `Matrix.symplecticGroup` under
`darbouxEquiv`. -/
lemma isSympMatrix_iff_mem_symplecticGroup (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    IsSympMatrix M ↔
      M.submatrix (darbouxEquiv m) (darbouxEquiv m) ∈ Matrix.symplecticGroup (Fin m) K := by
  rw [IsSympMatrix, SymplecticGroup.mem_iff',
    ← (Matrix.reindex (darbouxEquiv m).symm (darbouxEquiv m).symm).injective.eq_iff,
    Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (darbouxEquiv m),
    ← Matrix.submatrix_mul_equiv _ _ _ (darbouxEquiv m),
    ← Matrix.transpose_submatrix, darbouxSympForm_submatrix, Matrix.mul_neg, Matrix.neg_mul,
    neg_inj]

/-- Cartan–Liouville determinant theorem: every symplectic matrix over a commutative ring has
`det = 1`. -/
theorem isSympMatrix_det_eq_one {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsSympMatrix M) :
    M.det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (darbouxEquiv m)]
  exact SymplecticGroup.det_eq_one ((isSympMatrix_iff_mem_symplecticGroup M).mp hM)

/-- Coordinate formula for multiplying a vector by the Darboux symplectic form. -/
lemma darbouxSympForm_mulVec_apply (u : Fin (2 * m) → K) (i : Fin (2 * m)) :
    (darbouxSympForm m K *ᵥ u) i =
      if h : i.val < m then u ⟨i.val + m, by omega⟩
      else -u ⟨i.val - m, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, darbouxSympForm, Matrix.of_apply]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i.val + m, by omega⟩]
    · simp
    · intro j _ hne
      have : i.val + m ≠ j.val ∧ j.val + m ≠ i.val := ⟨fun h => hne (Fin.ext h.symm), by omega⟩
      simp [this.1, this.2]
    · simp
  · rw [Finset.sum_eq_single ⟨i.val - m, by omega⟩]
    · have : i.val + m ≠ i.val - m ∧ i.val - m + m = i.val := by omega
      simp [this.1, this.2]
    · intro j _ hne
      have : i.val + m ≠ j.val ∧ j.val + m ≠ i.val :=
        ⟨by omega, fun h => hne (Fin.ext (show j.val = i.val - m by omega))⟩
      simp [this.1, this.2]
    · simp

/-- Squaring the Darboux symplectic form gives `-1`. -/
@[simp]
theorem darbouxSympForm_mul_self (m : ℕ) (K : Type u) [CommRing K] :
    darbouxSympForm m K * darbouxSympForm m K = -1 := by
  apply (Matrix.reindex (darbouxEquiv m).symm (darbouxEquiv m).symm).injective
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (darbouxEquiv m), darbouxSympForm_submatrix,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.J_squared]
  ext x y
  simp [Matrix.one_apply]

/-- The Darboux symplectic form has determinant `1`. -/
@[simp]
theorem darbouxSympForm_det (m : ℕ) (K : Type u) [CommRing K] :
    (darbouxSympForm m K).det = 1 := by
  rw [← Matrix.det_submatrix_equiv_self (darbouxEquiv m), darbouxSympForm_submatrix,
    Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]
  exact SymplecticGroup.det_eq_one (SymplecticGroup.J_mem (Fin m) K)

/-- The Darboux symplectic form is injective as a linear map (`J *ᵥ u = 0 ↔ u = 0`). -/
lemma darbouxSympForm_mulVec_eq_zero_iff (u : Fin (2 * m) → K) :
    darbouxSympForm m K *ᵥ u = 0 ↔ u = 0 := by
  refine ⟨fun h0 => ?_, fun h => by rw [h, Matrix.mulVec_zero]⟩
  have h1 := congrArg (darbouxSympForm m K *ᵥ ·) h0
  simpa only [Matrix.mulVec_mulVec, darbouxSympForm_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, neg_eq_zero] using h1

private lemma sympFormPair_eq_sum (u v : Fin (2 * m) → K) :
    sympFormPair u v =
      ∑ j : Fin m, (u ⟨j.val, by omega⟩ * v ⟨j.val + m, by omega⟩ -
        u ⟨j.val + m, by omega⟩ * v ⟨j.val, by omega⟩) := by
  simp only [sympFormPair, dotProduct]
  rw [fin_two_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj2 : ¬ j.val + m < m := by omega
  simp only [darbouxSympForm_mulVec_apply, j.isLt, hj2, ↓reduceDIte, mul_neg, sub_eq_add_neg,
    Nat.add_sub_cancel]

@[simp]
lemma sympFormPair_self (u : Fin (2 * m) → K) : sympFormPair u u = 0 := by
  rw [sympFormPair_eq_sum]
  exact Finset.sum_eq_zero fun j _ => by ring

lemma sympFormPair_antisymm (u v : Fin (2 * m) → K) : sympFormPair u v = -sympFormPair v u := by
  sum_ring [sympFormPair_eq_sum]

lemma sympFormPair_add_left (u₁ u₂ v : Fin (2 * m) → K) :
    sympFormPair (u₁ + u₂) v = sympFormPair u₁ v + sympFormPair u₂ v := by
  simp [sympFormPair, add_dotProduct]

lemma sympFormPair_add_right (u v₁ v₂ : Fin (2 * m) → K) :
    sympFormPair u (v₁ + v₂) = sympFormPair u v₁ + sympFormPair u v₂ := by
  simp [sympFormPair, Matrix.mulVec_add, dotProduct_add]

/-- Left scalar linearity of `sympFormPair`. -/
private lemma sympFormPair_smul_left (c : K) (u v : Fin (2 * m) → K) :
    sympFormPair (c • u) v = c * sympFormPair u v := by
  simp [sympFormPair, smul_dotProduct]

lemma sympFormPair_smul_right (c : K) (u v : Fin (2 * m) → K) :
    sympFormPair u (c • v) = c * sympFormPair u v := by
  simp [sympFormPair, Matrix.mulVec_smul, dotProduct_smul]

lemma sympFormPair_sub_right (u v₁ v₂ : Fin (2 * m) → K) :
    sympFormPair u (v₁ - v₂) = sympFormPair u v₁ - sympFormPair u v₂ := by
  rw [sub_eq_add_neg, sympFormPair_add_right, ← neg_one_smul K v₂, sympFormPair_smul_right]
  ring

lemma sympFormPair_mulVec {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : IsSympMatrix M)
    (u v : Fin (2 * m) → K) :
    sympFormPair (M *ᵥ u) (M *ᵥ v) = sympFormPair u v := by
  simp only [sympFormPair, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc M.transpose, hM]

/-- Pairing a standard basis vector `eᵢ` with `v` evaluates `(darbouxSympForm m K *ᵥ v) i`. -/
@[simp]
lemma sympFormPair_single_left (i : Fin (2 * m)) (v : Fin (2 * m) → K) :
    sympFormPair (Pi.single i 1) v = (darbouxSympForm m K *ᵥ v) i := by
  simp [sympFormPair, dotProduct, Pi.single_apply]

/-- Pairing `u` with a standard basis vector `eᵢ` evaluates `-(darbouxSympForm m K *ᵥ u) i`. -/
lemma sympFormPair_single_right (u : Fin (2 * m) → K) (i : Fin (2 * m)) :
    sympFormPair u (Pi.single i 1) = -(darbouxSympForm m K *ᵥ u) i := by
  rw [sympFormPair_antisymm, sympFormPair_single_left]

/-- A matrix is symplectic if and only if it preserves the alternating pairing `sympFormPair`. -/
private theorem isSympMatrix_iff_forall_sympFormPair (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    IsSympMatrix M ↔
      ∀ u v : Fin (2 * m) → K, sympFormPair (M *ᵥ u) (M *ᵥ v) = sympFormPair u v := by
  refine ⟨fun hM => sympFormPair_mulVec hM, fun h => ?_⟩
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  have heval (N : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
      Pi.single i (1 : K) ⬝ᵥ (N *ᵥ Pi.single j 1) = N i j := by
    simp [single_dotProduct]
  rw [← heval (M.transpose * darbouxSympForm m K * M), ← heval (darbouxSympForm m K)]
  simpa only [sympFormPair, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc] using hij

/-- Symplectic group `Sp_{2m}(K) := {g : GL_{2m}(K) | IsSympMatrix g.val}`. -/
def SympMatGroup (m : ℕ) (K : Type u) [CommRing K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin (2 * m)) K) where
  carrier := {g | IsSympMatrix g.val}
  one_mem' := by
    change IsSympMatrix (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    rw [isSympMatrix_iff_mem_symplecticGroup, Matrix.submatrix_one_equiv]
    exact one_mem _
  mul_mem' {a b} ha hb := by
    change IsSympMatrix (a.val * b.val)
    rw [isSympMatrix_iff_mem_symplecticGroup,
      ← Matrix.submatrix_mul_equiv _ _ _ (darbouxEquiv m)]
    exact mul_mem ((isSympMatrix_iff_mem_symplecticGroup a.val).mp ha)
      ((isSympMatrix_iff_mem_symplecticGroup b.val).mp hb)
  inv_mem' {a} ha := by
    change IsSympMatrix (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val
    rw [isSympMatrix_iff_mem_symplecticGroup]
    let g : Matrix.symplecticGroup (Fin m) K :=
      ⟨a.val.submatrix (darbouxEquiv m) (darbouxEquiv m),
        (isSympMatrix_iff_mem_symplecticGroup a.val).mp ha⟩
    have hmul : (a⁻¹ : Matrix.GeneralLinearGroup (Fin (2 * m)) K).val.submatrix
        (darbouxEquiv m) (darbouxEquiv m) * g.val = 1 := by
      rw [Matrix.submatrix_mul_equiv]
      change (a⁻¹ * a).val.submatrix (darbouxEquiv m) (darbouxEquiv m) = 1
      rw [inv_mul_cancel, Units.val_one, Matrix.submatrix_one_equiv]
    rw [left_inv_eq_right_inv hmul (congrArg Subtype.val (mul_inv_cancel g))]
    exact g⁻¹.property

/-- Membership characterization for `SympMatGroup`. -/
@[simp]
theorem mem_sympMatGroup_iff (h : Matrix.GeneralLinearGroup (Fin (2 * m)) K) :
    h ∈ SympMatGroup m K ↔ IsSympMatrix h.val :=
  Iff.rfl

/-- Every element of `SympMatGroup m K` has an underlying symplectic matrix. -/
lemma sympMatGroup_isSymp (g : SympMatGroup m K) : IsSympMatrix g.val.val :=
  (mem_sympMatGroup_iff g.val).mp g.property

private lemma sympMatrix_inv_mul_self {M : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hM : IsSympMatrix M) :
    (-darbouxSympForm m K * M.transpose * darbouxSympForm m K) * M = 1 := by
  calc
    (-darbouxSympForm m K * M.transpose * darbouxSympForm m K) * M
        = -(darbouxSympForm m K * (M.transpose * darbouxSympForm m K * M)) := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(darbouxSympForm m K * darbouxSympForm m K) := by rw [hM]
    _ = 1 := by rw [darbouxSympForm_mul_self, neg_neg]

/-- Computable unit constructor for any symplectic matrix using its explicit inverse
`-J * Mᵀ * J`. -/
def sympMatrixToUnit (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hM : IsSympMatrix M) :
    Matrix.GeneralLinearGroup (Fin (2 * m)) K :=
  { val := M
    inv := -darbouxSympForm m K * M.transpose * darbouxSympForm m K
    val_inv := mul_eq_one_comm.mp (sympMatrix_inv_mul_self hM)
    inv_val := sympMatrix_inv_mul_self hM }

@[simp]
lemma sympMatrixToUnit_val (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hM : IsSympMatrix M) :
    (sympMatrixToUnit M hM).val = M := by
  rfl

/-- Explicit computable `Fintype` instance on `SympMatGroup m F`. -/
instance instFintypeSympMatGroup (m : ℕ) (F : Type u) [CommRing F] [Fintype F] [DecidableEq F] :
    Fintype (SympMatGroup m F) :=
  letI : DecidablePred (IsSympMatrix (m := m) (K := F)) :=
    fun M => inferInstanceAs (Decidable (_ = _))
  Fintype.ofEquiv {M : Matrix (Fin (2 * m)) (Fin (2 * m)) F // IsSympMatrix M}
    { toFun := fun M => ⟨sympMatrixToUnit M.val M.property, by exact M.property⟩
      invFun := fun g => ⟨g.val.val, by exact g.property⟩
      left_inv := fun _ => Subtype.ext (sympMatrixToUnit_val _ _)
      right_inv := fun _ => Subtype.ext (Units.ext (sympMatrixToUnit_val _ _)) }

/-- Underlying matrix of a symplectic transvection `x ↦ x + (c * sympFormPair x u) • u`. -/
@[expose] def sympTransvecMat (u : Fin (2 * m) → K) (c : K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  1 + Matrix.of fun i j => c * u i * (darbouxSympForm m K *ᵥ u) j

/-- Action of a symplectic transvection matrix on a vector. -/
theorem sympTransvecMat_mulVec (u x : Fin (2 * m) → K) (c : K) :
    sympTransvecMat u c *ᵥ x = x + (c * sympFormPair x u) • u := by
  rw [sympTransvecMat, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  sum_ring [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    sympFormPair]

private lemma sympTransvecMat_mul_same (u : Fin (2 * m) → K) (c d : K) :
    sympTransvecMat u c * sympTransvecMat u d = sympTransvecMat u (c + d) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  simp only [sympTransvecMat_mulVec, sympFormPair_add_left, sympFormPair_smul_left,
    sympFormPair_self, mul_zero, add_zero, add_assoc, ← add_smul]
  congr 2
  ring

@[simp]
lemma sympTransvecMat_zero (u : Fin (2 * m) → K) : sympTransvecMat u 0 = 1 := by
  ext i j
  simp [sympTransvecMat]

private lemma sympTransvecMat_isSymp (u : Fin (2 * m) → K) (c : K) :
    IsSympMatrix (sympTransvecMat u c) := by
  rw [isSympMatrix_iff_forall_sympFormPair]
  intro x y
  simp only [sympTransvecMat_mulVec, sympFormPair_add_left, sympFormPair_add_right,
    sympFormPair_smul_left, sympFormPair_smul_right, sympFormPair_self, mul_zero, add_zero]
  rw [sympFormPair_antisymm u y]
  ring

/-- Every symplectic transvection matrix has determinant `1`. -/
@[simp]
theorem sympTransvecMat_det (u : Fin (2 * m) → K) (c : K) :
    (sympTransvecMat u c).det = 1 :=
  isSympMatrix_det_eq_one (sympTransvecMat_isSymp u c)

/-- Computable symplectic transvection `τ_{u, c} : SympMatGroup m K`. -/
def sympTransvec (u : Fin (2 * m) → K) (c : K) : SympMatGroup m K :=
  ⟨{ val := sympTransvecMat u c
     inv := sympTransvecMat u (-c)
     val_inv := by rw [sympTransvecMat_mul_same, add_neg_cancel, sympTransvecMat_zero]
     inv_val := by rw [sympTransvecMat_mul_same, neg_add_cancel, sympTransvecMat_zero] },
   sympTransvecMat_isSymp u c⟩

/-- Underlying matrix of `sympTransvec u c`. -/
@[simp]
theorem sympTransvec_val (u : Fin (2 * m) → K) (c : K) :
    (sympTransvec u c).val.val = sympTransvecMat u c := by
  rfl

/-- Additivity of symplectic transvections along a fixed direction `u`. -/
theorem sympTransvec_add (u : Fin (2 * m) → K) (c d : K) :
    sympTransvec u (c + d) = sympTransvec u c * sympTransvec u d := by
  apply Subtype.ext
  apply Units.ext
  exact (sympTransvecMat_mul_same u c d).symm

/-- Conjugation law for symplectic transvections in `Sp_{2m}(K)`. -/
theorem sympTransvec_conj (g : SympMatGroup m K) (u : Fin (2 * m) → K) (c : K) :
    g * sympTransvec u c * g⁻¹ = sympTransvec (g.val.val *ᵥ u) c := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply Units.ext
  change g.val.val * sympTransvecMat u c = sympTransvecMat (g.val.val *ᵥ u) c * g.val.val
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sympTransvecMat_mulVec,
    sympTransvecMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, sympFormPair_mulVec g.property]

/-- A symplectic transvection along `0` is the identity. -/
@[simp]
theorem sympTransvec_zero_vec (c : K) : sympTransvec (0 : Fin (2 * m) → K) c = 1 := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp [sympTransvecMat]

/-- A symplectic transvection with parameter `0` is the identity. -/
theorem sympTransvec_zero_coeff (u : Fin (2 * m) → K) : sympTransvec u 0 = 1 :=
  Subtype.ext <| Units.ext (sympTransvecMat_zero u)

/-- Scaling the direction vector of a symplectic transvection squares the scalar parameter. -/
theorem sympTransvec_smul (r : K) (u : Fin (2 * m) → K) (c : K) :
    sympTransvec (r • u) c = sympTransvec u (c * r * r) := by
  apply Subtype.ext
  apply Units.ext
  ext i j
  simp only [sympTransvec_val, sympTransvecMat, Matrix.add_apply, Matrix.of_apply, Pi.smul_apply,
    Matrix.mulVec_smul, smul_eq_mul]
  ring

end CommRing

end Cslib.GroupTheory.SymplecticPSLAndBruhat
