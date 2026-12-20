/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import CslibFrontier.Tactic.SumRing

/-!
# Darboux's Alternating-Matrix Normal Form

Congruence classification of alternating matrices over an arbitrary field `K` (including
characteristic `2`).

## Main results

* `IsAlternatingMat.congr`: congruence `Pᵀ * Ω * P` preserves the alternating property over any
  commutative ring.
* `darboux_alternating_normal_form`: every alternating `n × n` matrix over a field `K` is
  congruent to `darbouxNormalMat n r K` for some `2 * r ≤ n`.
* `isUnit_iff_congr_darbouxSympForm`: an alternating matrix over a field is invertible if and only
  if `n = 2 * m` and it is congruent to `darbouxSympForm m K`.
* `even_of_isUnit_isAlternatingMat`: every invertible alternating matrix over a field has even
  dimension.

## Implementation notes

The proof proceeds by strong induction on `n`: given a nonzero entry `Ω i₀ j₀`, a permutation and
diagonal scaling normalize the `(0, 1)` entry to `1`, a block upper-triangular congruence along
`trailingSplitEquiv : Fin 2 ⊕ Fin (n - 2) ≃ Fin n` decouples the leading hyperbolic plane `{0, 1}`
from `{2, ..., n - 1}`, the inductive normal form on the trailing `(n - 2) × (n - 2)` block lifts
via `reindex_blockDiag_congr`, and reindexing along `darbouxInsertEquiv` interleaves the leading
hyperbolic plane into contiguous Darboux coordinates.

## References

* G. Darboux, *Sur le problème de Pfaff*, Bull. Sci. Math. Astron. (1882).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators Matrix

universe u

section Congruence

variable {n : ℕ} {K : Type u} [CommRing K]

private lemma alternating_quad_eq_zero {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) (v : Fin n → K) :
    ∑ i : Fin n, ∑ j : Fin n, v i * Ω i j * v j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    rw [Finset.sum_add_distrib]
    have hdiag : v 0 * Ω 0 0 * v 0 = 0 := by
      rw [hΩ.diag_zero 0, mul_zero, zero_mul]
    have hrest : ∑ i : Fin n, ∑ j : Fin n, v i.succ * Ω i.succ j.succ * v j.succ = 0 :=
      ih ⟨fun i => hΩ.diag_zero i.succ, fun i j => hΩ.skew i.succ j.succ⟩ (fun i => v i.succ)
    have hcross : ∑ j : Fin n, v 0 * Ω 0 j.succ * v j.succ +
        ∑ i : Fin n, v i.succ * Ω i.succ 0 * v 0 = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hΩ.skew 0 i.succ]
      ring
    rw [hdiag, zero_add, hrest, add_zero, hcross]

/-- Congruence `Pᵀ * Ω * P` preserves the alternating matrix property over any commutative ring. -/
theorem IsAlternatingMat.congr {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω)
    (P : Matrix (Fin n) (Fin n) K) :
    IsAlternatingMat (P.transpose * Ω * P) where
  diag_zero i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hrew : ∑ k : Fin n, (∑ l : Fin n, P l i * Ω l k) * P k i =
        ∑ l : Fin n, ∑ k : Fin n, P l i * Ω l k * P k i := by
      sum_ring
    rw [hrew]
    exact alternating_quad_eq_zero hΩ (fun l => P l i)
  skew i j := by
    have hΩt : Ω.transpose = -Ω := Matrix.ext fun a b => hΩ.skew a b
    have ht : (P.transpose * Ω * P).transpose = -(P.transpose * Ω * P) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hΩt,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact congrFun (congrFun ht i) j

end Congruence

section ReorderAndElimination

private def darbouxPermUnit {n : ℕ} (K : Type u) [CommRing K]
    (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.of fun i j => if i = π j then 1 else 0
  inv := Matrix.of fun i j => if i = π⁻¹ j then 1 else 0
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Equiv.apply_symm_apply]
  inv_val := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Equiv.symm_apply_apply]

private lemma darbouxPermUnit_congr {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (Ω : Matrix (Fin n) (Fin n) K) :
    (darbouxPermUnit K π).val.transpose * Ω * (darbouxPermUnit K π).val = Ω.submatrix π π := by
  ext a b
  simp [darbouxPermUnit, Matrix.mul_apply]

/-- Split `Fin n` (`2 ≤ n`) into the leading pair `{0, 1}` and trailing `{2, ..., n - 1}`. -/
private def trailingSplitEquiv {n : ℕ} (hn : 2 ≤ n) : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma trailingSplitEquiv_inl_zero {n : ℕ} (hn : 2 ≤ n) :
    trailingSplitEquiv hn (Sum.inl 0) = ⟨0, by omega⟩ :=
  Fin.ext (by simp [trailingSplitEquiv])

private lemma trailingSplitEquiv_inl_one {n : ℕ} (hn : 2 ≤ n) :
    trailingSplitEquiv hn (Sum.inl 1) = ⟨1, by omega⟩ :=
  Fin.ext (by simp [trailingSplitEquiv])

/-- Equivalence inserting a leading hyperbolic plane `Fin 2` at coordinates `{0, r' + 1}` and
interleaving `Fin (n - 2)` around it to form `darbouxNormalMat n (r' + 1) K`. -/
private def darbouxInsertEquiv (n r' : ℕ) (hr : 2 * (r' + 1) ≤ n) :
    Fin 2 ⊕ Fin (n - 2) ≃ Fin n where
  toFun
    | Sum.inl i => if i.val = 0 then ⟨0, by omega⟩ else ⟨r' + 1, by omega⟩
    | Sum.inr k => if h : k.val < r' then ⟨k.val + 1, by omega⟩ else ⟨k.val + 2, by omega⟩
  invFun a :=
    if h0 : a.val = 0 then Sum.inl 0
    else if h1 : a.val = r' + 1 then Sum.inl 1
    else if h2 : a.val < r' + 1 then Sum.inr ⟨a.val - 1, by omega⟩
    else Sum.inr ⟨a.val - 2, by omega⟩
  left_inv x := by
    rcases x with i | k
    · fin_cases i <;> simp
    · have := k.isLt
      by_cases hk : k.val < r'
      · simp only [hk, ↓reduceDIte]
        have h2 : k.val ≠ r' := by omega
        have h3 : k.val + 1 < r' + 1 := by omega
        simp [h2, h3]
      · simp only [hk, ↓reduceDIte]
        have h2 : k.val + 2 ≠ r' + 1 := by omega
        have h3 : ¬ k.val + 2 < r' + 1 := by omega
        simp [h2, h3]
  right_inv a := by
    have := a.isLt
    by_cases h0 : a.val = 0
    · simp [h0, Fin.ext_iff]
    · by_cases h1 : a.val = r' + 1
      · simp [h1, Fin.ext_iff]
      · by_cases h2 : a.val < r' + 1
        · have hlt : a.val - 1 < r' := by omega
          simp [h0, h1, h2, hlt, Fin.ext_iff]
          omega
        · have hge : ¬ a.val - 2 < r' := by omega
          simp [h0, h1, h2, hge, Fin.ext_iff]
          omega

private lemma darbouxNormalMat_submatrix_insert {n r' : ℕ} {K : Type u} [CommRing K]
    (hr : 2 * (r' + 1) ≤ n) :
    (darbouxNormalMat n (r' + 1) K).submatrix
        (darbouxInsertEquiv n r' hr) (darbouxInsertEquiv n r' hr) =
      Matrix.fromBlocks (darbouxSympForm 1 K) 0 0 (darbouxNormalMat (n - 2) r' K) := by
  ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp only [Matrix.submatrix_apply, darbouxInsertEquiv, Equiv.coe_fn_mk, darbouxNormalMat,
        darbouxSympForm, Matrix.of_apply, Matrix.fromBlocks_apply₁₁] <;>
      grind
  · have := j.isLt
    fin_cases i <;> by_cases hj : j.val < r' <;>
      simp only [Matrix.submatrix_apply, darbouxInsertEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte,
        darbouxNormalMat, darbouxSympForm, Matrix.of_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply] <;>
      grind
  · have := i.isLt
    fin_cases j <;> by_cases hi : i.val < r' <;>
      simp only [Matrix.submatrix_apply, darbouxInsertEquiv, Equiv.coe_fn_mk, hi, ↓reduceDIte,
        darbouxNormalMat, darbouxSympForm, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply] <;>
      grind
  · have := i.isLt
    have := j.isLt
    by_cases hi : i.val < r' <;> by_cases hj : j.val < r' <;>
      simp only [Matrix.submatrix_apply, darbouxInsertEquiv, Equiv.coe_fn_mk, hi, hj, ↓reduceDIte,
        darbouxNormalMat, darbouxSympForm, Matrix.of_apply, Matrix.fromBlocks_apply₂₂] <;>
      grind

end ReorderAndElimination

section FieldNormalForm

variable {K : Type u} [Field K]

/-- Given a nonzero alternating matrix, conjugate by a permutation and diagonal scaling so that
entry `(0, 1)` equals `1`. -/
private lemma exists_pivot_one {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K} (hΩ : IsAlternatingMat Ω)
    {i₀ j₀ : Fin n} (hij₀ : Ω i₀ j₀ ≠ 0) :
    ∃ (hn2 : 2 ≤ n) (P₁ : Matrix.GeneralLinearGroup (Fin n) K),
      (P₁.val.transpose * Ω * P₁.val) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
  have hne₀ : i₀ ≠ j₀ := fun h => hij₀ (h ▸ hΩ.diag_zero i₀)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hi₀ := i₀.isLt
    have hj₀ := j₀.isLt
    exact hne₀ (Fin.ext (by omega))
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := Fin.ne_of_val_ne Nat.zero_ne_one
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap idx0 i₀
  have hj₁0 : σ₁ j₀ ≠ idx0 := fun h =>
    hne₀ (σ₁.injective (h.trans (Equiv.swap_apply_right ..).symm)).symm
  let π : Equiv.Perm (Fin n) := σ₁ * Equiv.swap idx1 (σ₁ j₀)
  have hπ0 : π idx0 = i₀ := by
    change σ₁ (Equiv.swap idx1 (σ₁ j₀) idx0) = i₀
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm, Equiv.swap_apply_left]
  have hπ1 : π idx1 = j₀ := by
    change σ₁ (Equiv.swap idx1 (σ₁ j₀) idx1) = j₀
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
  let D : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.diagonal fun k =>
      if k = idx1 then Units.mk0 (Ω i₀ j₀)⁻¹ (inv_ne_zero hij₀) else 1
  refine ⟨hn2, darbouxPermUnit K π * D, ?_⟩
  change ((darbouxPermUnit K π * D).val.transpose * Ω * (darbouxPermUnit K π * D).val)
    idx0 idx1 = 1
  have hassoc : (darbouxPermUnit K π * D).val.transpose * Ω * (darbouxPermUnit K π * D).val =
      D.val.transpose * ((darbouxPermUnit K π).val.transpose * Ω * (darbouxPermUnit K π).val) *
        D.val := by
    simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hassoc, darbouxPermUnit_congr]
  have hDval : D.val = Matrix.diagonal (fun k => if k = idx1 then (Ω i₀ j₀)⁻¹ else 1) := by
    ext a b
    simp only [D, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hDval, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [hπ0, hπ1, h01, mul_inv_cancel₀ hij₀]

/-- Given an alternating matrix `Ω₁` with `Ω₁ 0 1 = 1`, conjugate by a block upper-triangular
unipotent matrix to decouple the leading hyperbolic plane `{0, 1}` from `{2, ..., n - 1}`. -/
private lemma exists_hyperbolic_split {n : ℕ} (hn2 : 2 ≤ n) {Ω₁ : Matrix (Fin n) (Fin n) K}
    (hΩ₁ : IsAlternatingMat Ω₁) (h01_eq : Ω₁ ⟨0, by omega⟩ ⟨1, by omega⟩ = 1) :
    ∃ (E : Matrix.GeneralLinearGroup (Fin n) K) (Ω' : Matrix (Fin (n - 2)) (Fin (n - 2)) K),
      IsAlternatingMat Ω' ∧
      E.val.transpose * Ω₁ * E.val =
        (Matrix.fromBlocks (darbouxSympForm 1 K) 0 0 Ω').submatrix
          (trailingSplitEquiv hn2).symm (trailingSplitEquiv hn2).symm := by
  let e := trailingSplitEquiv hn2
  let J₂ := darbouxSympForm 1 K
  let M := Ω₁.submatrix e e
  let B := M.toBlocks₁₂
  let D := M.toBlocks₂₂
  have hM11 : M.toBlocks₁₁ = J₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, J₂, e, Matrix.toBlocks₁₁, trailingSplitEquiv_inl_zero, trailingSplitEquiv_inl_one,
        darbouxSympForm, hΩ₁.diag_zero, h01_eq, hΩ₁.skew ⟨0, by omega⟩ ⟨1, by omega⟩]
  have hM21 : M.toBlocks₂₁ = -B.transpose := by
    ext i j
    exact hΩ₁.skew (e (Sum.inl j)) (e (Sum.inr i))
  have hΩ₁_eq : Ω₁ = (Matrix.fromBlocks J₂ B (-B.transpose) D).submatrix e.symm e.symm := by
    rw [← hM11, ← hM21, Matrix.fromBlocks_toBlocks]
    simp [M]
  have hJ₂t : J₂.transpose = -J₂ :=
    Matrix.ext fun a b => (darbouxSympForm_isAlternating 1 K).skew a b
  have hJ₂sq : J₂ * J₂ = -1 := darbouxSympForm_mul_self 1 K
  let E : Matrix.GeneralLinearGroup (Fin n) K :=
    { val := (Matrix.fromBlocks 1 (J₂ * B) 0 1).submatrix e.symm e.symm
      inv := (Matrix.fromBlocks 1 (-(J₂ * B)) 0 1).submatrix e.symm e.symm
      val_inv := by
        simp [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      inv_val := by
        simp [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one] }
  have hcongr : E.val.transpose * Ω₁ * E.val =
      (Matrix.fromBlocks J₂ 0 0 (D - B.transpose * J₂ * B)).submatrix e.symm e.symm := by
    conv_lhs => rw [hΩ₁_eq]
    simp only [E, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.transpose_mul, hJ₂t, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.neg_mul, Matrix.mul_neg, add_zero]
    congr 1
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc B.transpose J₂ J₂, hJ₂sq, Matrix.mul_neg,
      Matrix.mul_one, neg_neg, add_neg_cancel, neg_zero, add_zero, Matrix.neg_mul, Matrix.one_mul,
      neg_add_cancel, Matrix.zero_mul, zero_add]
    congr 1
    rw [sub_eq_add_neg, add_comm]
  have hΩ'_alt : IsAlternatingMat (D - B.transpose * J₂ * B) := by
    have hEalt := hΩ₁.congr E.val
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · simpa [hcongr] using hEalt.diag_zero (e (Sum.inr i))
    · simpa [hcongr] using hEalt.skew (e (Sum.inr i)) (e (Sum.inr j))
  exact ⟨E, D - B.transpose * J₂ * B, hΩ'_alt, hcongr⟩

/-- G. Darboux's alternating-matrix normal form (1882) over every field `K` (including `ZMod 2`):
every alternating matrix is congruent to `darbouxNormalMat n r K` for some `2 * r ≤ n`. -/
theorem darboux_alternating_normal_form {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) :
    ∃ (r : ℕ) (P : Matrix.GeneralLinearGroup (Fin n) K),
      2 * r ≤ n ∧ P.val.transpose * Ω * P.val = darbouxNormalMat n r K := by
  revert Ω hΩ
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ω hΩ
    by_cases hzero : ∀ i j : Fin n, Ω i j = 0
    · refine ⟨0, 1, Nat.zero_le n, ?_⟩
      ext i j
      simp [hzero i j, darbouxNormalMat]
    · push Not at hzero
      obtain ⟨i₀, j₀, hij₀⟩ := hzero
      obtain ⟨hn2, P₁, hΩ₁_01⟩ := exists_pivot_one hΩ hij₀
      obtain ⟨E, Ω', hΩ'_alt, hΩ₂⟩ := exists_hyperbolic_split hn2 (hΩ.congr P₁.val) hΩ₁_01
      obtain ⟨r', Q', hr', hQ'⟩ := ih (n - 2) (by omega) hΩ'_alt
      let e := trailingSplitEquiv hn2
      let Q : Matrix.GeneralLinearGroup (Fin n) K :=
        { val := (Matrix.fromBlocks 1 0 0 Q'.val).submatrix e.symm e.symm
          inv := (Matrix.fromBlocks 1 0 0 Q'.inv).submatrix e.symm e.symm
          val_inv := by
            rw [reindex_blockDiag_mul, Matrix.one_mul, Q'.val_inv, Matrix.fromBlocks_one,
              Matrix.submatrix_one_equiv]
          inv_val := by
            rw [reindex_blockDiag_mul, Matrix.one_mul, Q'.inv_val, Matrix.fromBlocks_one,
              Matrix.submatrix_one_equiv] }
      have hr : 2 * (r' + 1) ≤ n := by omega
      let ρ : Equiv.Perm (Fin n) := (darbouxInsertEquiv n r' hr).symm.trans e
      let Ptot : Matrix.GeneralLinearGroup (Fin n) K := P₁ * E * Q * darbouxPermUnit K ρ
      refine ⟨r' + 1, Ptot, hr, ?_⟩
      have hΩ₃ : Q.val.transpose * (E.val.transpose * (P₁.val.transpose * Ω * P₁.val) * E.val) *
            Q.val =
          (Matrix.fromBlocks (darbouxSympForm 1 K) 0 0 (darbouxNormalMat (n - 2) r' K)).submatrix
            e.symm e.symm := by
        rw [hΩ₂, reindex_blockDiag_congr, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hQ']
      have htot : Ptot.val.transpose * Ω * Ptot.val =
          (darbouxPermUnit K ρ).val.transpose *
            (Q.val.transpose * (E.val.transpose * (P₁.val.transpose * Ω * P₁.val) * E.val) *
              Q.val) * (darbouxPermUnit K ρ).val := by
        simp only [Ptot, Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [htot, hΩ₃, darbouxPermUnit_congr, Matrix.submatrix_submatrix]
      have hcomp : e.symm ∘ ρ = (darbouxInsertEquiv n r' hr).symm := by
        ext x
        simp [ρ]
      rw [hcomp, ← darbouxNormalMat_submatrix_insert hr, Matrix.submatrix_submatrix,
        Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- An alternating matrix over a field is invertible if and only if its dimension is even (`n = 2m`)
and it is congruent to the standard Darboux symplectic form `darbouxSympForm m K`. -/
theorem isUnit_iff_congr_darbouxSympForm {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) :
    IsUnit Ω ↔
      ∃ (m : ℕ) (hm : n = 2 * m) (P : Matrix.GeneralLinearGroup (Fin n) K),
        P.val.transpose * Ω * P.val =
          (darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm) := by
  obtain ⟨r, P, hr, hP⟩ := darboux_alternating_normal_form hΩ
  constructor
  · intro hu
    have hdet_ne : (darbouxNormalMat n r K).det ≠ 0 := by
      rw [← hP, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hPdet : P.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit |>.ne_zero
      have hΩdet : Ω.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det Ω).mp hu |>.ne_zero
      exact mul_ne_zero (mul_ne_zero hPdet hΩdet) hPdet
    have hnr : n = 2 * r := by
      by_contra hne
      apply hdet_ne
      exact Matrix.det_eq_zero_of_row_eq_zero ⟨2 * r, by omega⟩ fun j => by
        simp [darbouxNormalMat]
    refine ⟨r, hnr, P, ?_⟩
    rw [hP]
    ext i j
    have hi : i.val < 2 * r := by omega
    have hj : j.val < 2 * r := by omega
    simp [darbouxNormalMat, darbouxSympForm, hi, hj]
  · rintro ⟨m, hm, Q, hQ⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hΩ0
    have hdet0 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 0 := by
      rw [← hQ, Matrix.det_mul, Matrix.det_mul, hΩ0, mul_zero, zero_mul]
    have hdet1 : ((darbouxSympForm m K).submatrix (Fin.cast hm) (Fin.cast hm)).det = 1 := by
      change ((darbouxSympForm m K).submatrix (finCongr hm) (finCongr hm)).det = 1
      rw [Matrix.det_submatrix_equiv_self (finCongr hm), darbouxSympForm_det]
    exact zero_ne_one (hdet0.symm.trans hdet1)

/-- Every invertible alternating matrix over a field has even dimension. -/
theorem even_of_isUnit_isAlternatingMat {n : ℕ} {Ω : Matrix (Fin n) (Fin n) K}
    (hΩ : IsAlternatingMat Ω) (hu : IsUnit Ω) : Even n := by
  obtain ⟨m, hm, _, _⟩ := (isUnit_iff_congr_darbouxSympForm hΩ).mp hu
  exact ⟨m, by omega⟩

end FieldNormalForm

end Cslib.GroupTheory.SymplecticPSLAndBruhat
