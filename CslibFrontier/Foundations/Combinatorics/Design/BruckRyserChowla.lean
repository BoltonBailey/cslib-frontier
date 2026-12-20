/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.NumberTheory.DirichletLegendreThreeSquares.TwoSquaresAndHermite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Block Designs, Schützenberger's Theorem, and Bruck–Ryser–Chowla

This module develops classical symmetric combinatorial design theory purely over `ℕ`, `ℤ`, and `ℚ`
(strictly without `Real`, enforced by `assert_not_exists Real`), universe-polymorphic across
independent finite point and block types `P, B : Type*`:

1. **Symmetric `(v, k, λ)` designs, Ryser duality, determinant, and Schützenberger (1949):**
   `{0, 1}` incidence matrix `designIncMatrix`, Ryser's duality theorem and parameter law
   `IsSymmetricDesign.mul_pred_and_dual`, exact Gram and square determinant formulas
   `IsSymmetricDesign.det_designIncMatrix_mul_transpose` and
   `IsSymmetricDesign.det_designIncMatrix_sq` (using Schur complements via
   `Matrix.det_one_add_replicateCol_mul_replicateRow` for all `1 ≤ v`), and Schützenberger's
   even-`v` square criterion `schutzenberger_isSquare_sub_of_even` (for all `1 ≤ v`).
2. **Elementary `ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) and projective plane nonexistence:**
   Lagrange four-square quaternion block-diagonalization and rational linear elimination yielding
   `bruck_ryser_chowla_odd` for every `Odd v` (without `Real` or Hasse–Minkowski), followed by the
   Bruck–Ryser projective plane theorem `bruck_ryser_projective_plane` and the infinite nonexistence
   family `not_isProjectivePlaneDesign_of_prime_three_mod_four` via
   `Cslib.NumberTheory.RamanujanSumsAndThreeSquares.fermat_euler_two_squares_iff`.

## Main definitions

* `Cslib.Combinatorics.Design.designIncMatrix`: `{0, 1}` point–block incidence matrix over a
  commutative ring.
* `Cslib.Combinatorics.Design.IsSymmetricDesign`: symmetric `(v, k, λ)` block design.
* `Cslib.Combinatorics.Design.IsProjectivePlaneDesign`: finite projective plane of order `n`,
  defined as a symmetric `(n² + n + 1, n + 1, 1)` design.

## Main results

* `Cslib.Combinatorics.Design.IsSymmetricDesign.mul_pred_and_dual`: Ryser's duality and parameter
  law `k (k - 1) = λ (v - 1)`.
* `Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_mul_transpose`,
  `Cslib.Combinatorics.Design.IsSymmetricDesign.det_designIncMatrix_sq`: exact Gram and square
  determinant formulas for symmetric design incidence matrices.
* `Cslib.Combinatorics.Design.schutzenberger_isSquare_sub_of_even`: Schützenberger's even-`v`
  square criterion.
* `Cslib.Combinatorics.Design.bruck_ryser_chowla_odd`: elementary `ℚ`/`ℤ` Bruck–Ryser–Chowla
  theorem for odd `v`.
* `Cslib.Combinatorics.Design.bruck_ryser_projective_plane`,
  `Cslib.Combinatorics.Design.not_isProjectivePlaneDesign_of_prime_three_mod_four`: Bruck–Ryser
  finite projective plane theorem and infinite prime-`3 mod 4` nonexistence family.

## References

* [R. H. Bruck and H. J. Ryser, *The nonexistence of certain finite projective
  planes*][BruckRyser1949].
* [M.-P. Schützenberger, *A non-existence theorem for an infinite family of symmetrical block
  designs*][Schutzenberger1949].
* [S. Chowla and H. J. Ryser, *Combinatorial problems*][ChowlaRyser1950].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Design

open scoped BigOperators Matrix

/-! ### 1. Symmetric `(v, k, λ)` designs, Ryser duality, determinant, & Schützenberger (1949) -/

/-- `{0, 1}` point–block incidence matrix over any commutative ring `R`. -/
@[expose] def designIncMatrix (R : Type*) [CommRing R] {P : Type*} {B : Type*}
    (inc : P → B → Bool) : Matrix P B R :=
  Matrix.of fun p b => if inc p b = true then 1 else 0

/-- A symmetric `(v, k, lam)` block design on finite types `P, B` (`|P| = |B| = v`, every block of
size `k`, every two distinct blocks meeting in `lam` points). -/
structure IsSymmetricDesign {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (v k lam : ℕ) : Prop where
  card_points : Fintype.card P = v
  card_blocks : Fintype.card B = v
  card_block : ∀ b : B, (Finset.univ.filter fun p : P => inc p b = true).card = k
  card_inter : ∀ b₁ b₂ : B, b₁ ≠ b₂ →
    (Finset.univ.filter fun p : P => inc p b₁ = true ∧ inc p b₂ = true).card = lam

/-- A finite projective plane of order `n` (`n ≥ 2` for nondegenerate planes): a symmetric
`(n² + n + 1, n + 1, 1)` block design. -/
@[expose] def IsProjectivePlaneDesign {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    (inc : P → B → Bool) (n : ℕ) : Prop :=
  IsSymmetricDesign inc (n ^ 2 + n + 1) (n + 1) 1

section MatrixHelpers

private def allOnes (ι : Type*) (R : Type*) [One R] : Matrix ι ι R :=
  Matrix.of fun _ _ => 1

private theorem allOnes_transpose (ι : Type*) (R : Type*) [One R] :
    (allOnes ι R).transpose = allOnes ι R := rfl

private theorem allOnes_mul_allOnes (ι : Type*) [Fintype ι] (R : Type*) [CommRing R] :
    allOnes ι R * allOnes ι R = (Fintype.card ι : R) • allOnes ι R := by
  ext i j
  simp [allOnes, Matrix.mul_apply]

private theorem sum_bool_mul_bool {α R : Type*} [Fintype α] [CommRing R] (f g : α → Bool) :
    (∑ x : α, (if f x = true then (1 : R) else 0) * (if g x = true then 1 else 0)) =
      ((Finset.univ.filter fun x : α => f x = true ∧ g x = true).card : R) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases f x <;> cases g x <;> simp

private theorem designIncMatrix_transpose_mul {R : Type*} [CommRing R]
    {P : Type*} {B : Type*} [Fintype P] [Fintype B] [DecidableEq B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam) :
    (designIncMatrix R inc).transpose * designIncMatrix R inc =
      ((k : R) - (lam : R)) • (1 : Matrix B B R) + (lam : R) • allOnes B R := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, designIncMatrix, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, smul_eq_mul,
    sum_bool_mul_bool]
  split_ifs with h
  · subst h
    simp [hD.card_block b₁]
  · simp [hD.card_inter b₁ b₂ h]

private theorem IsSymmetricDesign.reindex {P B P' B' : Type*}
    [Fintype P] [Fintype B] [Fintype P'] [Fintype B']
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (eP : P' ≃ P) (eB : B' ≃ B) :
    IsSymmetricDesign (fun p b => inc (eP p) (eB b)) v k lam where
  card_points := (Fintype.card_congr eP).trans hD.card_points
  card_blocks := (Fintype.card_congr eB).trans hD.card_blocks
  card_block b := (Finset.card_equiv eP fun _ => by simp).trans (hD.card_block (eB b))
  card_inter b₁ b₂ hne :=
    (Finset.card_equiv eP fun _ => by simp).trans
      (hD.card_inter (eB b₁) (eB b₂) (eB.injective.ne hne))

private theorem IsSymmetricDesign.k_le_v {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) : k ≤ v := by
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (hD.card_blocks.symm ▸ hv : 0 < Fintype.card B)
  exact (hD.card_block b₀ ▸ Finset.card_le_univ _).trans_eq hD.card_points

private theorem IsSymmetricDesign.lam_le_k_of_two_le {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv2 : 2 ≤ v) : lam ≤ k := by
  obtain ⟨b₁, b₂, hne⟩ :=
    Fintype.one_lt_card_iff.mp (hD.card_blocks.symm ▸ hv2 : 1 < Fintype.card B)
  rw [← hD.card_inter b₁ b₂ hne, ← hD.card_block b₁]
  exact Finset.card_le_card fun _ hp => by simp_all

private theorem det_smul_one_add_smul_allOnes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℕ} (hv : Fintype.card ι = v) (hv1 : 1 ≤ v) (a b : ℚ) :
    (a • (1 : Matrix ι ι ℚ) + b • allOnes ι ℚ).det =
      (a + (v : ℚ) * b) * a ^ (v - 1) := by
  by_cases ha : a = 0
  · subst ha
    rcases Nat.eq_or_lt_of_le hv1 with rfl | hv2
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      let _ : Unique ι := ⟨⟨i₀⟩, fun i => Fintype.card_le_one_iff.mp (by omega) i i₀⟩
      simp [Matrix.det_unique, allOnes]
    · obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
      have hrow : (b • allOnes ι ℚ) i₁ = (b • allOnes ι ℚ) i₂ := by
        ext
        simp [allOnes]
      rw [zero_smul, zero_add, Matrix.det_zero_of_row_eq hne hrow, zero_pow (by omega), mul_zero]
  · have hmap : a • (1 : Matrix ι ι ℚ) + b • allOnes ι ℚ =
        a • ((1 : Matrix ι ι ℚ) +
          Matrix.replicateCol Unit (fun _ : ι => a⁻¹ * b) *
            Matrix.replicateRow Unit (fun _ : ι => (1 : ℚ))) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnes, Matrix.of_apply,
        Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, smul_eq_mul,
        mul_one, Finset.univ_unique, Finset.sum_singleton]
      split_ifs <;> simp [mul_add, mul_inv_cancel_left₀ ha]
    rw [hmap, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hv]
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul]
    rw [show a ^ v = a * a ^ (v - 1) by rw [← pow_succ', Nat.sub_add_cancel hv1]]
    field_simp

end MatrixHelpers

/-- **Ryser's Duality & Parameter Law:** for `2 ≤ v` and `lam < k`, block regularity plus constant
block intersection force `k * (k - 1) = lam * (v - 1)`, `k < v`, and the full dual symmetric
design. -/
theorem IsSymmetricDesign.mul_pred_and_dual {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hv : 2 ≤ v) (hlt : lam < k) :
    k * (k - 1) = lam * (v - 1) ∧ k < v ∧
      IsSymmetricDesign (fun b p => inc p b) v k lam := by
  classical
  let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
  let inc' : B → B → Bool := fun b₁ b₂ => inc (e.symm b₁) b₂
  have hD' : IsSymmetricDesign inc' v k lam := hD.reindex e.symm (Equiv.refl B)
  let A : Matrix B B ℚ := designIncMatrix ℚ inc'
  let J : Matrix B B ℚ := allOnes B ℚ
  let a : ℚ := (k : ℚ) - (lam : ℚ)
  let d : ℚ := a + (v : ℚ) * (lam : ℚ)
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAtA : A.transpose * A = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J :=
    designIncMatrix_transpose_mul (R := ℚ) hD'
  have hJA : J * A = (k : ℚ) • J := by
    ext _ b₂
    simpa only [Matrix.mul_apply, J, allOnes, A, designIncMatrix, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, one_mul, mul_one, ← hD'.card_block b₂, Finset.card_filter,
      Nat.cast_sum] using Finset.sum_congr rfl fun p _ => by cases inc' p b₂ <;> simp
  have hA_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A <| isUnit_iff_ne_zero.mpr fun h0 => by
    have h := congrArg Matrix.det hAtA
    have ha_pos : 0 < a := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero,
      det_smul_one_add_smul_allOnes hD.card_blocks (by omega)] at h
    exact mul_ne_zero (by positivity) (pow_ne_zero _ ha_pos.ne') h.symm
  have hJA_inv : J * A⁻¹ = (k : ℚ)⁻¹ • J := by
    simpa only [Matrix.mul_assoc, hA_inv, Matrix.mul_one, Matrix.smul_mul, smul_smul,
      inv_mul_cancel₀ hk_ne, one_smul] using congrArg (fun M => (k : ℚ)⁻¹ • (M * A⁻¹)) hJA.symm
  have hAJ : A * J = (d / (k : ℚ)) • J := by
    have h1 : J * A.transpose = (d / (k : ℚ)) • J := by
      rw [← Matrix.mul_one (J * A.transpose), ← hA_inv, ← Matrix.mul_assoc,
        Matrix.mul_assoc J A.transpose A, hAtA, mul_add, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, allOnes_mul_allOnes, hD.card_blocks, smul_smul, ← add_smul,
        mul_comm (lam : ℚ), Matrix.smul_mul, hJA_inv, smul_smul, div_eq_mul_inv]
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_smul, J,
      allOnes_transpose] using congrArg Matrix.transpose h1
  have hparamQ : d = (k : ℚ) ^ 2 := by
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (hD.card_blocks.symm ▸ by omega : 0 < Fintype.card B)
    have heq := congrArg (fun M : Matrix B B ℚ => M b₀ b₀) (Matrix.mul_assoc J A J)
    rw [hJA, hAJ, Matrix.mul_smul, Matrix.smul_mul, allOnes_mul_allOnes, hD.card_blocks] at heq
    simp only [Matrix.smul_apply, allOnes, Matrix.of_apply, smul_eq_mul, mul_one] at heq
    field_simp at heq
    nlinarith [Nat.cast_pos (α := ℚ).mpr (show 0 < v by omega)]
  have hparam : k * (k - 1) = lam * (v - 1) := Nat.cast_injective (R := ℚ) <| by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    linarith [hparamQ]
  have hkv : k < v := by
    nlinarith [Nat.sub_add_cancel (show 1 ≤ k by omega), Nat.sub_add_cancel (show 1 ≤ v by omega)]
  have hAAt : A * A.transpose = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J := by
    rw [← Matrix.mul_one (A * A.transpose), ← hA_inv, ← Matrix.mul_assoc,
      Matrix.mul_assoc A A.transpose A, hAtA, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAJ, hparamQ, sq,
      mul_div_cancel_right₀ _ hk_ne, ← hJA, Matrix.mul_assoc, hA_inv, Matrix.mul_one]
  have hAAt_pt (b₁ b₂ : B) :
      ((Finset.univ.filter fun b : B => inc' b₁ b = true ∧ inc' b₂ b = true).card : ℚ) =
        if b₁ = b₂ then (k : ℚ) else (lam : ℚ) := by
    have heq := congrArg (fun M : Matrix B B ℚ => M b₁ b₂) hAAt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, designIncMatrix, Matrix.of_apply,
      sum_bool_mul_bool, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, allOnes,
      smul_eq_mul, mul_one, a] at heq
    split_ifs at heq ⊢ <;> linarith
  refine ⟨hparam, hkv, ?_⟩
  simpa only [inc', Equiv.refl_apply, Equiv.symm_apply_apply] using
    (IsSymmetricDesign.mk (inc := fun b p => inc' p b) hD'.card_blocks hD'.card_points
      (fun p => Nat.cast_injective (by simpa only [and_self, ↓reduceIte] using hAAt_pt p p))
      (fun p₁ p₂ hne =>
        Nat.cast_injective (by simpa only [hne, ↓reduceIte] using hAAt_pt p₁ p₂))).reindex
      (Equiv.refl B) e

/-- **Exact Gram Incidence Determinant Law:** `(A * Aᵀ).det = k² * (k - lam)^(v - 1)` for arbitrary
finite point and block index types `P, B` whenever `1 ≤ v`. -/
theorem IsSymmetricDesign.det_designIncMatrix_mul_transpose {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] [DecidableEq P] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) :
    (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).det =
      (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  classical
  apply Int.cast_injective (α := ℚ)
  change (Int.castRingHom ℚ) _ = _
  rw [RingHom.map_det]
  have hmap : (Int.castRingHom ℚ).mapMatrix
      (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose) =
      designIncMatrix ℚ inc * (designIncMatrix ℚ inc).transpose := by
    ext p₁ p₂
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.transpose_apply, designIncMatrix, Matrix.of_apply, Int.coe_castRingHom,
      Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := ℚ)), Int.cast_one, Int.cast_zero]
  let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
  let A' : Matrix B B ℚ := (designIncMatrix ℚ inc).submatrix e.symm id
  rw [hmap, ← Matrix.det_submatrix_equiv_self e.symm,
    show (designIncMatrix ℚ inc * (designIncMatrix ℚ inc).transpose).submatrix e.symm e.symm =
        A' * A'.transpose by
      ext
      simp [A', Matrix.mul_apply],
    Matrix.det_mul, mul_comm, ← Matrix.det_mul,
    show A'.transpose * A' = (designIncMatrix ℚ inc).transpose * designIncMatrix ℚ inc by
      ext b₁ b₂
      simpa [A', Matrix.mul_apply] using
        Equiv.sum_comp e.symm fun p : P => designIncMatrix ℚ inc p b₁ * designIncMatrix ℚ inc p b₂,
    designIncMatrix_transpose_mul (R := ℚ) hD, det_smul_one_add_smul_allOnes hD.card_blocks hv]
  push_cast
  rcases Nat.eq_or_lt_of_le hv with rfl | hv2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hD.k_le_v hv) with rfl | rfl <;> simp
  · rcases Nat.eq_or_lt_of_le (hD.lam_le_k_of_two_le hv2) with rfl | hlt
    · simp [zero_pow (by omega : v - 1 ≠ 0)]
    · congr 1
      obtain ⟨hparam, _, _⟩ := hD.mul_pred_and_dual hv2 hlt
      have hQ := congrArg (Nat.cast (R := ℚ)) hparam
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hv, Nat.cast_one] at hQ
      linarith

/-- **Square Incidence Determinant Law:** `(det A)² = k² * (k - lam)^(v - 1)` when `P = B` and
`1 ≤ v`. -/
theorem IsSymmetricDesign.det_designIncMatrix_sq {P : Type*} [Fintype P] [DecidableEq P]
    {inc : P → P → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) :
    (designIncMatrix ℤ inc).det ^ 2 = (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  have h := hD.det_designIncMatrix_mul_transpose hv
  rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at h

/-- **Schützenberger's (1949) Even-`v` Theorem:** if a symmetric `(v, k, lam)` design exists with
`1 ≤ v` and `Even v`, then `k - lam` is a perfect square (since `Even v` and `1 ≤ v` force `2 ≤ v`,
so `lam ≤ k` and `k - lam` is exact). -/
theorem schutzenberger_isSquare_sub_of_even {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam)
    (hv : 1 ≤ v) (heven : Even v) :
    IsSquare (k - lam) := by
  by_cases hlt : lam < k
  · classical
    let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
    have hdet := (hD.reindex (Equiv.refl P) e).det_designIncMatrix_sq hv
    obtain ⟨m, hm⟩ := heven
    set n : ℕ := k - lam
    have hnat : (designIncMatrix ℤ fun p₁ p₂ => inc p₁ (e p₂)).det.natAbs ^ 2 =
        (k * n ^ (m - 1)) ^ 2 * n := Nat.cast_injective (R := ℤ) <| by
      simp only [Equiv.refl_apply, show v - 1 = 2 * (m - 1) + 1 by omega,
        ← Int.ofNat_sub hlt.le] at hdet
      push_cast
      rw [sq_abs, hdet, pow_succ (n : ℤ), mul_comm 2 (m - 1), pow_mul]
      ring
    have hb0 : 0 < k * n ^ (m - 1) := Nat.mul_pos (by omega) (pow_pos (by omega) _)
    obtain ⟨c, hc⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨n, hnat⟩
    refine ⟨c, Nat.eq_of_mul_eq_mul_left (pow_pos hb0 2) ?_⟩
    rw [← hnat, hc]
    ring
  · exact ⟨0, by omega⟩

/-! ### 2. Elementary `ℚ`/`ℤ` Bruck–Ryser–Chowla (1949/1950) & projective planes -/

section BRCHelpers

/-- Explicit `4 × 4` Lagrange quaternion similarity matrix `L * Lᵀ = (a²+b²+c²+d²) • 1`. -/
private def lagrangeFourSqMatrix {R : Type*} [CommRing R] (a b c d : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

private theorem lagrangeFourSqMatrix_mul_transpose {R : Type*} [CommRing R] (a b c d : R) :
    lagrangeFourSqMatrix a b c d * (lagrangeFourSqMatrix a b c d).transpose =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lagrangeFourSqMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private theorem sum_sq_lagrange_mulVec {a b c d n : ℚ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) (hn0 : n ≠ 0) (y : Fin 4 → ℚ) :
    n * ∑ j : Fin 4, (n⁻¹ • ((lagrangeFourSqMatrix a b c d).transpose *ᵥ y)) j ^ 2 =
      ∑ j : Fin 4, y j ^ 2 := by
  let H := lagrangeFourSqMatrix a b c d
  have hdot (w : Fin 4 → ℚ) : ∑ j : Fin 4, w j ^ 2 = dotProduct w w := by simp [dotProduct, sq]
  rw [hdot, hdot, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    lagrangeFourSqMatrix_mul_transpose, hn, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_dotProduct, smul_eq_mul]
  field_simp

private def lagrangeBlockDiag (H : Matrix (Fin 4) (Fin 4) ℚ) (n : ℚ) (m : ℕ) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) ℚ :=
  Matrix.of fun j k =>
    if k.val / 4 = j.val / 4 then
      n⁻¹ * H ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    else 0

private theorem sum_sq_lagrangeBlockDiag {a b c d n : ℚ}
    (hn : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) (hn0 : n ≠ 0) (m : ℕ) (y : Fin (4 * m) → ℚ) :
    n * ∑ i : Fin (4 * m), (lagrangeBlockDiag (lagrangeFourSqMatrix a b c d) n m *ᵥ y) i ^ 2 =
      ∑ i : Fin (4 * m), y i ^ 2 := by
  let H := lagrangeFourSqMatrix a b c d
  let eBlk : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun p => ⟨4 * p.1.val + p.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨_, _⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun _ => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp eBlk, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hpt (t : Fin 4) : (lagrangeBlockDiag H n m *ᵥ y) (eBlk (r, t)) =
      (n⁻¹ • (H.transpose *ᵥ fun s => y (eBlk (r, s)))) t := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type, Finset.sum_comm]
    have hdiv (r' : Fin m) (s : Fin 4) : (eBlk (r', s)).val / 4 = r'.val := by dsimp [eBlk]; omega
    have hmod (r' : Fin m) (s : Fin 4) : (eBlk (r', s)).val % 4 = s.val := by dsimp [eBlk]; omega
    simp only [lagrangeBlockDiag, Matrix.of_apply, hdiv, hmod, Fin.val_inj, Fin.eta,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, mul_assoc]
  simpa only [H, hpt] using sum_sq_lagrange_mulVec hn hn0 (fun s => y (eBlk (r, s)))

private theorem exists_linear_sq_cancel :
    ∀ (r : ℕ) (C : Matrix (Fin r) (Fin (r + 1)) ℚ),
      ∃ y : Fin (r + 1) → ℚ, y (Fin.last r) = 1 ∧
        ∀ i : Fin r, (C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2
  | 0, _ => ⟨fun _ => 1, rfl, fun i => Fin.elim0 i⟩
  | r + 1, C => by
    let c₀ : ℚ := C 0 0
    let s : ℚ := if c₀ = 1 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by
      dsimp only [s]
      split_ifs <;> norm_num
    have hden : s - c₀ ≠ 0 := by
      dsimp only [s]
      split_ifs with hc
      · rw [hc]
        norm_num
      · exact sub_ne_zero.mpr (Ne.symm hc)
    let coeff : Fin (r + 1) → ℚ := fun j => (s - c₀)⁻¹ * C 0 j.succ
    let C' : Matrix (Fin r) (Fin (r + 1)) ℚ :=
      Matrix.of fun i j => C i.succ 0 * coeff j + C i.succ j.succ
    obtain ⟨z, hz_last, hz_eq⟩ := exists_linear_sq_cancel r C'
    let y : Fin (r + 2) → ℚ := Fin.cons (α := fun _ => ℚ) (∑ j : Fin (r + 1), coeff j * z j) z
    refine ⟨y, by simpa only [y, ← Fin.succ_last, Fin.cons_succ] using hz_last,
      fun i => Fin.cases ?_ (fun i' => ?_) i⟩
    · have hrow0 : (C *ᵥ y) 0 = s * y 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp only [y, Fin.cons_zero, Fin.cons_succ]
        rw [show ∑ j : Fin (r + 1), C 0 j.succ * z j = (s - c₀) * ∑ j, coeff j * z j by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            dsimp only [coeff]
            rw [← mul_assoc, mul_inv_cancel_left₀ hden]]
        dsimp only [c₀]
        ring
      rw [hrow0, mul_pow, hs_sq, one_mul]
      rfl
    · rw [show (C *ᵥ y) i'.succ = (C' *ᵥ z) i' by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
        simp only [y, C', Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring, hz_eq i']
      rfl

private theorem clear_rat_triple {a b c : ℚ} (habc : (a, b, c) ≠ (0, 0, 0))
    {A B : ℤ} (heq : a ^ 2 = (A : ℚ) * b ^ 2 + (B : ℚ) * c ^ 2) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = A * y ^ 2 + B * z ^ 2 := by
  let D : ℕ := a.den * b.den * c.den
  have hD_ne : (D : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos).ne'
  have hclear (r : ℚ) (m : ℕ) (hm : D = r.den * m) :
      ((r.num * (m : ℤ) : ℤ) : ℚ) = (D : ℚ) * r := by
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num r]
    ring
  let x₀ : ℤ := a.num * (b.den * c.den : ℕ)
  let y₀ : ℤ := b.num * (a.den * c.den : ℕ)
  let z₀ : ℤ := c.num * (a.den * b.den : ℕ)
  have hx₀ : (x₀ : ℚ) = (D : ℚ) * a := hclear a (b.den * c.den) (mul_assoc _ _ _)
  have hy₀ : (y₀ : ℚ) = (D : ℚ) * b := hclear b (a.den * c.den) (by ring)
  have hz₀ : (z₀ : ℚ) = (D : ℚ) * c := hclear c (a.den * b.den) (by ring)
  have hZ0 : x₀ ^ 2 = A * y₀ ^ 2 + B * z₀ ^ 2 := Int.cast_injective (α := ℚ) <| by
    push_cast
    rw [hx₀, hy₀, hz₀]
    linear_combination (D : ℚ) ^ 2 * heq
  have hne0 : (x₀, y₀, z₀) ≠ (0, 0, 0) := fun h0 => by
    simp only [Prod.mk.injEq] at h0
    simp only [h0.1, h0.2.1, h0.2.2, Int.cast_zero, zero_eq_mul, hD_ne, false_or] at hx₀ hy₀ hz₀
    exact habc (by simp [hx₀, hy₀, hz₀])
  let g : ℕ := Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
    have h1 := Int.gcd_eq_zero_iff.mp hg0
    have h2 := Int.gcd_eq_zero_iff.mp (Int.ofNat.inj h1.2)
    exact hne0 (by simp [h1.1, h2.1, h2.2])
  obtain ⟨x, hx⟩ : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left x₀ (Int.gcd y₀ z₀ : ℤ)
  have hg_yz : (g : ℤ) ∣ (Int.gcd y₀ z₀ : ℤ) := Int.gcd_dvd_right x₀ (Int.gcd y₀ z₀ : ℤ)
  obtain ⟨y, hy⟩ := hg_yz.trans (Int.gcd_dvd_left y₀ z₀)
  obtain ⟨z, hz⟩ := hg_yz.trans (Int.gcd_dvd_right y₀ z₀)
  refine ⟨x, y, z, fun h0 => ?_, ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h0
    exact hne0 (by simp [hx, hy, hz, h0.1, h0.2.1, h0.2.2])
  · have hxyz : Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ) = g * Int.gcd x (Int.gcd y z : ℤ) := by
      rw [hx, hy, hz, Int.gcd_mul_left, Int.natAbs_natCast, Nat.cast_mul, Int.gcd_mul_left,
        Int.natAbs_natCast]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hxyz.symm.trans (mul_one g).symm)
  · refine mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')) ?_
    rw [hx, hy, hz] at hZ0
    linear_combination hZ0

private theorem exists_quadForm_of_isSymmetricDesign {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] {inc : P → B → Bool} {v k lam w : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hlt : lam < k) (hvw : v = w) :
    ∃ A : Matrix (Fin w) (Fin w) ℚ, ∀ x : Fin w → ℚ,
      ∑ i : Fin w, (A *ᵥ x) i ^ 2 =
        ((k - lam : ℕ) : ℚ) * ∑ i : Fin w, x i ^ 2 + (lam : ℚ) * (∑ i : Fin w, x i) ^ 2 := by
  classical
  subst hvw
  let eP : P ≃ Fin v := Fintype.equivFinOfCardEq hD.card_points
  let eB : B ≃ Fin v := Fintype.equivFinOfCardEq hD.card_blocks
  let inc' : Fin v → Fin v → Bool := fun p b => inc (eP.symm p) (eB.symm b)
  refine ⟨designIncMatrix ℚ inc', fun x => ?_⟩
  have hAtA := designIncMatrix_transpose_mul (R := ℚ) (hD.reindex eP.symm eB.symm)
  rw [← Nat.cast_sub hlt.le] at hAtA
  have hdot (u : Fin v → ℚ) : ∑ i : Fin v, u i ^ 2 = dotProduct u u := by simp [dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAtA,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hdot]
  simp only [dotProduct, Matrix.mulVec, allOnes, Matrix.of_apply, one_mul, ← Finset.mul_sum, sq]

end BRCHelpers

/-- **Bruck–Ryser–Chowla Theorem (Bruck–Ryser 1949; Chowla–Ryser 1950):** elementary `ℚ`/`ℤ`
theorem (without `Real` or Hasse–Minkowski) returning a primitive nontrivial integer solution
`(x, y, z) ≠ (0, 0, 0)` to `x² = (k - lam) * y² + (-1)^((v - 1)/2) * lam * z²` whenever a
symmetric `(v, k, lam)` design exists with `Odd v`. -/
theorem bruck_ryser_chowla_odd {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {v k lam : ℕ} (hD : IsSymmetricDesign inc v k lam) (hodd : Odd v) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = ((k : ℤ) - (lam : ℤ)) * y ^ 2 + (-1 : ℤ) ^ ((v - 1) / 2) * (lam : ℤ) * z ^ 2 := by
  classical
  obtain ⟨q, hq⟩ := hodd
  rcases Nat.eq_or_lt_of_le (show 1 ≤ v by omega) with rfl | hv2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hD.k_le_v le_rfl) with rfl | rfl
    · exact ⟨0, 1, 1, by decide, by decide, by simp⟩
    · exact ⟨1, 1, 1, by decide, by decide, by simp⟩
  rcases Nat.eq_or_lt_of_le (hD.lam_le_k_of_two_le hv2) with rfl | hlt
  · exact ⟨0, 1, 0, by decide, by decide, by simp⟩
  set n : ℕ := k - lam
  rw [← Int.ofNat_sub hlt.le, show (v - 1) / 2 = q by omega]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a₀, b₀, c₀, d₀, h4sq⟩ := Nat.sum_four_squares n
  have h4sqQ : (a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2 + (c₀ : ℚ) ^ 2 + (d₀ : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast h4sq
  let H : Matrix (Fin 4) (Fin 4) ℚ := lagrangeFourSqMatrix a₀ b₀ c₀ d₀
  rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [Even.neg_one_pow ⟨m, hm⟩, one_mul]
    obtain ⟨A, hquad⟩ := exists_quadForm_of_isSymmetricDesign hD hlt (show v = 4 * m + 1 by omega)
    let Tblk := lagrangeBlockDiag H (n : ℚ) m
    let T : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℚ := Matrix.of fun j k =>
      Fin.lastCases (Fin.lastCases 1 (fun _ => 0) k) (fun j' => Fin.lastCases 0 (Tblk j') k) j
    obtain ⟨y, hy_last, hy_cancel⟩ := exists_linear_sq_cancel (4 * m)
      (Matrix.of fun i j => (A * T) i.castSucc j)
    have hT_last : (T *ᵥ y) (Fin.last (4 * m)) = y (Fin.last (4 * m)) := by
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hT_cast (i : Fin (4 * m)) :
        (T *ᵥ y) i.castSucc = (Tblk *ᵥ fun k => y k.castSucc) i := by
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hblock : (n : ℚ) * ∑ i : Fin (4 * m + 1), (T *ᵥ y) i ^ 2 =
        ∑ i : Fin (4 * m), y i.castSucc ^ 2 + (n : ℚ) * y (Fin.last (4 * m)) ^ 2 := by
      rw [Fin.sum_univ_castSucc, mul_add, hT_last]
      simpa only [hT_cast] using congrArg (· + (n : ℚ) * y (Fin.last (4 * m)) ^ 2)
        (sum_sq_lagrangeBlockDiag h4sqQ hn_ne m (fun k => y k.castSucc))
    have hquad_y := hquad (T *ᵥ y)
    have hcancel : ∑ i : Fin (4 * m), ((A * T) *ᵥ y) i.castSucc ^ 2 =
        ∑ i : Fin (4 * m), y i.castSucc ^ 2 := Finset.sum_congr rfl fun i _ => hy_cancel i
    rw [hblock, Matrix.mulVec_mulVec, Fin.sum_univ_castSucc, hcancel] at hquad_y
    refine clear_rat_triple (a := ((A * T) *ᵥ y) (Fin.last (4 * m)))
      (b := y (Fin.last (4 * m))) (c := ∑ i : Fin (4 * m + 1), (T *ᵥ y) i)
      (fun h0 => one_ne_zero (hy_last ▸ (Prod.mk.inj (Prod.mk.inj h0).2).1)) ?_
    push_cast
    linarith
  · rw [Odd.neg_one_pow ⟨m, hm⟩, neg_one_mul]
    obtain ⟨A, hquad⟩ := exists_quadForm_of_isSymmetricDesign hD hlt (show v = 4 * m + 3 by omega)
    let T : Matrix (Fin (4 * (m + 1))) (Fin (4 * (m + 1))) ℚ := lagrangeBlockDiag H (n : ℚ) (m + 1)
    let Ttop : Matrix (Fin (4 * m + 3)) (Fin (4 * (m + 1))) ℚ := Matrix.of fun i k => T i.castSucc k
    obtain ⟨y, hy_last, hy_cancel⟩ := exists_linear_sq_cancel (4 * m + 3) (A * Ttop)
    have hquad_y := hquad (Ttop *ᵥ y)
    rw [Matrix.mulVec_mulVec, Finset.sum_congr rfl fun i _ => hy_cancel i] at hquad_y
    have hfull : (n : ℚ) * ∑ i : Fin ((4 * m + 3) + 1), (T *ᵥ y) i ^ 2 =
        ∑ i : Fin ((4 * m + 3) + 1), y i ^ 2 := sum_sq_lagrangeBlockDiag h4sqQ hn_ne (m + 1) y
    rw [Fin.sum_univ_castSucc (n := 4 * m + 3), Fin.sum_univ_castSucc (n := 4 * m + 3),
      mul_add] at hfull
    change (n : ℚ) * ∑ i, (Ttop *ᵥ y) i ^ 2 + _ = _ at hfull
    refine clear_rat_triple (a := y (Fin.last (4 * m + 3)))
      (b := (T *ᵥ y) (Fin.last (4 * m + 3))) (c := ∑ i : Fin (4 * m + 3), (Ttop *ᵥ y) i)
      (fun h0 => one_ne_zero (hy_last ▸ (Prod.mk.inj h0).1)) ?_
    push_cast
    linarith

/-- **Bruck–Ryser (1949) Finite Projective Plane Theorem:** if a projective plane of order `n`
exists and `n % 4 = 1 ∨ n % 4 = 2`, then `n` is a sum of two squares in `ℕ`. -/
theorem bruck_ryser_projective_plane {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {n : ℕ} (hP : IsProjectivePlaneDesign inc n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have hodd : Odd (n ^ 2 + n + 1) := by
    simpa only [sq, mul_add, mul_one] using (Nat.even_mul_succ_self n).add_one
  obtain ⟨x, y, z, hne, _, heq⟩ := bruck_ryser_chowla_odd hP hodd
  have hhalf_odd : Odd ((n ^ 2 + n + 1 - 1) / 2) := by
    rw [Nat.add_sub_cancel]
    rcases hmod with h | h <;>
      [refine ⟨4 * (n / 4) ^ 2 + 3 * (n / 4), Nat.div_eq_of_eq_mul_left (by decide) ?_⟩;
        refine ⟨4 * (n / 4) ^ 2 + 5 * (n / 4) + 1, Nat.div_eq_of_eq_mul_left (by decide) ?_⟩] <;>
      nlinarith [Nat.div_add_mod n 4]
  rw [Odd.neg_one_pow hhalf_odd] at heq
  have hsq : x ^ 2 + z ^ 2 = y ^ 2 * (n : ℤ) := by
    push_cast at heq
    linarith
  have hy_ne : y ≠ 0 := fun hy0 => by
    subst hy0
    exact hne (by simp [show x = 0 by nlinarith, show z = 0 by nlinarith])
  have hnat : x.natAbs ^ 2 + z.natAbs ^ 2 = y.natAbs ^ 2 * n := Nat.cast_injective (R := ℤ) <| by
    push_cast
    simpa only [sq_abs] using hsq
  have hev := (Cslib.NumberTheory.RamanujanSumsAndThreeSquares.fermat_euler_two_squares_iff
    (y.natAbs ^ 2 * n)).mp ⟨x.natAbs, z.natAbs, hnat⟩
  obtain ⟨a, b, hab⟩ :=
    (Cslib.NumberTheory.RamanujanSumsAndThreeSquares.fermat_euler_two_squares_iff n).mpr
      fun p hp hp4 => by
    have hmul := hev p hp hp4
    rw [Nat.primeFactorsList_count_eq,
      Nat.factorization_mul (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hy_ne)) (by omega),
      add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul] at hmul
    rw [Nat.primeFactorsList_count_eq]
    exact (Nat.even_add.mp hmul).mp (even_two_mul _)
  exact ⟨a, b, hab.symm⟩

/-- Infinite Bruck–Ryser nonexistence family: no projective plane of order `n` exists when
`n % 4 = 1 ∨ n % 4 = 2` and a prime `p ≡ 3 (mod 4)` divides `n` to an odd multiplicity `e`. -/
theorem not_isProjectivePlaneDesign_of_prime_three_mod_four {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] (inc : P → B → Bool) {n p e : ℕ}
    (hmod : n % 4 = 1 ∨ n % 4 = 2) (hp : p.Prime) (hp4 : p % 4 = 3) (he : Odd e)
    (hdvd : p ^ e ∣ n) (hndvd : ¬ p ^ (e + 1) ∣ n) :
    ¬ IsProjectivePlaneDesign inc n := by
  intro hP
  obtain ⟨a, b, hab⟩ := bruck_ryser_projective_plane hP hmod
  have hev := (Cslib.NumberTheory.RamanujanSumsAndThreeSquares.fermat_euler_two_squares_iff n).mp
    ⟨a, b, hab.symm⟩ p hp hp4
  have hn0 : n ≠ 0 := by omega
  have hle : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
  have hlt : ¬ e + 1 ≤ n.factorization p := mt (hp.pow_dvd_iff_le_factorization hn0).mpr hndvd
  rw [Nat.primeFactorsList_count_eq, show n.factorization p = e by omega] at hev
  exact (Nat.not_even_iff_odd.mpr he) hev

/-! ### Non-vacuity and concrete exclusion witnesses -/

section Examples

private example : IsSymmetricDesign (fun i j : Fin 3 => decide (i ≠ j)) 3 2 1 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private example :
    IsProjectivePlaneDesign
      (fun p b : Fin 7 =>
        let d := (p - b).val
        d == 0 || d == 1 || d == 3) 2 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private example {P B : Type*} [Fintype P] [Fintype B] (inc : P → B → Bool) :
    ¬ IsSymmetricDesign inc 22 7 2 ∧ ¬ IsSymmetricDesign inc 34 12 4 ∧
      ¬ IsSymmetricDesign inc 46 10 2 := by
  have hnot (n : ℕ) (hn : n = 5 ∨ n = 8) : ¬ IsSquare n := fun ⟨r, hr⟩ => by
    have : r < 3 := by rcases hn with rfl | rfl <;> nlinarith
    interval_cases r <;> omega
  exact ⟨fun hD =>
      hnot 5 (Or.inl rfl) (schutzenberger_isSquare_sub_of_even hD (by decide) ⟨11, rfl⟩),
    fun hD => hnot 8 (Or.inr rfl) (schutzenberger_isSquare_sub_of_even hD (by decide) ⟨17, rfl⟩),
    fun hD => hnot 8 (Or.inr rfl) (schutzenberger_isSquare_sub_of_even hD (by decide) ⟨23, rfl⟩)⟩

private example {P B : Type*} [Fintype P] [Fintype B] (inc : P → B → Bool) :
    ¬ IsSymmetricDesign inc 29 8 2 ∧ ¬ IsSymmetricDesign inc 43 15 5 := by
  constructor
  · intro hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ := bruck_ryser_chowla_odd hD ⟨14, rfl⟩
    have h1 : x ^ 2 = 6 * y ^ 2 + 2 * z ^ 2 := by simpa using heq
    have hmod : (x : ZMod 3) ^ 2 = 2 * (z : ZMod 3) ^ 2 := by
      have h := congrArg (Int.cast (R := ZMod 3)) h1
      push_cast at h
      simpa [show (6 : ZMod 3) = 0 by decide] using h
    have hxz : (x : ZMod 3) = 0 ∧ (z : ZMod 3) = 0 :=
      (by decide : ∀ a b : ZMod 3, a ^ 2 = 2 * b ^ 2 → a = 0 ∧ b = 0) _ _ hmod
    obtain ⟨x', hx'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp hxz.1
    obtain ⟨z', hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).mp hxz.2
    rw [Nat.cast_ofNat] at hx' hz'
    subst hx' hz'
    have hy0 : (y : ZMod 3) = 0 := by
      have h2 : ((3 : ℕ) : ℤ) ∣ y ^ 2 := ⟨y ^ 2 - x' ^ 2 + 2 * z' ^ 2, by push_cast; linarith⟩
      have hy2 : (y : ZMod 3) ^ 2 = 0 := by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2) 3).mpr h2
      exact (by decide : ∀ c : ZMod 3, c ^ 2 = 0 → c = 0) _ hy2
    have hy3 : (3 : ℤ) ∣ y := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd y 3).mp hy0
    have h3 : 3 ∣ Int.gcd (3 * x') (Int.gcd y (3 * z') : ℤ) :=
      Int.dvd_gcd (dvd_mul_right 3 x') (Int.ofNat_dvd.mpr (Int.dvd_gcd hy3 (dvd_mul_right 3 z')))
    rw [hgcd] at h3
    omega
  · intro hD
    obtain ⟨x, y, z, _, hgcd, heq⟩ := bruck_ryser_chowla_odd hD ⟨21, rfl⟩
    have h1 : x ^ 2 = 10 * y ^ 2 - 5 * z ^ 2 := by
      rw [show (-1 : ℤ) ^ ((43 - 1) / 2) = -1 by decide] at heq
      norm_num at heq
      linarith
    have hx0 : (x : ZMod 5) = 0 := by
      have hx2 : (x : ZMod 5) ^ 2 = 0 := by
        have hd : ((5 : ℕ) : ℤ) ∣ x ^ 2 := ⟨2 * y ^ 2 - z ^ 2, by push_cast; linarith⟩
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2) 5).mpr hd
      exact (by decide : ∀ a : ZMod 5, a ^ 2 = 0 → a = 0) _ hx2
    obtain ⟨x', hx'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 5).mp hx0
    rw [Nat.cast_ofNat] at hx'
    subst hx'
    have hmod : 2 * (y : ZMod 5) ^ 2 - (z : ZMod 5) ^ 2 = 0 := by
      have h := congrArg (Int.cast (R := ZMod 5)) (show 2 * y ^ 2 - z ^ 2 = 5 * x' ^ 2 by linarith)
      push_cast at h
      simpa [show (5 : ZMod 5) = 0 by decide] using h
    have hyz : (y : ZMod 5) = 0 ∧ (z : ZMod 5) = 0 :=
      (by decide : ∀ b c : ZMod 5, 2 * b ^ 2 - c ^ 2 = 0 → b = 0 ∧ c = 0) _ _ hmod
    have hy5 : (5 : ℤ) ∣ y := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mp hyz.1
    have hz5 : (5 : ℤ) ∣ z := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).mp hyz.2
    have h5 : 5 ∣ Int.gcd (5 * x') (Int.gcd y z : ℤ) :=
      Int.dvd_gcd (dvd_mul_right 5 x') (Int.ofNat_dvd.mpr (Int.dvd_gcd hy5 hz5))
    rw [hgcd] at h5
    omega

private example {P B : Type*} [Fintype P] [Fintype B] (inc : P → B → Bool) :
    ¬ IsProjectivePlaneDesign inc 6 ∧ ¬ IsProjectivePlaneDesign inc 14 ∧
      ¬ IsProjectivePlaneDesign inc 21 ∧ ¬ IsProjectivePlaneDesign inc 22 :=
  ⟨not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide),
    not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 7) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide),
    not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 3) (e := 1)
      (Or.inl rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide),
    not_isProjectivePlaneDesign_of_prime_three_mod_four inc (p := 11) (e := 1)
      (Or.inr rfl) (by decide) rfl ⟨0, rfl⟩ (by decide) (by decide)⟩

end Examples

end Cslib.Combinatorics.Design
