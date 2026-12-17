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
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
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
  by_cases h : b₁ = b₂
  · subst h
    simp only [and_self, hD.card_block b₁, ↓reduceIte, mul_one, sub_add_cancel]
  · simp [h, hD.card_inter b₁ b₂ h]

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
  calc k = (Finset.univ.filter fun p : P => inc p b₀ = true).card := (hD.card_block b₀).symm
    _ ≤ Fintype.card P := Finset.card_le_univ _
    _ = v := hD.card_points

private theorem IsSymmetricDesign.lam_le_k_of_two_le {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv2 : 2 ≤ v) : lam ≤ k := by
  obtain ⟨b₁, b₂, hne⟩ :=
    Fintype.one_lt_card_iff.mp (hD.card_blocks.symm ▸ hv2 : 1 < Fintype.card B)
  rw [← hD.card_inter b₁ b₂ hne, ← hD.card_block b₁]
  exact Finset.card_le_card fun p hp =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.1⟩

private theorem det_smul_one_add_smul_allOnes {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℕ} (hv : Fintype.card ι = v) (hv1 : 1 ≤ v) (a b : ℤ) :
    (a • (1 : Matrix ι ι ℤ) + b • allOnes ι ℤ).det =
      (a + (v : ℤ) * b) * a ^ (v - 1) := by
  by_cases ha : a = 0
  · subst ha
    rcases Nat.eq_or_lt_of_le hv1 with rfl | hv2
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      let _ : Unique ι := ⟨⟨i₀⟩, fun i => Fintype.card_le_one_iff.mp (by omega) i i₀⟩
      simp [Matrix.det_unique, allOnes]
    · obtain ⟨i₁, i₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
      have hdet0 : (b • allOnes ι ℤ).det = 0 :=
        Matrix.det_zero_of_row_eq hne (by ext j; simp [allOnes])
      rw [zero_smul, zero_add, hdet0, zero_pow (by omega), mul_zero]
  · apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) (a • (1 : Matrix ι ι ℤ) + b • allOnes ι ℤ).det = _
    rw [RingHom.map_det]
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hmap : (Int.castRingHom ℚ).mapMatrix (a • (1 : Matrix ι ι ℤ) + b • allOnes ι ℤ) =
        (a : ℚ) • ((1 : Matrix ι ι ℚ) +
          Matrix.replicateCol Unit (fun _ : ι => (a : ℚ)⁻¹ * (b : ℚ)) *
            Matrix.replicateRow Unit (fun _ : ι => (1 : ℚ))) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, allOnes, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, smul_eq_mul, mul_one, Finset.univ_unique, Finset.sum_singleton,
        Int.coe_castRingHom]
      by_cases h : i = j <;> simp [h, mul_add, mul_inv_cancel_left₀ haQ]
    rw [hmap, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, hv]
    simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul]
    have hv' : (a : ℚ) ^ v = (a : ℚ) * (a : ℚ) ^ (v - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hv1]
    push_cast
    rw [hv']
    field_simp [haQ]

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
  let c : ℚ := (lam : ℚ) / (a * d)
  let Minv : Matrix B B ℚ := a⁻¹ • (1 : Matrix B B ℚ) - c • J
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr hlt).ne'
  have hd_ne : d ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sub_pos.mpr (Nat.cast_lt.mpr hlt)) (by positivity)).ne'
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcd : a * d * c = (lam : ℚ) := mul_div_cancel₀ _ (mul_ne_zero ha_ne hd_ne)
  have hAtA : A.transpose * A = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J :=
    designIncMatrix_transpose_mul (R := ℚ) hD'
  have hJA : J * A = (k : ℚ) • J := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, J, allOnes, A, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      one_mul, mul_one, designIncMatrix, ← hD'.card_block b₂, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => by cases inc' p b₂ <;> simp
  have hM_inv : (A.transpose * A) * Minv = 1 := by
    rw [hAtA]
    dsimp only [Minv, J]
    rw [mul_sub, add_mul, add_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      allOnes_mul_allOnes, hD.card_blocks, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
    have hc0 : a⁻¹ * (lam : ℚ) - (c * a + c * ((lam : ℚ) * (v : ℚ))) = 0 :=
      mul_left_cancel₀ ha_ne (by linear_combination mul_inv_cancel₀ ha_ne * (lam : ℚ) - hcd)
    rw [add_sub_assoc, ← add_smul, ← sub_smul, hc0, zero_smul, add_zero]
  have hA_right : A * (Minv * A.transpose) = 1 :=
    mul_eq_one_comm.mp ((Matrix.mul_assoc Minv A.transpose A).symm ▸ mul_eq_one_comm.mp hM_inv)
  have hJMinv : J * Minv = d⁻¹ • J := by
    dsimp only [Minv, J]
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, allOnes_mul_allOnes,
      hD.card_blocks, smul_smul, ← sub_smul]
    congr 1
    apply mul_left_cancel₀ (mul_ne_zero ha_ne hd_ne)
    linear_combination mul_inv_cancel₀ ha_ne * d - mul_inv_cancel₀ hd_ne * a - (v : ℚ) * hcd
  have hAJ : A * J = (d / (k : ℚ)) • J := by
    have h1 : (k : ℚ) • (d⁻¹ • (J * A.transpose)) = J := by
      calc (k : ℚ) • (d⁻¹ • (J * A.transpose))
          = (J * A) * (Minv * A.transpose) := by
              rw [hJA, Matrix.smul_mul, ← Matrix.mul_assoc J Minv, hJMinv, Matrix.smul_mul]
        _ = J := by rw [Matrix.mul_assoc, hA_right, Matrix.mul_one]
    have h2 := congrArg (fun M => (d / (k : ℚ)) • M.transpose) h1
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
      J, allOnes_transpose, smul_smul] at h2
    rwa [show d / (k : ℚ) * ((k : ℚ) * d⁻¹) = 1 by field_simp [hk_ne, hd_ne], one_smul] at h2
  have hparamQ : d = (k : ℚ) ^ 2 := by
    obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (hD.card_blocks.symm ▸ by omega : 0 < Fintype.card B)
    have h12 : J * (A * J) = (J * A) * J := (Matrix.mul_assoc J A J).symm
    rw [hAJ, hJA, Matrix.mul_smul, Matrix.smul_mul, allOnes_mul_allOnes, hD.card_blocks,
      smul_smul, smul_smul] at h12
    have heq := congrArg (fun M : Matrix B B ℚ => M b₀ b₀) h12
    simp only [Matrix.smul_apply, allOnes, Matrix.of_apply, smul_eq_mul, mul_one] at heq
    rw [sq, ← div_eq_iff hk_ne]
    exact mul_right_cancel₀ hv_ne heq
  have hparam : k * (k - 1) = lam * (v - 1) := Nat.cast_injective (R := ℚ) <| by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [d, a] at hparamQ
    linarith
  have hkv : k < v := by
    by_cases hk1 : k = 1
    · omega
    · by_contra h
      have : lam * (v - 1) < k * (k - 1) :=
        (Nat.mul_le_mul_left lam (by omega)).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))
      omega
  have hAAt : A * A.transpose = a • (1 : Matrix B B ℚ) + (lam : ℚ) • J := by
    have hAJ_k : A * J = (k : ℚ) • J := by rw [hAJ, hparamQ, sq, mul_div_cancel_right₀ _ hk_ne]
    have hcomm : (A * A.transpose) * A = (a • (1 : Matrix B B ℚ) + (lam : ℚ) • J) * A := by
      rw [Matrix.mul_assoc, hAtA, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hAJ_k, hJA]
    simpa only [Matrix.mul_assoc, hA_right, Matrix.mul_one] using
      congrArg (· * (Minv * A.transpose)) hcomm
  have hAAt_pt (b₁ b₂ : B) :
      ((Finset.univ.filter fun b : B => inc' b₁ b = true ∧ inc' b₂ b = true).card : ℚ) =
        if b₁ = b₂ then (k : ℚ) else (lam : ℚ) := by
    have heq := congrArg (fun M : Matrix B B ℚ => M b₁ b₂) hAAt
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A, designIncMatrix, Matrix.of_apply,
      sum_bool_mul_bool, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, J, allOnes,
      smul_eq_mul, mul_one, a] at heq
    split_ifs at heq ⊢ <;> linarith
  have hdual' : IsSymmetricDesign (fun b p => inc' p b) v k lam :=
    ⟨hD'.card_blocks, hD'.card_points,
      fun p => Nat.cast_injective (by simpa only [and_self, ↓reduceIte] using hAAt_pt p p),
      fun p₁ p₂ hne => Nat.cast_injective (by simpa only [hne, ↓reduceIte] using hAAt_pt p₁ p₂)⟩
  refine ⟨hparam, hkv, ?_⟩
  simpa only [inc', Equiv.refl_apply, Equiv.symm_apply_apply] using hdual'.reindex (Equiv.refl B) e

/-- **Exact Gram Incidence Determinant Law:** `(A * Aᵀ).det = k² * (k - lam)^(v - 1)` for arbitrary
finite point and block index types `P, B` whenever `1 ≤ v`. -/
theorem IsSymmetricDesign.det_designIncMatrix_mul_transpose {P : Type*} {B : Type*}
    [Fintype P] [Fintype B] [DecidableEq P] {inc : P → B → Bool} {v k lam : ℕ}
    (hD : IsSymmetricDesign inc v k lam) (hv : 1 ≤ v) :
    (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).det =
      (k : ℤ) ^ 2 * ((k : ℤ) - (lam : ℤ)) ^ (v - 1) := by
  classical
  let e : P ≃ B := Fintype.equivOfCardEq (hD.card_points.trans hD.card_blocks.symm)
  let A' : Matrix B B ℤ := (designIncMatrix ℤ inc).submatrix e.symm id
  have hsub1 : (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).submatrix e.symm e.symm =
      A' * A'.transpose := by
    ext b₁ b₂
    simp [A', Matrix.mul_apply]
  have hsub2 : A'.transpose * A' = (designIncMatrix ℤ inc).transpose * designIncMatrix ℤ inc := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A', Matrix.submatrix_apply, id_eq]
    exact Equiv.sum_comp e.symm fun p : P => designIncMatrix ℤ inc p b₁ * designIncMatrix ℤ inc p b₂
  have hdet_eq : (designIncMatrix ℤ inc * (designIncMatrix ℤ inc).transpose).det =
      ((designIncMatrix ℤ inc).transpose * designIncMatrix ℤ inc).det := by
    rw [← Matrix.det_submatrix_equiv_self e.symm, hsub1, Matrix.det_mul, mul_comm,
      ← Matrix.det_mul, hsub2]
  rw [hdet_eq, designIncMatrix_transpose_mul (R := ℤ) hD,
    det_smul_one_add_smul_allOnes hD.card_blocks hv]
  rcases Nat.eq_or_lt_of_le hv with rfl | hv2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hD.k_le_v hv) with rfl | rfl <;> simp
  · have hle : lam ≤ k := hD.lam_le_k_of_two_le hv2
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · simp [zero_pow (by omega : v - 1 ≠ 0)]
    · congr 1
      obtain ⟨hparam, _, _⟩ := hD.mul_pred_and_dual hv2 hlt
      have hZ : (k : ℤ) * ((k : ℤ) - 1) = (lam : ℤ) * ((v : ℤ) - 1) := by
        have := congrArg (Nat.cast (R := ℤ)) hparam
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hv] at this
        exact this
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
    let inc' : P → P → Bool := fun p₁ p₂ => inc p₁ (e p₂)
    have hdet := (hD.reindex (Equiv.refl P) e).det_designIncMatrix_sq hv
    obtain ⟨m, hm⟩ := heven
    have hv_sub : v - 1 = 2 * (m - 1) + 1 := by omega
    set n : ℕ := k - lam
    have hdetQ : ((designIncMatrix ℤ inc').det : ℚ) ^ 2 =
        ((k : ℚ) * (n : ℚ) ^ (m - 1)) ^ 2 * (n : ℚ) := by
      have hQ : ((designIncMatrix ℤ inc').det : ℚ) ^ 2 =
          (k : ℚ) ^ 2 * (n : ℚ) ^ (2 * (m - 1) + 1) := by
        rw [hv_sub, (Int.ofNat_sub hlt.le).symm] at hdet
        exact_mod_cast hdet
      rw [hQ, pow_succ (n : ℚ), mul_comm 2 (m - 1), pow_mul]
      ring
    have hden_ne : (k : ℚ) * (n : ℚ) ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    let q : ℚ := ((designIncMatrix ℤ inc').det : ℚ) / ((k : ℚ) * (n : ℚ) ^ (m - 1))
    have hq_sq : q ^ 2 = (n : ℚ) := by
      dsimp only [q]
      rw [div_pow, hdetQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hden_ne)]
    have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
      have hnum_den : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
        have hd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        rw [← Rat.num_div_den q, div_pow, div_eq_iff (pow_ne_zero 2 hd_ne)] at hq_sq
        exact hq_sq
      have hZ : (q.num : ℤ) ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum_den
      have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((n * q.den ^ 2 : ℕ) : ℤ) := by
        push_cast
        rw [sq_abs]
        exact hZ
      exact Int.ofNat.inj h1
    have hden1 : q.den = 1 :=
      Nat.eq_one_of_dvd_one <| ((q.reduced.symm).pow_right 2).dvd_of_dvd_mul_left <| by
        rw [mul_one]
        exact ⟨n * q.den, by rw [hnat]; ring⟩
    refine ⟨q.num.natAbs, ?_⟩
    rw [hden1, one_pow, mul_one, sq] at hnat
    exact hnat.symm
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
  have hHHt : H * H.transpose = n • (1 : Matrix (Fin 4) (Fin 4) ℚ) := by
    rw [lagrangeFourSqMatrix_mul_transpose, hn]
  have hdot (w : Fin 4 → ℚ) : ∑ j : Fin 4, w j ^ 2 = dotProduct w w := by simp [dotProduct, sq]
  rw [hdot, hdot]
  have h1 : dotProduct (n⁻¹ • (H.transpose *ᵥ y)) (n⁻¹ • (H.transpose *ᵥ y)) =
      (n⁻¹ * n⁻¹) * dotProduct (H.transpose *ᵥ y) (H.transpose *ᵥ y) := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hHHt,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul]
  field_simp [hn0]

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
    { toFun := fun p => ⟨4 * p.fst.val + p.snd.val, by omega⟩
      invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨p, q⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp eBlk, ← Equiv.sum_comp eBlk, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  let yBlk : Fin 4 → ℚ := fun t => y (eBlk (r, t))
  have hpt (t : Fin 4) :
      (lagrangeBlockDiag H n m *ᵥ y) (eBlk (r, t)) = (n⁻¹ • (H.transpose *ᵥ yBlk)) t := by
    simp only [Matrix.mulVec, dotProduct, lagrangeBlockDiag, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.transpose_apply, yBlk]
    have hdiv (s : Fin 4) : (eBlk (r, s)).val / 4 = r.val := by dsimp [eBlk]; omega
    have hmod (s : Fin 4) : (eBlk (r, s)).val % 4 = s.val := by dsimp [eBlk]; omega
    rw [Finset.mul_sum,
      ← Finset.sum_subset (s₁ := Finset.univ.image fun s : Fin 4 => eBlk (r, s))
        (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd (eBlk.injective h))]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [hdiv, ↓reduceIte, hmod, Fin.eta, mul_assoc]
    · intro k _ hk_not
      split_ifs with hblk
      · exfalso
        refine hk_not (Finset.mem_image.mpr ⟨⟨k.val % 4, Nat.mod_lt _ (by decide)⟩,
          Finset.mem_univ _, Fin.ext ?_⟩)
        have hkd : k.val / 4 = r.val := hblk.trans (hdiv t)
        dsimp [eBlk]
        omega
      · simp
  change n * ∑ t : Fin 4, (lagrangeBlockDiag H n m *ᵥ y) (eBlk (r, t)) ^ 2 = ∑ t : Fin 4, yBlk t ^ 2
  simp_rw [hpt]
  exact sum_sq_lagrange_mulVec hn hn0 yBlk

private theorem exists_linear_sq_cancel :
    ∀ (r : ℕ) (C : Matrix (Fin r) (Fin (r + 1)) ℚ),
      ∃ y : Fin (r + 1) → ℚ, y (Fin.last r) = 1 ∧
        ∀ i : Fin r, (C *ᵥ y) i ^ 2 = (y i.castSucc) ^ 2
  | 0, _ => ⟨fun _ => 1, rfl, fun i => Fin.elim0 i⟩
  | r + 1, C => by
    let c₀ : ℚ := C 0 0
    let s : ℚ := if c₀ = 1 then -1 else 1
    have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hden : s - c₀ ≠ 0 := by
      dsimp only [s]
      split_ifs with hc
      · rw [hc]; norm_num
      · exact sub_ne_zero.mpr (Ne.symm hc)
    let coeff : Fin (r + 1) → ℚ := fun j => (s - c₀)⁻¹ * C 0 j.succ
    let C' : Matrix (Fin r) (Fin (r + 1)) ℚ :=
      Matrix.of fun i j => C i.succ 0 * coeff j + C i.succ j.succ
    obtain ⟨z, hz_last, hz_eq⟩ := exists_linear_sq_cancel r C'
    let y : Fin (r + 2) → ℚ := Fin.cons (α := fun _ => ℚ) (∑ j : Fin (r + 1), coeff j * z j) z
    refine ⟨y, ?_, fun i => Fin.cases ?_ (fun i' => ?_) i⟩
    · change Fin.cons (α := fun _ => ℚ) (∑ j : Fin (r + 1), coeff j * z j) z (Fin.last r).succ = 1
      simpa only [Fin.cons_succ] using hz_last
    · have hrow0 : (C *ᵥ y) 0 = s * y 0 := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
        simp only [y, Fin.cons_zero, Fin.cons_succ]
        have hrest : ∑ j : Fin (r + 1), C 0 j.succ * z j =
            (s - c₀) * ∑ j : Fin (r + 1), coeff j * z j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [coeff]
          field_simp [hden]
        rw [hrest]
        dsimp only [c₀]
        ring
      rw [hrow0, mul_pow, hs_sq, one_mul]
      rfl
    · have hrow : (C *ᵥ y) i'.succ = (C' *ᵥ z) i' := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ]
        simp only [y, C', Fin.cons_zero, Fin.cons_succ, Matrix.of_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrow, hz_eq i']
      rfl

private theorem clear_rat_triple {a b c : ℚ} (habc : (a, b, c) ≠ (0, 0, 0))
    {A B : ℤ} (heq : a ^ 2 = (A : ℚ) * b ^ 2 + (B : ℚ) * c ^ 2) :
    ∃ x y z : ℤ, (x, y, z) ≠ (0, 0, 0) ∧ Int.gcd x (Int.gcd y z : ℤ) = 1 ∧
      x ^ 2 = A * y ^ 2 + B * z ^ 2 := by
  let D : ℤ := (a.den * b.den * c.den : ℕ)
  have hD_ne : (D : ℚ) ≠ 0 := by
    dsimp only [D]
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos a.pos b.pos) c.pos).ne'
  have hclear (r : ℚ) (m : ℕ) (hm : a.den * b.den * c.den = r.den * m) :
      ((r.num * (m : ℤ) : ℤ) : ℚ) = (D : ℚ) * r := by
    dsimp only [D]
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
  have hZ0 : x₀ ^ 2 = A * y₀ ^ 2 + B * z₀ ^ 2 := by
    have hQ : (x₀ : ℚ) ^ 2 = (A : ℚ) * (y₀ : ℚ) ^ 2 + (B : ℚ) * (z₀ : ℚ) ^ 2 := by
      rw [hx₀, hy₀, hz₀]
      linear_combination (D : ℚ) ^ 2 * heq
    exact_mod_cast hQ
  have hne0 : (x₀, y₀, z₀) ≠ (0, 0, 0) := by
    intro h0
    simp only [Prod.mk.injEq] at h0
    rcases h0 with ⟨hx, hy, hz⟩
    have hzero (r : ℚ) (w : ℤ) (h1 : (w : ℚ) = (D : ℚ) * r) (h2 : w = 0) : r = 0 :=
      mul_left_cancel₀ hD_ne (by simpa [h2] using h1.symm)
    exact habc (by simp [hzero a x₀ hx₀ hx, hzero b y₀ hy₀ hy, hzero c z₀ hz₀ hz])
  let g : ℕ := Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by
    have h1 := Int.gcd_eq_zero_iff.mp hg0
    have h2 := Int.gcd_eq_zero_iff.mp (Int.ofNat.inj h1.2)
    exact hne0 (by simp [h1.1, h2.1, h2.2])
  have hg_x : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  have hg_yz : (g : ℤ) ∣ (Int.gcd y₀ z₀ : ℤ) :=
    Int.gcd_dvd_right (a := x₀) (b := (Int.gcd y₀ z₀ : ℤ))
  obtain ⟨x, hx⟩ := hg_x
  obtain ⟨y, hy⟩ := hg_yz.trans (Int.gcd_dvd_left (a := y₀) (b := z₀))
  obtain ⟨z, hz⟩ := hg_yz.trans (Int.gcd_dvd_right (a := y₀) (b := z₀))
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · intro h0
    simp only [Prod.mk.injEq] at h0
    rcases h0 with ⟨hx1, hy1, hz1⟩
    exact hne0 (by simp [hx, hy, hz, hx1, hy1, hz1])
  · have hyz : Int.gcd y₀ z₀ = g * Int.gcd y z := by
      rw [hy, hz, Int.gcd_mul_left, Int.natAbs_natCast]
    have hxyz : Int.gcd x₀ (Int.gcd y₀ z₀ : ℤ) = g * Int.gcd x (Int.gcd y z : ℤ) := by
      rw [hx, hyz, Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hxyz.symm.trans (mul_one g).symm)
  · have hsq : (g : ℤ) ^ 2 * x ^ 2 = (g : ℤ) ^ 2 * (A * y ^ 2 + B * z ^ 2) := by
      rw [hx, hy, hz] at hZ0
      linear_combination hZ0
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')) hsq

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
  have hD' : IsSymmetricDesign inc' v k lam := hD.reindex eP.symm eB.symm
  refine ⟨designIncMatrix ℚ inc', fun x => ?_⟩
  have hAtA := designIncMatrix_transpose_mul (R := ℚ) hD'
  rw [(Nat.cast_sub hlt.le).symm] at hAtA
  have hdot (u : Fin v → ℚ) : ∑ i : Fin v, u i ^ 2 = dotProduct u u := by simp [dotProduct, sq]
  rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAtA,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← hdot]
  congr 1
  have hJx (i : Fin v) : (allOnes (Fin v) ℚ *ᵥ x) i = ∑ j : Fin v, x j := by
    simp [Matrix.mulVec, dotProduct, allOnes]
  simp only [dotProduct, hJx, ← Finset.mul_sum, sq]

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
  have hv1 : 1 ≤ v := by omega
  rcases Nat.eq_or_lt_of_le hv1 with rfl | hv2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hD.k_le_v hv1) with rfl | rfl
    · exact ⟨0, 1, 1, by decide, by decide, by simp⟩
    · exact ⟨1, 1, 1, by decide, by decide, by simp⟩
  rcases Nat.eq_or_lt_of_le (hD.lam_le_k_of_two_le hv2) with rfl | hlt
  · exact ⟨0, 1, 0, by decide, by decide, by simp⟩
  set n : ℕ := k - lam
  rw [(Int.ofNat_sub hlt.le).symm]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a₀, b₀, c₀, d₀, h4sq⟩ := Nat.sum_four_squares n
  have h4sqQ : (a₀ : ℚ) ^ 2 + (b₀ : ℚ) ^ 2 + (c₀ : ℚ) ^ 2 + (d₀ : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast h4sq
  let H : Matrix (Fin 4) (Fin 4) ℚ := lagrangeFourSqMatrix a₀ b₀ c₀ d₀
  have hq_div : (v - 1) / 2 = q := by omega
  rcases Nat.even_or_odd q with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hq_div, Even.neg_one_pow ⟨m, hm⟩, one_mul]
    obtain ⟨A, hquad⟩ := exists_quadForm_of_isSymmetricDesign hD hlt (show v = 4 * m + 1 by omega)
    let Tblk := lagrangeBlockDiag H (n : ℚ) m
    let T : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) ℚ :=
      Matrix.of fun j k =>
        Fin.lastCases (Fin.lastCases 1 (fun _ => 0) k)
          (fun j' => Fin.lastCases 0 (fun k' => Tblk j' k') k) j
    let C : Matrix (Fin (4 * m)) (Fin (4 * m + 1)) ℚ := Matrix.of fun i j => (A * T) i.castSucc j
    obtain ⟨y, hy_last, hy_cancel⟩ := exists_linear_sq_cancel (4 * m) C
    have hT_last : (T *ᵥ y) (Fin.last (4 * m)) = y (Fin.last (4 * m)) := by
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hT_cast (i : Fin (4 * m)) :
        (T *ᵥ y) i.castSucc = (Tblk *ᵥ fun k => y k.castSucc) i := by
      simp [T, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hblock : (n : ℚ) * ∑ i : Fin (4 * m + 1), (T *ᵥ y) i ^ 2 =
        ∑ i : Fin (4 * m), y i.castSucc ^ 2 + (n : ℚ) * y (Fin.last (4 * m)) ^ 2 := by
      rw [Fin.sum_univ_castSucc, mul_add, hT_last]
      congr 1
      simp_rw [hT_cast]
      exact sum_sq_lagrangeBlockDiag h4sqQ hn_ne m (fun k => y k.castSucc)
    have hquad_y := hquad (T *ᵥ y)
    have hcancel : ∑ i : Fin (4 * m), ((A * T) *ᵥ y) i.castSucc ^ 2 =
        ∑ i : Fin (4 * m), y i.castSucc ^ 2 := Finset.sum_congr rfl fun i _ => hy_cancel i
    rw [hblock, Matrix.mulVec_mulVec, Fin.sum_univ_castSucc, hcancel] at hquad_y
    refine clear_rat_triple (a := ((A * T) *ᵥ y) (Fin.last (4 * m)))
      (b := y (Fin.last (4 * m))) (c := ∑ i : Fin (4 * m + 1), (T *ᵥ y) i) ?_ ?_
    · intro h0
      simp only [Prod.mk.injEq] at h0
      exact one_ne_zero (hy_last ▸ h0.2.1)
    · rw [Int.cast_natCast, Int.cast_natCast]
      linarith
  · rw [hq_div, Odd.neg_one_pow ⟨m, hm⟩, neg_one_mul]
    obtain ⟨A, hquad⟩ := exists_quadForm_of_isSymmetricDesign hD hlt (show v = 4 * m + 3 by omega)
    let N4 : ℕ := 4 * (m + 1)
    have hv_lt : (4 * m + 3) + 1 = N4 := by omega
    let T : Matrix (Fin N4) (Fin N4) ℚ := lagrangeBlockDiag H (n : ℚ) (m + 1)
    let Ttop : Matrix (Fin (4 * m + 3)) (Fin N4) ℚ :=
      Matrix.of fun i k => T (i.castSucc.cast hv_lt) k
    let C : Matrix (Fin (4 * m + 3)) (Fin ((4 * m + 3) + 1)) ℚ :=
      (A * Ttop).submatrix id (finCongr hv_lt)
    obtain ⟨y', hy'_last, hy'_cancel⟩ := exists_linear_sq_cancel (4 * m + 3) C
    let y : Fin N4 → ℚ := fun k => y' (k.cast hv_lt.symm)
    let xV : Fin (4 * m + 3) → ℚ := fun i => (T *ᵥ y) (i.castSucc.cast hv_lt)
    have hC_eq (i : Fin (4 * m + 3)) : (A *ᵥ xV) i = (C *ᵥ y') i := by
      have hxV : xV = Ttop *ᵥ y := by ext j; simp [xV, Ttop, Matrix.mulVec, dotProduct]
      rw [hxV, Matrix.mulVec_mulVec]
      simp only [C, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, y]
      rw [← Equiv.sum_comp (finCongr hv_lt)]
      rfl
    have hquad_y := hquad xV
    rw [Finset.sum_congr rfl fun i _ => by rw [hC_eq i, hy'_cancel i]] at hquad_y
    have hfull := sum_sq_lagrangeBlockDiag h4sqQ hn_ne (m + 1) y
    have hsum_split : ∑ i : Fin N4, (T *ᵥ y) i ^ 2 =
        (∑ i : Fin (4 * m + 3), xV i ^ 2) + (T *ᵥ y) ((Fin.last (4 * m + 3)).cast hv_lt) ^ 2 := by
      rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
      rfl
    have hy_split : ∑ i : Fin N4, y i ^ 2 =
        (∑ i : Fin (4 * m + 3), y' i.castSucc ^ 2) + y' (Fin.last (4 * m + 3)) ^ 2 := by
      rw [← Equiv.sum_comp (finCongr hv_lt), Fin.sum_univ_castSucc]
      rfl
    rw [hsum_split, mul_add, hy_split] at hfull
    refine clear_rat_triple (a := y' (Fin.last (4 * m + 3)))
      (b := (T *ᵥ y) ((Fin.last (4 * m + 3)).cast hv_lt)) (c := ∑ i : Fin (4 * m + 3), xV i) ?_ ?_
    · intro h0
      simp only [Prod.mk.injEq] at h0
      exact one_ne_zero (hy'_last ▸ h0.1)
    · rw [Int.cast_natCast, Int.cast_neg, Int.cast_natCast]
      linarith

/-- **Bruck–Ryser (1949) Finite Projective Plane Theorem:** if a projective plane of order `n`
exists and `n % 4 = 1 ∨ n % 4 = 2`, then `n` is a sum of two squares in `ℕ`. -/
theorem bruck_ryser_projective_plane {P : Type*} {B : Type*} [Fintype P] [Fintype B]
    {inc : P → B → Bool} {n : ℕ} (hP : IsProjectivePlaneDesign inc n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have hodd : Odd (n ^ 2 + n + 1) := by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨2 * t ^ 2 + t, by ring⟩
    · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩
  obtain ⟨x, y, z, hne, _, heq⟩ := bruck_ryser_chowla_odd hP hodd
  have hhalf_odd : Odd ((n ^ 2 + n + 1 - 1) / 2) := by
    have h1 : (n ^ 2 + n + 1 - 1) / 2 = n * (n + 1) / 2 := by congr 1; ring_nf; omega
    rw [h1]
    set t := n / 4
    rcases hmod with h1 | h2
    · have hmul : n * (n + 1) = 2 * ((4 * t + 1) * (2 * t + 1)) := by
        rw [show n = 4 * t + 1 by omega]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 3 * t, by ring⟩
    · have hmul : n * (n + 1) = 2 * ((2 * t + 1) * (4 * t + 3)) := by
        rw [show n = 4 * t + 2 by omega]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨4 * t ^ 2 + 5 * t + 1, by ring⟩
  rw [Odd.neg_one_pow hhalf_odd] at heq
  have hsq : x ^ 2 + z ^ 2 = y ^ 2 * (n : ℤ) := by
    have h1 : x ^ 2 = (n : ℤ) * y ^ 2 + -1 * (1 : ℤ) * z ^ 2 := by
      push_cast at heq
      linarith
    linarith
  have hy_ne : y ≠ 0 := fun hy0 => by
    rw [hy0] at hsq
    exact hne (by simp [show x = 0 by nlinarith, hy0, show z = 0 by nlinarith])
  have hnat : x.natAbs ^ 2 + z.natAbs ^ 2 = y.natAbs ^ 2 * n := by
    have h1 : ((x.natAbs ^ 2 + z.natAbs ^ 2 : ℕ) : ℤ) = ((y.natAbs ^ 2 * n : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hsq
    exact Int.ofNat.inj h1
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
