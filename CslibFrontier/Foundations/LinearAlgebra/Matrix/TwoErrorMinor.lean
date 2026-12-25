/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/LinearAlgebra/Matrix/Rank.lean`)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.Field.Power

/-!
# Determinants of a low-rank matrix plus a coarse matrix

Let `M = Z + G` be a square matrix with `s` rows, where `Z` has rank at most `R` and `G` is a
multiple of `a`. Expanding the determinant by multilinearity in the rows writes `det M` as a sum
over the sets `S` of rows taken from `Z`, with the other rows taken from `G`. A term with more than
`R` rows from `Z` vanishes, because those rows are linearly dependent. Every other term has at least
`s - R` rows from `G`, so it is divisible by `a ^ (s - R)`.

This is the minor estimate in the proof of the robust cut-rank bound
[OpenAI2026ArithmeticTensorGeometry, Theorem 2.1]: a matrix with entries in `2 ^ (-b) ℤ` plus a
matrix with entries in `2 ^ q ℤ` is either singular or has a determinant of absolute value at least
`2 ^ (q (s - R) - b R)`. Here `s - R` is truncated subtraction of natural numbers. The paper uses
the bound only for `R ≤ s`, where the truncation does not matter.

## Main results

* `Cslib.ForMathlib.Matrix.pow_dvd_det_add_smul`: for integer matrices `Z` and `G` and an integer
  `a`, if `Z` has rank at most `R` over a field of characteristic zero, then `a ^ (s - R)` divides
  `det (Z + a • G)`.
* `Cslib.ForMathlib.Matrix.zpow_le_abs_det_two_error`: the determinant of a nonsingular matrix
  `2 ^ (-b) • Z + 2 ^ q • G` over an ordered field, with `Z` and `G` integer matrices and `Z` of
  rank at most `R`, has absolute value at least `2 ^ (q (s - R) - b R)`.
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a sum of two matrices is the sum, over all sets `S` of rows, of the
determinant of the matrix with the rows in `S` taken from the first summand and the other rows
taken from the second. -/
private theorem det_add_eq_sum_piecewise {R : Type*} [CommRing R] (A B : Matrix ι ι R) :
    (A + B).det = ∑ S : Finset ι, (Matrix.of (S.piecewise A B)).det :=
  (detRowAlternating (n := ι) (R := R)).toMultilinearMap.map_add_univ A B

/-- If the rows of an integer matrix in a set `S` are rows of `Z`, and `S` has more elements than
the rank of `Z` over a field of characteristic zero, then the matrix is singular. -/
private theorem det_piecewise_eq_zero_of_rank_lt (K : Type*) [Field K] [CharZero K]
    (Z B : Matrix ι ι ℤ) {S : Finset ι} (hS : (Z.map (Int.cast : ℤ → K)).rank < #S) :
    (Matrix.of (S.piecewise Z B)).det = 0 := by
  by_contra h
  let N := (Int.castRingHom K).mapMatrix (Matrix.of (S.piecewise Z B))
  have hN : N.det ≠ 0 := by
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact_mod_cast h
  have hind : LinearIndependent K fun i : S => (Z.map (Int.cast : ℤ → K)).row i := by
    have hrow : (fun i : S => (Z.map (Int.cast : ℤ → K)).row i) = N.row ∘ Subtype.val := by
      funext i j
      change (Z i j : K) = ((S.piecewise Z B i j : ℤ) : K)
      exact congrArg _ (congrFun (Finset.piecewise_eq_of_mem S Z B i.property) j).symm
    rw [hrow]
    exact (linearIndependent_rows_of_det_ne_zero hN).comp _ Subtype.val_injective
  have hle : Module.finrank K (Submodule.span K (Set.range fun i : S => (Z.map
      (Int.cast : ℤ → K)).row i)) ≤ (Z.map (Int.cast : ℤ → K)).rank := by
    rw [← finrank_span_range_row]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))
  rw [finrank_span_eq_card hind, Fintype.card_coe] at hle
  omega

/-- Scaling the rows outside `S` by `a` scales the determinant by `a ^ #Sᶜ`. -/
private theorem det_piecewise_smul {R : Type*} [CommRing R] (A B : Matrix ι ι R) (S : Finset ι)
    (a : R) :
    (Matrix.of (S.piecewise A (a • B))).det = a ^ #Sᶜ * (Matrix.of (S.piecewise A B)).det := by
  have h : Matrix.of (S.piecewise A (a • B)) =
      diagonal (fun i => if i ∈ S then 1 else a) * Matrix.of (S.piecewise A B) := by
    ext i j
    by_cases hi : i ∈ S <;> simp [hi, Finset.piecewise]
  rw [h, det_mul, det_diagonal, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.compl_eq_univ_sdiff]

/-- If the integer matrix `Z` has rank at most `R` over a field of characteristic zero, then
`a ^ (s - R)` divides the determinant of `Z + a • G` for every integer matrix `G`, where `s` is the
number of rows. -/
theorem pow_dvd_det_add_smul (K : Type*) [Field K] [CharZero K] (Z G : Matrix ι ι ℤ) (a : ℤ)
    {R : ℕ} (hR : (Z.map (Int.cast : ℤ → K)).rank ≤ R) :
    a ^ (Fintype.card ι - R) ∣ (Z + a • G).det := by
  rw [det_add_eq_sum_piecewise]
  refine Finset.dvd_sum fun S _ => ?_
  by_cases hS : R < #S
  · rw [det_piecewise_eq_zero_of_rank_lt K Z _ (hR.trans_lt hS)]
    exact dvd_zero _
  · rw [det_piecewise_smul]
    refine Dvd.dvd.mul_right (pow_dvd_pow a ?_) _
    rw [Finset.card_compl]
    omega

/-- **Two-error minor bound.** Let `M = 2 ^ (-b) • Z + 2 ^ q • G` be a square matrix with `s` rows
over an ordered field `K`, where `Z` and `G` are integer matrices and `Z` has rank at most `R`. If
`M` is nonsingular, then `|det M| ≥ 2 ^ (q (s - R) - b R)`, with `s - R` truncated at zero
[OpenAI2026ArithmeticTensorGeometry, proof of Theorem 2.1]. -/
theorem zpow_le_abs_det_two_error {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (Z G : Matrix ι ι ℤ) (b q : ℕ) {R : ℕ} (hR : (Z.map (Int.cast : ℤ → K)).rank ≤ R)
    (hdet : (((2 : K) ^ b)⁻¹ • Z.map (Int.cast : ℤ → K) +
      (2 : K) ^ q • G.map (Int.cast : ℤ → K)).det ≠ 0) :
    (2 : K) ^ ((q : ℤ) * (Fintype.card ι - R : ℕ) - b * R) ≤
      |(((2 : K) ^ b)⁻¹ • Z.map (Int.cast : ℤ → K) +
        (2 : K) ^ q • G.map (Int.cast : ℤ → K)).det| := by
  set s := Fintype.card ι
  have h2 : (0 : K) < 2 := two_pos
  have hM : ((2 : K) ^ b)⁻¹ • Z.map (Int.cast : ℤ → K) + (2 : K) ^ q • G.map (Int.cast : ℤ → K) =
      ((2 : K) ^ b)⁻¹ • (Int.castRingHom K).mapMatrix (Z + (2 : ℤ) ^ (b + q) • G) := by
    rw [RingHom.mapMatrix_apply, Matrix.map_add _ (map_add _), Matrix.map_smul' _ _ _ (by simp),
      smul_add, smul_smul, Int.coe_castRingHom, Int.cast_pow, Int.cast_ofNat, pow_add,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  obtain ⟨k, hk⟩ := pow_dvd_det_add_smul K Z G ((2 : ℤ) ^ (b + q)) hR
  rw [hM, det_smul, ← RingHom.map_det, hk] at hdet ⊢
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hdet
  have hk1 : (1 : K) ≤ |(k : K)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have e1 : (2 : K) ^ (-((b : ℤ) * s)) = ((2 : K) ^ b)⁻¹ ^ s := by
    rw [inv_pow, ← pow_mul, zpow_neg, ← Nat.cast_mul, zpow_natCast]
  have e2 : (2 : K) ^ (((b : ℤ) + q) * (s - R : ℕ)) = ((2 : K) ^ (b + q)) ^ (s - R) := by
    rw [← pow_mul, ← zpow_natCast]
    push_cast
    ring_nf
  calc (2 : K) ^ ((q : ℤ) * (s - R : ℕ) - b * R)
      ≤ (2 : K) ^ (-((b : ℤ) * s) + (b + q) * (s - R : ℕ)) := by
        refine zpow_le_zpow_right₀ one_le_two ?_
        have : (s : ℤ) ≤ ((s - R : ℕ) : ℤ) + R := by omega
        nlinarith [Int.natCast_nonneg b]
    _ = ((2 : K) ^ b)⁻¹ ^ s * ((2 : K) ^ (b + q)) ^ (s - R) * 1 := by
        rw [mul_one, zpow_add₀ h2.ne', e1, e2]
    _ ≤ ((2 : K) ^ b)⁻¹ ^ s * ((2 : K) ^ (b + q)) ^ (s - R) * |(k : K)| := by
        gcongr
    _ = ((2 : K) ^ b)⁻¹ ^ s * (((2 : K) ^ (b + q)) ^ (s - R) * |(k : K)|) := mul_assoc _ _ _

/-- The bound of `zpow_le_abs_det_two_error` is attained when `0 < R < s`, where the low-rank
cancellation matters. With `Z = diag(1, 0)` of rank `R = 1`, `G = diag(0, 1)` and `b = q = 1` on
two rows, `M = diag(1/2, 2)` has `|det M| = 2 ^ (1 * (2 - 1) - 1 * 1) = 1`. -/
private example :
    |(((2 : ℚ) ^ 1)⁻¹ • (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) +
      (2 : ℚ) ^ 1 • (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)).det| =
      (2 : ℚ) ^ ((1 : ℤ) * (2 - 1 : ℕ) - 1 * 1) := by
  simp [det_fin_two]

/-- With `Z = 0`, `R = 0`, `G = 1` and `b = q = 1` on two rows, `M = 2 • 1` attains
`|det M| = 2 ^ (1 * 2) = 4`. -/
private example :
    |(((2 : ℚ) ^ 1)⁻¹ • (0 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) +
      (2 : ℚ) ^ 1 • (1 : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)).det| =
      (2 : ℚ) ^ ((1 : ℤ) * (2 - 0 : ℕ) - 1 * 0) := by
  simp

end Cslib.ForMathlib.Matrix
