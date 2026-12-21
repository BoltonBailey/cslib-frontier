/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.TotalPositivity.Fekete
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Canonical totally positive matrix families

Strict total positivity over arbitrary linearly ordered fields for four classical matrix families:
generalized `ℕ`-exponent alternant matrices, Vandermonde matrices, rectangular additive Cauchy
matrices `(x i + y j)⁻¹`, and rectangular symmetric Pascal matrices `C(i + j, i)`.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.alternantMatrix`: generalized `ℕ`-exponent alternant
  matrix `(alternantMatrix x α) i j = x i ^ α j`.
* `Cslib.LinearAlgebra.TotalPositivity.ordCauchyMatrix`: rectangular Cauchy matrix
  `(ordCauchyMatrix x y) i j = (x i + y j)⁻¹`.
* `Cslib.LinearAlgebra.TotalPositivity.pascalMatrix`: rectangular symmetric Pascal matrix
  `(pascalMatrix R m n) i j = C(i + j, i)`.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.det_alternantMatrix_pos`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_alternantMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_vandermonde`: positivity of square
  alternant determinants and strict total positivity of alternant and Vandermonde matrices.
* `Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix_div`,
  `Cslib.LinearAlgebra.TotalPositivity.det_ordCauchyMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_ordCauchyMatrix`: Cauchy's
  double-alternant determinant identity (in fractional and cleared-denominator forms) and strict
  total positivity of Cauchy matrices.
* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_pascalMatrix_initial`,
  `Cslib.LinearAlgebra.TotalPositivity.det_pascalMatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.isTotallyPositive_pascalMatrix`: unit initial-contiguous
  minors, unit determinant, and strict total positivity of Pascal matrices.

## Implementation notes

* `det_alternantMatrix_pos` shifts exponents by `α 0`, subtracts row `0` from all lower rows,
  factors the resulting geometric sums `x i ^ m - x 0 ^ m = (x i - x 0) * ∑ x i ^ β * x 0 ^ ...`
  as a matrix product `P * Q`, and applies Cauchy–Binet (`single_le_orderedMinor_mul`) using a
  `0`-`1` interlacing determinant lemma (`det_interlacing_step_zero_or_one`).
* `det_ordCauchyMatrix` proves Cauchy's double-alternant formula by inductive column elimination
  (`det_ordCauchyMatrix_div`), complementing the subtraction-convention
  nonsingularity theorem `Matrix.det_cauchy_ne_zero` in
  `CslibFrontier/Foundations/Data/Matrix/TotallyRegular.lean`.
* `orderedMinor_pascalMatrix_initial` evaluates shifted Pascal blocks (`det_shiftedPascal`) by
  subtracting adjacent columns via Pascal's identity, and `isTotallyPositive_pascalMatrix` then
  follows in two lines from the Gasca–Peña initial-minor criterion.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* A.-L. Cauchy (1841), Cauchy double-alternant determinant formula (exact locator not verified
  offline).
* M. Gasca & J. M. Peña, *Linear Algebra Appl.* (1992), initial-minor criterion applied to Pascal
  matrices (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Matrix family definitions -/

section Definitions

/-- Generalized `ℕ`-exponent alternant matrix `(alternantMatrix x α) i j = x i ^ α j`. -/
@[expose] def alternantMatrix {R : Type*} [CommRing R] {m n : ℕ}
    (x : Fin m → R) (α : Fin n → ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => x i ^ α j

/-- Rectangular Cauchy matrix `(ordCauchyMatrix x y) i j = (x i + y j)⁻¹`. -/
@[expose] def ordCauchyMatrix {K : Type*} [Field K] {m n : ℕ}
    (x : Fin m → K) (y : Fin n → K) : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i j => (x i + y j)⁻¹

/-- Rectangular symmetric Pascal matrix `(pascalMatrix R m n) i j = C(i + j, i)`. -/
@[expose] def pascalMatrix (R : Type*) [CommRing R] (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => ((i.val + j.val).choose i.val : R)

end Definitions

/-! ### 2. Generalized alternant and Vandermonde total positivity -/

section AlternantAndVandermonde

/-- For strictly increasing `β, α : Fin k → ℕ`, the `0`-`1` step matrix `R s j = [β s < α j]`
has determinant `1` when `β` and `α` strictly interlace, and `0` otherwise. -/
private theorem det_interlacing_step_zero_or_one {R : Type*} [CommRing R] :
    ∀ {k : ℕ} {β α : Fin k → ℕ}, StrictMono β → StrictMono α →
      (Matrix.of fun s j : Fin k => if β s < α j then (1 : R) else 0).det = 0 ∨
        (Matrix.of fun s j : Fin k => if β s < α j then (1 : R) else 0).det = 1
  | 0, _, _, _, _ => Or.inr Matrix.det_isEmpty
  | 1, β, α, _, _ => by
    rw [Matrix.det_fin_one]
    dsimp only [Matrix.of_apply]
    split_ifs <;> simp
  | m + 2, β, α, hβ, hα => by
    set M : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
      Matrix.of fun s j => if β s < α j then 1 else 0
    by_cases h0 : β 0 < α 0
    · by_cases h1 : β (0 : Fin (m + 1)).succ < α 0
      · refine Or.inl (Matrix.det_zero_of_row_eq (Fin.succ_ne_zero (0 : Fin (m + 1))).symm
          (funext fun j => ?_))
        have hα0 : α 0 ≤ α j := hα.monotone (Fin.zero_le j)
        simp only [M, Matrix.of_apply, lt_of_lt_of_le h0 hα0, lt_of_lt_of_le h1 hα0, ↓reduceIte]
      · have hcol (i : Fin (m + 1)) : M i.succ 0 = 0 := by
          simp [M, show ¬(β i.succ < α 0) from fun h =>
            h1 (lt_of_le_of_lt (hβ.monotone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))) h)]
        rw [Matrix.det_succ_column M 0, Fin.sum_univ_succ,
          sum_eq_zero fun i _ => by rw [hcol i, mul_zero, zero_mul]]
        simp only [Fin.val_zero, add_zero, pow_zero, one_mul, M, Matrix.of_apply, h0, ↓reduceIte,
          Fin.succAbove_zero]
        exact det_interlacing_step_zero_or_one
          (fun _ _ h => hβ (Fin.succ_lt_succ_iff.mpr h))
          (fun _ _ h => hα (Fin.succ_lt_succ_iff.mpr h))
    · exact Or.inl (Matrix.det_eq_zero_of_column_eq_zero 0 fun s => by
        simp [M, show ¬(β s < α 0) from fun h =>
          h0 (lt_of_le_of_lt (hβ.monotone (Fin.zero_le s)) h)])

section FieldAlternant

variable {K : Type*} [Field K]

/-- Geometric-sum coefficient matrix `Q β j = [β < α' j.succ] * x₀ ^ (α' j.succ - 1 - β)`. -/
private def geomSumFactor {k N : ℕ} (x₀ : K) (α' : Fin (k + 2) → ℕ) :
    Matrix (Fin N) (Fin (k + 1)) K :=
  Matrix.of fun β j => if β.val < α' j.succ then x₀ ^ (α' j.succ - 1 - β.val) else 0

/-- Factor the geometric-sum minor matrix on a `(k + 1)`-element row set `S` into diagonal powers
of `x₀` and a `0`-`1` interlacing matrix. -/
private theorem orderedMinor_geomSumFactor_eq {k N : ℕ} {x₀ : K} (hx₀ : x₀ ≠ 0)
    {α' : Fin (k + 2) → ℕ} (S : Finset (Fin N)) (hScard : S.card = k + 1)
    (hS : S.card = (Finset.univ : Finset (Fin (k + 1))).card)
    {f : Fin (k + 1) → Fin N} (hf_mem : ∀ a, f a ∈ S) (hf_mono : StrictMono f) :
    orderedMinor (geomSumFactor (N := N) x₀ α') S Finset.univ hS =
      ((∏ s : Fin (k + 1), (x₀ ^ (f s).val)⁻¹) * ∏ j : Fin (k + 1), x₀ ^ (α' j.succ - 1)) *
        (Matrix.of fun s j : Fin (k + 1) =>
          if (f s).val < α' j.succ then (1 : K) else 0).det := by
  rw [orderedMinor_eq_det_of_strictMono _ S Finset.univ hS hScard hf_mem hf_mono
    (fun _ => Finset.mem_univ _) strictMono_id]
  have hmat : (geomSumFactor x₀ α').submatrix f id =
      Matrix.diagonal (fun s : Fin (k + 1) => (x₀ ^ (f s).val)⁻¹) *
        (Matrix.of fun s j : Fin (k + 1) => if (f s).val < α' j.succ then (1 : K) else 0) *
        Matrix.diagonal (fun j : Fin (k + 1) => x₀ ^ (α' j.succ - 1)) := by
    ext s j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.diagonal_mul,
      geomSumFactor, Matrix.of_apply]
    split_ifs with hlt
    · rw [mul_one, mul_comm, ← pow_sub₀ x₀ hx₀ (by omega)]
    · simp
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_right_comm]

/-- Subtracting row `0` from all lower rows of a zero-shifted alternant matrix reduces its
determinant to `(∏ (x i.succ - x 0)) * (P * Q).det`, where `P` is a Vandermonde-type matrix and
`Q` collects the geometric-sum weights. -/
private theorem det_alternantMatrix_zero_elim {k : ℕ} {x : Fin (k + 2) → K}
    {α' : Fin (k + 2) → ℕ} (hα'_zero : α' 0 = 0) (hα'_mono : StrictMono α') :
    (alternantMatrix x α').det =
      (∏ i : Fin (k + 1), (x i.succ - x 0)) *
        ((Matrix.of fun (i : Fin (k + 1)) (β : Fin (α' (Fin.last (k + 1)))) =>
            x i.succ ^ β.val) *
          geomSumFactor (N := α' (Fin.last (k + 1))) (x 0) α').det := by
  set N : ℕ := α' (Fin.last (k + 1))
  set A : Matrix (Fin (k + 2)) (Fin (k + 2)) K := alternantMatrix x α'
  let Nmat : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
    Matrix.of fun i j => if i ≠ 0 ∧ j = 0 then -1 else 0
  have hEdet : (1 + Nmat).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j (hij : i < j) => by
      simp [Nmat, ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij), ne_of_lt hij]]
    exact Finset.prod_eq_one fun i _ => by simp [Nmat]
  have hEA (i j : Fin (k + 2)) :
      ((1 + Nmat) * A) i j = A i j + (if i ≠ 0 then -1 else 0) * A 0 j := by
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply,
      Finset.sum_eq_single 0 (fun r _ hr => by simp [Nmat, hr]) (by simp)]
    simp [Nmat]
  rw [← one_mul A.det, ← hEdet, ← Matrix.det_mul, Matrix.det_succ_column ((1 + Nmat) * A) 0,
    Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
      rw [hEA]
      simp [A, alternantMatrix, hα'_zero]]
  rw [hEA 0 0]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, ne_eq, not_true_eq_false, ↓reduceIte,
    zero_mul, A, alternantMatrix, Matrix.of_apply, hα'_zero]
  have hB : ((1 + Nmat) * A).submatrix (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove =
      Matrix.diagonal (fun i : Fin (k + 1) => x i.succ - x 0) *
        ((Matrix.of fun (i : Fin (k + 1)) (β : Fin N) => x i.succ ^ β.val) *
          geomSumFactor (x 0) α') := by
    ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hEA, Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [ne_eq, Fin.succ_ne_zero, not_false_eq_true, ↓reduceIte, neg_mul, one_mul,
      ← sub_eq_add_neg, A, alternantMatrix, geomSumFactor, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range fun β =>
      x i.succ ^ β * if β < α' j.succ then x 0 ^ (α' j.succ - 1 - β) else 0]
    simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (· < α' j.succ) = Finset.range (α' j.succ) := by
      ext b
      have hle : α' j.succ ≤ N := hα'_mono.monotone (Fin.le_last j.succ)
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, mul_comm, geom_sum₂_mul]
  change (((1 + Nmat) * A).submatrix (0 : Fin (k + 2)).succAbove (0 : Fin (k + 2)).succAbove).det =
    _
  rw [hB, Matrix.det_mul, Matrix.det_diagonal]

end FieldAlternant

section OrderedFieldAlternant

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Strict positivity of square generalized `ℕ`-exponent alternant determinants. -/
theorem det_alternantMatrix_pos {n : ℕ} {x : Fin n → K} {α : Fin n → ℕ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (hα : StrictMono α) :
    0 < (alternantMatrix x α).det := by
  match n with
  | 0 => simp [Matrix.det_isEmpty]
  | 1 => simp [alternantMatrix, pow_pos (hxpos 0)]
  | k + 2 =>
    let α' : Fin (k + 2) → ℕ := fun j => α j - α 0
    have hα'_mono : StrictMono α' := fun a _ hab =>
      Nat.sub_lt_sub_right (hα.monotone (Fin.zero_le a)) (hα hab)
    rw [show alternantMatrix x α = Matrix.diagonal (fun i => x i ^ α 0) * alternantMatrix x α' from
      Matrix.ext fun i j => by
        simp only [Matrix.diagonal_mul, alternantMatrix, Matrix.of_apply, ← pow_add, α',
          Nat.add_sub_of_le (hα.monotone (Fin.zero_le j))],
      Matrix.det_mul, Matrix.det_diagonal, det_alternantMatrix_zero_elim (Nat.sub_self _) hα'_mono]
    refine mul_pos (prod_pos fun i _ => pow_pos (hxpos i) _)
      (mul_pos (prod_pos fun i _ => sub_pos.mpr (hx (Fin.succ_pos i))) ?_)
    set N : ℕ := α' (Fin.last (k + 1))
    set P : Matrix (Fin (k + 1)) (Fin N) K := Matrix.of fun i β => x i.succ ^ β.val
    set Q : Matrix (Fin N) (Fin (k + 1)) K := geomSumFactor (x 0) α'
    have hα'_pos (j : Fin (k + 1)) : 0 < α' j.succ := Nat.sub_self (α 0) ▸ hα'_mono (Fin.succ_pos j)
    have hdiag_pos (f : Fin (k + 1) → Fin N) :
        0 < (∏ s : Fin (k + 1), (x 0 ^ (f s).val)⁻¹) * ∏ j : Fin (k + 1), x 0 ^ (α' j.succ - 1) :=
      mul_pos (prod_pos fun _ _ => inv_pos.mpr (pow_pos (hxpos 0) _))
        (prod_pos fun _ _ => pow_pos (hxpos 0) _)
    rw [← orderedMinor_univ (P * Q)]
    have hP_pos (S : Finset (Fin N)) (hS : (univ : Finset (Fin (k + 1))).card = S.card) :
        0 < orderedMinor P univ S hS := by
      have hScard : S.card = k + 1 := by simpa using hS.symm
      rw [orderedMinor_eq_det_of_strictMono P _ S hS (Fintype.card_fin _) (fun _ => mem_univ _)
        strictMono_id (fun b => orderEmbOfFin_mem S hScard b) (S.orderEmbOfFin hScard).strictMono]
      exact det_alternantMatrix_pos (fun i => hxpos i.succ)
        (fun _ _ h => hx (Fin.succ_lt_succ_iff.mpr h))
        (fun _ _ h => (S.orderEmbOfFin hScard).strictMono h)
    let f₀ : Fin (k + 1) → Fin N := fun j =>
      ⟨α' j.succ - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (hα'_pos j) Nat.one_pos)
        (hα'_mono.monotone (Fin.le_last j.succ))⟩
    have hf₀_mono : StrictMono f₀ := fun a _ hab => Fin.mk_lt_mk.mpr
      (Nat.sub_lt_sub_right (hα'_pos a) (hα'_mono (Fin.succ_lt_succ_iff.mpr hab)))
    let S₀ : Finset (Fin N) := univ.image f₀
    have hS0_card : S₀.card = k + 1 := by simp [S₀, card_image_of_injective _ hf₀_mono.injective]
    have hIS0 : (univ : Finset (Fin (k + 1))).card = S₀.card := by simpa using hS0_card.symm
    refine lt_of_lt_of_le (mul_pos (hP_pos S₀ hIS0) ?_)
      (single_le_orderedMinor_mul P Q univ univ rfl S₀ hIS0 fun S hS =>
        mul_nonneg (hP_pos S hS).le ?_)
    · rw [orderedMinor_geomSumFactor_eq (hxpos 0).ne' S₀ hS0_card _
        (fun a => mem_image_of_mem f₀ (mem_univ a)) hf₀_mono]
      refine mul_pos (hdiag_pos f₀) ?_
      rw [Matrix.det_of_isUpperTriangular fun s j hjs => by
        simpa [Matrix.of_apply, f₀] using Nat.le_sub_one_of_lt
          (hα'_mono (Fin.succ_lt_succ_iff.mpr hjs))]
      exact prod_pos fun s _ => by simp [Matrix.of_apply, f₀, Nat.sub_lt (hα'_pos s) Nat.one_pos]
    · have hScard : S.card = k + 1 := by simpa using hS.symm
      rw [orderedMinor_geomSumFactor_eq (hxpos 0).ne' S hScard _
        (fun b => orderEmbOfFin_mem S hScard b) (S.orderEmbOfFin hScard).strictMono]
      refine mul_nonneg (hdiag_pos _).le ?_
      rcases det_interlacing_step_zero_or_one (R := K)
        (fun _ _ h => (S.orderEmbOfFin hScard).strictMono h)
        (fun _ _ h => hα'_mono (Fin.succ_lt_succ_iff.mpr h)) with h | h <;> simp [h]

/-- Total positivity of rectangular generalized `ℕ`-exponent alternant matrices. -/
theorem isTotallyPositive_alternantMatrix {m n : ℕ} {x : Fin m → K} {α : Fin n → ℕ}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) (hα : StrictMono α) :
    IsTotallyPositive (alternantMatrix x α) := fun I J hIJ _ =>
  det_alternantMatrix_pos (fun _ => hxpos _)
    (fun _ _ h => hx ((I.orderEmbOfFin rfl).strictMono h))
    (fun _ _ h => hα ((J.orderEmbOfFin hIJ.symm).strictMono h))

/-- Strict Vandermonde total positivity for strictly increasing positive nodes. -/
theorem isTotallyPositive_vandermonde {n : ℕ} {x : Fin n → K}
    (hxpos : ∀ i, 0 < x i) (hx : StrictMono x) :
    IsTotallyPositive (Matrix.vandermonde x) := by
  have heq : Matrix.vandermonde x = alternantMatrix x Fin.val :=
    Matrix.ext fun i j => by simp [Matrix.vandermonde, alternantMatrix]
  rw [heq]
  exact isTotallyPositive_alternantMatrix hxpos hx Fin.val_strictMono

end OrderedFieldAlternant

end AlternantAndVandermonde

/-! ### 3. Cauchy determinant formula and total positivity -/

section Cauchy

private theorem prod_lt_pairs_succ {R : Type*} [CommRing R] {d : ℕ} (f : Fin (d + 1) → R) :
    ∏ r : Fin (d + 1), ∏ r' ∈ Finset.univ.filter (r < ·), (f r' - f r) =
      (∏ r' : Fin d, (f r'.succ - f 0)) *
        ∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (f r'.succ - f r.succ) := by
  rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter, Fin.prod_univ_succ, lt_irrefl, Fin.not_lt_zero, ↓reduceIte,
    Fin.succ_pos, Fin.succ_lt_succ_iff, one_mul]

/-- **Cauchy's double-alternant determinant formula** in fractional form over any field `K`:
the determinant of `(ordCauchyMatrix x y) r s = (x r + y s)⁻¹` equals the product of strictly
ordered row and column differences divided by `∏ r, ∏ s, (x r + y s)`. -/
theorem det_ordCauchyMatrix_div {K : Type*} [Field K] {d : ℕ} (x y : Fin d → K)
    (hxy : ∀ r s, x r + y s ≠ 0) :
    (ordCauchyMatrix x y).det =
      (∏ r : Fin d, ∏ r' ∈ Finset.univ.filter (r < ·), (x r' - x r)) *
      (∏ s : Fin d, ∏ s' ∈ Finset.univ.filter (s < ·), (y s' - y s)) /
      ∏ r : Fin d, ∏ s : Fin d, (x r + y s) := by
  induction d with
  | zero =>
    simp only [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one]
  | succ d ih =>
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := ordCauchyMatrix x y
    let N : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j => if i = 0 ∧ j ≠ 0 then -((x 0 + y 0) * (x 0 + y j)⁻¹) else 0
    have hU_det : (1 + N).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => by
        simp [N, ne_of_gt hij, ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)]]
      exact Finset.prod_eq_one fun i _ => by simp [N]
    have hMU (i j : Fin (d + 1)) : (M * (1 + N)) i j = M i j + M i 0 * N 0 j := by
      rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single 0 (fun k _ hk => by simp [N, hk]) (by simp)]
    have hA0s (s : Fin d) : (M * (1 + N)) 0 s.succ = 0 := by
      rw [hMU]
      simp only [M, N, ordCauchyMatrix, Matrix.of_apply, true_and, ne_eq, Fin.succ_ne_zero,
        not_false_eq_true, ↓reduceIte]
      field_simp [hxy 0 0, hxy 0 s.succ]
      ring
    have hdet_eq : M.det = (x 0 + y 0)⁻¹ * ((M * (1 + N)).submatrix Fin.succ Fin.succ).det := by
      rw [← mul_one M.det, ← hU_det, ← Matrix.det_mul, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        Finset.sum_eq_zero fun s _ => by rw [hA0s s, mul_zero, zero_mul], hMU]
      simp [M, N, ordCauchyMatrix]
    have hsub : (M * (1 + N)).submatrix Fin.succ Fin.succ =
        Matrix.diagonal (fun r => (x r.succ - x 0) / (x r.succ + y 0)) *
          ordCauchyMatrix (x ∘ Fin.succ) (y ∘ Fin.succ) *
          Matrix.diagonal (fun s => (y s.succ - y 0) / (x 0 + y s.succ)) := by
      ext r s
      rw [Matrix.submatrix_apply, hMU]
      simp only [M, N, Matrix.mul_diagonal, Matrix.diagonal_mul, ordCauchyMatrix, Matrix.of_apply,
        Function.comp_apply, true_and, ne_eq, Fin.succ_ne_zero, not_false_eq_true, ↓reduceIte]
      field_simp [hxy 0 0, hxy 0 s.succ, hxy r.succ 0, hxy r.succ s.succ]
      ring
    change M.det = _
    rw [hdet_eq, hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun r s => hxy r.succ s.succ),
      prod_lt_pairs_succ x, prod_lt_pairs_succ y]
    simp only [Fin.prod_univ_succ, Finset.prod_mul_distrib, Function.comp_apply,
      Finset.prod_div_distrib]
    have hdx : ∏ r : Fin d, (x r.succ + y 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ => hxy r.succ 0
    have hdy : ∏ s : Fin d, (x 0 + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => hxy 0 s.succ
    have hdxy : ∏ r : Fin d, ∏ s : Fin d, (x r.succ + y s.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ =>
        Finset.prod_ne_zero_iff.mpr fun s _ => hxy r.succ s.succ
    field_simp [hxy 0 0]

/-- **Cauchy's double-alternant determinant formula** over any field `K`, proved by inductive
Gaussian column elimination. -/
theorem det_ordCauchyMatrix {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K)
    (hxy : ∀ i j, x i + y j ≠ 0) :
    (ordCauchyMatrix x y).det * (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) =
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
        (x p.snd - x p.fst)) *
      (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.fst < p.snd),
        (y p.snd - y p.fst)) := by
  have hden : (∏ i : Fin n, ∏ j : Fin n, (x i + y j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hxy i j
  rw [det_ordCauchyMatrix_div x y hxy, div_mul_cancel₀ _ hden]
  simp only [Finset.prod_filter, Fintype.prod_prod_type]

/-- Total positivity of rectangular Cauchy matrices for strictly increasing `x, y` with
`0 < x i + y j`. -/
theorem isTotallyPositive_ordCauchyMatrix {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m n : ℕ} {x : Fin m → K} {y : Fin n → K}
    (hx : StrictMono x) (hy : StrictMono y) (hxy : ∀ i j, 0 < x i + y j) :
    IsTotallyPositive (ordCauchyMatrix x y) := by
  intro I J hIJ _
  change 0 < (ordCauchyMatrix (x ∘ I.orderEmbOfFin rfl) (y ∘ J.orderEmbOfFin hIJ.symm)).det
  rw [det_ordCauchyMatrix_div (x ∘ I.orderEmbOfFin rfl) (y ∘ J.orderEmbOfFin hIJ.symm)
    fun _ _ => (hxy _ _).ne']
  exact div_pos (mul_pos
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hp =>
      sub_pos.mpr (hx ((I.orderEmbOfFin rfl).strictMono (Finset.mem_filter.mp hp).2)))
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hp =>
      sub_pos.mpr (hy ((J.orderEmbOfFin hIJ.symm).strictMono (Finset.mem_filter.mp hp).2))))
    (Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => hxy _ _)

end Cauchy

/-! ### 4. Pascal matrix minors, determinant, and total positivity -/

section Pascal

private theorem det_shiftedPascal {R : Type*} [CommRing R] :
    ∀ (k b : ℕ),
      (Matrix.of fun (i j : Fin k) => ((b + i.val + j.val).choose i.val : R)).det = 1
  | 0, _ => Matrix.det_isEmpty
  | k + 1, b => by
    set M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => ((b + i.val + j.val).choose i.val : R)
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      Matrix.of fun i j => if j.val = i.val + 1 then -1 else 0
    have hUdet : (1 + N).det = 1 := by
      rw [Matrix.det_of_isUpperTriangular fun i j (hij : j < i) => by
        have : j.val < i.val := hij
        simp [N, ne_of_gt hij, show j.val ≠ i.val + 1 by omega]]
      exact Finset.prod_eq_one fun i _ => by simp [N]
    have hMU_col0 (i : Fin (k + 1)) : (M * (1 + N)) i 0 = M i 0 := by
      rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
      simp [N]
    have hMU_colSucc (i : Fin (k + 1)) (j : Fin k) :
        (M * (1 + N)) i j.succ = M i j.succ - M i j.castSucc := by
      rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply,
        Finset.sum_eq_single j.castSucc (fun x _ hx => by
          have : j.val ≠ x.val := fun h => hx (Fin.ext h.symm)
          simp [N, this]) (by simp)]
      simp only [N, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, ↓reduceIte]
      ring
    have hMU_row0 : ∀ j : Fin (k + 1), (M * (1 + N)) 0 j = if j = 0 then 1 else 0 :=
      Fin.cases (by simp [hMU_col0, M]) fun j' => by simp [hMU_colSucc, M]
    have hdet_U : M.det = (M * (1 + N)).det := by rw [Matrix.det_mul, hUdet, mul_one]
    rw [hdet_U, Matrix.det_succ_row_zero,
      sum_eq_single 0 (fun j _ hj => by simp [hMU_row0 j, hj]) (by simp)]
    simp only [Fin.val_zero, pow_zero, one_mul, hMU_row0 0, ↓reduceIte]
    convert det_shiftedPascal (R := R) k (b + 1) using 2
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, hMU_colSucc, M, Matrix.of_apply,
      Fin.val_succ, Fin.val_castSucc]
    rw [show b + (i.val + 1) + (j.val + 1) = (b + (i.val + 1) + j.val).succ by omega,
      Nat.choose_succ_succ, show b + (i.val + 1) + j.val = (b + 1) + i.val + j.val by omega]
    push_cast
    ring

/-- Every initial-contiguous minor of the Pascal matrix equals `1` over any commutative ring. -/
theorem orderedMinor_pascalMatrix_initial {R : Type*} [CommRing R] {m n : ℕ}
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card)
    (hIc : IsContiguousFinset I) (hJc : IsContiguousFinset J)
    (hinit : IsInitialFinset I ∨ IsInitialFinset J) :
    orderedMinor (pascalMatrix R m n) I J hIJ = 1 := by
  have hrow0 {p q : ℕ} (b k : ℕ) (hk : 0 + k ≤ p) (hb : b + k ≤ q) :
      orderedMinor (pascalMatrix R p q) (blockFinset 0 k) (blockFinset b k)
        (by rw [card_blockFinset _ _ hk, card_blockFinset _ _ hb]) = 1 := by
    rw [orderedMinor_blockFinset (pascalMatrix R p q) 0 b k hk hb]
    convert det_shiftedPascal (R := R) k b using 2
    ext i j
    simp only [pascalMatrix, Matrix.submatrix_apply, Matrix.of_apply, Nat.zero_add]
    congr 2
    omega
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact orderedMinor_eq_one_of_eq_empty (pascalMatrix R m n) hIJ rfl
  · rcases exists_orderedMinor_blockFinset_of_isContiguous (pascalMatrix R m n)
        hIJ hIne hIc hJc with ⟨a, b, ha, hb, _, hiI, hiJ, hEq⟩
    rw [hEq]
    rcases hinit with hinitI | hinitJ
    · obtain rfl := hiI hinitI
      exact hrow0 b I.card ha hb
    · obtain rfl := hiJ hinitJ
      have hT : (pascalMatrix R m n).transpose = pascalMatrix R n m := Matrix.ext fun i j => by
        simp only [pascalMatrix, Matrix.transpose_apply, Matrix.of_apply]
        rw [Nat.add_comm j.val i.val, Nat.choose_symm_add]
      rw [← Matrix.transpose_transpose (pascalMatrix R m n), orderedMinor_transpose, hT]
      exact hrow0 a I.card hb ha

/-- Every square Pascal matrix has determinant `1` over any commutative ring. -/
theorem det_pascalMatrix (R : Type*) [CommRing R] (n : ℕ) : (pascalMatrix R n n).det = 1 := by
  rw [← orderedMinor_univ]
  exact orderedMinor_pascalMatrix_initial Finset.univ Finset.univ rfl
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ _ => Finset.mem_univ _)
    (Or.inl fun _ _ _ _ => Finset.mem_univ _)

/-- Every rectangular Pascal matrix over a linearly ordered field is totally positive. -/
theorem isTotallyPositive_pascalMatrix (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (m n : ℕ) : IsTotallyPositive (pascalMatrix K m n) := by
  rw [isTotallyPositive_iff_initialContiguous]
  intro I J hIJ _ hIc hJc hinit
  rw [orderedMinor_pascalMatrix_initial I J hIJ hIc hJc hinit]
  exact zero_lt_one

end Pascal

end Cslib.LinearAlgebra.TotalPositivity
