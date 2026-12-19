/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Tridiagonal matrices

Defines `Cslib.ForMathlib.Matrix.tridiagonal a b c n`, the `n × n` tridiagonal matrix with
superdiagonal `a`, diagonal `b`, and subdiagonal `c`, together with its entrywise specification,
transpose/symmetry lemmas, matrix-vector product formula, diagonal intertwining, and
three-term characteristic-polynomial recurrence.

Follow-up work consolidating sibling module-local tridiagonal helpers and Jacobi-matrix consumers is
tracked in #17961.

## Main definitions

* `Cslib.ForMathlib.Matrix.tridiagonal`: the `n × n` tridiagonal matrix with superdiagonal `a`,
  diagonal `b`, and subdiagonal `c`.

## Main results

* `Cslib.ForMathlib.Matrix.tridiagonal_transpose`, `Cslib.ForMathlib.Matrix.isSymm_tridiagonal`:
  transpose swaps superdiagonal and subdiagonal; `a = c → (tridiagonal a b c n).IsSymm`.
* `Cslib.ForMathlib.Matrix.tridiagonal_mulVec`,
  `Cslib.ForMathlib.Matrix.dotProduct_tridiagonal_mulVec`: row-wise three-term action and
  quadratic form on sequences.
* `Cslib.ForMathlib.Matrix.diagonal_mul_tridiagonal`: diagonal intertwining scaling superdiagonal
  and subdiagonal weights (yielding diagonal similarity when the diagonal entries are units).
* `Cslib.ForMathlib.Matrix.charpoly_tridiagonal_add_two`: three-term characteristic-polynomial
  recurrence
  `(tridiagonal a b c (m + 2)).charpoly = (X - C (b (m + 1))) * p_{m+1} - C (a m * c m) * p_m`
  (where `p_k = (tridiagonal a b c k).charpoly`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.ForMathlib.Matrix

open Finset Polynomial

/-- The `n × n` tridiagonal matrix with superdiagonal `a`, diagonal `b`, and subdiagonal `c`:
entry `(i, j)` is `b i` for `i = j`, `a i` for `i + 1 = j`, `c j` for `j + 1 = i`, and `0`
otherwise. -/
def tridiagonal {S : Type*} [Zero S] (a b c : ℕ → S) (n : ℕ) : Matrix (Fin n) (Fin n) S :=
  fun i j =>
    if i.val = j.val then b i.val
    else if i.val + 1 = j.val then a i.val
    else if j.val + 1 = i.val then c j.val
    else 0

/-- Entrywise specification of `tridiagonal`. -/
theorem tridiagonal_apply {S : Type*} [Zero S] (a b c : ℕ → S) (n : ℕ) (i j : Fin n) :
    tridiagonal a b c n i j =
      if i.val = j.val then b i.val
      else if i.val + 1 = j.val then a i.val
      else if j.val + 1 = i.val then c j.val
      else 0 := by
  conv_lhs => unfold tridiagonal

/-- Congruence for `tridiagonal` depending only on the entries read within `Fin n`. -/
theorem tridiagonal_congr {S : Type*} [Zero S] {a a' b b' c c' : ℕ → S} {n : ℕ}
    (ha : ∀ m : ℕ, m + 1 < n → a m = a' m) (hb : ∀ m : ℕ, m < n → b m = b' m)
    (hc : ∀ m : ℕ, m + 1 < n → c m = c' m) :
    tridiagonal a b c n = tridiagonal a' b' c' n := by
  ext i j
  rw [tridiagonal_apply, tridiagonal_apply]
  split_ifs with h0 h1 h2
  · exact hb i.val i.isLt
  · exact ha i.val (by omega)
  · exact hc j.val (by omega)
  · rfl

/-- Transposing a tridiagonal matrix swaps its superdiagonal and subdiagonal. -/
theorem tridiagonal_transpose {S : Type*} [Zero S] (a b c : ℕ → S) (n : ℕ) :
    Matrix.transpose (tridiagonal a b c n) = tridiagonal c b a n := by
  ext i j
  rw [Matrix.transpose_apply, tridiagonal_apply, tridiagonal_apply]
  by_cases h0 : i.val = j.val
  · rw [ite_eq_left h0.symm, ite_eq_left h0, h0]
  · by_cases h1 : i.val + 1 = j.val
    · rw [ite_eq_right (Ne.symm h0), ite_eq_right (by omega : j.val + 1 ≠ i.val), ite_eq_left h1,
        ite_eq_right h0, ite_eq_left h1]
    · by_cases h2 : j.val + 1 = i.val
      · rw [ite_eq_right (Ne.symm h0), ite_eq_left h2, ite_eq_right h0, ite_eq_right h1,
          ite_eq_left h2]
      · simp only [Ne.symm h0, h0, h1, h2, ↓reduceIte]

/-- A tridiagonal matrix with equal superdiagonal and subdiagonal entries is symmetric. -/
theorem isSymm_tridiagonal {S : Type*} [Zero S] (b s : ℕ → S) (n : ℕ) :
    (tridiagonal s b s n).IsSymm :=
  tridiagonal_transpose s b s n

/-- Row-wise action of `tridiagonal a b c n` on a sequence `u : ℕ → S`. -/
theorem tridiagonal_mulVec {S : Type*} [NonUnitalNonAssocSemiring S] (a b c u : ℕ → S)
    (n : ℕ) (i : Fin n) :
    (tridiagonal a b c n).mulVec (fun j => u j.val) i =
      b i.val * u i.val + (if i.val + 1 < n then a i.val * u (i.val + 1) else 0) +
        (if 0 < i.val then c (i.val - 1) * u (i.val - 1) else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin n) :
      tridiagonal a b c n i j * u j.val =
        (if j.val = i.val then b i.val * u j.val else 0) +
          (if j.val = i.val + 1 then a i.val * u j.val else 0) +
          (if j.val + 1 = i.val then c j.val * u j.val else 0) := by
    rw [tridiagonal_apply]
    by_cases h0 : i.val = j.val
    · rw [ite_eq_left h0, ite_eq_left h0.symm, ite_eq_right (by omega : j.val ≠ i.val + 1),
        ite_eq_right (by omega : j.val + 1 ≠ i.val), add_zero, add_zero]
    · by_cases h1 : i.val + 1 = j.val
      · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right (Ne.symm h0), ite_eq_left h1.symm,
          ite_eq_right (by omega : j.val + 1 ≠ i.val), zero_add, add_zero]
      · by_cases h2 : j.val + 1 = i.val
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right (Ne.symm h0),
            ite_eq_right (Ne.symm h1), ite_eq_left h2, zero_add, zero_add]
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, zero_mul,
            ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm h1), ite_eq_right h2,
            add_zero, add_zero]
  have hdiag :
      (∑ j : Fin n, if j.val = i.val then b i.val * u j.val else 0) = b i.val * u i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = i.val then b i.val * u k else 0),
      sum_ite_eq', ite_eq_left (mem_range.mpr i.isLt)]
  have hsup : (∑ j : Fin n, if j.val = i.val + 1 then a i.val * u j.val else 0) =
      if i.val + 1 < n then a i.val * u (i.val + 1) else 0 := by
    simp only [Fin.sum_univ_eq_sum_range (fun k => if k = i.val + 1 then a i.val * u k else 0),
      sum_ite_eq', mem_range]
  have hsub : (∑ j : Fin n, if j.val + 1 = i.val then c j.val * u j.val else 0) =
      if 0 < i.val then c (i.val - 1) * u (i.val - 1) else 0 := by
    by_cases hpos : 0 < i.val
    · simp_rw [show ∀ j : Fin n, (j.val + 1 = i.val) ↔ (j.val = i.val - 1) by intro; omega]
      rw [Fin.sum_univ_eq_sum_range (fun k => if k = i.val - 1 then c k * u k else 0),
        sum_ite_eq', ite_eq_left hpos, ite_eq_left (mem_range.mpr (by omega))]
    · rw [ite_eq_right hpos]
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  simp_rw [hterm, sum_add_distrib, hdiag, hsup, hsub]

/-- Quadratic form of `tridiagonal a b c n` on a sequence `v : ℕ → S`. -/
theorem dotProduct_tridiagonal_mulVec {S : Type*} [CommSemiring S] (a b c v : ℕ → S) (n : ℕ) :
    dotProduct (fun i : Fin n => v i.val)
        ((tridiagonal a b c n).mulVec fun i : Fin n => v i.val) =
      ∑ i ∈ range n, b i * (v i) ^ 2 +
        ∑ m ∈ range (n - 1), (a m + c m) * (v m * v (m + 1)) := by
  rw [dotProduct]
  simp_rw [tridiagonal_mulVec]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    v i * (b i * v i + (if i + 1 < n then a i * v (i + 1) else 0) +
      (if 0 < i then c (i - 1) * v (i - 1) else 0))) n]
  simp_rw [mul_add, sum_add_distrib]
  have hdiag : (∑ i ∈ range n, v i * (b i * v i)) = ∑ i ∈ range n, b i * (v i) ^ 2 :=
    sum_congr rfl fun _ _ => by ring
  have hsup : (∑ i ∈ range n, v i * if i + 1 < n then a i * v (i + 1) else 0) =
      ∑ m ∈ range (n - 1), a m * (v m * v (m + 1)) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, sum_range_succ, ite_eq_right (lt_irrefl _), mul_zero, add_zero]
      refine sum_congr rfl fun m hm => ?_
      rw [ite_eq_left (Nat.succ_lt_succ (mem_range.mp hm))]
      ring
  have hsub : (∑ i ∈ range n, v i * if 0 < i then c (i - 1) * v (i - 1) else 0) =
      ∑ m ∈ range (n - 1), c m * (v m * v (m + 1)) := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, sum_range_succ', ite_eq_right (lt_irrefl 0), mul_zero, add_zero]
      refine sum_congr rfl fun m _ => ?_
      rw [ite_eq_left (Nat.succ_pos m), Nat.add_sub_cancel]
      ring
  rw [hdiag, hsup, hsub, add_assoc, ← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)

/-- Diagonal intertwining
`D * tridiagonal (d * a) b c n = tridiagonal a b (d * c) n * D`,
where `D = diagonal (fun i => ∏ j ∈ range i.val, d j)` (yielding diagonal similarity when the
diagonal entries are units). -/
theorem diagonal_mul_tridiagonal {S : Type*} [CommSemiring S] (a b c d : ℕ → S) (n : ℕ) :
    Matrix.diagonal (fun i : Fin n => ∏ j ∈ range i.val, d j) *
        tridiagonal (fun m => d m * a m) b c n =
      tridiagonal a b (fun m => d m * c m) n *
        Matrix.diagonal (fun i : Fin n => ∏ j ∈ range i.val, d j) := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, tridiagonal_apply, tridiagonal_apply]
  by_cases h0 : i.val = j.val
  · rw [ite_eq_left h0, ite_eq_left h0, h0, mul_comm]
  · by_cases h1 : i.val + 1 = j.val
    · rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1, ← h1,
        prod_range_succ]
      ring
    · by_cases h2 : j.val + 1 = i.val
      · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_right h0, ite_eq_right h1,
          ite_eq_left h2, ← h2, prod_range_succ]
        ring
      · simp only [h0, h1, h2, ↓reduceIte, mul_zero, zero_mul]

private theorem charmatrix_tridiagonal_submatrix {S : Type*} [CommRing S] (a b c : ℕ → S)
    {n k : ℕ} (f : Fin k → Fin n) (hf : ∀ i : Fin k, (f i).val = i.val) :
    (tridiagonal a b c n).charmatrix.submatrix f f = (tridiagonal a b c k).charmatrix := by
  rw [← Matrix.charmatrix_submatrix _ fun i j e => Fin.ext (by rw [← hf i, ← hf j, e])]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, tridiagonal_apply, hf]

private theorem charmatrix_tridiagonal_apply_zero {S : Type*} [CommRing S] (a b c : ℕ → S)
    {n : ℕ} {i j : Fin n} (h0 : i ≠ j) (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) :
    (tridiagonal a b c n).charmatrix i j = 0 := by
  rw [Matrix.charmatrix_apply_ne _ _ _ h0, tridiagonal_apply]
  have hv : i.val ≠ j.val := fun e => h0 (Fin.ext e)
  simp only [hv, h1, h2, ↓reduceIte, map_zero, neg_zero]

/-- Characteristic polynomial of a `1 × 1` tridiagonal matrix. -/
theorem charpoly_tridiagonal_one {S : Type*} [CommRing S] (a b c : ℕ → S) :
    (tridiagonal a b c 1).charpoly = X - C (b 0) := by
  change (tridiagonal a b c 1).charmatrix.det = _
  rw [Matrix.det_fin_one, Matrix.charmatrix_apply_eq, tridiagonal_apply]
  simp only [Fin.val_zero, ↓reduceIte]

/-- Three-term recurrence for the characteristic polynomial of `tridiagonal a b c`. -/
theorem charpoly_tridiagonal_add_two {S : Type*} [CommRing S] (a b c : ℕ → S) (m : ℕ) :
    (tridiagonal a b c (m + 2)).charpoly =
      (X - C (b (m + 1))) * (tridiagonal a b c (m + 1)).charpoly -
        C (a m * c m) * (tridiagonal a b c m).charpoly := by
  let A := (tridiagonal a b c (m + 2)).charmatrix
  let j₀ : Fin (m + 2) := (Fin.last m).castSucc
  let j₁ : Fin (m + 2) := Fin.last (m + 1)
  have hjne : j₀ ≠ j₁ := Fin.ne_of_lt (by simp [j₀, j₁])
  change A.det = _
  rw [Matrix.det_succ_row A j₁, Finset.sum_eq_add j₁ j₀ hjne.symm]
  · have hcp1 : (A.submatrix j₁.succAbove j₁.succAbove).det =
        (tridiagonal a b c (m + 1)).charpoly :=
      congrArg Matrix.det (charmatrix_tridiagonal_submatrix a b c _ fun _ => by simp [j₁])
    let B := A.submatrix j₁.succAbove j₀.succAbove
    have hcol : j₀.succAbove (Fin.last m) = j₁ := by simp [j₀, j₁, Fin.succAbove]
    have hBdet : B.det = (-C (a m)) * (tridiagonal a b c m).charpoly := by
      rw [Matrix.det_succ_column B (Fin.last m),
        Finset.sum_eq_single_of_mem (Fin.last m) (Finset.mem_univ _)]
      · have hv : B (Fin.last m) (Fin.last m) = -C (a m) := by
          dsimp only [B, A]
          rw [Matrix.submatrix_apply, Fin.succAbove_last, hcol,
            Matrix.charmatrix_apply_ne _ _ _ hjne, tridiagonal_apply]
          simp [j₀, j₁]
        have hm : B.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
            (tridiagonal a b c m).charmatrix := by
          change A.submatrix _ (j₀.succAbove ∘ (Fin.last m).succAbove) = _
          rw [show j₀.succAbove ∘ (Fin.last m).succAbove = j₁.succAbove ∘ (Fin.last m).succAbove by
            ext i; simp [j₀, j₁, Fin.succAbove, Fin.lt_def]]
          exact charmatrix_tridiagonal_submatrix a b c _ fun _ => by simp [j₁]
        rw [Even.neg_one_pow ⟨(Fin.last m : ℕ), rfl⟩, one_mul, hv, hm]
        rfl
      · intro i _ hi
        have him : i.val ≠ m := fun e => hi (Fin.ext e)
        have hsub : j₁.succAbove i = i.castSucc := by simp [j₁]
        dsimp only [B, A]
        rw [Matrix.submatrix_apply, hsub, hcol,
          charmatrix_tridiagonal_apply_zero _ _ _ (Fin.ne_of_lt (Fin.castSucc_lt_last i))
            (by simp; omega) (by simp; omega), mul_zero, zero_mul]
    have hdiag : A j₁ j₁ = X - C (b (m + 1)) := by
      dsimp only [A]
      rw [Matrix.charmatrix_apply_eq, tridiagonal_apply]
      simp [j₁]
    have hA0 : A j₁ j₀ = -C (c m) := by
      dsimp only [A]
      rw [Matrix.charmatrix_apply_ne _ _ _ hjne.symm, tridiagonal_apply]
      simp [j₀, j₁, show m + 1 + 1 ≠ m by omega]
    have hsgn1 : (-1 : S[X]) ^ ((j₁ : ℕ) + (j₁ : ℕ)) = 1 :=
      Even.neg_one_pow ⟨(j₁ : ℕ), rfl⟩
    have hsgn0 : (-1 : S[X]) ^ ((j₁ : ℕ) + (j₀ : ℕ)) = -1 :=
      Odd.neg_one_pow ⟨m, by simp [j₁, j₀]; omega⟩
    rw [hsgn1, one_mul, hdiag, hcp1, hsgn0, hA0,
      show (A.submatrix j₁.succAbove j₀.succAbove).det = B.det from rfl, hBdet, C_mul]
    ring
  · intro j _ ⟨h1, h0⟩
    have : j.val ≠ m + 1 ∧ j.val ≠ m := ⟨fun e => h1 (Fin.ext e), fun e => h0 (Fin.ext e)⟩
    dsimp only [A]
    rw [charmatrix_tridiagonal_apply_zero _ _ _
      (Fin.ne_of_gt ((Fin.lt_def).mpr (by simp only [j₁, Fin.val_last]; omega)))
      (by simp only [j₁, Fin.val_last]; omega) (by simp only [j₁, Fin.val_last]; omega),
      mul_zero, zero_mul]
  all_goals exact fun h => (h (Finset.mem_univ _)).elim

end Cslib.ForMathlib.Matrix
