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
  grind [tridiagonal_apply]

/-- Transposing a tridiagonal matrix swaps its superdiagonal and subdiagonal. -/
theorem tridiagonal_transpose {S : Type*} [Zero S] (a b c : ℕ → S) (n : ℕ) :
    Matrix.transpose (tridiagonal a b c n) = tridiagonal c b a n := by
  ext i j
  grind [Matrix.transpose_apply, tridiagonal_apply]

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
  trans ∑ k ∈ range n,
    ((if i.val = k then b i.val * u k else 0) +
      (if i.val + 1 = k then a i.val * u k else 0) +
      (if k + 1 = i.val then c k * u k else 0))
  · rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by grind [tridiagonal_apply, add_zero, zero_add, zero_mul]
  · simp only [sum_add_distrib, sum_ite_eq, mem_range, i.isLt, ↓reduceIte]
    congr 1
    cases h : i.val with
    | zero => simp
    | succ m => simp [sum_ite_eq', show m < n by omega]

/-- Quadratic form of `tridiagonal a b c n` on a sequence `v : ℕ → S`. -/
theorem dotProduct_tridiagonal_mulVec {S : Type*} [CommSemiring S] (a b c v : ℕ → S) (n : ℕ) :
    dotProduct (fun i : Fin n => v i.val)
        ((tridiagonal a b c n).mulVec fun i : Fin n => v i.val) =
      ∑ i ∈ range n, b i * (v i) ^ 2 +
        ∑ m ∈ range (n - 1), (a m + c m) * (v m * v (m + 1)) := by
  cases n with
  | zero => simp [dotProduct]
  | succ k =>
    simp only [dotProduct, tridiagonal_mulVec]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      v i * (b i * v i + (if i + 1 < k + 1 then a i * v (i + 1) else 0) +
        (if 0 < i then c (i - 1) * v (i - 1) else 0)))]
    simp only [mul_add, sum_add_distrib, Nat.add_sub_cancel]
    rw [sum_range_succ (fun i => v i * if i + 1 < k + 1 then a i * v (i + 1) else 0),
      sum_range_succ' (fun i => v i * if 0 < i then c (i - 1) * v (i - 1) else 0)]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
    rw [add_assoc, ← sum_add_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun m hm => ?_)
    rw [ite_eq_left (Nat.succ_lt_succ (mem_range.mp hm))]
    ring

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
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, tridiagonal_apply]
  split_ifs with h0 h1 h2
  · rw [h0, mul_comm]
  · simp only [← h1, prod_range_succ, mul_comm (a i.val), mul_assoc]
  · simp only [← h2, prod_range_succ, mul_assoc, mul_comm (d j.val * c j.val)]
  · simp only [mul_zero, zero_mul]

private theorem charmatrix_tridiagonal_submatrix {S : Type*} [CommRing S] (a b c : ℕ → S)
    {n k : ℕ} (f g : Fin k → Fin n) (hf : ∀ i : Fin k, (f i).val = i.val)
    (hg : ∀ i : Fin k, (g i).val = i.val) :
    (tridiagonal a b c n).charmatrix.submatrix f g = (tridiagonal a b c k).charmatrix := by
  obtain rfl : g = f := funext fun i => Fin.ext ((hg i).trans (hf i).symm)
  rw [← Matrix.charmatrix_submatrix _ fun i j e => Fin.ext (by rw [← hf i, ← hf j, e])]
  exact congrArg Matrix.charmatrix (Matrix.ext fun i j => by simp [tridiagonal_apply, hf])

private theorem charmatrix_tridiagonal_apply_zero {S : Type*} [CommRing S] (a b c : ℕ → S)
    {n : ℕ} {i j : Fin n} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    (tridiagonal a b c n).charmatrix i j = 0 := by
  rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.ne_of_val_ne (by omega)), tridiagonal_apply]
  split_ifs <;> first | omega | simp

/-- Characteristic polynomial of a `1 × 1` tridiagonal matrix. -/
theorem charpoly_tridiagonal_one {S : Type*} [CommRing S] (a b c : ℕ → S) :
    (tridiagonal a b c 1).charpoly = X - C (b 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, tridiagonal_apply]
  simp

/-- Three-term recurrence for the characteristic polynomial of `tridiagonal a b c`. -/
theorem charpoly_tridiagonal_add_two {S : Type*} [CommRing S] (a b c : ℕ → S) (m : ℕ) :
    (tridiagonal a b c (m + 2)).charpoly =
      (X - C (b (m + 1))) * (tridiagonal a b c (m + 1)).charpoly -
        C (a m * c m) * (tridiagonal a b c m).charpoly := by
  have hjne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  have hcol : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
    simp [Fin.succAbove]
  have hBdet : ((tridiagonal a b c (m + 2)).charmatrix.submatrix
      (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove).det =
      (-C (a m)) * (tridiagonal a b c m).charpoly := by
    rw [Matrix.det_succ_column _ (Fin.last m), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun i _ => by
        rw [Matrix.submatrix_apply, Fin.succAbove_last, hcol,
          charmatrix_tridiagonal_apply_zero _ _ _ (Or.inl (Nat.succ_lt_succ i.isLt)),
          mul_zero, zero_mul],
      zero_add, Even.neg_one_pow ⟨(Fin.last m : ℕ), rfl⟩, one_mul, Matrix.submatrix_apply,
      Fin.succAbove_last, hcol, Matrix.charmatrix_apply_ne _ _ _ hjne, tridiagonal_apply,
      Matrix.submatrix_submatrix, charmatrix_tridiagonal_submatrix a b c _ _
        (fun _ => by simp) (fun i => by simp [Fin.succAbove, Fin.lt_def])]
    simp [Matrix.charpoly]
  rw [Matrix.charpoly, Matrix.det_succ_row _ (Fin.last (m + 1)), Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun i _ => by
      rw [charmatrix_tridiagonal_apply_zero _ _ _ (Or.inr (Nat.succ_lt_succ i.isLt)),
        mul_zero, zero_mul],
    zero_add, Even.neg_one_pow ⟨(Fin.last (m + 1) : ℕ), rfl⟩,
    Odd.neg_one_pow ⟨m, by simp only [Fin.val_last, Fin.val_castSucc]; omega⟩,
    one_mul, hBdet,
    charmatrix_tridiagonal_submatrix a b c _ _ (fun _ => by simp) (fun _ => by simp),
    Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ hjne.symm,
    tridiagonal_apply, tridiagonal_apply, C_mul]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte, Matrix.charpoly,
    show m + 1 ≠ m by omega, show m + 1 + 1 ≠ m by omega]
  ring

end Cslib.ForMathlib.Matrix
