/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants with a common block of columns, evaluated by the kernel

`borderedDets n rows` takes `n + 1` rational rows of one length `n + q` and returns the `q`
determinants of the `(n + 1) × (n + 1)` matrices formed by the first `n` columns and one of the
last `q` columns. One Gaussian elimination on the first `n` columns gives all of them: the first
row with a nonzero leading entry is the pivot, its multiples clear the first column of the other
rows, and the signed pivot multiplies the determinants of the rest. Rows that need no clearing are
kept, which makes the elimination cheap on sparse equations.

By Cramer's rule such determinants solve a linear system for several right sides at once. A checker
that needs the **sign** of a determinant, and not only that it is nonzero, uses them.

## Main definitions

* `Cslib.LinearAlgebra.clearHead`: one elimination step on a row.
* `Cslib.LinearAlgebra.borderedDets`.

## Main results

* `Cslib.LinearAlgebra.getD_borderedDets`: the entries are the determinants (`Matrix.det`).

The proof does not follow a source.
-/

public section

open Matrix

namespace Cslib.LinearAlgebra

/-- The row `s` without its first entry, after subtracting the multiple of the pivot row `r` that
clears it. Zero entries are skipped, since circuit equations are sparse. -/
@[expose] def clearHead (r s : List ℚ) : List ℚ :=
  if s.getD 0 0 = 0 then s.tail else
    let c := s.getD 0 0 / r.getD 0 0
    List.zipWith (fun x y => if y = 0 then x else x - c * y) s.tail r.tail

private theorem length_clearHead {r s : List ℚ} (h : s.length = r.length) :
    (clearHead r s).length = r.length - 1 := by
  rw [clearHead]
  split_ifs <;> simp [h]

/-- `clearHead` is one step of Gaussian elimination, on rows of equal length. -/
private theorem getD_clearHead {r s : List ℚ} (h : s.length = r.length) (j : ℕ) :
    (clearHead r s).getD j 0 =
      s.getD (j + 1) 0 - s.getD 0 0 / r.getD 0 0 * r.getD (j + 1) 0 := by
  simp only [clearHead, List.getD_eq_getElem?_getD]
  split_ifs with h0
  · simp [h0]
  · by_cases hj : j + 1 < s.length
    · by_cases hy : r[j + 1]'(h ▸ hj) = 0 <;>
        simp [hj, h ▸ hj, Nat.lt_sub_of_add_lt hj, Nat.lt_sub_of_add_lt (h ▸ hj), hy]
    · rw [List.getElem?_eq_none (by simp only [List.length_zipWith, List.length_tail]; omega)]
      simp [List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none (h ▸ not_lt.1 hj)]

/-- The determinants of the matrices formed by the first `n` columns of `n + 1` rows and each one
of the further columns, by Gaussian elimination on the first row whose leading entry is nonzero.
The empty list stands for zeros. -/
@[expose] def borderedDets : ℕ → List (List ℚ) → List ℚ
  | 0, rows => rows.headD []
  | n + 1, rows =>
    let p := rows.findIdx (·.getD 0 0 != 0)
    let r := rows.getD p []
    let a := r.getD 0 0
    if a = 0 then [] else
      (borderedDets n ((rows.eraseIdx p).map (clearHead r))).map ((if p % 2 = 0 then a else -a) * ·)

/-- Clearing the first column with the pivot row `p` leaves the signed pivot times the determinant
of the remaining rows. -/
private theorem det_eq_pivot_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (p : Fin (n + 1)) (hp : A p 0 ≠ 0) :
    A.det = (-1) ^ (p : ℕ) * A p 0 * (Matrix.of fun (i j : Fin n) =>
      A (p.succAbove i) j.succ - A (p.succAbove i) 0 / A p 0 * A p j.succ).det := by
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if i = p then A p j else A i j - A i 0 / A p 0 * A p j with hB
  have hAB : A.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const (fun i => if i = p then 0 else A i 0 / A p 0) p
      (by simp) fun i j => by
        by_cases h : i = p <;> simp [hB, h]
  rw [hAB, det_succ_column_zero, Finset.sum_eq_single p]
  · congr 1
    · simp [hB]
    · congr 1
      ext i j
      simp [hB, Fin.succAbove_ne]
  · intro i _ hi
    simp [hB, hi, div_mul_cancel₀ _ hp]
  · simp

/-- Dropping row `t` renumbers the other rows by `Fin.succAbove`. -/
private theorem getD_map_eraseIdx {n : ℕ} {rows : List (List ℚ)} (f : List ℚ → List ℚ)
    (hl : rows.length = n + 2) (t : Fin (n + 2)) (i : Fin (n + 1)) :
    ((rows.eraseIdx t).map f).getD i [] = f (rows.getD (t.succAbove i) []) := by
  have hi : (i : ℕ) < (rows.eraseIdx t).length := by
    simp only [List.length_eraseIdx, hl, t.isLt, ite_true]
    omega
  have ht : (t.succAbove i : ℕ) < rows.length := (t.succAbove i).isLt.trans_eq hl.symm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
    List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some,
    List.getElem_eraseIdx]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- **The entries of `borderedDets` are determinants**: on `n + 1` rows of one length, entry `k` is
the determinant of the first `n` columns bordered by column `n + k`, where columns beyond the rows
are zero. -/
theorem getD_borderedDets {k : ℕ} : ∀ (n m : ℕ) (rows : List (List ℚ)),
    rows.length = n + 1 → (∀ r ∈ rows, r.length = m) →
    (borderedDets n rows).getD k 0 = (Matrix.of fun i j : Fin (n + 1) =>
      (rows.getD i []).getD (if (j : ℕ) < n then j else n + k) 0).det
  | 0, _, rows, hl, _ => by
    obtain ⟨r, rfl⟩ := List.length_eq_one_iff.1 hl
    simp [borderedDets]
  | n + 1, m, rows, hl, hr => by
    set p := rows.findIdx (·.getD 0 0 != 0) with hp
    set A := Matrix.of fun i j : Fin (n + 2) =>
      (rows.getD i []).getD (if (j : ℕ) < n + 1 then j else n + 1 + k) 0 with hA
    have hget {k : ℕ} (hk : k < n + 2) : rows.getD k [] = rows[k]'(hk.trans_eq hl.symm) := by
      simp [List.getD_eq_getElem?_getD, hl, hk]
    have hw {k : ℕ} (hk : k < n + 2) : (rows.getD k []).length = m := by
      rw [hget hk]
      exact hr _ (List.getElem_mem _)
    have hA0 (i : Fin (n + 2)) : A i 0 = (rows.getD i []).getD 0 0 := by simp [hA]
    simp only [borderedDets, ← hp]
    by_cases ha : (rows.getD p []).getD 0 0 = 0
    · rw [ite_eq_left ha]
      refine (det_eq_zero_of_column_eq_zero 0 fun i => ?_).symm
      have hpl : rows.length ≤ p := by
        by_contra! h
        have := List.findIdx_getElem (w := h)
        rw [← hget (h.trans_eq hl), bne_iff_ne] at this
        exact this ha
      have := List.not_of_lt_findIdx (xs := rows) (p := (·.getD 0 0 != 0)) (i := i) (by omega)
      rw [← hget i.isLt, bne_eq_false_iff_eq] at this
      rw [hA0]
      exact this
    · have hpl : p < n + 2 := by
        by_contra! h
        exact ha (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (hl.trans_le h)])
      have hlen : (rows.eraseIdx p).length = n + 1 := by simp [List.length_eraseIdx, hl, hpl]
      set t : Fin (n + 2) := ⟨p, hpl⟩ with ht
      have hmap (b : ℚ) (l : List ℚ) : (l.map (b * ·)).getD k 0 = b * l.getD k 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases l[k]? <;> simp
      rw [ite_eq_right ha, hmap, getD_borderedDets n (m - 1) _ (by simpa using hlen) ?_,
        det_eq_pivot_mul _ t ?_]
      · congr 1
        · rw [hA0]
          rcases Nat.mod_two_eq_zero_or_one p with hs | hs
          · simp [ht, hs, (Nat.even_iff.2 hs).neg_one_pow]
          · simp [ht, hs, (Nat.odd_iff.2 hs).neg_one_pow]
        · congr 1
          ext i j
          have hsa := getD_map_eraseIdx (clearHead (rows.getD p [])) hl t i
          have hc : (if (j.succ : ℕ) < n + 1 then (j.succ : ℕ) else n + 1 + k) =
              (if (j : ℕ) < n then (j : ℕ) else n + k) + 1 := by
            rw [Fin.val_succ]
            split_ifs <;> omega
          rw [Matrix.of_apply, Matrix.of_apply, hA0, hA0,
            show ((rows.eraseIdx p).map _).getD i [] = _ from hsa,
            getD_clearHead ((hw (t.succAbove i).isLt).trans (hw hpl).symm)]
          simp only [hA, Matrix.of_apply, hc, ht]
      · rw [hA0]
        exact ha
      · simp only [List.mem_map]
        rintro _ ⟨s, hs, rfl⟩
        rw [length_clearHead ((hr s (List.mem_of_mem_eraseIdx hs)).trans (hw hpl).symm), hw hpl]

end Cslib.LinearAlgebra
