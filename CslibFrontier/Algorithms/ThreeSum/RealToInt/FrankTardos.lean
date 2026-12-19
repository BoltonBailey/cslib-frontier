/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Defs
import CslibFrontier.Algorithms.LatticeReduction.LLL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frank–Tardos Hyperplane-Sign-Preserving Integer Rounding via LLL

This module formalizes the Frank–Tardos rounding pipeline used in
[FischerPolakSchmidt2026], Section 3.1 (pp. 10–12), following the exposition of
[Eisenbrand2010] (Lemma 14.9 and Theorem 14.30) and building directly on the
executable `3/4`-LLL basis reduction algorithm `Cslib.Algorithms.LatticeReduction.lll`
([LenstraLenstraLovasz1982]).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.dirichletRat`: constructive simultaneous Diophantine
  approximation for rational vectors via `Cslib.Algorithms.LatticeReduction.lll`
  ([FischerPolakSchmidt2026], Theorem 3.2; [Eisenbrand2010], Lemma 14.9).
* `Cslib.Algorithms.ThreeSum.RealToInt.dirichletReal`: real simultaneous Diophantine approximation
  via rational rounding ([FischerPolakSchmidt2026], Corollary 3.3; [Eisenbrand2010],
  Theorem 14.30).
* `Cslib.Algorithms.ThreeSum.RealToInt.frankTardos`: recursive Frank–Tardos integer rounding
  preserving all `{-1, 0, 1}` hyperplane signs with entry bound `2 ^ (5 * d ^ 3)`
  ([FischerPolakSchmidt2026], Theorem 1.4 / 3.1; [FrankTardos1987]).
* `Cslib.Algorithms.ThreeSum.RealToInt.frankTardosBounded`,
  `Cslib.Algorithms.ThreeSum.RealToInt.frankTardosThreshold`: black-box extensions to bounded
  integer coefficients `[-C, C]^d` and scaled threshold tests `|α · x| ≤ c Δ ↔ |v · x| ≤ c D`
  ([FischerPolakSchmidt2026], Remark 3.1).

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.dirichletRat_spec`: `1 ≤ q ≤ 2^(d^2) * Q^d` and
  `|q * α i - p i| < 1 / Q`.
* `Cslib.Algorithms.ThreeSum.RealToInt.floor_ratio_eq_iff_comparison`: exact comparison-addition
  characterization `⌊(a / β) * N⌋ = k ↔ k * β ≤ N * a < (k + 1) * β` for rational rounding
  ([FischerPolakSchmidt2026], §3.1.1–§3.1.2).
* `Cslib.Algorithms.ThreeSum.RealToInt.dirichletReal_spec`: `1 ≤ q ≤ 2^(d^2 + d) * Q^d` and
  `|q * α i - p i * ‖α‖| < ‖α‖ / Q`.
* `Cslib.Algorithms.ThreeSum.RealToInt.frankTardos_sign_iff`,
  `Cslib.Algorithms.ThreeSum.RealToInt.frankTardos_abs_le`: exact `{-1, 0, 1}` hyperplane sign
  preservation and `|v i| ≤ 2^(5 * d^3)`.
* `Cslib.Algorithms.ThreeSum.RealToInt.frankTardosBounded_spec`,
  `Cslib.Algorithms.ThreeSum.RealToInt.frankTardosThreshold_spec`: Remark 3.1 coefficient and
  threshold preservation.
* `Cslib.Algorithms.ThreeSum.RealToInt.distinctThreeSum_iff_hasSolution_frankTardos`: direct
  equivalence between real distinct-position 3SUM and canonical integer 3SUM
  (`Cslib.Algorithms.ThreeSum.HasSolution`).

No Turing-machine or Word-RAM running-time bound is proved in this module; the constructive
rational core invokes `Cslib.Algorithms.LatticeReduction.lll`, whose square-matrix Turing-machine
polynomial-time realization lives in `CslibFrontier.Algorithms.LatticeReduction.LLLPolyTime`.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], arXiv:2610.10153, §1.2 and §3.1, pp. 4 and 10–12.
* [A. Frank and É. Tardos, *An application of simultaneous Diophantine approximation in
  combinatorial optimization*][FrankTardos1987].
* [F. Eisenbrand, *Integer programming and algorithmic geometry of numbers*][Eisenbrand2010],
  Lemma 14.9 and Theorem 14.30.
* [A. K. Lenstra, H. W. Lenstra Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982].
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset InnerProductSpace Cslib.Algorithms.LatticeReduction
open scoped Matrix

/-! ### Section 1: Determinant First-Vector Bound for `Cslib.Algorithms.LatticeReduction.lll` -/

/-- View a `Vector (Vector ℤ m) n` as an `n × m` integer matrix whose rows are `rows B`. -/
private def rowMatrix {m n : ℕ} (B : Vector (Vector ℤ m) n) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of (rows B)

private theorem rowMatrix_apply {m n : ℕ} (B : Vector (Vector ℤ m) n) (i : Fin n) (j : Fin m) :
    rowMatrix B i j = rows B i j :=
  rfl

/-- The Gram matrix of `realRows B` equals `M * Mᵀ` for the real-cast square row matrix `M`. -/
private theorem gram_realRows_eq_mul_transpose {n : ℕ} (B : Vector (Vector ℤ n) n) :
    Matrix.gram ℝ (realRows B) =
      ((Int.castRingHom ℝ).mapMatrix (rowMatrix B)) *
        ((Int.castRingHom ℝ).mapMatrix (rowMatrix B))ᵀ := by
  ext i j
  simp only [Matrix.gram_apply, inner_realRows, Matrix.mul_apply, Matrix.transpose_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, rowMatrix_apply, dotProduct,
    Int.cast_sum, Int.cast_mul]

/-- For a square integer basis `B`, the Gram determinant of `realRows B` equals `(det B)^2`. -/
private theorem det_gram_realRows_eq_sq {n : ℕ} (B : Vector (Vector ℤ n) n) :
    (Matrix.gram ℝ (realRows B)).det = ((rowMatrix B).det : ℝ) ^ 2 := by
  rw [gram_realRows_eq_mul_transpose, Matrix.det_mul, Matrix.det_transpose, ← sq,
    ← RingHom.map_det, eq_intCast]

/-- A square integer basis with nonzero determinant has `ℝ`-linearly independent rows. -/
private theorem linearIndependent_realRows_of_det_ne_zero {n : ℕ} {B : Vector (Vector ℤ n) n}
    (hdet : (rowMatrix B).det ≠ 0) : LinearIndependent ℝ (realRows B) := by
  refine Matrix.linearIndependent_of_det_gram_ne_zero ?_
  rw [det_gram_realRows_eq_sq]
  exact pow_ne_zero 2 (Int.cast_ne_zero.mpr hdet)

/-- If two `n × n` integer bases span the same `ℤ`-module, their rows are related by an integer
change-of-basis matrix `U` with `rowMatrix C = U * rowMatrix B`. -/
private theorem exists_matrix_mul_of_span_le {n : ℕ} {B C : Vector (Vector ℤ n) n}
    (h : Submodule.span ℤ (Set.range (rows C)) ≤ Submodule.span ℤ (Set.range (rows B))) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, rowMatrix C = U * rowMatrix B := by
  have hrow : ∀ i : Fin n, ∃ c : Fin n → ℤ, rows C i = ∑ j, c j • rows B j := fun i => by
    have hmem : rows C i ∈ Submodule.span ℤ (Set.range (rows B)) :=
      h (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℤ).mp hmem
    exact ⟨c, hc.symm⟩
  choose U hU using hrow
  refine ⟨Matrix.of U, ?_⟩
  ext i k
  have hk := congrFun (hU i) k
  simpa only [rowMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using hk

/-- LLL preserves the squared determinant of every nonsingular square integer basis. -/
private theorem det_sq_lll_eq {n : ℕ} {B : Vector (Vector ℤ n) n} (hdet : (rowMatrix B).det ≠ 0) :
    (rowMatrix (lll B)).det ^ 2 = (rowMatrix B).det ^ 2 := by
  have hspan := span_lll B
  obtain ⟨U, hU⟩ := exists_matrix_mul_of_span_le hspan.le
  obtain ⟨V, hV⟩ := exists_matrix_mul_of_span_le hspan.symm.le
  have hVU : (V * U).det * (rowMatrix B).det = (rowMatrix B).det := by
    calc (V * U).det * (rowMatrix B).det
        = (V * U * rowMatrix B).det := (Matrix.det_mul _ _).symm
      _ = (V * rowMatrix (lll B)).det := by rw [Matrix.mul_assoc, ← hU]
      _ = (rowMatrix B).det := by rw [← hV]
  have hmul : V.det * U.det = 1 := by
    have h1 : (V * U).det = 1 := mul_right_cancel₀ hdet (by simpa only [one_mul] using hVU)
    simpa only [Matrix.det_mul] using h1
  have hU_sq : U.det ^ 2 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨-, h1⟩ | ⟨-, h1⟩ <;>
      simp only [h1, one_pow, neg_one_sq]
  rw [hU, Matrix.det_mul, mul_pow, hU_sq, one_mul]

/-- The sum `∑ k : Fin (d + 1), k.val` equals `d * (d + 1) / 2`. -/
private theorem sum_fin_val_eq (d : ℕ) :
    ∑ k : Fin (d + 1), k.val = d * (d + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- **Determinant first-vector bound for LLL** ([LenstraLenstraLovasz1982], (1.6)–(1.8)): on any
nonsingular `(d + 1) × (d + 1)` integer basis `B`, the first row `b₀` of `lll B` satisfies
`‖b₀‖^(2(d+1)) ≤ 2^(d(d+1)/2) * (det B)^2`. -/
private theorem norm_sq_lll_zero_pow_le {d : ℕ} {B : Vector (Vector ℤ (d + 1)) (d + 1)}
    (hdet : (rowMatrix B).det ≠ 0) :
    ((dotProduct (rows (lll B) 0) (rows (lll B) 0) : ℤ) : ℝ) ^ (d + 1) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) * ((rowMatrix B).det : ℝ) ^ 2 := by
  have hli : LinearIndependent ℝ (realRows B) := linearIndependent_realRows_of_det_ne_zero hdet
  obtain ⟨hred, -⟩ := isReduced_lll B hli
  set b := realRows (lll B)
  have h0_eq : gramSchmidt ℝ b 0 = b 0 := by rw [← bot_eq_zero, gramSchmidt_bot]
  have hchain : ∀ k : Fin (d + 1),
      ‖b 0‖ ^ 2 ≤ (2 : ℝ) ^ k.val * ‖gramSchmidt ℝ b k‖ ^ 2 := fun k => by
    have hc := hred.norm_sq_gramSchmidt_chain (by norm_num) 0 k.val
      (by simp only [Fin.val_zero, zero_add, k.isLt])
    have hidx : (⟨(0 : Fin (d + 1)).val + k.val, by simp only [Fin.val_zero, zero_add, k.isLt]⟩ :
        Fin (d + 1)) = k := Fin.ext (by simp only [Fin.val_zero, zero_add])
    rw [h0_eq, hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hc
    exact hc
  have hprod : (‖b 0‖ ^ 2) ^ (d + 1) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) * (Matrix.gram ℝ b).det := by
    calc (‖b 0‖ ^ 2) ^ (d + 1)
        = ∏ _k : Fin (d + 1), ‖b 0‖ ^ 2 := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ k : Fin (d + 1), ((2 : ℝ) ^ k.val * ‖gramSchmidt ℝ b k‖ ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k _ => hchain k)
      _ = (∏ k : Fin (d + 1), (2 : ℝ) ^ k.val) *
            (∏ k : Fin (d + 1), ‖gramSchmidt ℝ b k‖ ^ 2) := Finset.prod_mul_distrib
      _ = (2 : ℝ) ^ (∑ k : Fin (d + 1), k.val) * (Matrix.gram ℝ b).det := by
          rw [Finset.prod_pow_eq_pow_sum, det_gram_eq_prod_norm_gramSchmidt_sq]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
      _ = (2 : ℝ) ^ (d * (d + 1) / 2) * (Matrix.gram ℝ b).det := by rw [sum_fin_val_eq]
  have hdet_eq : (Matrix.gram ℝ b).det = ((rowMatrix B).det : ℝ) ^ 2 := by
    rw [det_gram_realRows_eq_sq]
    exact_mod_cast det_sq_lll_eq hdet
  simpa only [b, norm_sq_realRows, hdet_eq] using hprod

/-! ### Section 2: Constructive Dirichlet's Theorem for Rationals (Theorem 3.2) -/

/-- A positive common denominator for a rational vector `α : Fin d → ℚ`. -/
private def commonDenom {d : ℕ} (α : Fin d → ℚ) : ℕ :=
  ∏ i : Fin d, (α i).den

private theorem commonDenom_pos {d : ℕ} (α : Fin d → ℚ) : 0 < commonDenom α :=
  Finset.prod_pos fun i _ => (α i).pos

private theorem den_dvd_commonDenom {d : ℕ} (α : Fin d → ℚ) (i : Fin d) :
    (α i).den ∣ commonDenom α :=
  Finset.dvd_prod_of_mem (fun j => (α j).den) (Finset.mem_univ i)

/-- The integer numerator of `α i` scaled to the common denominator `commonDenom α`. -/
private def scaledNum {d : ℕ} (α : Fin d → ℚ) (i : Fin d) : ℤ :=
  (α i).num * ((commonDenom α / (α i).den : ℕ) : ℤ)

private theorem scaledNum_div_commonDenom {d : ℕ} (α : Fin d → ℚ) (i : Fin d) :
    (scaledNum α i : ℚ) / (commonDenom α : ℚ) = α i := by
  have hd : ((commonDenom α / (α i).den : ℕ) : ℚ) * ((α i).den : ℚ) = (commonDenom α : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (den_dvd_commonDenom α i)
  have hpos : (commonDenom α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (commonDenom_pos α).ne'
  rw [scaledNum, Int.cast_mul, Int.cast_natCast, div_eq_iff hpos, ← hd, ← mul_assoc,
    mul_right_comm, Rat.mul_den_eq_num]

/-- Scaling factor `T = 2^(⌊d(d+1)/4⌋ + 1) * Q^(d+1)` used in the Dirichlet LLL lattice. -/
private def dirichletScale (d Q : ℕ) : ℕ :=
  2 ^ (d * (d + 1) / 4 + 1) * Q ^ (d + 1)

private theorem dirichletScale_pos (d : ℕ) {Q : ℕ} (hQ : 0 < Q) : 0 < dirichletScale d Q :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hQ)

/-- The `(d + 1) × (d + 1)` lower-triangular integer lattice basis for simultaneous Diophantine
approximation of `α : Fin d → ℚ` with parameter `Q`, scaled by `D * T` so all entries are exact
integers: row `i < d` is `(D * T) eᵢ`, and row `d` is `(T a₀, …, T a_{d-1}, D)`. -/
private def dirichletBasis {d : ℕ} (α : Fin d → ℚ) (Q : ℕ) :
    Vector (Vector ℤ (d + 1)) (d + 1) :=
  let D : ℤ := (commonDenom α : ℤ)
  let T : ℤ := (dirichletScale d Q : ℤ)
  Vector.ofFn fun r =>
    Vector.ofFn fun c =>
      if r.val < d then
        if c.val = r.val then D * T else 0
      else if hc : c.val < d then
        T * scaledNum α ⟨c.val, hc⟩
      else D

/-- `rowMatrix (dirichletBasis α Q)` is lower triangular. -/
private theorem lowerTriangular_dirichletBasis {d : ℕ} (α : Fin d → ℚ) (Q : ℕ) :
    (rowMatrix (dirichletBasis α Q)).BlockTriangular OrderDual.toDual := by
  intro r c hrc
  have hlt : r.val < c.val := hrc
  have hr : r.val < d := by omega
  have hne : c.val ≠ r.val := by omega
  simp only [rowMatrix_apply, rows_apply, dirichletBasis, Vector.getElem_ofFn, Fin.getElem_fin,
    hr, ↓reduceIte, hne]

/-- The determinant of `dirichletBasis α Q` equals `D^(d+1) * T^d`. -/
private theorem det_dirichletBasis {d : ℕ} (α : Fin d → ℚ) (Q : ℕ) :
    (rowMatrix (dirichletBasis α Q)).det =
      (commonDenom α : ℤ) ^ (d + 1) * (dirichletScale d Q : ℤ) ^ d := by
  rw [Matrix.det_of_isLowerTriangular _ (lowerTriangular_dirichletBasis α Q),
    Fin.prod_univ_castSucc]
  have hdiag : ∀ i : Fin d,
      rowMatrix (dirichletBasis α Q) i.castSucc i.castSucc =
        (commonDenom α : ℤ) * (dirichletScale d Q : ℤ) := fun i => by
    simp only [rowMatrix_apply, rows_apply, dirichletBasis, Vector.getElem_ofFn, Fin.getElem_fin,
      Fin.val_castSucc, i.isLt, ↓reduceIte]
  have hlast : rowMatrix (dirichletBasis α Q) (Fin.last d) (Fin.last d) = (commonDenom α : ℤ) := by
    simp only [rowMatrix_apply, rows_apply, dirichletBasis, Vector.getElem_ofFn, Fin.getElem_fin,
      Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
  rw [Finset.prod_congr rfl (fun i _ => hdiag i), Finset.prod_const, Finset.card_fin, hlast,
    mul_pow]
  ring

/-- Constructive Dirichlet simultaneous approximation for `α : Fin d → ℚ` and parameter `Q`,
computed by running `Cslib.Algorithms.LatticeReduction.lll` on `dirichletBasis α Q` and reading
`(q, p)` from the first reduced row ([FischerPolakSchmidt2026], Theorem 3.2;
[Eisenbrand2010], Lemma 14.9). -/
def dirichletRat {d : ℕ} (α : Fin d → ℚ) (Q : ℕ) : ℤ × (Fin d → ℤ) :=
  let B := dirichletBasis α Q
  let v := rows (lll B) 0
  let D : ℤ := (commonDenom α : ℤ)
  let T : ℤ := (dirichletScale d Q : ℤ)
  let q₀ : ℤ := v (Fin.last d) / D
  let s : ℤ := if q₀ < 0 then -1 else 1
  (s * q₀, fun i => (s * q₀ * scaledNum α i - s * (v i.castSucc / T)) / D)

/-- Exact coordinate decomposition of the first row `v = rows (lll (dirichletBasis α Q)) 0` in
terms of `(q, p) = dirichletRat α Q`. -/
private theorem dirichletRat_firstRow_coords {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 0 < Q) :
    let v := rows (lll (dirichletBasis α Q)) 0
    let D : ℤ := (commonDenom α : ℤ)
    let T : ℤ := (dirichletScale d Q : ℤ)
    let s : ℤ := if v (Fin.last d) / D < 0 then -1 else 1
    0 ≤ (dirichletRat α Q).1 ∧
      s * v (Fin.last d) = D * (dirichletRat α Q).1 ∧
      ∀ i : Fin d, s * v i.castSucc =
        T * ((dirichletRat α Q).1 * scaledNum α i - (dirichletRat α Q).2 i * D) := by
  have hv : rows (lll (dirichletBasis α Q)) 0 ∈
      Submodule.span ℤ (Set.range (rows (dirichletBasis α Q))) := by
    rw [← span_lll (dirichletBasis α Q)]
    exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℤ).mp hv
  set v := rows (lll (dirichletBasis α Q)) 0
  set D : ℤ := (commonDenom α : ℤ)
  set T : ℤ := (dirichletScale d Q : ℤ)
  have hD : D ≠ 0 := Int.natCast_ne_zero.mpr (commonDenom_pos α).ne'
  have hT : T ≠ 0 := Int.natCast_ne_zero.mpr (dirichletScale_pos d hQ).ne'
  have hv_last : v (Fin.last d) = c (Fin.last d) * D := by
    have h1 := congrFun hc.symm (Fin.last d)
    rw [Finset.sum_apply, Fin.sum_univ_castSucc] at h1
    have hzero : ∀ i : Fin d, (c i.castSucc • rows (dirichletBasis α Q) i.castSucc) (Fin.last d) =
        0 := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
        Fin.getElem_fin, Fin.val_castSucc, Fin.val_last, i.isLt, ↓reduceIte,
        ne_of_gt i.isLt, mul_zero]
    rw [Finset.sum_eq_zero (fun i _ => hzero i), zero_add] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
      Fin.getElem_fin, Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte] using h1
  have hv_i : ∀ i : Fin d, v i.castSucc =
      T * (c (Fin.last d) * scaledNum α i + c i.castSucc * D) := fun i => by
    have h1 := congrFun hc.symm i.castSucc
    rw [Finset.sum_apply, Fin.sum_univ_castSucc] at h1
    have hdiag : ∀ j : Fin d,
        (c j.castSucc • rows (dirichletBasis α Q) j.castSucc) i.castSucc =
          if j = i then c i.castSucc * (D * T) else 0 := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
          Fin.getElem_fin, Fin.val_castSucc, j.isLt, ↓reduceIte, D, T]
      · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
          Fin.getElem_fin, Fin.val_castSucc, j.isLt, ↓reduceIte, hne, mul_zero, hji]
    rw [Finset.sum_congr rfl (fun j _ => hdiag j), Finset.sum_ite_eq'] at h1
    simp only [Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis,
      Vector.getElem_ofFn, Fin.getElem_fin, Fin.val_last, Fin.val_castSucc, lt_self_iff_false,
      i.isLt, ↓reduceDIte] at h1
    rw [h1]
    ring
  have hq0 : v (Fin.last d) / D = c (Fin.last d) := by
    rw [hv_last, Int.mul_ediv_cancel _ hD]
  dsimp only [dirichletRat]
  rw [hq0]
  set s : ℤ := if c (Fin.last d) < 0 then -1 else 1
  refine ⟨?_, ?_, fun i => ?_⟩
  · dsimp only [s]; split_ifs <;> omega
  · rw [hv_last]; ring
  · have hdivT : v i.castSucc / T = c (Fin.last d) * scaledNum α i + c i.castSucc * D := by
      rw [hv_i i, Int.mul_ediv_cancel_left _ hT]
    have hdivD : (s * c (Fin.last d) * scaledNum α i - s * (v i.castSucc / T)) / D =
        -(s * c i.castSucc) := by
      rw [hdivT, show s * c (Fin.last d) * scaledNum α i -
          s * (c (Fin.last d) * scaledNum α i + c i.castSucc * D) =
          (-(s * c i.castSucc)) * D by ring, Int.mul_ediv_cancel _ hD]
    rw [hdivD, hv_i i]
    ring

/-- Coordinate-wise upper bound on the first reduced row of `dirichletBasis α Q`. -/
private theorem dirichletBasis_lll_coord_pow_le {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 0 < Q)
    (k : Fin (d + 1)) :
    ((rows (lll (dirichletBasis α Q)) 0 k : ℝ) ^ 2) ^ (d + 1) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) *
        ((commonDenom α : ℝ) ^ (d + 1) * (dirichletScale d Q : ℝ) ^ d) ^ 2 := by
  have hdet : (rowMatrix (dirichletBasis α Q)).det ≠ 0 := by
    rw [det_dirichletBasis]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (commonDenom_pos α).ne'))
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (dirichletScale_pos d hQ).ne'))
  set v := rows (lll (dirichletBasis α Q)) 0
  have hle : (v k : ℝ) ^ 2 ≤ ((dotProduct v v : ℤ) : ℝ) := by
    have hterm : ∀ j : Fin (d + 1), 0 ≤ v j * v j := fun j => mul_self_nonneg _
    have h1 : ((v k * v k : ℤ) : ℝ) ≤ ((dotProduct v v : ℤ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ k)
    simpa only [sq, Int.cast_mul] using h1
  have hnorm := norm_sq_lll_zero_pow_le hdet
  rw [det_dirichletBasis] at hnorm
  refine (pow_le_pow_left₀ (sq_nonneg _) hle (d + 1)).trans ?_
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, v] using hnorm

/-- Integer exponent inequality justifying `q ≤ 2^(d^2) * Q^d` in `dirichletRat_spec`. -/
private theorem dirichlet_q_exp_le (d : ℕ) :
    d * (d + 1) / 2 + 2 * d * (d * (d + 1) / 4 + 1) ≤ 2 * (d + 1) * d ^ 2 := by
  rcases d with _ | d
  · simp
  · set m := d + 1
    have h1 : 2 * (m * (m + 1) / 2) ≤ m * (m + 1) := Nat.mul_div_le _ 2
    have h2 : 4 * (m * (m + 1) / 4) ≤ m * (m + 1) := Nat.mul_div_le _ 4
    have h3 : 4 * (m * (m * (m + 1) / 4)) ≤ m * (m * (m + 1)) := by
      calc 4 * (m * (m * (m + 1) / 4)) = m * (4 * (m * (m + 1) / 4)) := by ring
        _ ≤ m * (m * (m + 1)) := Nat.mul_le_mul_left _ h2
    have h4 : m * (m + 1) + m * (m * (m + 1)) + 4 * m ≤ 4 * (m + 1) * m ^ 2 := by
      have hm : 1 ≤ m := Nat.succ_pos d
      nlinarith
    have h5 : 2 * (m * (m + 1) / 2 + 2 * m * (m * (m + 1) / 4 + 1)) =
        2 * (m * (m + 1) / 2) + 4 * (m * (m * (m + 1) / 4)) + 4 * m := by ring
    have h6 : 2 * (2 * (m + 1) * m ^ 2) = 4 * (m + 1) * m ^ 2 := by ring
    change m * (m + 1) / 2 + 2 * m * (m * (m + 1) / 4 + 1) ≤ 2 * (m + 1) * m ^ 2
    omega

/-- Approximation accuracy of `dirichletRat α Q`: `|q * α i - p i| < 1 / Q`. -/
private theorem dirichletRat_approx_lt {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 1 ≤ Q) (i : Fin d) :
    |((dirichletRat α Q).1 : ℚ) * α i - ((dirichletRat α Q).2 i : ℚ)| < (1 : ℚ) / Q := by
  have hQpos : 0 < Q := by omega
  set D : ℝ := (commonDenom α : ℝ)
  set T : ℝ := (dirichletScale d Q : ℝ)
  have hDpos : 0 < D := Nat.cast_pos.mpr (commonDenom_pos α)
  have hTpos : 0 < T := Nat.cast_pos.mpr (dirichletScale_pos d hQpos)
  have hQposR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQpos
  obtain ⟨-, -, hvi⟩ := dirichletRat_firstRow_coords α hQpos
  set v := rows (lll (dirichletBasis α Q)) 0
  set q := (dirichletRat α Q).1
  set p := (dirichletRat α Q).2
  set s : ℤ := if v (Fin.last d) / (commonDenom α : ℤ) < 0 then -1 else 1
  have hs_sq : (s : ℝ) ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsc : (scaledNum α i : ℝ) = (α i : ℝ) * D := by
    have hqr : (scaledNum α i : ℝ) / D = (α i : ℝ) := by
      dsimp only [D]
      exact_mod_cast scaledNum_div_commonDenom α i
    exact (div_eq_iff hDpos.ne').mp hqr
  have hval : (s : ℝ) * (v i.castSucc : ℝ) = D * T * ((q : ℝ) * (α i : ℝ) - (p i : ℝ)) := by
    have h1 : ((s * v i.castSucc : ℤ) : ℝ) =
        (((dirichletScale d Q : ℤ) * (q * scaledNum α i - p i * (commonDenom α : ℤ)) : ℤ) : ℝ) :=
      by exact_mod_cast hvi i
    push_cast at h1
    rw [h1, hsc]
    ring
  have hsq : (v i.castSucc : ℝ) ^ 2 = (D * T) ^ 2 * ((q : ℝ) * (α i : ℝ) - (p i : ℝ)) ^ 2 := by
    have := congrArg (· ^ 2) hval
    rw [mul_pow, hs_sq, one_mul, mul_pow] at this
    exact this
  have hc := dirichletBasis_lll_coord_pow_le α hQpos i.castSucc
  rw [hsq, mul_pow, ← pow_mul, ← pow_mul] at hc
  have h1 : (D * T) ^ (2 * (d + 1)) * ((q : ℝ) * (α i : ℝ) - (p i : ℝ)) ^ (2 * (d + 1)) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) * D ^ (2 * (d + 1)) * T ^ (2 * d) :=
    hc.trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d + 1) 2, mul_comm d 2, mul_assoc])
  have h2 : (2 : ℝ) ^ (d * (d + 1) / 2) * (Q : ℝ) ^ (2 * (d + 1)) < T ^ 2 := by
    have hexp : d * (d + 1) / 2 < 2 * (d * (d + 1) / 4 + 1) := by omega
    have h2pow : (2 : ℝ) ^ (d * (d + 1) / 2) < (2 : ℝ) ^ (2 * (d * (d + 1) / 4 + 1)) :=
      pow_lt_pow_right₀ (by norm_num) hexp
    have hTsq : T ^ 2 = (2 : ℝ) ^ (2 * (d * (d + 1) / 4 + 1)) * (Q : ℝ) ^ (2 * (d + 1)) := by
      dsimp only [T, dirichletScale]; push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d * (d + 1) / 4 + 1) 2, mul_comm (d + 1) 2]
    rw [hTsq]
    exact mul_lt_mul_of_pos_right h2pow (by positivity)
  have h3 : (2 : ℝ) ^ (d * (d + 1) / 2) * D ^ (2 * (d + 1)) * T ^ (2 * d) <
      (D * T) ^ (2 * (d + 1)) * (1 / (Q : ℝ)) ^ (2 * (d + 1)) := by
    have hT2 : T ^ (2 * (d + 1)) = T ^ (2 * d) * T ^ 2 := by
      rw [← pow_add, show 2 * (d + 1) = 2 * d + 2 by ring]
    rw [mul_pow, hT2, one_div, inv_pow, lt_mul_inv_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (d * (d + 1) / 2) * D ^ (2 * (d + 1)) * T ^ (2 * d) * (Q : ℝ) ^ (2 * (d + 1))
        = D ^ (2 * (d + 1)) * T ^ (2 * d) *
            ((2 : ℝ) ^ (d * (d + 1) / 2) * (Q : ℝ) ^ (2 * (d + 1))) := by ring
      _ < D ^ (2 * (d + 1)) * T ^ (2 * d) * T ^ 2 := mul_lt_mul_of_pos_left h2 (by positivity)
      _ = D ^ (2 * (d + 1)) * (T ^ (2 * d) * T ^ 2) := by ring
  have hpow_lt : ((q : ℝ) * (α i : ℝ) - (p i : ℝ)) ^ (2 * (d + 1)) <
      (1 / (Q : ℝ)) ^ (2 * (d + 1)) :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h3) (by positivity)
  have hpow_abs : |(q : ℝ) * (α i : ℝ) - (p i : ℝ)| ^ (2 * (d + 1)) <
      (1 / (Q : ℝ)) ^ (2 * (d + 1)) := by
    rwa [show |(q : ℝ) * (α i : ℝ) - (p i : ℝ)| ^ (2 * (d + 1)) =
        ((q : ℝ) * (α i : ℝ) - (p i : ℝ)) ^ (2 * (d + 1)) by
      rw [pow_mul, sq_abs, ← pow_mul]]
  have hreal : |(q : ℝ) * (α i : ℝ) - (p i : ℝ)| < 1 / (Q : ℝ) :=
    (pow_lt_pow_iff_left₀ (abs_nonneg _) (by positivity) (by omega)).mp hpow_abs
  have hrat : ((|(q : ℚ) * α i - (p i : ℚ)| : ℚ) : ℝ) < (((1 : ℚ) / (Q : ℚ) : ℚ) : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast] using hreal
  exact Rat.cast_lt.mp hrat

/-- Denominator bounds `1 ≤ q ≤ 2^(d^2) * Q^d` for `dirichletRat α Q`. -/
private theorem dirichletRat_q_bounds {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ (dirichletRat α Q).1 ∧ (dirichletRat α Q).1 ≤ (2 : ℤ) ^ (d ^ 2) * (Q : ℤ) ^ d := by
  have hQpos : 0 < Q := by omega
  set D : ℝ := (commonDenom α : ℝ)
  set T : ℝ := (dirichletScale d Q : ℝ)
  have hDpos : 0 < D := Nat.cast_pos.mpr (commonDenom_pos α)
  have hTpos : 0 < T := Nat.cast_pos.mpr (dirichletScale_pos d hQpos)
  obtain ⟨hq_nn, hvl, hvi⟩ := dirichletRat_firstRow_coords α hQpos
  let v := rows (lll (dirichletBasis α Q)) 0
  let s : ℤ := if v (Fin.last d) / (commonDenom α : ℤ) < 0 then -1 else 1
  set q := (dirichletRat α Q).1
  set p := (dirichletRat α Q).2
  have hs0 : s ≠ 0 := by dsimp only [s]; split_ifs <;> decide
  have hs_sq : (s : ℝ) ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hdet : (rowMatrix (dirichletBasis α Q)).det ≠ 0 := by
    rw [det_dirichletBasis]
    exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (commonDenom_pos α).ne'))
      (pow_ne_zero _ (Int.natCast_ne_zero.mpr (dirichletScale_pos d hQpos).ne'))
  have hv_ne : v ≠ 0 := by
    have hli := (isReduced_lll _ (linearIndependent_realRows_of_det_ne_zero hdet)).2
    intro hv0
    exact hli.ne_zero 0 (by simp only [realRows_eq_intToEuclidean, v, hv0, map_zero])
  have hq_ge_one : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := by omega
    have hvl0 : v (Fin.last d) = 0 :=
      (mul_eq_zero.mp (by simpa only [hq0, mul_zero] using hvl)).resolve_left hs0
    have hvi0 : ∀ i : Fin d, v i.castSucc = 0 := fun i => by
      have hi := dirichletRat_approx_lt α hQ i
      have h1 : ((1 : ℚ) / Q) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hQpos)]; exact_mod_cast hQ
      have hlt1 : |(p i : ℚ)| < 1 := by
        have := hi.trans_le h1
        simpa only [q, p, hq0, Int.cast_zero, zero_mul, zero_sub, abs_neg] using this
      have hp0 : p i = 0 := by
        have hltZ : |p i| < 1 := by exact_mod_cast hlt1
        have := abs_lt.mp hltZ; omega
      have h := hvi i
      rw [hq0, hp0] at h
      simp only [zero_mul, sub_self, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hs0
    exact hv_ne (funext fun k => Fin.lastCases hvl0 hvi0 k)
  have hq_le : q ≤ (2 : ℤ) ^ (d ^ 2) * (Q : ℤ) ^ d := by
    have hsq_last : (v (Fin.last d) : ℝ) ^ 2 = D ^ 2 * (q : ℝ) ^ 2 := by
      have h1 : (s : ℝ) * (v (Fin.last d) : ℝ) = D * (q : ℝ) := by
        dsimp only [D]
        exact_mod_cast hvl
      have := congrArg (· ^ 2) h1
      rw [mul_pow, hs_sq, one_mul, mul_pow] at this
      exact this
    have hc := dirichletBasis_lll_coord_pow_le α hQpos (Fin.last d)
    rw [hsq_last, mul_pow, ← pow_mul, ← pow_mul] at hc
    have h1 : D ^ (2 * (d + 1)) * (q : ℝ) ^ (2 * (d + 1)) ≤
        D ^ (2 * (d + 1)) * ((2 : ℝ) ^ (d * (d + 1) / 2) * T ^ (2 * d)) :=
      hc.trans_eq (by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d + 1) 2, mul_comm d 2]; ring)
    have h2 : (q : ℝ) ^ (2 * (d + 1)) ≤ (2 : ℝ) ^ (d * (d + 1) / 2) * T ^ (2 * d) :=
      le_of_mul_le_mul_left h1 (by positivity)
    have hTpow : (2 : ℝ) ^ (d * (d + 1) / 2) * T ^ (2 * d) =
        (2 : ℝ) ^ (d * (d + 1) / 2 + 2 * d * (d * (d + 1) / 4 + 1)) *
          (Q : ℝ) ^ (d * (2 * (d + 1))) := by
      dsimp only [T, dirichletScale]; push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
        mul_comm (d * (d + 1) / 4 + 1) (2 * d), show (d + 1) * (2 * d) = d * (2 * (d + 1)) by ring]
    have hq_pow : (q : ℝ) ^ (2 * (d + 1)) ≤
        ((2 : ℝ) ^ (d ^ 2) * (Q : ℝ) ^ d) ^ (2 * (d + 1)) := by
      calc (q : ℝ) ^ (2 * (d + 1))
          ≤ (2 : ℝ) ^ (d * (d + 1) / 2 + 2 * d * (d * (d + 1) / 4 + 1)) *
              (Q : ℝ) ^ (d * (2 * (d + 1))) := hTpow ▸ h2
        _ ≤ (2 : ℝ) ^ (2 * (d + 1) * d ^ 2) * (Q : ℝ) ^ (d * (2 * (d + 1))) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (dirichlet_q_exp_le d)) (by positivity)
        _ = ((2 : ℝ) ^ (d ^ 2) * (Q : ℝ) ^ d) ^ (2 * (d + 1)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d ^ 2) (2 * (d + 1))]
    have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) * (Q : ℝ) ^ d :=
      (pow_le_pow_iff_left₀ (by exact_mod_cast hq_nn) (by positivity) (by omega)).mp hq_pow
    exact_mod_cast hq_real
  exact ⟨hq_ge_one, hq_le⟩

/-- **Dirichlet's Theorem for Rationals** ([FischerPolakSchmidt2026], Theorem 3.2;
[Eisenbrand2010], Lemma 14.9): for any `α : Fin d → ℚ` and `1 ≤ Q`, `dirichletRat α Q`
constructs integers `(q, p)` via `Cslib.Algorithms.LatticeReduction.lll` satisfying
`1 ≤ q ≤ 2^(d^2) * Q^d` and `|q * α i - p i| < 1 / Q` for every `i : Fin d`. -/
theorem dirichletRat_spec {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ (dirichletRat α Q).1 ∧
    (dirichletRat α Q).1 ≤ (2 : ℤ) ^ (d ^ 2) * (Q : ℤ) ^ d ∧
    ∀ i : Fin d, |((dirichletRat α Q).1 : ℚ) * α i - ((dirichletRat α Q).2 i : ℚ)| <
      (1 : ℚ) / Q :=
  ⟨(dirichletRat_q_bounds α hQ).1, (dirichletRat_q_bounds α hQ).2, dirichletRat_approx_lt α hQ⟩

/-! ### Section 3: Dirichlet's Theorem for Reals (Corollary 3.3) -/

/-- **Comparison-addition characterization of rational rounding**
([FischerPolakSchmidt2026], §3.1.1–§3.1.2, p. 11): for `β > 0`, the rounded numerator
`⌊(a / β) * N⌋` is uniquely determined by integer-coefficient linear comparisons
`k * β ≤ N * a < (k + 1) * β`, which binary search over `[-N, N]` evaluates in `O(log N)`
comparison-addition queries. -/
theorem floor_ratio_eq_iff_comparison {a β : ℝ} (hβ : 0 < β) (N : ℕ) (k : ℤ) :
    ⌊(a / β) * (N : ℝ)⌋ = k ↔
      (k : ℝ) * β ≤ (N : ℝ) * a ∧ (N : ℝ) * a < ((k + 1 : ℤ) : ℝ) * β := by
  rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]
  have hrew : (a / β) * (N : ℝ) = ((N : ℝ) * a) / β := by ring
  rw [hrew, le_div_iff₀ hβ, div_lt_iff₀ hβ]

/-- Rational rounding `α' i = ⌊(α i / ‖α‖) * N⌋ / N` from [FischerPolakSchmidt2026],
Corollary 3.3, p. 11. -/
private noncomputable def roundToRat {d : ℕ} (α : Fin d → ℝ) (N : ℕ) (i : Fin d) : ℚ :=
  if ‖α‖ = 0 then 0
  else ((⌊(α i / ‖α‖) * (N : ℝ)⌋ : ℤ) : ℚ) / (N : ℚ)

private theorem abs_sub_roundToRat_mul_norm_le {d : ℕ} (α : Fin d → ℝ) {N : ℕ} (hN : 0 < N)
    (i : Fin d) :
    |α i - (roundToRat α N i : ℝ) * ‖α‖| ≤ ‖α‖ / (N : ℝ) := by
  by_cases hβ : ‖α‖ = 0
  · have hα0 : α = 0 := norm_eq_zero.mp hβ
    subst hα0
    simp only [roundToRat, hβ, ↓reduceIte, Pi.zero_apply, Rat.cast_zero, mul_zero, sub_self,
      abs_zero, zero_div, le_refl]
  · have hβpos : 0 < ‖α‖ := lt_of_le_of_ne (norm_nonneg α) (Ne.symm hβ)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set k : ℤ := ⌊(α i / ‖α‖) * (N : ℝ)⌋
    have hfl : (k : ℝ) ≤ (α i / ‖α‖) * (N : ℝ) ∧
        (α i / ‖α‖) * (N : ℝ) < (k : ℝ) + 1 :=
      ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have hcast : (roundToRat α N i : ℝ) * ‖α‖ = ((k : ℝ) * ‖α‖) / (N : ℝ) := by
      simp only [roundToRat, hβ, ↓reduceIte, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, k]
      ring
    have hmul1 : (k : ℝ) * ‖α‖ ≤ (N : ℝ) * α i := by
      have := mul_le_mul_of_nonneg_right hfl.1 hβpos.le
      rwa [mul_right_comm, div_mul_cancel₀ _ hβpos.ne', mul_comm (α i)] at this
    have hmul2 : (N : ℝ) * α i ≤ ((k : ℝ) + 1) * ‖α‖ := by
      have := mul_le_mul_of_nonneg_right hfl.2.le hβpos.le
      rwa [mul_right_comm, div_mul_cancel₀ _ hβpos.ne', mul_comm (α i)] at this
    rw [hcast, abs_le]
    have h1 : -‖α‖ ≤ (N : ℝ) * α i - (k : ℝ) * ‖α‖ := by linarith
    have h2 : (N : ℝ) * α i - (k : ℝ) * ‖α‖ ≤ ‖α‖ := by linarith
    have hrew : α i - (k : ℝ) * ‖α‖ / (N : ℝ) =
        ((N : ℝ) * α i - (k : ℝ) * ‖α‖) / (N : ℝ) := by
      field_simp
    rw [hrew]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hNpos.le
    · exact div_le_div_of_nonneg_right h2 hNpos.le

/-- Real simultaneous Diophantine approximation ([FischerPolakSchmidt2026], Corollary 3.3;
[Eisenbrand2010], Theorem 14.30), rounding `α` to precision `N = 2^(d^2 + d + 1) * Q^(d + 1)`
and invoking `dirichletRat` with parameter `2 * Q`. -/
noncomputable def dirichletReal {d : ℕ} (α : Fin d → ℝ) (Q : ℕ) : ℤ × (Fin d → ℤ) :=
  dirichletRat (roundToRat α (2 ^ (d ^ 2 + d + 1) * Q ^ (d + 1))) (2 * Q)

/-- **Dirichlet's Theorem for Reals** ([FischerPolakSchmidt2026], Corollary 3.3;
[Eisenbrand2010], Theorem 14.30): for any nonzero `α : Fin d → ℝ` and `1 ≤ Q`,
`dirichletReal α Q` produces `(q, p)` with `1 ≤ q ≤ 2^(d^2 + d) * Q^d`,
`|q * α i - p i * ‖α‖| < ‖α‖ / Q`, and `|p i| ≤ q` for every `i : Fin d`. -/
theorem dirichletReal_spec {d : ℕ} {α : Fin d → ℝ} (hα : α ≠ 0) {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ (dirichletReal α Q).1 ∧
    (dirichletReal α Q).1 ≤ (2 : ℤ) ^ (d ^ 2 + d) * (Q : ℤ) ^ d ∧
    (∀ i : Fin d,
      |((dirichletReal α Q).1 : ℝ) * α i - ((dirichletReal α Q).2 i : ℝ) * ‖α‖| <
        ‖α‖ / (Q : ℝ)) ∧
    (∀ i : Fin d, |(dirichletReal α Q).2 i| ≤ (dirichletReal α Q).1) := by
  set N : ℕ := 2 ^ (d ^ 2 + d + 1) * Q ^ (d + 1)
  have hQpos : 0 < Q := by omega
  have hNpos : 0 < N := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hQpos)
  obtain ⟨hq1, hq_le_raw, hrat⟩ := dirichletRat_spec (roundToRat α N) (by omega : 1 ≤ 2 * Q)
  set q := (dirichletReal α Q).1
  set p := (dirichletReal α Q).2
  change 1 ≤ q at hq1
  change q ≤ (2 : ℤ) ^ (d ^ 2) * ((2 * Q : ℕ) : ℤ) ^ d at hq_le_raw
  have hq_le : q ≤ (2 : ℤ) ^ (d ^ 2 + d) * (Q : ℤ) ^ d := by
    have heq : (2 : ℤ) ^ (d ^ 2) * ((2 * Q : ℕ) : ℤ) ^ d =
        (2 : ℤ) ^ (d ^ 2 + d) * (Q : ℤ) ^ d := by
      push_cast; rw [mul_pow, ← mul_assoc, ← pow_add]
    exact hq_le_raw.trans_eq heq
  have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hQposR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQpos
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  have herr : ∀ i : Fin d, |(q : ℝ) * α i - (p i : ℝ) * ‖α‖| < ‖α‖ / (Q : ℝ) := by
    intro i
    have hsplit : (q : ℝ) * α i - (p i : ℝ) * ‖α‖ =
        (q : ℝ) * (α i - (roundToRat α N i : ℝ) * ‖α‖) +
          ((q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)) * ‖α‖ := by ring
    have hterm1 : |(q : ℝ) * (α i - (roundToRat α N i : ℝ) * ‖α‖)| ≤
        ‖α‖ / (2 * (Q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hq_nn]
      have h2 : (q : ℝ) ≤ (2 : ℝ) ^ (d ^ 2 + d) * (Q : ℝ) ^ d := by exact_mod_cast hq_le
      have hN_eq : (N : ℝ) = ((2 : ℝ) ^ (d ^ 2 + d) * (Q : ℝ) ^ d) * (2 * (Q : ℝ)) := by
        dsimp only [N]; push_cast; rw [pow_succ, pow_succ]; ring
      calc (q : ℝ) * |α i - (roundToRat α N i : ℝ) * ‖α‖|
          ≤ (q : ℝ) * (‖α‖ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_sub_roundToRat_mul_norm_le α hNpos i) hq_nn
        _ ≤ ((2 : ℝ) ^ (d ^ 2 + d) * (Q : ℝ) ^ d) * (‖α‖ / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ‖α‖ / (2 * (Q : ℝ)) := by rw [hN_eq]; field_simp
    have hterm2 : |((q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)) * ‖α‖| <
        ‖α‖ / (2 * (Q : ℝ)) := by
      rw [abs_mul, abs_of_pos hβpos]
      have hr : |(q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)| < 1 / (2 * (Q : ℝ)) := by
        have hr' : (|(q : ℚ) * roundToRat α N i - (p i : ℚ)| : ℝ) <
            ((1 : ℚ) / (2 * Q : ℕ) : ℝ) := by exact_mod_cast hrat i
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
          Rat.cast_one, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using hr'
      calc |(q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)| * ‖α‖
          < (1 / (2 * (Q : ℝ))) * ‖α‖ := mul_lt_mul_of_pos_right hr hβpos
        _ = ‖α‖ / (2 * (Q : ℝ)) := by ring
    calc |(q : ℝ) * α i - (p i : ℝ) * ‖α‖|
        ≤ |(q : ℝ) * (α i - (roundToRat α N i : ℝ) * ‖α‖)| +
            |((q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)) * ‖α‖| := by
          rw [hsplit]; exact abs_add_le _ _
      _ < ‖α‖ / (2 * (Q : ℝ)) + ‖α‖ / (2 * (Q : ℝ)) :=
          add_lt_add_of_le_of_lt hterm1 hterm2
      _ = ‖α‖ / (Q : ℝ) := by ring
  have hp_le : ∀ i : Fin d, |p i| ≤ q := fun i => by
    have hdiv : ‖α‖ / (Q : ℝ) ≤ ‖α‖ := div_le_self hβpos.le (by exact_mod_cast hQ)
    have htri : |(p i : ℝ)| * ‖α‖ ≤
        |(q : ℝ) * α i - (p i : ℝ) * ‖α‖| + (q : ℝ) * |α i| := by
      have h1 := abs_sub_abs_le_abs_sub ((p i : ℝ) * ‖α‖) ((q : ℝ) * α i)
      rw [abs_sub_comm, abs_mul, abs_mul, abs_of_pos hβpos, abs_of_nonneg hq_nn] at h1
      linarith
    have hαi : (q : ℝ) * |α i| ≤ (q : ℝ) * ‖α‖ :=
      mul_le_mul_of_nonneg_left (Real.norm_eq_abs (α i) ▸ norm_le_pi_norm α i) hq_nn
    have h2 : |(p i : ℝ)| * ‖α‖ < ((q : ℝ) + 1) * ‖α‖ := by linarith [herr i]
    have h3 : |(p i : ℝ)| < (q : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hβpos.le
    have h4 : |p i| < q + 1 := by exact_mod_cast h3
    exact Int.le_of_lt_add_one h4
  exact ⟨hq1, hq_le, herr, hp_le⟩

/-! ### Section 4: Frank–Tardos Theorem (Theorem 1.4 / 3.1 and Remark 3.1) -/

/-- Number of nonzero coordinates of `α : Fin d → ℝ`. -/
private noncomputable def supportCard {d : ℕ} (α : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin d => α i ≠ 0).card

private theorem supportCard_le {d : ℕ} (α : Fin d → ℝ) : supportCard α ≤ d :=
  (Finset.card_filter_le _ _).trans (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])

/-- One Frank–Tardos residual step `α' = q α - ‖α‖ p` strictly decreases the number of nonzero
coordinates whenever `α ≠ 0`. -/
private theorem supportCard_residual_lt {d : ℕ} {α : Fin d → ℝ} (hα : α ≠ 0) :
    let qp := dirichletReal α d
    supportCard (fun i => (qp.1 : ℝ) * α i - (qp.2 i : ℝ) * ‖α‖) < supportCard α := by
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    exact hα (funext fun i => i.elim0)
  obtain ⟨-, -, herr, -⟩ := dirichletReal_spec hα hd
  set q := (dirichletReal α d).1
  set p := (dirichletReal α d).2
  set α' : Fin d → ℝ := fun i => (q : ℝ) * α i - (p i : ℝ) * ‖α‖
  have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub : (Finset.univ.filter fun i : Fin d => α' i ≠ 0) ⊂
      (Finset.univ.filter fun i : Fin d => α i ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨i₀, -, hi₀_nn⟩ :=
        Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j => ‖α j‖₊)
      have hi₀ : |α i₀| = ‖α‖ := by
        rw [Pi.norm_def, hi₀_nn]
        exact (Real.norm_eq_abs (α i₀)).symm
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
        rw [h0, abs_zero] at hi₀; linarith⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hlt : |α' i₀| < ‖α‖ := (herr i₀).trans_le (div_le_self hβpos.le hdR)
      rcases (abs_eq (norm_nonneg α)).mp hi₀ with hpos | hneg
      · have hfac : α' i₀ = ((q - p i₀ : ℤ) : ℝ) * ‖α‖ := by
          simp only [α', hpos, Int.cast_sub]; ring
        rw [hfac, abs_mul, abs_of_pos hβpos] at hlt
        have h1 : |((q - p i₀ : ℤ) : ℝ)| < 1 :=
          lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) hβpos.le
        have h1Z : |q - p i₀| < 1 := by exact_mod_cast h1
        have h0 : q - p i₀ = 0 := by have := abs_lt.mp h1Z; omega
        rw [hfac, h0, Int.cast_zero, zero_mul]
      · have hfac : α' i₀ = ((-q - p i₀ : ℤ) : ℝ) * ‖α‖ := by
          simp only [α', hneg, Int.cast_sub, Int.cast_neg]; ring
        rw [hfac, abs_mul, abs_of_pos hβpos] at hlt
        have h1 : |((-q - p i₀ : ℤ) : ℝ)| < 1 :=
          lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) hβpos.le
        have h1Z : |-q - p i₀| < 1 := by exact_mod_cast h1
        have h0 : -q - p i₀ = 0 := by have := abs_lt.mp h1Z; omega
        rw [hfac, h0, Int.cast_zero, zero_mul]
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h0
      apply hi
      have hi' := herr i
      rw [h0, mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hβpos] at hi'
      have hlt' : |(p i : ℝ)| * ‖α‖ < 1 * ‖α‖ := by
        rw [one_mul]; exact hi'.trans_le (div_le_self hβpos.le hdR)
      have hlt : |(p i : ℝ)| < 1 := lt_of_mul_lt_mul_right hlt' hβpos.le
      have hp0 : |p i| < 1 := by exact_mod_cast hlt
      have hpz : p i = 0 := by have := abs_lt.mp hp0; omega
      simp only [α', h0, hpz, mul_zero, Int.cast_zero, zero_mul, sub_self]
  simpa only [supportCard, α', q, p] using Finset.card_lt_card hsub

/-- Fuel-bounded recursive Frank–Tardos algorithm ([FischerPolakSchmidt2026], proof of
Theorem 1.4 / 3.1, p. 11). -/
private noncomputable def frankTardosAux {d : ℕ} : ℕ → (Fin d → ℝ) → (Fin d → ℤ)
  | 0, _ => 0
  | fuel + 1, α =>
    if α = 0 then 0
    else
      let qp := dirichletReal α d
      let α' : Fin d → ℝ := fun i => (qp.1 : ℝ) * α i - (qp.2 i : ℝ) * ‖α‖
      let v' := frankTardosAux fuel α'
      let M : ℤ := (∑ i : Fin d, |v' i|) + 1
      fun i => M * qp.2 i + v' i

/-- The Frank–Tardos integer rounding of `α : Fin d → ℝ` ([FischerPolakSchmidt2026],
Theorem 1.4 / 3.1; [FrankTardos1987]). -/
noncomputable def frankTardos {d : ℕ} (α : Fin d → ℝ) : Fin d → ℤ :=
  frankTardosAux d α

@[simp, scoped grind =]
theorem frankTardos_zero {d : ℕ} : frankTardos (0 : Fin d → ℝ) = 0 := by
  cases d with
  | zero => rfl
  | succ d => simp only [frankTardos, frankTardosAux, ↓reduceIte]

/-- Inductive hyperplane-sign preservation of `frankTardosAux` whenever `supportCard α ≤ fuel`. -/
private theorem frankTardosAux_sign_iff {d : ℕ} :
    ∀ (fuel : ℕ) (α : Fin d → ℝ), supportCard α ≤ fuel →
      ∀ x : Fin d → ℤ, (∀ i, |x i| ≤ 1) →
        ((0 ≤ ∑ i : Fin d, α i * (x i : ℝ)) ↔
          (0 ≤ ∑ i : Fin d, frankTardosAux fuel α i * x i)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro α hsupp x _
    have hα0 : α = 0 := funext fun i => by
      by_contra hne
      have : 0 < supportCard α :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      omega
    subst hα0
    simp only [frankTardosAux, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl]
  | succ fuel ih =>
    intro α hsupp x hx
    by_cases hα : α = 0
    · subst hα
      simp only [frankTardosAux, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        le_refl]
    · have hd : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        exact hα (funext fun i => i.elim0)
      obtain ⟨hq1, -, herr, -⟩ := dirichletReal_spec hα hd
      set q := (dirichletReal α d).1
      set p := (dirichletReal α d).2
      set α' : Fin d → ℝ := fun i => (q : ℝ) * α i - (p i : ℝ) * ‖α‖
      set v' := frankTardosAux fuel α'
      set M : ℤ := (∑ i : Fin d, |v' i|) + 1
      have hsupp' : supportCard α' ≤ fuel :=
        Nat.lt_succ_iff.mp (lt_of_lt_of_le (supportCard_residual_lt hα) hsupp)
      have hdef : frankTardosAux (fuel + 1) α = fun i => M * p i + v' i := by
        simp only [frankTardosAux, hα, ↓reduceIte, α', v', M, q, p]
      rw [hdef]
      have hsum_v : ∑ i : Fin d, (M * p i + v' i) * x i =
          M * (∑ i : Fin d, p i * x i) + ∑ i : Fin d, v' i * x i := by
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      have hsum_α' : ∑ i : Fin d, α' i * (x i : ℝ) =
          (q : ℝ) * (∑ i : Fin d, α i * (x i : ℝ)) -
            ‖α‖ * ((∑ i : Fin d, p i * x i : ℤ) : ℝ) := by
        simp only [α', sub_mul, mul_assoc, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
      have hα'_lt : |∑ i : Fin d, α' i * (x i : ℝ)| < ‖α‖ := by
        calc |∑ i : Fin d, α' i * (x i : ℝ)|
            ≤ ∑ i : Fin d, |α' i * (x i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin d, |α' i| := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              have hxi : |(x i : ℝ)| ≤ 1 := by exact_mod_cast hx i
              simpa only [mul_one] using mul_le_mul_of_nonneg_left hxi (abs_nonneg _)
          _ < ∑ _i : Fin d, ‖α‖ / (d : ℝ) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ => herr i)
          _ = ‖α‖ := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                mul_div_cancel₀ _ (by exact_mod_cast (by omega : d ≠ 0))]
      have hv'_lt : |∑ i : Fin d, v' i * x i| < M := by
        have h1 : |∑ i : Fin d, v' i * x i| ≤ ∑ i : Fin d, |v' i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
        omega
      have hMpos : 0 < M := by
        have : 0 ≤ ∑ i : Fin d, |v' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        omega
      by_cases hpx : ∑ i : Fin d, p i * x i = 0
      · rw [hsum_v, hpx, mul_zero, zero_add, ← ih α' hsupp' x hx, hsum_α', hpx, Int.cast_zero,
          mul_zero, sub_zero, mul_nonneg_iff_of_pos_left hqposR]
      · rcases lt_or_gt_of_ne hpx with hneg | hpos
        · have hpx_le : ((∑ i : Fin d, p i * x i : ℤ) : ℝ) ≤ -1 := by
            exact_mod_cast (by omega : ∑ i : Fin d, p i * x i ≤ -1)
          have h1 := (abs_lt.mp hα'_lt).2; rw [hsum_α'] at h1
          have hα_neg : ∑ i : Fin d, α i * (x i : ℝ) < 0 := by nlinarith
          have hv_neg : ∑ i : Fin d, (M * p i + v' i) * x i < 0 := by
            rw [hsum_v]; nlinarith [(abs_lt.mp hv'_lt).2]
          exact iff_of_false (not_le.mpr hα_neg) (not_le.mpr hv_neg)
        · have hpx_ge : (1 : ℝ) ≤ ((∑ i : Fin d, p i * x i : ℤ) : ℝ) := by
            exact_mod_cast (by omega : 1 ≤ ∑ i : Fin d, p i * x i)
          have h1 := (abs_lt.mp hα'_lt).1; rw [hsum_α'] at h1
          have hα_pos : 0 < ∑ i : Fin d, α i * (x i : ℝ) := by nlinarith
          have hv_pos : 0 < ∑ i : Fin d, (M * p i + v' i) * x i := by
            rw [hsum_v]; nlinarith [(abs_lt.mp hv'_lt).1]
          exact iff_of_true hα_pos.le hv_pos.le

/-- Inductive entry-magnitude bound for `frankTardosAux`. -/
private theorem frankTardosAux_abs_le {d : ℕ} :
    ∀ (fuel : ℕ) (α : Fin d → ℝ) (i : Fin d),
      |frankTardosAux fuel α i| + 1 ≤
        (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ fuel := by
  have hbase : 1 ≤ ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1) := by
    have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d := by positivity
    nlinarith
  intro fuel
  induction fuel with
  | zero =>
    intro α i
    simp only [frankTardosAux, Pi.zero_apply, abs_zero, zero_add, pow_zero, le_refl]
  | succ fuel ih =>
    intro α i
    by_cases hα : α = 0
    · subst hα
      simp only [frankTardosAux, ↓reduceIte, Pi.zero_apply, abs_zero, zero_add]
      exact one_le_pow₀ hbase
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
      obtain ⟨-, hq_le, -, hp_le⟩ := dirichletReal_spec hα hd
      set q := (dirichletReal α d).1
      set p := (dirichletReal α d).2
      set α' : Fin d → ℝ := fun j => (q : ℝ) * α j - (p j : ℝ) * ‖α‖
      set v' := frankTardosAux fuel α'
      set M : ℤ := (∑ j : Fin d, |v' j|) + 1
      have hdef : frankTardosAux (fuel + 1) α i = M * p i + v' i := by
        simp only [frankTardosAux, hα, ↓reduceIte, α', v', M, q, p]
      rw [hdef]
      set B : ℤ := (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ fuel
      have hBpos : 1 ≤ B := one_le_pow₀ hbase
      have hsum_le : ∑ j : Fin d, |v' j| ≤ (d : ℤ) * (B - 1) := by
        calc ∑ j : Fin d, |v' j|
            ≤ ∑ _j : Fin d, (B - 1) := Finset.sum_le_sum fun j _ => by linarith [ih α' j]
          _ = (d : ℤ) * (B - 1) := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hM_le : M ≤ (d : ℤ) * B := by
        have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
        dsimp only [M]; nlinarith
      have hM_nn : 0 ≤ M := by
        have : 0 ≤ ∑ j : Fin d, |v' j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        omega
      have hpi_le : |p i| ≤ (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d := (hp_le i).trans hq_le
      have hv'i_le : |v' i| + 1 ≤ B := ih α' i
      calc |M * p i + v' i| + 1
          ≤ |M * p i| + |v' i| + 1 := by linarith [abs_add_le (M * p i) (v' i)]
        _ = M * |p i| + (|v' i| + 1) := by rw [abs_mul, abs_of_nonneg hM_nn, add_assoc]
        _ ≤ ((d : ℤ) * B) * ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d) + B := by
            have hmul := mul_le_mul hM_le hpi_le (abs_nonneg _) (by positivity)
            linarith
        _ ≤ (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) * B := by
            have h1 : (0 : ℤ) ≤ (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d := by positivity
            nlinarith
        _ = (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ (fuel + 1) := by
            dsimp only [B]; exact (pow_succ' _ fuel).symm

/-- **Frank–Tardos Hyperplane-Sign Preservation** ([FischerPolakSchmidt2026], Theorem 1.4 / 3.1(ii);
[FrankTardos1987]): for every `α : Fin d → ℝ` and every `x ∈ {-1, 0, 1}^d`,
`α · x ≥ 0 ↔ frankTardos α · x ≥ 0`. -/
theorem frankTardos_sign_iff {d : ℕ} (α : Fin d → ℝ) (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    (0 ≤ ∑ i : Fin d, α i * (x i : ℝ)) ↔ (0 ≤ ∑ i : Fin d, frankTardos α i * x i) :=
  frankTardosAux_sign_iff d α (supportCard_le α) x hx

/-- Negated-sign corollary: `α · x ≤ 0 ↔ frankTardos α · x ≤ 0` for `x ∈ {-1, 0, 1}^d`. -/
theorem frankTardos_le_zero_iff {d : ℕ} (α : Fin d → ℝ) (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i : Fin d, α i * (x i : ℝ) ≤ 0) ↔ (∑ i : Fin d, frankTardos α i * x i ≤ 0) := by
  have h := frankTardos_sign_iff α (fun i => -x i) (fun i => by simpa only [abs_neg] using hx i)
  simpa only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Left.nonneg_neg_iff] using h

/-- Exact-zero corollary: `α · x = 0 ↔ frankTardos α · x = 0` for `x ∈ {-1, 0, 1}^d`. -/
theorem frankTardos_zero_iff {d : ℕ} (α : Fin d → ℝ) (x : Fin d → ℤ) (hx : ∀ i, |x i| ≤ 1) :
    (∑ i : Fin d, α i * (x i : ℝ) = 0) ↔ (∑ i : Fin d, frankTardos α i * x i = 0) := by
  rw [le_antisymm_iff, le_antisymm_iff, frankTardos_le_zero_iff α x hx,
    frankTardos_sign_iff α x hx]

/-- Auxiliary exponential bound `((2^(d^2+d) * d^d + 1) * (d + 1)) ≤ 2^(5 * d^2)` for `d ≥ 1`. -/
private theorem frankTardos_step_bound {d : ℕ} (hd : 1 ≤ d) :
    ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1) ≤ (2 : ℤ) ^ (5 * d ^ 2) := by
  have hd_le : (d : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
  have hd1_le : (d : ℤ) + 1 ≤ (2 : ℤ) ^ d := by
    have : d + 1 ≤ 2 ^ d := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact_mod_cast this
  have hdd_le : (d : ℤ) ^ d ≤ (2 : ℤ) ^ (d ^ 2) := by
    calc (d : ℤ) ^ d ≤ ((2 : ℤ) ^ d) ^ d := pow_le_pow_left₀ (by positivity) hd_le d
      _ = (2 : ℤ) ^ (d ^ 2) := by rw [← pow_mul, sq]
  have h1 : (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1 ≤ (2 : ℤ) ^ (2 * d ^ 2 + d + 1) := by
    have hmul : (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d ≤ (2 : ℤ) ^ (2 * d ^ 2 + d) := by
      calc (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d
          ≤ (2 : ℤ) ^ (d ^ 2 + d) * (2 : ℤ) ^ (d ^ 2) :=
            mul_le_mul_of_nonneg_left hdd_le (by positivity)
        _ = (2 : ℤ) ^ (2 * d ^ 2 + d) := by rw [← pow_add]; congr 1; ring
    have hpos : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * d ^ 2 + d) := one_le_pow₀ (by norm_num)
    calc (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1
        ≤ (2 : ℤ) ^ (2 * d ^ 2 + d) + (2 : ℤ) ^ (2 * d ^ 2 + d) := add_le_add hmul hpos
      _ = (2 : ℤ) ^ (2 * d ^ 2 + d + 1) := by rw [pow_succ]; ring
  have hexp : (2 * d ^ 2 + d + 1) + d ≤ 5 * d ^ 2 := by nlinarith
  calc ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)
      ≤ (2 : ℤ) ^ (2 * d ^ 2 + d + 1) * (2 : ℤ) ^ d :=
        mul_le_mul h1 hd1_le (by positivity) (by positivity)
    _ = (2 : ℤ) ^ ((2 * d ^ 2 + d + 1) + d) := (pow_add _ _ _).symm
    _ ≤ (2 : ℤ) ^ (5 * d ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

/-- **Frank–Tardos `2^{O(d^3)}` Entry Bound** ([FischerPolakSchmidt2026], Theorem 1.4 / 3.1(i);
[FrankTardos1987]): every coordinate of `frankTardos α` satisfies `|v i| ≤ 2 ^ (5 * d ^ 3)`. -/
theorem frankTardos_abs_le {d : ℕ} (α : Fin d → ℝ) (i : Fin d) :
    |frankTardos α i| ≤ (2 : ℤ) ^ (5 * d ^ 3) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 => by have := i.isLt; omega)
  have h := frankTardosAux_abs_le d α i
  have hpow : (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ d ≤
      (2 : ℤ) ^ (5 * d ^ 3) := by
    calc (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ d
        ≤ ((2 : ℤ) ^ (5 * d ^ 2)) ^ d :=
          pow_le_pow_left₀ (by positivity) (frankTardos_step_bound hd) d
      _ = (2 : ℤ) ^ (5 * d ^ 3) := by rw [← pow_mul]; congr 1; ring
  have hle : |frankTardos α i| + 1 ≤ (2 : ℤ) ^ (5 * d ^ 3) := h.trans hpow
  omega

/-! ### Section 5: Remark 3.1 Extensions (Bounded Coefficients and Threshold Preservation) -/

/-- Binary bit `0` or `1` of `n` at position `j`. -/
@[expose] def binBit (n j : ℕ) : ℤ :=
  if (n / 2 ^ j) % 2 = 1 then 1 else 0

private theorem binBit_abs_le (n j : ℕ) : |binBit n j| ≤ 1 := by
  unfold binBit; split_ifs <;> norm_num

/-- Every natural number `n < 2^k` equals its `k`-bit binary expansion. -/
theorem sum_binBit_mul_two_pow :
    ∀ (k n : ℕ), n < 2 ^ k →
      ∑ j : Fin k, binBit n j.val * (2 : ℤ) ^ j.val = (n : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
  | succ k ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hhalf : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      omega
    have hshift : ∀ j : Fin k, binBit n j.succ.val = binBit (n / 2) j.val := fun j => by
      simp only [binBit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    have htail : ∑ j : Fin k, binBit n j.succ.val * (2 : ℤ) ^ j.succ.val =
        2 * ∑ j : Fin k, binBit (n / 2) j.val * (2 : ℤ) ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hshift j, Fin.val_succ, pow_succ']; ring
    rw [htail, ih (n / 2) hhalf]
    have h0 : binBit n 0 = ((n % 2 : ℕ) : ℤ) := by
      unfold binBit
      simp only [pow_zero, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp only [h, zero_ne_one, ↓reduceIte, Nat.cast_zero]
      · simp only [h, ↓reduceIte, Nat.cast_one]
    rw [Fin.val_zero, pow_zero, mul_one, h0]
    omega

/-- Equivalence indexing the `d * k * 2` duplicated powers of two for `frankTardosBounded`. -/
private def dupEquiv (d k : ℕ) : (Fin d × Fin k) × Bool ≃ Fin (d * k * 2) :=
  ((finProdFinEquiv (m := d) (n := k)).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv (m := d * k) (n := 2))

/-- Duplicated power-of-two real vector used by `frankTardosBounded`. -/
private noncomputable def dupPowVec {d : ℕ} (k : ℕ) (α : Fin d → ℝ) : Fin (d * k * 2) → ℝ :=
  fun idx =>
    match (dupEquiv d k).symm idx with
    | ((i, j), _) => (2 : ℝ) ^ j.val * α i

/-- Extended vector with two copies of each `2^j * α i` for `j < Nat.log 2 C + 1`
([FischerPolakSchmidt2026], Remark 3.1, first part, p. 10). -/
noncomputable def frankTardosBounded {d : ℕ} (C : ℕ) (α : Fin d → ℝ) : Fin d → ℤ :=
  let k := Nat.log 2 C + 1
  fun i => frankTardos (dupPowVec k α) (dupEquiv d k ((i, ⟨0, Nat.succ_pos _⟩), false))

/-- `frankTardos` assigns equal integer values to the `true` and `false` copies of each power of two
in `dupPowVec k α`. -/
private theorem frankTardos_dupPowVec_true_eq_false {d k : ℕ} (α : Fin d → ℝ) (i : Fin d)
    (j : Fin k) :
    frankTardos (dupPowVec k α) (dupEquiv d k ((i, j), true)) =
      frankTardos (dupPowVec k α) (dupEquiv d k ((i, j), false)) := by
  set e := dupEquiv d k
  set αExt := dupPowVec k α
  set w := frankTardos αExt
  let y : Fin (d * k * 2) → ℤ := fun idx =>
    (if idx = e ((i, j), true) then 1 else 0) - (if idx = e ((i, j), false) then 1 else 0)
  have hy : ∀ idx, |y idx| ≤ 1 := fun idx => by dsimp only [y]; split_ifs <;> norm_num
  have hsum_α : ∑ idx, αExt idx * (y idx : ℝ) = 0 := by
    simp only [y, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      αExt, dupPowVec, e, Equiv.symm_apply_apply, sub_self]
  have hsum_w := (frankTardos_zero_iff αExt y hy).mp hsum_α
  simp only [y, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hsum_w
  dsimp only [w]
  omega

/-- `frankTardos` scales the `j`-th power-of-two coordinate of `dupPowVec k α` by exactly `2^j`. -/
private theorem frankTardos_dupPowVec_pow_two {d k : ℕ} (hk : 0 < k) (α : Fin d → ℝ)
    (i : Fin d) (j : Fin k) :
    frankTardos (dupPowVec k α) (dupEquiv d k ((i, j), false)) =
      (2 : ℤ) ^ j.val * frankTardos (dupPowVec k α) (dupEquiv d k ((i, ⟨0, hk⟩), false)) := by
  set e := dupEquiv d k
  set αExt := dupPowVec k α
  set w := frankTardos αExt
  rcases j with ⟨j, hj⟩
  induction j with
  | zero => simp only [pow_zero, one_mul]
  | succ j ih =>
    let j₀ : Fin k := ⟨j, by omega⟩
    let j₁ : Fin k := ⟨j + 1, hj⟩
    have hne1 : e ((i, j₀), false) ≠ e ((i, j₀), true) := e.injective.ne (by simp)
    have hne2 : e ((i, j₀), false) ≠ e ((i, j₁), false) := e.injective.ne (by simp [j₀, j₁])
    have hne3 : e ((i, j₀), true) ≠ e ((i, j₁), false) := e.injective.ne (by simp)
    let y : Fin (d * k * 2) → ℤ := fun idx =>
      (if idx = e ((i, j₀), false) then 1 else 0) +
      (if idx = e ((i, j₀), true) then 1 else 0) -
      (if idx = e ((i, j₁), false) then 1 else 0)
    have hy : ∀ idx, |y idx| ≤ 1 := fun idx => by
      dsimp only [y]
      split_ifs <;> first | (norm_num; done) | grind
    have hsum_α : ∑ idx, αExt idx * (y idx : ℝ) = 0 := by
      simp only [y, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        αExt, dupPowVec, e, Equiv.symm_apply_apply, j₀, j₁, pow_succ']
      ring
    have hsum_w := (frankTardos_zero_iff αExt y hy).mp hsum_α
    simp only [y, mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_w
    have hcopy : w (e ((i, j₀), true)) = w (e ((i, j₀), false)) :=
      frankTardos_dupPowVec_true_eq_false α i j₀
    have hrec : w (e ((i, j₁), false)) = 2 * w (e ((i, j₀), false)) := by
      dsimp only [w] at hcopy ⊢
      omega
    rw [hrec, ih (by omega), pow_succ']
    ring

/-- **Remark 3.1 (Bounded Coefficients)** ([FischerPolakSchmidt2026], p. 10):
`frankTardosBounded C α` preserves the sign of `α · x` for every `x : Fin d → ℤ` with
`∀ i, |x i| ≤ C`, and every output coordinate is bounded by
`2 ^ (5 * (d * (Nat.log 2 C + 1) * 2) ^ 3)`. -/
theorem frankTardosBounded_spec {d : ℕ} (C : ℕ) (α : Fin d → ℝ) :
    (∀ x : Fin d → ℤ, (∀ i, |x i| ≤ (C : ℤ)) →
      ((0 ≤ ∑ i : Fin d, α i * (x i : ℝ)) ↔
        (0 ≤ ∑ i : Fin d, frankTardosBounded C α i * x i))) ∧
    (∀ i : Fin d, |frankTardosBounded C α i| ≤
      (2 : ℤ) ^ (5 * (d * (Nat.log 2 C + 1) * 2) ^ 3)) := by
  set k := Nat.log 2 C + 1
  set e := dupEquiv d k
  set αExt := dupPowVec k α
  set w := frankTardos αExt
  refine ⟨fun x hx => ?_, fun i =>
    frankTardos_abs_le αExt (e ((i, ⟨0, Nat.succ_pos _⟩), false))⟩
  let s : Fin d → ℤ := fun i => if x i < 0 then -1 else 1
  let y : Fin (d * k * 2) → ℤ := fun idx =>
    match e.symm idx with
    | ((i, j), false) => s i * binBit (x i).natAbs j.val
    | (_, true) => 0
  have hy : ∀ idx, |y idx| ≤ 1 := fun idx => by
    dsimp only [y]
    rcases e.symm idx with ⟨⟨i, j⟩, b⟩
    cases b with
    | true => norm_num
    | false =>
      rw [abs_mul, show |s i| = 1 from by dsimp only [s]; split_ifs <;> norm_num, one_mul]
      exact binBit_abs_le _ _
  have hx_decomp : ∀ i : Fin d,
      ∑ j : Fin k, (s i * binBit (x i).natAbs j.val) * (2 : ℤ) ^ j.val = x i := fun i => by
    have hlt : (x i).natAbs < 2 ^ k := by
      have hle : (x i).natAbs ≤ C := Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hx i)
      exact lt_of_le_of_lt hle (Nat.lt_pow_succ_log_self (by norm_num) C)
    calc ∑ j : Fin k, (s i * binBit (x i).natAbs j.val) * (2 : ℤ) ^ j.val
        = s i * ∑ j : Fin k, binBit (x i).natAbs j.val * (2 : ℤ) ^ j.val := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = s i * ((x i).natAbs : ℤ) := by rw [sum_binBit_mul_two_pow k _ hlt]
      _ = x i := by dsimp only [s]; split_ifs <;> omega
  have hα_eq : ∑ idx, αExt idx * (y idx : ℝ) = ∑ i : Fin d, α i * (x i : ℝ) := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, αExt, dupPowVec, y, e,
      Equiv.symm_apply_apply, Int.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcast : ((∑ j : Fin k, (s i * binBit (x i).natAbs j.val) * (2 : ℤ) ^ j.val : ℤ) : ℝ) =
        (x i : ℝ) := by exact_mod_cast hx_decomp i
    rw [← hcast]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hw_eq : ∑ idx, w idx * y idx = ∑ i : Fin d, frankTardosBounded C α i * x i := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, y, Equiv.symm_apply_apply, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ∑ j : Fin k, w (e ((i, j), false)) * (s i * binBit (x i).natAbs j.val) =
      w (e ((i, ⟨0, Nat.succ_pos _⟩), false)) * x i
    conv_rhs => rw [← hx_decomp i]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := frankTardos_dupPowVec_pow_two (Nat.succ_pos (Nat.log 2 C)) α i j
    change w (e ((i, j), false)) = (2 : ℤ) ^ j.val * w (e ((i, ⟨0, Nat.succ_pos _⟩), false)) at hp
    rw [hp]; ring
  rw [← hα_eq, ← hw_eq]
  exact frankTardos_sign_iff αExt y hy

/-- Threshold-preserving Frank–Tardos rounding ([FischerPolakSchmidt2026], Remark 3.1, second
part, p. 10): appends `Δ` as an extra coordinate to `α` and runs `frankTardosBounded (max C CΔ)`
so that `|α · x| ≤ c * Δ ↔ |v · x| ≤ c * D` for all `x ∈ [-C, C]^d` and `0 ≤ c ≤ CΔ`. -/
noncomputable def frankTardosThreshold {d : ℕ} (C CΔ : ℕ) (α : Fin d → ℝ) (Δ : ℝ) :
    (Fin d → ℤ) × ℤ :=
  let vExt := frankTardosBounded (max C CΔ) (Fin.snoc α Δ)
  (fun i => vExt i.castSucc, vExt (Fin.last d))

/-- **Remark 3.1 (Threshold Preservation)** ([FischerPolakSchmidt2026], p. 10):
for `Δ ≥ 0` and `1 ≤ max C CΔ`, `frankTardosThreshold C CΔ α Δ` yields `(v, D)` with `0 ≤ D`
(and `0 < D` iff `0 < Δ`), entry/threshold bound
`2 ^ (5 * ((d + 1) * (Nat.log 2 (max C CΔ) + 1) * 2) ^ 3)`, and exact equivalence
`|α · x| ≤ c * Δ ↔ |v · x| ≤ c * D` for all `x ∈ [-C, C]^d` and `0 ≤ c ≤ CΔ`. -/
theorem frankTardosThreshold_spec {d : ℕ} (C CΔ : ℕ) (hmax : 1 ≤ max C CΔ)
    (α : Fin d → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    let vD := frankTardosThreshold C CΔ α Δ
    0 ≤ vD.2 ∧ (0 < Δ ↔ 0 < vD.2) ∧
    (∀ i : Fin d, |vD.1 i| ≤ (2 : ℤ) ^ (5 * ((d + 1) * (Nat.log 2 (max C CΔ) + 1) * 2) ^ 3)) ∧
    vD.2 ≤ (2 : ℤ) ^ (5 * ((d + 1) * (Nat.log 2 (max C CΔ) + 1) * 2) ^ 3) ∧
    (∀ (x : Fin d → ℤ), (∀ i, |x i| ≤ (C : ℤ)) → ∀ c : ℤ, 0 ≤ c → c ≤ (CΔ : ℤ) →
      (|∑ i : Fin d, α i * (x i : ℝ)| ≤ (c : ℝ) * Δ ↔
        |∑ i : Fin d, vD.1 i * x i| ≤ c * vD.2)) := by
  dsimp only [frankTardosThreshold]
  obtain ⟨hsign, hbound⟩ := frankTardosBounded_spec (max C CΔ) (Fin.snoc α Δ)
  set vExt := frankTardosBounded (max C CΔ) (Fin.snoc α Δ)
  have h1le : (1 : ℤ) ≤ ((max C CΔ : ℕ) : ℤ) := by exact_mod_cast hmax
  have hD_nonneg : 0 ≤ vExt (Fin.last d) := by
    let eLast : Fin (d + 1) → ℤ := fun j => if j = Fin.last d then 1 else 0
    have he : ∀ j, |eLast j| ≤ ((max C CΔ : ℕ) : ℤ) := fun j => by
      dsimp only [eLast]; split_ifs <;> simp only [abs_one, abs_zero] <;> omega
    have h := (hsign eLast he).mp
    simp only [eLast, mul_ite, mul_one, mul_zero, Int.cast_ite, Int.cast_one, Int.cast_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.snoc_last] at h
    exact h hΔ
  have hD_pos : 0 < Δ ↔ 0 < vExt (Fin.last d) := by
    let eNeg : Fin (d + 1) → ℤ := fun j => if j = Fin.last d then -1 else 0
    have he : ∀ j, |eNeg j| ≤ ((max C CΔ : ℕ) : ℤ) := fun j => by
      dsimp only [eNeg]; split_ifs <;> simp only [abs_neg, abs_one, abs_zero] <;> omega
    have h := hsign eNeg he
    simp only [eNeg, mul_ite, mul_neg, mul_one, mul_zero, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Fin.snoc_last, Left.nonneg_neg_iff] at h
    rw [← not_le, ← not_le]
    exact not_congr h
  have hD_le : vExt (Fin.last d) ≤ (2 : ℤ) ^ (5 * ((d + 1) * (Nat.log 2 (max C CΔ) + 1) * 2) ^ 3) :=
    (le_abs_self _).trans (hbound (Fin.last d))
  refine ⟨hD_nonneg, hD_pos, fun i => hbound i.castSucc, hD_le, fun x hx c hc0 hcC => ?_⟩
  let xPlus : Fin (d + 1) → ℤ := Fin.snoc (fun i => -x i) c
  let xMinus : Fin (d + 1) → ℤ := Fin.snoc x c
  have hxPlus : ∀ j, |xPlus j| ≤ ((max C CΔ : ℕ) : ℤ) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [xPlus, Fin.snoc_last, abs_of_nonneg hc0]
      exact hcC.trans (by exact_mod_cast le_max_right C CΔ)
    · simp only [xPlus, Fin.snoc_castSucc, abs_neg]
      exact (hx i).trans (by exact_mod_cast le_max_left C CΔ)
  have hxMinus : ∀ j, |xMinus j| ≤ ((max C CΔ : ℕ) : ℤ) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [xMinus, Fin.snoc_last, abs_of_nonneg hc0]
      exact hcC.trans (by exact_mod_cast le_max_right C CΔ)
    · simp only [xMinus, Fin.snoc_castSucc]
      exact (hx i).trans (by exact_mod_cast le_max_left C CΔ)
  have h1 := hsign xPlus hxPlus
  have h2 := hsign xMinus hxMinus
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, xPlus, xMinus,
    Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h1 h2
  rw [abs_le, abs_le]
  constructor
  · rintro ⟨hl, hr⟩
    have hr' : 0 ≤ -(∑ i : Fin d, vExt i.castSucc * x i) + vExt (Fin.last d) * c :=
      h1.mp (by linarith)
    have hl' : 0 ≤ (∑ i : Fin d, vExt i.castSucc * x i) + vExt (Fin.last d) * c :=
      h2.mp (by linarith)
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hl, hr⟩
    have hr' : 0 ≤ -(∑ i : Fin d, α i * (x i : ℝ)) + Δ * (c : ℝ) := h1.mpr (by nlinarith)
    have hl' : 0 ≤ (∑ i : Fin d, α i * (x i : ℝ)) + Δ * (c : ℝ) := h2.mpr (by nlinarith)
    exact ⟨by linarith, by linarith⟩

/-! ### Section 6: Direct Real-to-Integer 3SUM Equivalence (Section 1.2, Eq. (1)) -/

/-- **Direct Frank–Tardos equivalence for distinct-position 3SUM**
([FischerPolakSchmidt2026], §1.2, Idea 1, Eq. (1), p. 4): for any `α : Fin n → ℝ`,
`frankTardos α : Fin n → ℤ` preserves distinct-position 3SUM solutions identically into
canonical integer 3SUM (`Cslib.Algorithms.ThreeSum.HasSolution`). -/
theorem distinctThreeSum_iff_hasSolution_frankTardos {n : ℕ} (α : Fin n → ℝ) :
    (∃ i j k : Fin n, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ α i + α j + α k = 0) ↔
      Cslib.Algorithms.ThreeSum.HasSolution (frankTardos α) := by
  unfold Cslib.Algorithms.ThreeSum.HasSolution
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k =>
    and_congr_right fun hij => and_congr_right fun hjk => and_congr_right fun hik => ?_
  let x : Fin n → ℤ := fun t =>
    (if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0)
  have hx : ∀ t, |x t| ≤ 1 := fun t => by
    dsimp only [x]
    split_ifs <;> first | (norm_num; done) | grind
  have hsum_α : ∑ t : Fin n, α t * (x t : ℝ) = α i + α j + α k := by
    simp only [x, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_v : ∑ t : Fin n, frankTardos α t * x t =
      frankTardos α i + frankTardos α j + frankTardos α k := by
    simp only [x, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [← hsum_α, ← hsum_v]
  exact frankTardos_zero_iff α x hx

/-- **Unrestricted-index 3-sum equivalence** via `frankTardosBounded 3`:
for any `α : Fin n → ℝ`, `v := frankTardosBounded 3 α` preserves `α i + α j + α k = 0` for all
triples `(i, j, k)` including repeated indices. -/
theorem threeSum_eq_zero_iff_frankTardosBounded {n : ℕ} (α : Fin n → ℝ) (i j k : Fin n) :
    α i + α j + α k = 0 ↔
      frankTardosBounded 3 α i + frankTardosBounded 3 α j + frankTardosBounded 3 α k = 0 := by
  let x : Fin n → ℤ := fun t =>
    (if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0)
  have hx : ∀ t, |x t| ≤ (3 : ℤ) := fun t => by dsimp only [x]; split_ifs <;> norm_num
  have hneg : ∀ t, |-x t| ≤ (3 : ℤ) := fun t => by simpa only [abs_neg] using hx t
  have hsum_α : ∑ t : Fin n, α t * (x t : ℝ) = α i + α j + α k := by
    have hterm : ∀ t : Fin n, α t * (x t : ℝ) =
        (if t = i then α t else 0) + (if t = j then α t else 0) +
          (if t = k then α t else 0) := fun t => by
      dsimp only [x]
      split_ifs <;> push_cast <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_v : ∑ t : Fin n, frankTardosBounded 3 α t * x t =
      frankTardosBounded 3 α i + frankTardosBounded 3 α j + frankTardosBounded 3 α k := by
    have hterm : ∀ t : Fin n, frankTardosBounded 3 α t * x t =
        (if t = i then frankTardosBounded 3 α t else 0) +
          (if t = j then frankTardosBounded 3 α t else 0) +
          (if t = k then frankTardosBounded 3 α t else 0) := fun t => by
      dsimp only [x]
      split_ifs <;> ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hge := (frankTardosBounded_spec 3 α).1 x hx
  have hle := (frankTardosBounded_spec 3 α).1 (fun t => -x t) hneg
  simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Left.nonneg_neg_iff] at hle
  rw [← hsum_α, ← hsum_v, le_antisymm_iff, le_antisymm_iff, hle, hge]

/-! ### Non-vacuity and boundary witnesses -/

private example :
    let α : Fin 2 → ℚ := ![1 / 3, 2 / 5]
    commonDenom α = 15 ∧ scaledNum α 0 = 5 ∧ scaledNum α 1 = 6 := by
  simp only [commonDenom, scaledNum, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private example : (dirichletRat (Fin.elim0 : Fin 0 → ℚ) 3).1 = 1 := by
  obtain ⟨h1, h2, -⟩ := dirichletRat_spec (Fin.elim0 : Fin 0 → ℚ) (by decide : 1 ≤ 3)
  simp only [Nat.zero_pow (by decide : 0 < 2), pow_zero, mul_one] at h2
  omega

private example : HasSolution (frankTardos (![(1 : ℝ), 2, -3, 10])) := by
  rw [← distinctThreeSum_iff_hasSolution_frankTardos]
  exact ⟨0, 1, 2, by decide, by decide, by decide, by norm_num⟩

private example : ¬HasSolution (frankTardos (![(1 : ℝ), 2, 4, 8])) := by
  rw [← distinctThreeSum_iff_hasSolution_frankTardos]
  rintro ⟨i, j, k, -, -, -, hsum⟩
  have hpos : ∀ t : Fin 4, (0 : ℝ) < (![(1 : ℝ), 2, 4, 8]) t := fun t => by
    match t with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => norm_num
  linarith [hpos i, hpos j, hpos k]

private example :
    let α : Fin 2 → ℝ := ![2, -4]
    frankTardosBounded 3 α 0 + frankTardosBounded 3 α 0 + frankTardosBounded 3 α 1 = 0 := by
  intro α
  exact (threeSum_eq_zero_iff_frankTardosBounded α 0 0 1).mp (by norm_num [α])

private example :
    let α : Fin 3 → ℝ := ![1, 2, -3]
    let res := frankTardosThreshold 3 10 α (1 / 2)
    |res.fst 0 + res.fst 1 + res.fst 2| ≤ 0 * res.snd ∧
      ¬(|res.fst 0 + res.fst 1| ≤ 5 * res.snd) := by
  intro α res
  obtain ⟨-, -, -, -, hthresh⟩ :=
    frankTardosThreshold_spec 3 10 (by decide) α (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsum : ∀ x : Fin 3 → ℤ,
      ∑ i : Fin 3, α i * (x i : ℝ) =
        1 * (x 0 : ℝ) + 2 * (x 1 : ℝ) + (-3) * (x 2 : ℝ) := fun x => by
    simp only [Fin.sum_univ_three, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsumV : ∀ x : Fin 3 → ℤ,
      ∑ i : Fin 3, res.fst i * x i = res.fst 0 * x 0 + res.fst 1 * x 1 + res.fst 2 * x 2 :=
    fun x => by
      simp only [Fin.sum_univ_three]
  constructor
  · have h := hthresh ![1, 1, 1]
      (fun i => by fin_cases i <;> norm_num) 0 (by decide) (by decide)
    rw [hsum, hsumV] at h
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] using
      h.mp (by norm_num)
  · have h := hthresh ![1, 1, 0]
      (fun i => by fin_cases i <;> norm_num) 5 (by decide) (by decide)
    rw [hsum, hsumV] at h
    intro hle
    have hreal : |(1 : ℝ) * (1 : ℤ) + 2 * (1 : ℤ) + (-3) * (0 : ℤ)| ≤ (5 : ℤ) * (1 / 2 : ℝ) :=
      h.mpr (by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
          add_zero] using hle)
    norm_num at hreal

end Cslib.Algorithms.ThreeSum.RealToInt
