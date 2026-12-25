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
import Mathlib.Tactic.Positivity

/-!
# Frank–Tardos Hyperplane-Sign-Preserving Integer Rounding via LLL

This module formalizes the Frank–Tardos rounding pipeline used in
[FischerPolakSchmidt2026], Section 3.1 (pp. 10-13), following the exposition of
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
  ([FischerPolakSchmidt2026], Theorem 1.4; [FrankTardos1987]).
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
  Reduction*][FischerPolakSchmidt2026], arXiv:2610.10153, §1.2 and §3.1, pp. 4 and 10-13.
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
    (hdet : (rowMatrix B).det ≠ 0) : LinearIndependent ℝ (realRows B) :=
  Matrix.linearIndependent_of_det_gram_ne_zero <|
    (det_gram_realRows_eq_sq B).symm ▸ pow_ne_zero 2 (Int.cast_ne_zero.mpr hdet)

/-- If two `n × n` integer bases span the same `ℤ`-module, their rows are related by an integer
change-of-basis matrix `U` with `rowMatrix C = U * rowMatrix B`. -/
private theorem exists_matrix_mul_of_span_le {n : ℕ} {B C : Vector (Vector ℤ n) n}
    (h : Submodule.span ℤ (Set.range (rows C)) ≤ Submodule.span ℤ (Set.range (rows B))) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ, rowMatrix C = U * rowMatrix B := by
  choose U hU using fun i : Fin n =>
    Submodule.mem_span_range_iff_exists_fun (R := ℤ).mp (h (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨Matrix.of U, Matrix.ext fun i k => ?_⟩
  simpa only [rowMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] using (congrFun (hU i) k).symm

/-- LLL preserves the squared determinant of every nonsingular square integer basis. -/
private theorem det_sq_lll_eq {n : ℕ} {B : Vector (Vector ℤ n) n} (hdet : (rowMatrix B).det ≠ 0) :
    (rowMatrix (lll B)).det ^ 2 = (rowMatrix B).det ^ 2 := by
  obtain ⟨U, hU⟩ := exists_matrix_mul_of_span_le (span_lll B).le
  obtain ⟨V, hV⟩ := exists_matrix_mul_of_span_le (span_lll B).symm.le
  have hmul : V.det * U.det = 1 := mul_right_cancel₀ hdet <| by
    rw [← Matrix.det_mul, ← Matrix.det_mul, Matrix.mul_assoc, ← hU, ← hV, one_mul]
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
  obtain ⟨hred, -⟩ := isReduced_lll B (linearIndependent_realRows_of_det_ne_zero hdet)
  set b := realRows (lll B)
  have hchain (k : Fin (d + 1)) : ‖b 0‖ ^ 2 ≤ (2 : ℝ) ^ k.val * ‖gramSchmidt ℝ b k‖ ^ 2 := by
    have hc := hred.norm_sq_gramSchmidt_chain (by norm_num) 0 k.val
      (by simp only [Fin.val_zero, zero_add, k.isLt])
    rw [show gramSchmidt ℝ b 0 = b 0 by rw [← bot_eq_zero, gramSchmidt_bot],
      show (⟨(0 : Fin (d + 1)).val + k.val, _⟩ : Fin (d + 1)) = k from
        Fin.ext (by simp only [Fin.val_zero, zero_add]),
      show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hc
    exact hc
  have hprod : (‖b 0‖ ^ 2) ^ (d + 1) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) * (Matrix.gram ℝ b).det := by
    calc (‖b 0‖ ^ 2) ^ (d + 1)
        = ∏ _k : Fin (d + 1), ‖b 0‖ ^ 2 := by rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ k : Fin (d + 1), ((2 : ℝ) ^ k.val * ‖gramSchmidt ℝ b k‖ ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun k _ => hchain k)
      _ = (2 : ℝ) ^ (d * (d + 1) / 2) * (Matrix.gram ℝ b).det := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_fin_val_eq,
            det_gram_eq_prod_norm_gramSchmidt_sq]
          simp only [RCLike.ofReal_real_eq_id, id_eq]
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
    Fin.prod_univ_castSucc,
    Finset.prod_congr (g := fun _ => (commonDenom α : ℤ) * (dirichletScale d Q : ℤ)) rfl
      fun i _ => by
        simp only [rowMatrix_apply, rows_apply, dirichletBasis, Vector.getElem_ofFn,
          Fin.getElem_fin, Fin.val_castSucc, i.isLt, ↓reduceIte],
    Finset.prod_const, Finset.card_fin, mul_pow]
  simp only [rowMatrix_apply, rows_apply, dirichletBasis, Vector.getElem_ofFn, Fin.getElem_fin,
    Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
  ring

private theorem det_dirichletBasis_ne_zero {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 0 < Q) :
    (rowMatrix (dirichletBasis α Q)).det ≠ 0 := by
  rw [det_dirichletBasis]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (commonDenom_pos α).ne'))
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (dirichletScale_pos d hQ).ne'))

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
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℤ).mp
    ((span_lll (dirichletBasis α Q)).le (Submodule.subset_span ⟨0, rfl⟩))
  set v := rows (lll (dirichletBasis α Q)) 0
  set D : ℤ := (commonDenom α : ℤ)
  set T : ℤ := (dirichletScale d Q : ℤ)
  have hD : D ≠ 0 := Int.natCast_ne_zero.mpr (commonDenom_pos α).ne'
  have hT : T ≠ 0 := Int.natCast_ne_zero.mpr (dirichletScale_pos d hQ).ne'
  have hv_last : v (Fin.last d) = c (Fin.last d) * D := by
    have h1 := congrFun hc.symm (Fin.last d)
    rw [Finset.sum_apply, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => by
      simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
        Fin.getElem_fin, Fin.val_castSucc, Fin.val_last, i.isLt, ↓reduceIte, ne_of_gt i.isLt,
        mul_zero], zero_add] at h1
    simpa only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
      Fin.getElem_fin, Fin.val_last, lt_self_iff_false, ↓reduceIte, ↓reduceDIte] using h1
  have hv_i (i : Fin d) :
      v i.castSucc = T * (c (Fin.last d) * scaledNum α i + c i.castSucc * D) := by
    have h1 := congrFun hc.symm i.castSucc
    rw [Finset.sum_apply, Fin.sum_univ_castSucc,
      Finset.sum_eq_single i (fun j _ hji => by
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
        simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
          Fin.getElem_fin, Fin.val_castSucc, j.isLt, ↓reduceIte, hne, mul_zero])
        (fun h => absurd (Finset.mem_univ i) h)] at h1
    simp only [Pi.smul_apply, smul_eq_mul, rows_apply, dirichletBasis, Vector.getElem_ofFn,
      Fin.getElem_fin, Fin.val_last, Fin.val_castSucc, lt_self_iff_false, i.isLt,
      ↓reduceIte, ↓reduceDIte] at h1
    rw [h1]
    ring
  have hq0 : v (Fin.last d) / D = c (Fin.last d) := by rw [hv_last, Int.mul_ediv_cancel _ hD]
  dsimp only [dirichletRat]
  rw [hq0]
  set s : ℤ := if c (Fin.last d) < 0 then -1 else 1
  refine ⟨by
      dsimp only [s]
      split_ifs <;> omega,
    by rw [hv_last, mul_comm D, mul_assoc], fun i => ?_⟩
  rw [show v i.castSucc / T = c (Fin.last d) * scaledNum α i + c i.castSucc * D by
      rw [hv_i i, Int.mul_ediv_cancel_left _ hT],
    show s * c (Fin.last d) * scaledNum α i -
      s * (c (Fin.last d) * scaledNum α i + c i.castSucc * D) = (-(s * c i.castSucc)) * D by ring,
    Int.mul_ediv_cancel _ hD, hv_i i]
  ring

/-- Coordinate-wise upper bound on the first reduced row of `dirichletBasis α Q`. -/
private theorem dirichletBasis_lll_coord_pow_le {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 0 < Q)
    (k : Fin (d + 1)) :
    ((rows (lll (dirichletBasis α Q)) 0 k : ℝ) ^ 2) ^ (d + 1) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) *
        ((commonDenom α : ℝ) ^ (d + 1) * (dirichletScale d Q : ℝ) ^ d) ^ 2 := by
  set v := rows (lll (dirichletBasis α Q)) 0
  have hle : (v k : ℝ) ^ 2 ≤ ((dotProduct v v : ℤ) : ℝ) := by
    have h1 : ((v k * v k : ℤ) : ℝ) ≤ ((dotProduct v v : ℤ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ k)
    simpa only [sq, Int.cast_mul] using h1
  have hnorm := norm_sq_lll_zero_pow_le (det_dirichletBasis_ne_zero α hQ)
  rw [det_dirichletBasis] at hnorm
  exact (pow_le_pow_left₀ (sq_nonneg _) hle (d + 1)).trans <| by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, v] using hnorm

/-- Integer exponent inequality justifying `q ≤ 2^(d^2) * Q^d` in `dirichletRat_spec`. -/
private theorem dirichlet_q_exp_le (d : ℕ) :
    d * (d + 1) / 2 + 2 * d * (d * (d + 1) / 4 + 1) ≤ 2 * (d + 1) * d ^ 2 := by
  rcases d with _ | d
  · decide
  · set m := d + 1
    have h1 := Nat.mul_div_le (m * (m + 1)) 2
    have h2 := Nat.mul_le_mul_left m (Nat.mul_div_le (m * (m + 1)) 4)
    have h3 : m * (m + 1) + m * (m * (m + 1)) + 4 * m + m * d * (3 * d + 8) =
        4 * (m + 1) * m ^ 2 := by
      dsimp only [m]
      ring
    have h4 : 2 * (m * (m + 1) / 2 + 2 * m * (m * (m + 1) / 4 + 1)) =
        2 * (m * (m + 1) / 2) + m * (4 * (m * (m + 1) / 4)) + 4 * m := by ring
    have h5 : 2 * (2 * (m + 1) * m ^ 2) = 4 * (m + 1) * m ^ 2 := by ring
    change m * (m + 1) / 2 + 2 * m * (m * (m + 1) / 4 + 1) ≤ 2 * (m + 1) * m ^ 2
    omega

/-- Canceling the sign `s ∈ {-1, 1}` and common denominator `D` from the coordinate-wise LLL
bound on `dirichletBasis α Q`. -/
private theorem dirichletRat_scaled_pow_le {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 0 < Q)
    (k : Fin (d + 1)) (x : ℝ)
    (hx : ((if rows (lll (dirichletBasis α Q)) 0 (Fin.last d) / (commonDenom α : ℤ) < 0
      then (-1 : ℤ) else 1 : ℤ) : ℝ) * (rows (lll (dirichletBasis α Q)) 0 k : ℝ) =
      (commonDenom α : ℝ) * x) :
    |x| ^ (2 * (d + 1)) ≤
      (2 : ℝ) ^ (d * (d + 1) / 2) * (dirichletScale d Q : ℝ) ^ (2 * d) := by
  have hDpos : (0 : ℝ) < (commonDenom α : ℝ) := Nat.cast_pos.mpr (commonDenom_pos α)
  have hsq : (rows (lll (dirichletBasis α Q)) 0 k : ℝ) ^ 2 =
      (commonDenom α : ℝ) ^ 2 * x ^ 2 := by
    have hs : ((if rows (lll (dirichletBasis α Q)) 0 (Fin.last d) / (commonDenom α : ℤ) < 0
        then (-1 : ℤ) else 1 : ℤ) : ℝ) ^ 2 = 1 := by
      split_ifs <;> norm_num
    have h2 := congrArg (· ^ 2) hx
    rwa [mul_pow, hs, one_mul, mul_pow] at h2
  have hc := dirichletBasis_lll_coord_pow_le α hQ k
  rw [hsq, mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
    mul_comm (d + 1) 2, mul_comm d 2,
    show x ^ (2 * (d + 1)) = |x| ^ (2 * (d + 1)) by rw [pow_mul, ← sq_abs, ← pow_mul]] at hc
  exact le_of_mul_le_mul_left (hc.trans_eq (by ring)) (by positivity)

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
  set q := (dirichletRat α Q).1
  set p := (dirichletRat α Q).2
  have hsc : (scaledNum α i : ℝ) = (α i : ℝ) * D :=
    (div_eq_iff hDpos.ne').mp (by
      dsimp only [D]
      exact_mod_cast scaledNum_div_commonDenom α i)
  have h1 := dirichletRat_scaled_pow_le α hQpos i.castSucc
    (T * ((q : ℝ) * (α i : ℝ) - (p i : ℝ))) (by
      have hcast : (((if rows (lll (dirichletBasis α Q)) 0 (Fin.last d) / (commonDenom α : ℤ) < 0
          then (-1 : ℤ) else 1) * rows (lll (dirichletBasis α Q)) 0 i.castSucc : ℤ) : ℝ) =
          (((dirichletScale d Q : ℤ) * (q * scaledNum α i - p i * (commonDenom α : ℤ)) : ℤ) : ℝ) :=
        by exact_mod_cast hvi i
      push_cast at hcast ⊢
      rw [hcast, hsc]
      ring)
  rw [abs_mul, abs_of_pos hTpos, mul_pow, show T ^ (2 * (d + 1)) = T ^ (2 * d) * T ^ 2 by
    rw [← pow_add, show 2 * (d + 1) = 2 * d + 2 by ring]] at h1
  have h2 : (2 : ℝ) ^ (d * (d + 1) / 2) * (Q : ℝ) ^ (2 * (d + 1)) < T ^ 2 := by
    have hTsq : T ^ 2 = (2 : ℝ) ^ (2 * (d * (d + 1) / 4 + 1)) * (Q : ℝ) ^ (2 * (d + 1)) := by
      dsimp only [T, dirichletScale]
      push_cast
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d * (d + 1) / 4 + 1) 2, mul_comm (d + 1) 2]
    rw [hTsq]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have h3 : (2 : ℝ) ^ (d * (d + 1) / 2) < T ^ 2 * (1 / (Q : ℝ)) ^ (2 * (d + 1)) := by
    rw [one_div, inv_pow, lt_mul_inv_iff₀ (by positivity)]
    exact h2
  have hlt := lt_of_le_of_lt (le_of_mul_le_mul_left
    (by linarith [h1] : T ^ (2 * d) * (T ^ 2 * |(q : ℝ) * (α i : ℝ) - (p i : ℝ)| ^ (2 * (d + 1))) ≤
      T ^ (2 * d) * (2 : ℝ) ^ (d * (d + 1) / 2)) (by positivity)) h3
  have hreal : |(q : ℝ) * (α i : ℝ) - (p i : ℝ)| < 1 / (Q : ℝ) :=
    (pow_lt_pow_iff_left₀ (abs_nonneg _) (by positivity) (by omega)).mp
      (lt_of_mul_lt_mul_left hlt (by positivity))
  exact Rat.cast_lt (K := ℝ).mp <| by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast] using hreal

/-- Denominator bounds `1 ≤ q ≤ 2^(d^2) * Q^d` for `dirichletRat α Q`. -/
private theorem dirichletRat_q_bounds {d : ℕ} (α : Fin d → ℚ) {Q : ℕ} (hQ : 1 ≤ Q) :
    1 ≤ (dirichletRat α Q).1 ∧ (dirichletRat α Q).1 ≤ (2 : ℤ) ^ (d ^ 2) * (Q : ℤ) ^ d := by
  have hQpos : 0 < Q := by omega
  obtain ⟨hq_nn, hvl, hvi⟩ := dirichletRat_firstRow_coords α hQpos
  let v := rows (lll (dirichletBasis α Q)) 0
  let s : ℤ := if v (Fin.last d) / (commonDenom α : ℤ) < 0 then -1 else 1
  set q := (dirichletRat α Q).1
  set p := (dirichletRat α Q).2
  have hs0 : s ≠ 0 := by
    dsimp only [s]
    split_ifs <;> decide
  refine ⟨by_contra fun hlt => ?_, ?_⟩
  · have hq0 : q = 0 := by omega
    have hvl0 : v (Fin.last d) = 0 :=
      (mul_eq_zero.mp (by simpa only [hq0, mul_zero] using hvl)).resolve_left hs0
    have hvi0 (i : Fin d) : v i.castSucc = 0 := by
      have hlt1 : |(p i : ℚ)| < 1 := by
        have := (dirichletRat_approx_lt α hQ i).trans_le
          ((div_le_one (by exact_mod_cast hQpos)).mpr (by exact_mod_cast hQ))
        simpa only [q, p, hq0, Int.cast_zero, zero_mul, zero_sub, abs_neg] using this
      have hp0 : p i = 0 := by
        have := abs_lt.mp (by exact_mod_cast hlt1 : |p i| < 1)
        omega
      exact (mul_eq_zero.mp <| by
        simpa only [hq0, hp0, zero_mul, sub_self, mul_zero] using hvi i).resolve_left hs0
    have hli := (isReduced_lll _ (linearIndependent_realRows_of_det_ne_zero
      (det_dirichletBasis_ne_zero α hQpos))).2
    have hv0 : rows (lll (dirichletBasis α Q)) 0 = 0 := funext (Fin.lastCases hvl0 hvi0)
    exact hli.ne_zero 0 (by simp only [realRows_eq_intToEuclidean, hv0, map_zero])
  · have hq_nnR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_nn
    have h2 : (q : ℝ) ^ (2 * (d + 1)) ≤
        (2 : ℝ) ^ (d * (d + 1) / 2) * (dirichletScale d Q : ℝ) ^ (2 * d) := by
      simpa only [abs_of_nonneg hq_nnR] using
        dirichletRat_scaled_pow_le α hQpos (Fin.last d) (q : ℝ) (by exact_mod_cast hvl)
    have hq_pow : (q : ℝ) ^ (2 * (d + 1)) ≤
        ((2 : ℝ) ^ (d ^ 2) * (Q : ℝ) ^ d) ^ (2 * (d + 1)) := by
      refine (h2.trans_eq <| by
        dsimp only [dirichletScale]
        push_cast
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add,
          mul_comm (d * (d + 1) / 4 + 1) (2 * d),
          show (d + 1) * (2 * d) = d * (2 * (d + 1)) by ring]).trans <|
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (dirichlet_q_exp_le d)) (by positivity)).trans_eq <| by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d ^ 2) (2 * (d + 1))]
    exact_mod_cast (pow_le_pow_iff_left₀ hq_nnR (by positivity) (by omega)).mp hq_pow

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
([FischerPolakSchmidt2026], §3.1.1 (proof of Corollary 3.3, p. 11) and §3.1.2 (pp. 12-13)):
for `β > 0`, the rounded numerator `⌊(a / β) * N⌋` is uniquely determined by
integer-coefficient linear comparisons
`k * β ≤ N * a < (k + 1) * β`, which binary search over `[-N, N]` evaluates in `O(log N)`
comparison-addition queries. -/
theorem floor_ratio_eq_iff_comparison {a β : ℝ} (hβ : 0 < β) (N : ℕ) (k : ℤ) :
    ⌊(a / β) * (N : ℝ)⌋ = k ↔
      (k : ℝ) * β ≤ (N : ℝ) * a ∧ (N : ℝ) * a < ((k + 1 : ℤ) : ℝ) * β := by
  rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]
  have hrew : (a / β) * (N : ℝ) = ((N : ℝ) * a) / β := by ring
  rw [hrew, le_div_iff₀ hβ, div_lt_iff₀ hβ]

/-- Rational rounding `α' i = ⌊(α i / ‖α‖) * N⌋ / N` from [FischerPolakSchmidt2026],
proof of Corollary 3.3, p. 11 (statement p. 10). -/
private noncomputable def roundToRat {d : ℕ} (α : Fin d → ℝ) (N : ℕ) (i : Fin d) : ℚ :=
  if ‖α‖ = 0 then 0
  else ((⌊(α i / ‖α‖) * (N : ℝ)⌋ : ℤ) : ℚ) / (N : ℚ)

private theorem abs_sub_roundToRat_mul_norm_le {d : ℕ} (α : Fin d → ℝ) {N : ℕ} (hN : 0 < N)
    (i : Fin d) :
    |α i - (roundToRat α N i : ℝ) * ‖α‖| ≤ ‖α‖ / (N : ℝ) := by
  by_cases hβ : ‖α‖ = 0
  · obtain rfl : α = 0 := norm_eq_zero.mp hβ
    simp only [roundToRat, hβ, ↓reduceIte, Pi.zero_apply, Rat.cast_zero, mul_zero, sub_self,
      abs_zero, zero_div, le_refl]
  · have hβpos : 0 < ‖α‖ := lt_of_le_of_ne (norm_nonneg α) (Ne.symm hβ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set k : ℤ := ⌊(α i / ‖α‖) * (N : ℝ)⌋
    have hfl := Int.floor_le ((α i / ‖α‖) * (N : ℝ))
    have hlt := Int.lt_floor_add_one ((α i / ‖α‖) * (N : ℝ))
    have hrew : α i - (roundToRat α N i : ℝ) * ‖α‖ =
        ((α i / ‖α‖) * (N : ℝ) - k) * (‖α‖ / (N : ℝ)) := by
      simp only [roundToRat, hβ, ↓reduceIte, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, k]
      field_simp
    rw [hrew, abs_le]
    exact ⟨by simpa only [neg_one_mul] using
        mul_le_mul_of_nonneg_right (by linarith : (-1 : ℝ) ≤ _) (div_nonneg hβpos.le hNpos.le),
      by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by linarith : _ ≤ (1 : ℝ)) (div_nonneg hβpos.le hNpos.le)⟩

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
  have hq_le : q ≤ (2 : ℤ) ^ (d ^ 2 + d) * (Q : ℤ) ^ d :=
    hq_le_raw.trans_eq (by
      push_cast
      rw [mul_pow, ← mul_assoc, ← pow_add])
  have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hQposR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQpos
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ q)
  have herr (i : Fin d) : |(q : ℝ) * α i - (p i : ℝ) * ‖α‖| < ‖α‖ / (Q : ℝ) := by
    have hterm1 : |(q : ℝ) * (α i - (roundToRat α N i : ℝ) * ‖α‖)| ≤ ‖α‖ / (2 * (Q : ℝ)) := by
      rw [abs_mul, abs_of_nonneg hq_nn]
      have hN_eq : (N : ℝ) = ((2 : ℝ) ^ (d ^ 2 + d) * (Q : ℝ) ^ d) * (2 * (Q : ℝ)) := by
        dsimp only [N]
        push_cast
        rw [pow_succ, pow_succ]
        ring
      calc (q : ℝ) * |α i - (roundToRat α N i : ℝ) * ‖α‖|
          ≤ ((2 : ℝ) ^ (d ^ 2 + d) * (Q : ℝ) ^ d) * (‖α‖ / (N : ℝ)) :=
            mul_le_mul (by exact_mod_cast hq_le) (abs_sub_roundToRat_mul_norm_le α hNpos i)
              (abs_nonneg _) (by positivity)
        _ = ‖α‖ / (2 * (Q : ℝ)) := by
            rw [hN_eq]
            field_simp
    have hterm2 : |((q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)) * ‖α‖| <
        ‖α‖ / (2 * (Q : ℝ)) := by
      rw [abs_mul, abs_of_pos hβpos]
      have hr : |(q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)| < 1 / (2 * (Q : ℝ)) := by
        have hr' : (|(q : ℚ) * roundToRat α N i - (p i : ℚ)| : ℝ) <
            ((1 : ℚ) / (2 * Q : ℕ) : ℝ) := by exact_mod_cast hrat i
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div,
          Rat.cast_one, Rat.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using hr'
      exact (mul_lt_mul_of_pos_right hr hβpos).trans_eq (by ring)
    have hsplit : (q : ℝ) * α i - (p i : ℝ) * ‖α‖ =
        (q : ℝ) * (α i - (roundToRat α N i : ℝ) * ‖α‖) +
          ((q : ℝ) * (roundToRat α N i : ℝ) - (p i : ℝ)) * ‖α‖ := by ring
    exact (hsplit ▸ abs_add_le _ _).trans_lt
      ((add_lt_add_of_le_of_lt hterm1 hterm2).trans_eq (by ring))
  have hp_le (i : Fin d) : |p i| ≤ q := by
    have hdiv : ‖α‖ / (Q : ℝ) ≤ ‖α‖ := div_le_self hβpos.le (by exact_mod_cast hQ)
    have h1 := abs_sub_abs_le_abs_sub ((p i : ℝ) * ‖α‖) ((q : ℝ) * α i)
    rw [abs_sub_comm, abs_mul, abs_mul, abs_of_pos hβpos, abs_of_nonneg hq_nn] at h1
    have hαi := mul_le_mul_of_nonneg_left (Real.norm_eq_abs (α i) ▸ norm_le_pi_norm α i) hq_nn
    have h3 : |(p i : ℝ)| < (q : ℝ) + 1 :=
      lt_of_mul_lt_mul_right (by linarith [herr i]) hβpos.le
    exact Int.le_of_lt_add_one (by exact_mod_cast h3)
  exact ⟨hq1, hq_le, herr, hp_le⟩

/-! ### Section 4: Frank-Tardos Theorem (Theorem 1.4 and Remark 3.1) -/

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
    exact hα (funext fun i => absurd i.isLt (by omega))
  obtain ⟨-, -, herr, -⟩ := dirichletReal_spec hα hd
  set q := (dirichletReal α d).1
  set p := (dirichletReal α d).2
  set α' : Fin d → ℝ := fun i => (q : ℝ) * α i - (p i : ℝ) * ‖α‖
  have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hzero {x : ℝ} (m : ℤ) (hlt : |x| < ‖α‖) (hfac : x = (m : ℝ) * ‖α‖) : x = 0 := by
    rw [hfac, abs_mul, abs_of_pos hβpos] at hlt
    have h1 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right (by simpa only [one_mul] using hlt) hβpos.le
    have hm : |m| < 1 := by exact_mod_cast h1
    rw [hfac, show m = 0 by
      have := abs_lt.mp hm
      omega, Int.cast_zero, zero_mul]
  have hsub : (Finset.univ.filter fun i : Fin d => α' i ≠ 0) ⊂
      (Finset.univ.filter fun i : Fin d => α i ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨i₀, -, hi₀_nn⟩ :=
        Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j => ‖α j‖₊)
      have hi₀ : |α i₀| = ‖α‖ := (Real.norm_eq_abs (α i₀)).symm.trans (hi₀_nn ▸ Pi.norm_def α).symm
      refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => by
        rw [h0, abs_zero] at hi₀
        linarith⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hlt : |α' i₀| < ‖α‖ :=
        (herr i₀).trans_le (div_le_self hβpos.le (by exact_mod_cast hd))
      rcases (abs_eq (norm_nonneg α)).mp hi₀ with hpos | hneg
      · exact hzero (q - p i₀) hlt (by simp only [α', hpos, Int.cast_sub, sub_mul])
      · exact hzero (-q - p i₀) hlt (by
          simp only [α', hneg, Int.cast_sub, Int.cast_neg]
          ring)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h0
      exact hi (hzero (-p i) ((herr i).trans_le (div_le_self hβpos.le (by exact_mod_cast hd))) (by
        simp only [α', h0, mul_zero, zero_sub, Int.cast_neg, neg_mul]))
  simpa only [supportCard, α', q, p] using Finset.card_lt_card hsub

/-- Fuel-bounded recursive Frank–Tardos algorithm ([FischerPolakSchmidt2026], proof of
Theorem 1.4, pp. 11-12). -/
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
Theorem 1.4; [FrankTardos1987]). -/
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
    obtain rfl : α = 0 := funext fun i => by_contra fun hne =>
      (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩).not_ge hsupp
    simp only [frankTardosAux, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl]
  | succ fuel ih =>
    intro α hsupp x hx
    by_cases hα : α = 0
    · simp only [hα, frankTardosAux, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        le_refl]
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => hα (funext fun i => absurd i.isLt (by omega))
      obtain ⟨hq1, -, herr, -⟩ := dirichletReal_spec hα hd
      set q := (dirichletReal α d).1
      set p := (dirichletReal α d).2
      set α' : Fin d → ℝ := fun i => (q : ℝ) * α i - (p i : ℝ) * ‖α‖
      set v' := frankTardosAux fuel α'
      set M : ℤ := (∑ i : Fin d, |v' i|) + 1
      set s : ℤ := ∑ i : Fin d, p i * x i
      rw [show frankTardosAux (fuel + 1) α = fun i => M * p i + v' i by
        simp only [frankTardosAux, hα, ↓reduceIte, α', v', M, q, p]]
      have hsum_v : ∑ i : Fin d, (M * p i + v' i) * x i = M * s + ∑ i : Fin d, v' i * x i := by
        simp only [s, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      have hsum_α' : ∑ i : Fin d, α' i * (x i : ℝ) =
          (q : ℝ) * (∑ i : Fin d, α i * (x i : ℝ)) - ‖α‖ * (s : ℝ) := by
        simp only [α', s, sub_mul, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul,
          Finset.mul_sum, mul_assoc, mul_left_comm (p _ : ℝ) ‖α‖]
      have hβpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
      have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < q)
      have hα'_lt : |∑ i : Fin d, α' i * (x i : ℝ)| < ‖α‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans_lt <| (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (by exact_mod_cast hx i)).trans_lt <|
          (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd⟩, Finset.mem_univ _⟩ fun i _ => herr i).trans_eq <|
            by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
      have hv'_lt : |∑ i : Fin d, v' i * x i| < M :=
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hx i))).trans_lt (lt_add_one _)
      have hMpos : 0 < M := by linarith [sum_nonneg (s := univ) fun i _ => abs_nonneg (v' i)]
      rcases lt_trichotomy s 0 with hneg | hpx | hpos
      · have := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (by omega : s ≤ -1) : (s : ℝ) ≤ -1) hβpos.le
        have := mul_le_mul_of_nonneg_left (by omega : s ≤ -1) hMpos.le
        exact iff_of_false
          (not_le.mpr (lt_of_mul_lt_mul_left (a := (q : ℝ))
            (by linarith [(abs_lt.mp hα'_lt).2, hsum_α']) hqposR.le))
          (not_le.mpr (by linarith [(abs_lt.mp hv'_lt).2, hsum_v]))
      · rw [hsum_v, hpx, mul_zero, zero_add,
          ← ih α' (Nat.lt_succ_iff.mp ((supportCard_residual_lt hα).trans_le hsupp)) x hx,
          hsum_α', hpx, Int.cast_zero, mul_zero, sub_zero, mul_nonneg_iff_of_pos_left hqposR]
      · have := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (by omega : 1 ≤ s) : (1 : ℝ) ≤ s) hβpos.le
        have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ s) hMpos.le
        exact iff_of_true
          ((mul_pos_iff_of_pos_left hqposR).mp (by linarith [(abs_lt.mp hα'_lt).1, hsum_α'])).le
          (by linarith [(abs_lt.mp hv'_lt).1, hsum_v])

/-- Inductive entry-magnitude bound for `frankTardosAux`. -/
private theorem frankTardosAux_abs_le {d : ℕ} :
    ∀ (fuel : ℕ) (α : Fin d → ℝ) (i : Fin d),
      |frankTardosAux fuel α i| + 1 ≤
        (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ fuel := by
  have hbase : 1 ≤ ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1) := by
    have : (0 : ℤ) ≤ (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d := by positivity
    exact (one_mul (1 : ℤ)).symm.trans_le (mul_le_mul (by omega) (by omega) zero_le_one (by omega))
  intro fuel
  induction fuel with
  | zero =>
    intro _ _
    simp only [frankTardosAux, Pi.zero_apply, abs_zero, zero_add, pow_zero, le_refl]
  | succ fuel ih =>
    intro α i
    by_cases hα : α = 0
    · subst hα
      simpa only [frankTardosAux, ↓reduceIte, Pi.zero_apply, abs_zero, zero_add] using
        one_le_pow₀ hbase
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => absurd i.isLt (by omega)
      obtain ⟨-, hq_le, -, hp_le⟩ := dirichletReal_spec hα hd
      set q := (dirichletReal α d).1
      set p := (dirichletReal α d).2
      set α' : Fin d → ℝ := fun j => (q : ℝ) * α j - (p j : ℝ) * ‖α‖
      set v' := frankTardosAux fuel α'
      set M : ℤ := (∑ j : Fin d, |v' j|) + 1
      rw [show frankTardosAux (fuel + 1) α i = M * p i + v' i by
        simp only [frankTardosAux, hα, ↓reduceIte, α', v', M, q, p]]
      set B : ℤ := (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ fuel
      have hBpos : 1 ≤ B := one_le_pow₀ hbase
      have hM_le : M ≤ (d : ℤ) * B := by
        have hsum_le : ∑ j : Fin d, |v' j| ≤ (d : ℤ) * (B - 1) :=
          (Finset.sum_le_sum (g := fun _ => B - 1) fun j _ => by linarith [ih α' j]).trans_eq
            (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
        have : (1 : ℤ) ≤ d := by exact_mod_cast hd
        linarith
      have hM_nn : 0 ≤ M :=
        by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => abs_nonneg (v' j)]
      calc |M * p i + v' i| + 1
          ≤ |M * p i| + |v' i| + 1 := by linarith [abs_add_le (M * p i) (v' i)]
        _ = M * |p i| + (|v' i| + 1) := by rw [abs_mul, abs_of_nonneg hM_nn, add_assoc]
        _ ≤ ((d : ℤ) * B) * ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d) + B :=
            add_le_add (mul_le_mul hM_le ((hp_le i).trans hq_le) (abs_nonneg _) (by positivity))
              (ih α' i)
        _ ≤ (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) * B := by
            have : (0 : ℤ) ≤ ((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + (d : ℤ)) * B := by positivity
            linarith
        _ = (((2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1) * ((d : ℤ) + 1)) ^ (fuel + 1) :=
            (pow_succ' _ fuel).symm

/-- **Frank-Tardos Hyperplane-Sign Preservation** ([FischerPolakSchmidt2026], Theorem 1.4(ii);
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
  have hd1_le : (d : ℤ) + 1 ≤ (2 : ℤ) ^ d := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := d))
  have hdd_le : (d : ℤ) ^ d ≤ (2 : ℤ) ^ (d ^ 2) :=
    (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.lt_two_pow_self.le : (d : ℤ) ≤ (2 : ℤ) ^ d) d).trans_eq
      (by rw [← pow_mul, sq])
  have h1 : (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d + 1 ≤ (2 : ℤ) ^ (2 * d ^ 2 + d + 1) := by
    have hmul : (2 : ℤ) ^ (d ^ 2 + d) * (d : ℤ) ^ d ≤ (2 : ℤ) ^ (2 * d ^ 2 + d) :=
      (mul_le_mul_of_nonneg_left hdd_le (by positivity)).trans_eq
        (by rw [← pow_add, show d ^ 2 + d + d ^ 2 = 2 * d ^ 2 + d by ring])
    exact (add_le_add hmul (one_le_pow₀ (a := (2 : ℤ)) (n := 2 * d ^ 2 + d) (by norm_num))).trans_eq
      (by
        rw [pow_succ]
        ring)
  have hexp : (2 * d ^ 2 + d + 1) + d ≤ 5 * d ^ 2 := by
    have : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
    omega
  exact ((mul_le_mul h1 hd1_le (by positivity) (by positivity)).trans_eq (pow_add _ _ _).symm).trans
    (pow_le_pow_right₀ (by norm_num) hexp)

/-- **Frank-Tardos `2 ^ (5 * d ^ 3)` Entry Bound** ([FischerPolakSchmidt2026], Theorem 1.4(i);
[FrankTardos1987]): every coordinate of `frankTardos α` satisfies `|v i| ≤ 2 ^ (5 * d ^ 3)`. -/
theorem frankTardos_abs_le {d : ℕ} (α : Fin d → ℝ) (i : Fin d) :
    |frankTardos α i| ≤ (2 : ℤ) ^ (5 * d ^ 3) := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => by
    have := i.isLt
    omega
  have hle : |frankTardos α i| + 1 ≤ (2 : ℤ) ^ (5 * d ^ 3) :=
    (frankTardosAux_abs_le d α i).trans <|
      (pow_le_pow_left₀ (by positivity) (frankTardos_step_bound hd) d).trans_eq <| by
        rw [← pow_mul, show 5 * d ^ 2 * d = 5 * d ^ 3 by ring]
  omega

/-! ### Section 5: Remark 3.1 Extensions (Bounded Coefficients and Threshold Preservation) -/

/-- Binary bit `0` or `1` of `n` at position `j`. -/
@[expose] def binBit (n j : ℕ) : ℤ :=
  if (n / 2 ^ j) % 2 = 1 then 1 else 0

private theorem binBit_abs_le (n j : ℕ) : |binBit n j| ≤ 1 := by
  unfold binBit
  split_ifs <;> norm_num

/-- Every natural number `n < 2^k` equals its `k`-bit binary expansion. -/
theorem sum_binBit_mul_two_pow :
    ∀ (k n : ℕ), n < 2 ^ k →
      ∑ j : Fin k, binBit n j.val * (2 : ℤ) ^ j.val = (n : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
  | succ k ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    have hhalf : n / 2 < 2 ^ k := by
      rw [pow_succ'] at hn
      omega
    have htail : ∑ j : Fin k, binBit n j.succ.val * (2 : ℤ) ^ j.succ.val =
        2 * ∑ j : Fin k, binBit (n / 2) j.val * (2 : ℤ) ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [binBit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      ring
    have h0 : binBit n 0 = ((n % 2 : ℕ) : ℤ) := by
      simp only [binBit, pow_zero, Nat.div_one]
      split_ifs <;> omega
    rw [htail, ih (n / 2) hhalf, Fin.val_zero, pow_zero, mul_one, h0]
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
  let y : Fin (d * k * 2) → ℤ := fun idx =>
    (if idx = e ((i, j), true) then 1 else 0) - (if idx = e ((i, j), false) then 1 else 0)
  have hy (idx : Fin (d * k * 2)) : |y idx| ≤ 1 := by
    dsimp only [y]
    split_ifs <;> norm_num
  have hsum_w := (frankTardos_zero_iff αExt y hy).mp (by
    simp only [y, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      αExt, dupPowVec, e, Equiv.symm_apply_apply, sub_self])
  simp only [y, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hsum_w
  omega

/-- `frankTardos` scales the `j`-th power-of-two coordinate of `dupPowVec k α` by exactly `2^j`. -/
private theorem frankTardos_dupPowVec_pow_two {d k : ℕ} (hk : 0 < k) (α : Fin d → ℝ)
    (i : Fin d) (j : Fin k) :
    frankTardos (dupPowVec k α) (dupEquiv d k ((i, j), false)) =
      (2 : ℤ) ^ j.val * frankTardos (dupPowVec k α) (dupEquiv d k ((i, ⟨0, hk⟩), false)) := by
  set e := dupEquiv d k
  set αExt := dupPowVec k α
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
    have hy (idx : Fin (d * k * 2)) : |y idx| ≤ 1 := by
      dsimp only [y]
      split_ifs <;> grind
    have hsum_w := (frankTardos_zero_iff αExt y hy).mp (by
      simp only [y, Int.cast_sub, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        αExt, dupPowVec, e, Equiv.symm_apply_apply, j₀, j₁, pow_succ']
      ring)
    simp only [y, mul_sub, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_w
    have hcopy : frankTardos αExt (e ((i, j₀), true)) = frankTardos αExt (e ((i, j₀), false)) :=
      frankTardos_dupPowVec_true_eq_false α i j₀
    have hrec : frankTardos αExt (e ((i, j₁), false)) =
        2 * frankTardos αExt (e ((i, j₀), false)) := by omega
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
  have hy (idx : Fin (d * k * 2)) : |y idx| ≤ 1 := by
    dsimp only [y]
    rcases e.symm idx with ⟨⟨i, j⟩, _ | _⟩
    · have hb := binBit_abs_le (x i).natAbs j.val
      dsimp only [s]
      split_ifs <;> simp only [one_mul, neg_one_mul, abs_neg, hb]
    · simp only [abs_zero, zero_le_one]
  have hx_decomp (i : Fin d) :
      ∑ j : Fin k, (s i * binBit (x i).natAbs j.val) * (2 : ℤ) ^ j.val = x i := by
    have hlt : (x i).natAbs < 2 ^ k := lt_of_le_of_lt
      (Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hx i))
      (Nat.lt_pow_succ_log_self (by norm_num) C)
    rw [show ∑ j : Fin k, (s i * binBit (x i).natAbs j.val) * (2 : ℤ) ^ j.val =
        s i * ∑ j : Fin k, binBit (x i).natAbs j.val * (2 : ℤ) ^ j.val by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring,
      sum_binBit_mul_two_pow k _ hlt]
    dsimp only [s]
    split_ifs <;> omega
  have hα_eq : ∑ idx, αExt idx * (y idx : ℝ) = ∑ i : Fin d, α i * (x i : ℝ) := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, αExt, dupPowVec, y, e,
      Equiv.symm_apply_apply, Int.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (by exact_mod_cast hx_decomp i : ((∑ j : Fin k, _ : ℤ) : ℝ) = x i)]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hw_eq : ∑ idx, w idx * y idx = ∑ i : Fin d, frankTardosBounded C α i * x i := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, y, Equiv.symm_apply_apply, mul_zero,
      zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← hx_decomp i]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      change w (e ((i, j), false)) * _ = w (e ((i, ⟨0, Nat.succ_pos _⟩), false)) * _
      rw [show w (e ((i, j), false)) = (2 : ℤ) ^ j.val * w (e ((i, ⟨0, Nat.succ_pos _⟩), false))
        from frankTardos_dupPowVec_pow_two (Nat.succ_pos (Nat.log 2 C)) α i j]
      ring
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
  have hlast (s : ℤ) (hs : |s| ≤ 1) :
      0 ≤ Δ * (s : ℝ) ↔ 0 ≤ vExt (Fin.last d) * s := by
    have he (j : Fin (d + 1)) : |(if j = Fin.last d then s else 0)| ≤ ((max C CΔ : ℕ) : ℤ) := by
      split_ifs
      · omega
      · simp only [abs_zero]
        omega
    simpa only [mul_ite, mul_zero, Int.cast_ite, Int.cast_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.snoc_last] using
        hsign (fun j => if j = Fin.last d then s else 0) he
  refine ⟨by
      have h := (hlast 1 (by decide)).mp
      rw [Int.cast_one, mul_one, mul_one] at h
      exact h hΔ,
    by
      have h := hlast (-1) (by decide)
      simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Left.nonneg_neg_iff] at h
      rw [← not_le, ← not_le]
      exact not_congr h,
    fun i => hbound i.castSucc, (le_abs_self _).trans (hbound (Fin.last d)),
    fun x hx c hc0 hcC => ?_⟩
  have hsnoc (y : Fin d → ℤ) (hy : ∀ i, |y i| ≤ (C : ℤ)) :
      (0 ≤ (∑ i : Fin d, α i * (y i : ℝ)) + Δ * (c : ℝ)) ↔
        (0 ≤ (∑ i : Fin d, vExt i.castSucc * y i) + vExt (Fin.last d) * c) := by
    let z : Fin (d + 1) → ℤ := Fin.snoc y c
    have hbd (j : Fin (d + 1)) : |z j| ≤ ((max C CΔ : ℕ) : ℤ) := by
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [z, Fin.snoc_last, abs_of_nonneg hc0]
        exact hcC.trans (by exact_mod_cast le_max_right C CΔ)
      · simp only [z, Fin.snoc_castSucc]
        exact (hy i).trans (by exact_mod_cast le_max_left C CΔ)
    simpa only [z, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] using hsign z hbd
  have h1 := hsnoc (fun i => -x i) (fun i => by simpa only [abs_neg] using hx i)
  have h2 := hsnoc x hx
  simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib] at h1
  rw [abs_le, abs_le, mul_comm c (vExt (Fin.last d)), mul_comm (c : ℝ) Δ]
  exact ⟨fun ⟨hl, hr⟩ => ⟨by linarith [h2.mp (by linarith)], by linarith [h1.mp (by linarith)]⟩,
    fun ⟨hl, hr⟩ => ⟨by linarith [h2.mpr (by linarith)], by linarith [h1.mpr (by linarith)]⟩⟩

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
  have hx (t : Fin n) : |x t| ≤ 1 := by
    dsimp only [x]
    split_ifs <;> grind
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
  have hx (t : Fin n) : |x t| ≤ (3 : ℤ) := by
    dsimp only [x]
    split_ifs <;> norm_num
  have hsum_α : ∑ t : Fin n, α t * (x t : ℝ) = α i + α j + α k := by
    simp only [x, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add, mul_ite,
      mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_v : ∑ t : Fin n, frankTardosBounded 3 α t * x t =
      frankTardosBounded 3 α i + frankTardosBounded 3 α j + frankTardosBounded 3 α k := by
    simp only [x, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hle := (frankTardosBounded_spec 3 α).1 (fun t => -x t) (fun t => by
    simpa only [abs_neg, Nat.cast_ofNat] using hx t)
  simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Left.nonneg_neg_iff] at hle
  rw [← hsum_α, ← hsum_v, le_antisymm_iff, le_antisymm_iff, hle,
    (frankTardosBounded_spec 3 α).1 x hx]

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
