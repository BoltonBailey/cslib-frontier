/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Stern–Brocot Tree Bijection and Binary-Tree In-Order Isomorphism

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of the
positive rationals `PosRat`, the `SL_2(ℕ)` path matrices `sternBrocotMat`, M. A. Stern's (1858)
and A. Brocot's (1861) computable bijection `sternBrocotEquiv : List Bool ≃ PosRat`, and its exact
binary-tree in-order isomorphism against `sternBrocotInOrderLt`.

## Main definitions

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.PosRat`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.instDecidableEqPosRat`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotStepMat`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotMat`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotEquiv`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotInOrderLt`

## Main results

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotMat_unimodular_and_coprime`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.sternBrocotEquiv_reduced_and_inorder_iff`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

/-! ### 2a. Stern–Brocot tree (1858/1861) & `SL_2(ℕ)` path matrices -/

/-- Type of strictly positive rational numbers `{q : ℚ // 0 < q}`. -/
@[expose] def PosRat : Type :=
  {q : ℚ // 0 < q}

/-- Computable `DecidableEq` on `PosRat`. -/
instance instDecidableEqPosRat : DecidableEq PosRat :=
  fun p q => decidable_of_iff (p.val = q.val) Subtype.ext_iff.symm

/-- Elementary `SL_2(ℕ)` Stern–Brocot step matrix: `false ↦ L = !![1, 1; 0, 1]`,
`true ↦ R = !![1, 0; 1, 1]`. -/
@[expose] def sternBrocotStepMat (step : Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  if step then !![1, 0; 1, 1] else !![1, 1; 0, 1]

/-- Computable `SL_2(ℕ)` path matrix `∏ step ∈ path, sternBrocotStepMat step`. -/
@[expose] def sternBrocotMat (path : List Bool) : Matrix (Fin 2) (Fin 2) ℕ :=
  (path.map sternBrocotStepMat).prod

private lemma sternBrocotMat_nil : sternBrocotMat [] = 1 := by
  simp only [sternBrocotMat, List.map_nil, List.prod_nil]

private lemma sternBrocotMat_cons (b : Bool) (u : List Bool) :
    sternBrocotMat (b :: u) = sternBrocotStepMat b * sternBrocotMat u := by
  simp only [sternBrocotMat, List.map_cons, List.prod_cons]

private lemma sternBrocotMat_mul_false (M : Matrix (Fin 2) (Fin 2) ℕ) :
    let N := sternBrocotStepMat false * M
    N 0 0 = M 0 0 + M 1 0 ∧ N 0 1 = M 0 1 + M 1 1 ∧ N 1 0 = M 1 0 ∧ N 1 1 = M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sternBrocotStepMat, Bool.false_eq_true, ↓reduceIte, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, zero_add]

private lemma sternBrocotMat_mul_true (M : Matrix (Fin 2) (Fin 2) ℕ) :
    let N := sternBrocotStepMat true * M
    N 0 0 = M 0 0 ∧ N 0 1 = M 0 1 ∧ N 1 0 = M 0 0 + M 1 0 ∧ N 1 1 = M 0 1 + M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sternBrocotStepMat, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]

@[local grind =]
private lemma sternBrocotMat_row0_nil :
    sternBrocotMat [] 0 0 + sternBrocotMat [] 0 1 = 1 := by
  simp only [sternBrocotMat_nil, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]

@[local grind =]
private lemma sternBrocotMat_row1_nil :
    sternBrocotMat [] 1 0 + sternBrocotMat [] 1 1 = 1 := by
  simp only [sternBrocotMat_nil, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]

@[local grind =]
private lemma sternBrocotMat_row0_false (u : List Bool) :
    sternBrocotMat (false :: u) 0 0 + sternBrocotMat (false :: u) 0 1 =
      (sternBrocotMat u 0 0 + sternBrocotMat u 0 1) +
        (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) := by
  rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨h00, h01, _, _⟩
  rw [sternBrocotMat_cons, h00, h01]
  omega

@[local grind =]
private lemma sternBrocotMat_row1_false (u : List Bool) :
    sternBrocotMat (false :: u) 1 0 + sternBrocotMat (false :: u) 1 1 =
      sternBrocotMat u 1 0 + sternBrocotMat u 1 1 := by
  rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨_, _, h10, h11⟩
  rw [sternBrocotMat_cons, h10, h11]

@[local grind =]
private lemma sternBrocotMat_row0_true (u : List Bool) :
    sternBrocotMat (true :: u) 0 0 + sternBrocotMat (true :: u) 0 1 =
      sternBrocotMat u 0 0 + sternBrocotMat u 0 1 := by
  rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨h00, h01, _, _⟩
  rw [sternBrocotMat_cons, h00, h01]

@[local grind =]
private lemma sternBrocotMat_row1_true (u : List Bool) :
    sternBrocotMat (true :: u) 1 0 + sternBrocotMat (true :: u) 1 1 =
      (sternBrocotMat u 0 0 + sternBrocotMat u 0 1) +
        (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) := by
  rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨_, _, h10, h11⟩
  rw [sternBrocotMat_cons, h10, h11]
  omega

private lemma sternBrocotMat_det_and_pos (u : List Bool) :
    let M := sternBrocotMat u
    (M.map (Nat.cast : ℕ → ℤ)).det = 1 ∧ 1 ≤ M 0 0 + M 0 1 ∧ 1 ≤ M 1 0 + M 1 1 := by
  induction u with
  | nil =>
    refine ⟨?_, by grind, by grind⟩
    simp only [sternBrocotMat_nil, Matrix.det_fin_two, Matrix.map_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_one, Nat.cast_zero,
      mul_one, mul_zero, sub_zero]
  | cons b u ih =>
    rcases ih with ⟨hdet, hd, hn⟩
    simp only [Matrix.det_fin_two, Matrix.map_apply] at hdet ⊢
    cases b with
    | false =>
      rcases sternBrocotMat_mul_false (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
      refine ⟨?_, by grind, by grind⟩
      rw [sternBrocotMat_cons, h00, h01, h10, h11]
      push_cast
      linarith
    | true =>
      rcases sternBrocotMat_mul_true (sternBrocotMat u) with ⟨h00, h01, h10, h11⟩
      refine ⟨?_, by grind, by grind⟩
      rw [sternBrocotMat_cons, h00, h01, h10, h11]
      push_cast
      linarith

/-- Monoid homomorphism law, unimodularity `det = 1`, row-sum positivity, and reduced-fraction
coprimality of `sternBrocotMat path` for every `path : List Bool`. -/
theorem sternBrocotMat_unimodular_and_coprime (u v : List Bool) :
    let M := sternBrocotMat u
    sternBrocotMat [] = 1 ∧
      sternBrocotMat (u ++ v) = sternBrocotMat u * sternBrocotMat v ∧
      (M.map (Nat.cast : ℕ → ℤ)).det = 1 ∧
      1 ≤ M 0 0 + M 0 1 ∧
      1 ≤ M 1 0 + M 1 1 ∧
      Nat.Coprime (M 1 0 + M 1 1) (M 0 0 + M 0 1) := by
  dsimp only
  rcases sternBrocotMat_det_and_pos u with ⟨hdet, hd, hn⟩
  refine ⟨sternBrocotMat_nil, by simp only [sternBrocotMat, List.map_append, List.prod_append],
    hdet, hd, hn, ?_⟩
  set M := sternBrocotMat u
  simp only [Matrix.det_fin_two, Matrix.map_apply] at hdet
  have hcop : IsCoprime ((M 1 0 + M 1 1 : ℕ) : ℤ) ((M 0 0 + M 0 1 : ℕ) : ℤ) := by
    refine ⟨-(M 0 1 : ℤ), (M 1 1 : ℤ), ?_⟩
    push_cast
    linarith
  simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcop

private lemma sternBrocotMat_row0_pos (u : List Bool) :
    1 ≤ sternBrocotMat u 0 0 + sternBrocotMat u 0 1 :=
  (sternBrocotMat_det_and_pos u).2.1

private lemma sternBrocotMat_row1_pos (u : List Bool) :
    1 ≤ sternBrocotMat u 1 0 + sternBrocotMat u 1 1 :=
  (sternBrocotMat_det_and_pos u).2.2

local grind_pattern sternBrocotMat_row0_pos => sternBrocotMat u
local grind_pattern sternBrocotMat_row1_pos => sternBrocotMat u

private def sbEncode (u : List Bool) : PosRat :=
  let M := sternBrocotMat u
  let q : ℚ :=
    { num := ((M 1 0 + M 1 1 : ℕ) : ℤ)
      den := M 0 0 + M 0 1
      den_nz := Nat.ne_of_gt (sternBrocotMat_row0_pos u)
      reduced := by
        simpa only [Int.natAbs_natCast] using
          (sternBrocotMat_unimodular_and_coprime u []).2.2.2.2.2 }
  ⟨q, by
    rw [← Rat.num_div_den q]
    have h1 := sternBrocotMat_row1_pos u
    have h0 := sternBrocotMat_row0_pos u
    change (0 : ℚ) < (((M 1 0 + M 1 1 : ℕ) : ℤ) : ℚ) / ((M 0 0 + M 0 1 : ℕ) : ℚ)
    rw [Int.cast_natCast]
    positivity⟩

private def sbDecode (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) : List Bool :=
  if hEq : c = d then []
  else if hLt : c < d then false :: sbDecode c (d - c) hc (by omega)
  else true :: sbDecode (c - d) d (by omega) hd
termination_by c + d
decreasing_by all_goals omega

private lemma sbDecode_left_inv (u : List Bool) :
    sbDecode (sbEncode u).val.num.natAbs (sbEncode u).val.den
      (by simpa only [sbEncode, Int.natAbs_natCast] using sternBrocotMat_row1_pos u)
      (sbEncode u).val.den_pos = u := by
  induction u with
  | nil =>
    rw [sbDecode]
    simp only [sbEncode, Int.natAbs_natCast, sternBrocotMat_row0_nil, sternBrocotMat_row1_nil,
      ↓reduceDIte]
  | cons b u ih =>
    have h0 := sternBrocotMat_row0_pos u
    have h1 := sternBrocotMat_row1_pos u
    rw [sbDecode]
    simp only [sbEncode, Int.natAbs_natCast] at ih ⊢
    cases b with
    | false =>
      simp only [sternBrocotMat_row0_false, sternBrocotMat_row1_false,
        show ¬ sternBrocotMat u 1 0 + sternBrocotMat u 1 1 =
            sternBrocotMat u 0 0 + sternBrocotMat u 0 1 +
              (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) by omega,
        show sternBrocotMat u 1 0 + sternBrocotMat u 1 1 <
            sternBrocotMat u 0 0 + sternBrocotMat u 0 1 +
              (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) by omega,
        ↓reduceDIte, Nat.add_sub_cancel]
      exact congrArg (List.cons false) ih
    | true =>
      simp only [sternBrocotMat_row0_true, sternBrocotMat_row1_true,
        show ¬ sternBrocotMat u 0 0 + sternBrocotMat u 0 1 +
              (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) =
            sternBrocotMat u 0 0 + sternBrocotMat u 0 1 by omega,
        show ¬ sternBrocotMat u 0 0 + sternBrocotMat u 0 1 +
              (sternBrocotMat u 1 0 + sternBrocotMat u 1 1) <
            sternBrocotMat u 0 0 + sternBrocotMat u 0 1 by omega,
        ↓reduceDIte, Nat.add_sub_cancel_left]
      exact congrArg (List.cons true) ih

private lemma sbDecode_right_inv (c d : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hcop : Nat.Coprime c d) :
    let u := sbDecode c d hc hd
    let M := sternBrocotMat u
    M 1 0 + M 1 1 = c ∧ M 0 0 + M 0 1 = d := by
  rw [sbDecode]
  split_ifs with hEq hLt
  · subst hEq
    have hc1 : c = 1 := by rwa [Nat.coprime_self] at hcop
    simp only [hc1, sternBrocotMat_row1_nil, sternBrocotMat_row0_nil, and_self]
  · have ih := sbDecode_right_inv c (d - c) hc (by omega)
      ((Nat.coprime_sub_self_right (le_of_lt hLt)).mpr hcop)
    dsimp only at ih ⊢
    rw [sternBrocotMat_row1_false, sternBrocotMat_row0_false, ih.1, ih.2]
    omega
  · have ih := sbDecode_right_inv (c - d) d (by omega) hd
      ((Nat.coprime_sub_self_left (by omega)).mpr hcop)
    dsimp only at ih ⊢
    rw [sternBrocotMat_row1_true, sternBrocotMat_row0_true, ih.1, ih.2]
    omega
termination_by c + d
decreasing_by all_goals omega

/-- **M. A. Stern (1858) & A. Brocot's (1861) Computable Tree Bijection `List Bool ≃ PosRat`**
sending `path` to `(M 1 0 + M 1 1) / (M 0 0 + M 0 1)` where `M = sternBrocotMat path`. -/
def sternBrocotEquiv : List Bool ≃ PosRat where
  toFun := sbEncode
  invFun q :=
    sbDecode q.val.num.natAbs q.val.den
      (by
        have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
        omega)
      q.val.den_pos
  left_inv u := sbDecode_left_inv u
  right_inv q := by
    apply Subtype.ext
    have hpos : 0 < q.val.num := Rat.num_pos.mpr q.property
    have hinv := sbDecode_right_inv q.val.num.natAbs q.val.den (by omega) q.val.den_pos
      q.val.reduced
    dsimp only at hinv
    apply Rat.ext
    · change ((sternBrocotMat _ 1 0 + sternBrocotMat _ 1 1 : ℕ) : ℤ) = q.val.num
      rw [hinv.1, Int.natAbs_of_nonneg (le_of_lt hpos)]
    · exact hinv.2

/-- Computable binary-tree in-order strict comparison on `List Bool` (`false < [] < true`). -/
@[expose] def sternBrocotInOrderLt : List Bool → List Bool → Bool
  | [], [] => false
  | [], b :: _ => b
  | b :: _, [] => !b
  | a :: u, b :: v => if a == b then sternBrocotInOrderLt u v else (!a) && b

private lemma sbEncode_val_eq_div (u : List Bool) :
    let M := sternBrocotMat u
    (sternBrocotEquiv u).val = ((M 1 0 + M 1 1 : ℕ) : ℚ) / ((M 0 0 + M 0 1 : ℕ) : ℚ) := by
  rw [← Rat.num_div_den (sternBrocotEquiv u).val]
  change (((sternBrocotMat u 1 0 + sternBrocotMat u 1 1 : ℕ) : ℤ) : ℚ) /
    ((sternBrocotMat u 0 0 + sternBrocotMat u 0 1 : ℕ) : ℚ) = _
  rw [Int.cast_natCast]

private lemma sbEncode_false_lt_one (u : List Bool) : (sternBrocotEquiv (false :: u)).val < 1 := by
  rw [Rat.lt_iff]
  change ((sternBrocotMat (false :: u) 1 0 + sternBrocotMat (false :: u) 1 1 : ℕ) : ℤ) * 1 <
    1 * ((sternBrocotMat (false :: u) 0 0 + sternBrocotMat (false :: u) 0 1 : ℕ) : ℤ)
  grind

private lemma one_lt_sbEncode_true (u : List Bool) : 1 < (sternBrocotEquiv (true :: u)).val := by
  rw [Rat.lt_iff]
  change (1 : ℤ) * ((sternBrocotMat (true :: u) 0 0 + sternBrocotMat (true :: u) 0 1 : ℕ) : ℤ) <
    ((sternBrocotMat (true :: u) 1 0 + sternBrocotMat (true :: u) 1 1 : ℕ) : ℤ) * 1
  grind

private lemma sbEncode_cons_lt_iff (a : Bool) (u v : List Bool) :
    (sternBrocotEquiv (a :: u)).val < (sternBrocotEquiv (a :: v)).val ↔
      (sternBrocotEquiv u).val < (sternBrocotEquiv v).val := by
  rw [Rat.lt_iff, Rat.lt_iff]
  change (((sternBrocotMat (a :: u) 1 0 + sternBrocotMat (a :: u) 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat (a :: v) 0 0 + sternBrocotMat (a :: v) 0 1 : ℕ) : ℤ) <
      ((sternBrocotMat (a :: v) 1 0 + sternBrocotMat (a :: v) 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat (a :: u) 0 0 + sternBrocotMat (a :: u) 0 1 : ℕ) : ℤ)) ↔
    (((sternBrocotMat u 1 0 + sternBrocotMat u 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat v 0 0 + sternBrocotMat v 0 1 : ℕ) : ℤ) <
      ((sternBrocotMat v 1 0 + sternBrocotMat v 1 1 : ℕ) : ℤ) *
      ((sternBrocotMat u 0 0 + sternBrocotMat u 0 1 : ℕ) : ℤ))
  cases a <;>
    simp only [sternBrocotMat_row0_false, sternBrocotMat_row1_false,
      sternBrocotMat_row0_true, sternBrocotMat_row1_true] <;>
    push_cast <;>
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private lemma sternBrocotEquiv_nil_val : (sternBrocotEquiv []).val = 1 := by
  rw [sbEncode_val_eq_div, sternBrocotMat_row1_nil, sternBrocotMat_row0_nil, Nat.cast_one, div_one]

private lemma sternBrocotInOrderLt_iff (u v : List Bool) :
    sternBrocotInOrderLt u v = true ↔ (sternBrocotEquiv u).val < (sternBrocotEquiv v).val := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp only [sternBrocotInOrderLt, Bool.false_eq_true, lt_self_iff_false]
    | cons b v =>
      rw [sternBrocotInOrderLt, sternBrocotEquiv_nil_val]
      cases b
      · simpa only [Bool.false_eq_true, false_iff] using not_lt_of_gt (sbEncode_false_lt_one v)
      · simpa only [true_iff] using one_lt_sbEncode_true v
  | cons a u ih =>
    cases v with
    | nil =>
      rw [sternBrocotInOrderLt, sternBrocotEquiv_nil_val]
      cases a
      · simpa only [Bool.not_false, true_iff] using sbEncode_false_lt_one u
      · simpa only [Bool.not_true, Bool.false_eq_true, false_iff] using
          not_lt_of_gt (one_lt_sbEncode_true u)
    | cons b v =>
      rw [sternBrocotInOrderLt]
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, ih v, sbEncode_cons_lt_iff]
      · cases a <;> cases b
        · exact absurd rfl hab
        · simpa only [Bool.false_beq, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, Bool.and_self, true_iff] using
            lt_trans (sbEncode_false_lt_one u) (one_lt_sbEncode_true v)
        · simpa only [Bool.true_beq, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
            Bool.and_self, false_iff] using
            not_lt_of_gt (lt_trans (sbEncode_false_lt_one v) (one_lt_sbEncode_true u))
        · exact absurd rfl hab

/-- **Stern–Brocot Reduced-Fraction Law & Strict Binary-Tree In-Order Isomorphism (`iff`):**
`sternBrocotEquiv path` has exact reduced numerator `M 1 0 + M 1 1` and denominator
`M 0 0 + M 0 1`, maps `[] ↦ 1`, and is a strict order-isomorphism from
`(List Bool, sternBrocotInOrderLt)` onto `(PosRat, <)`. -/
theorem sternBrocotEquiv_reduced_and_inorder_iff (u : List Bool) :
    let M := sternBrocotMat u
    (sternBrocotEquiv u).val.num = ((M 1 0 + M 1 1 : ℕ) : ℤ) ∧
      (sternBrocotEquiv u).val.den = M 0 0 + M 0 1 ∧
      (sternBrocotEquiv []).val = 1 ∧
      ∀ v : List Bool,
        sternBrocotInOrderLt u v = true ↔ (sternBrocotEquiv u).val < (sternBrocotEquiv v).val :=
  ⟨rfl, rfl, sternBrocotEquiv_nil_val, fun v => sternBrocotInOrderLt_iff u v⟩

end Cslib.NumberTheory.FareySternBrocotAndCalkinWilf
