/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Circuit.Rational.Runtime.Determinant
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Crypto.Computational.Lattice.MR07Shorten
public import CslibFrontier.Crypto.Computational.SIS.MR07Core
public import CslibFrontier.Foundations.Data.List.DotProduct
public import CslibFrontier.Foundations.Data.Matrix.RowTable

import Mathlib.Data.List.GetD

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Strict-PPT Basis Shortening Helpers for the Micciancio–Regev Reduction

Executable polynomial-time implementations on row-major `IntTable`s of the deterministic basis
shortening primitives in `CslibFrontier.Crypto.Computational.Lattice.MR07Shorten` (supporting
the finite-parameter reduction step toward `[MicciancioRegev2007]` Lemma 5.10, p. 24):

* Row-major `IntTable` column helpers (`intTableCol`, `intTableColSqNorm`, `intTableMaxColSqNorm`,
  `intTableMaxSqNormIdx`) matching `MR07Shorten.maxSqNormIndex`.
* Strict-PPT rational orthogonal target `ratOrthoTargetIntTable` matching
  `MR07Shorten.ratOrthoTarget`, reusing `RationalElimination.{rowDenomProd_computableInPolyTime,
  clearRow_computableInPolyTime}`.
* Strict-PPT guarded column update `guardedUpdateIntTable` (using Bird's staged determinant
  `detRows_polytime`) preserving unconditional well-formedness and column-norm bounds and
  matching `MR07Shorten.shortenGuardedStep` column-by-column.
* Cubic `IntTable.enc` encoding-length bound `length_intTableEnc_le_of_colSqNorm_le` for
  `IsPPTOn.iterateWith_spec`.
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Cslib Cslib.LinearAlgebra Cslib.Crypto Cslib.Crypto.MR07Shorten Mathlib.Tactic.Matrix
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped Cslib.LinearAlgebra.IntTable Cslib.LinearAlgebra.RatTable
open scoped BigOperators _root_.Matrix RealInnerProductSpace

attribute [local irreducible] encRat encIntBin encNat encUnary IntTable.enc RatTable.enc

private theorem foldl_max_le_nat (l : List ℕ) (f : ℕ → ℕ) (a B : ℕ) (ha : a ≤ B)
    (hf : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc j => max acc (f j)) a ≤ B :=
  List.foldlRecOn (motive := fun acc => acc ≤ B) l (fun acc j => max acc (f j)) ha
    fun _ hacc x hx => max_le hacc (hf x hx)

/-! ### 1. Row-major `IntTable` column helpers and `RowTable.ofMatrix` bridge -/

/-- A well-formed `n × n` `IntTable` equals `RowTable.ofMatrix` of its entry matrix. -/
theorem intTable_eq_ofMatrix_of_wellFormed {n : ℕ} (T : IntTable)
    (hr : T.numRows = n) (hc : T.numCols = n) (hwf : T.WellFormed) :
    T = RowTable.ofMatrix (Matrix.of fun i j : Fin n => T.entry i.val j.val) :=
  RowTable.eq_of_wellFormed_of_entry_eq hwf (RowTable.wellFormed_ofMatrix _) hr hc
    fun i hi j hj => by
      rw [RowTable.entry_ofMatrix_of_lt _ (hr ▸ hi) (hc ▸ hj), Matrix.of_apply]

/-- Column `j` of a row-major `IntTable`, matching `MR07.intCol T.toMatrix`. -/
def intTableCol (T : IntTable) (j : ℕ) : List ℤ :=
  (List.range T.numRows).map fun i => T.entry i j

/-- Exact squared Euclidean norm of column `j` of `T` (as `ℕ`). -/
def intTableColSqNorm (T : IntTable) (j : ℕ) : ℕ :=
  let c := intTableCol T j
  (ListMatrix.dotProduct T.numRows c c).natAbs

/-- Maximum squared column norm across all columns `j < T.numCols` (as `ℕ`). -/
def intTableMaxColSqNorm (T : IntTable) : ℕ :=
  (List.range T.numCols).foldl (fun acc j => max acc (intTableColSqNorm T j)) 0

/-- Column index `iStar < T.numCols` maximizing squared Euclidean column norm. -/
def intTableMaxSqNormIdx (T : IntTable) : ℕ :=
  (List.range T.numCols).foldl
    (fun best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best) 0

/-- `intTableColSqNorm T j` equals the sum of squared `natAbs` entries in column `j`. -/
theorem intTableColSqNorm_eq_sum_sq (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j = ((List.range T.numRows).map fun i => (T.entry i j).natAbs ^ 2).sum := by
  dsimp only [intTableColSqNorm]
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  have hget : ∀ i < T.numRows, (intTableCol T j).getD i 0 = T.entry i j := fun i hi => by
    have hlen : i < (intTableCol T j).length := by simp [intTableCol, hi]
    rw [List.getD_eq_getElem _ _ hlen]
    simp [intTableCol]
  have hmap_eq :
      ((List.range T.numRows).map fun i =>
        (intTableCol T j).getD i 0 * (intTableCol T j).getD i 0) =
      ((List.range T.numRows).map fun i => (((T.entry i j).natAbs ^ 2 : ℕ) : ℤ)) := by
    refine List.map_congr_left fun i hi => ?_
    rw [hget i (List.mem_range.mp hi), Nat.cast_pow, sq, Int.natAbs_mul_self']
  rw [hmap_eq]
  have hsum_cast :
      (((List.range T.numRows).map fun i => (((T.entry i j).natAbs ^ 2 : ℕ) : ℤ)).sum) =
      ((((List.range T.numRows).map fun i => (T.entry i j).natAbs ^ 2).sum : ℕ) : ℤ) := by
    rw [List.sum_map_range, List.sum_map_range, Nat.cast_sum]
  rw [hsum_cast, Int.natAbs_natCast]

/-- Every column squared norm `j < T.numCols` is at most `intTableMaxColSqNorm T`. -/
theorem intTableColSqNorm_le_max (T : IntTable) {j : ℕ} (hj : j < T.numCols) :
    intTableColSqNorm T j ≤ intTableMaxColSqNorm T := by
  have hfold : ∀ (l : List ℕ) (a : ℕ),
      a ≤ l.foldl (fun acc k => max acc (intTableColSqNorm T k)) a ∧
      ∀ x ∈ l,
        intTableColSqNorm T x ≤ l.foldl (fun acc k => max acc (intTableColSqNorm T k)) a := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨le_rfl, fun _ h => (List.not_mem_nil h).elim⟩
    | cons y ys ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a (intTableColSqNorm T y))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx
  exact (hfold (List.range T.numCols) 0).2 j (List.mem_range.mpr hj)

/-- `intTableMaxColSqNorm T` is at most `B` whenever every column squared norm is at most `B`. -/
theorem intTableMaxColSqNorm_le (T : IntTable) {B : ℕ}
    (h : ∀ j < T.numCols, intTableColSqNorm T j ≤ B) :
    intTableMaxColSqNorm T ≤ B :=
  foldl_max_le_nat (List.range T.numCols) (intTableColSqNorm T) 0 B (Nat.zero_le B)
    fun j hj => h j (List.mem_range.mp hj)

/-- For any nonempty-column table `T`, `intTableMaxSqNormIdx T < T.numCols`. -/
theorem intTableMaxSqNormIdx_lt (T : IntTable) (hpos : 0 < T.numCols) :
    intTableMaxSqNormIdx T < T.numCols := by
  refine List.foldlRecOn (motive := fun best => best < T.numCols) _ _ hpos
    fun best hbest j hj => ?_
  split_ifs
  · exact List.mem_range.mp hj
  · exact hbest

/-- Polynomial-time certificate for extracting column `j` of a row-major `IntTable`. -/
private theorem computableInPolyTime_intTableCol :
    ComputableInPolyTime (fun p : IntTable × ℕ => intTableCol p.fst p.snd)
      (encProd IntTable.enc encUnary) (encList encIntBin) := by
  let encP := encProd IntTable.enc encUnary
  exact mapWithInput (f := fun (p : IntTable × ℕ) i => p.1.entry i p.2)
    (unary_range' (IntTable.enc_numRows_polyTime (fst IntTable.enc encUnary)))
    (listGetDWithInput (listGetDWithInput
      (IntTable.enc_rows_polyTime ((fst IntTable.enc encUnary).comp (fst encP encUnary)))
      (snd encP encUnary) []) ((snd IntTable.enc encUnary).comp (fst encP encUnary)) 0)

/-- Polynomial-time certificate for `intTableColSqNorm`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableColSqNorm :
    ComputableInPolyTime (fun p : IntTable × ℕ => intTableColSqNorm p.1 p.2)
      (encProd IntTable.enc encUnary) encNat :=
  intBin_natAbs.comp <| listDotProduct.comp <|
    (IntTable.enc_numRows_polyTime (fst _ _)).prod
      (computableInPolyTime_intTableCol.prod computableInPolyTime_intTableCol)

private theorem intTableColSqNorm_le_numRows_mul_two_pow (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j ≤ T.numRows * 2 ^ (2 * (IntTable.enc T).length) := by
  set L := (IntTable.enc T).length
  rw [intTableColSqNorm_eq_sum_sq]
  refine (List.sum_le_length_nsmul _ (2 ^ (2 * L)) fun x hx => ?_).trans (by simp)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have habs := IntTable.natAbs_entry_lt_two_pow_enc T i j
  have hsq : (T.entry i j).natAbs ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left habs.le 2
  simpa only [← pow_mul, mul_comm L 2] using hsq

private theorem intTableColSqNorm_lt_two_pow (T : IntTable) (j : ℕ) :
    intTableColSqNorm T j < 2 ^ (3 * (IntTable.enc T).length + 1) := by
  set L := (IntTable.enc T).length
  have hnr_le : T.numRows ≤ L := IntTable.numRows_le_length_enc T
  have h1 := intTableColSqNorm_le_numRows_mul_two_pow T j
  have hnr_lt : T.numRows < 2 ^ (L + 1) :=
    hnr_le.trans_lt (Nat.lt_two_pow_self.trans
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self L)))
  have hmul : T.numRows * 2 ^ (2 * L) < 2 ^ (L + 1) * 2 ^ (2 * L) :=
    Nat.mul_lt_mul_of_pos_right hnr_lt (Nat.two_pow_pos _)
  have hpow : 2 ^ (L + 1) * 2 ^ (2 * L) = 2 ^ (3 * L + 1) := by
    rw [← pow_add]
    congr 1
    omega
  exact h1.trans_lt (hpow ▸ hmul)

private theorem computableInPolyTime_intTableColsFoldl {β : Type} {encB : β ↪ List Bool}
    (init : β) (step : IntTable → β → ℕ → β) (B : IntTable → ℕ)
    (hstep : ComputableInPolyTime (fun q : (IntTable × β) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd IntTable.enc encB) encUnary) encB)
    (hB : PolyBounded (fun T : IntTable => (IntTable.enc T).length) B)
    (hbound : ∀ T i, i ≤ (List.range T.numCols).length →
      (encB (((List.range T.numCols).take i).foldl (step T) init)).length ≤ B T) :
    ComputableInPolyTime (fun T : IntTable => (List.range T.numCols).foldl (step T) init)
      IntTable.enc encB :=
  ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encB) (encL := encList encUnary)
    (encP := IntTable.enc) (par := id) (list := fun T => List.range T.numCols)
    (init := fun _ => init) (step := step) (by fun_prop) (by fun_prop) (.const init)
    hstep hB hbound

/-- Polynomial-time certificate for `intTableMaxColSqNorm`. -/
theorem computableInPolyTime_intTableMaxColSqNorm :
    ComputableInPolyTime intTableMaxColSqNorm IntTable.enc encNat := by
  let encTN := encProd IntTable.enc encNat
  have hacc := (snd IntTable.enc encNat).comp (fst encTN encUnary)
  have hcol := computableInPolyTime_intTableColSqNorm.comp
    (((fst IntTable.enc encNat).comp (fst encTN encUnary)).prod (snd encTN encUnary))
  refine computableInPolyTime_intTableColsFoldl (encB := encNat) 0
    (fun T acc j => max acc (intTableColSqNorm T j)) (fun T => 3 * (IntTable.enc T).length + 1)
    ((ite_decide (binary_lt' hacc hcol) hcol hacc).of_enc_eq fun q => congrArg encNat <| by
      split_ifs with h
      · exact max_eq_right h.le
      · exact max_eq_left (Nat.le_of_not_lt h))
    (PolyBounded.of_forall_le 3 1 fun T => by simp only [pow_one, mul_add, mul_one]; omega)
    fun T _ _ => length_encNat_le_of_lt_two_pow <|
      List.foldlRecOn (motive := fun acc => acc < 2 ^ (3 * (IntTable.enc T).length + 1)) _ _
        (Nat.pow_pos (by decide : 0 < 2)) fun _ hacc x _ =>
        max_lt hacc (intTableColSqNorm_lt_two_pow T x)

/-- Polynomial-time certificate for `intTableMaxSqNormIdx`. -/
@[local fun_prop]
theorem computableInPolyTime_intTableMaxSqNormIdx :
    ComputableInPolyTime intTableMaxSqNormIdx IntTable.enc encUnary := by
  let encTU := encProd IntTable.enc encUnary
  have hT := (fst IntTable.enc encUnary).comp (fst encTU encUnary)
  have hbest := (snd IntTable.enc encUnary).comp (fst encTU encUnary)
  have hj := snd encTU encUnary
  refine computableInPolyTime_intTableColsFoldl (encB := encUnary) 0
    (fun T best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best)
    (fun T => (IntTable.enc T).length)
    (ite_decide (binary_lt' (computableInPolyTime_intTableColSqNorm.comp (hT.prod hbest))
      (computableInPolyTime_intTableColSqNorm.comp (hT.prod hj))) hj hbest)
    (PolyBounded.of_forall_le 1 1 fun T => by simp only [one_mul, pow_one]; omega) fun T _ _ => ?_
  simpa only [encUnary_apply, List.length_replicate] using
    (List.foldlRecOn (motive := fun best => best ≤ T.numCols) _ _ (Nat.zero_le _)
      fun _ hbest x hx => by
        split_ifs
        · exact (List.mem_range.mp (List.mem_of_mem_take hx)).le
        · exact hbest).trans (IntTable.numCols_le_length_enc T)

/-- Exact cast equality between `intTableColSqNorm T j` and `MR07Shorten.sqNormRat`. -/
private theorem intTableColSqNorm_cast_eq_sqNormRat {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (j : Fin (m + 1)) :
    ((intTableColSqNorm T j.val : ℕ) : ℚ) =
      MR07Shorten.sqNormRat (fun k : Fin (m + 1) => (T.entry k.val j.val : ℚ)) := by
  rw [intTableColSqNorm_eq_sum_sq, hr, List.sum_map_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]

/-- Exact real cast equality between `intTableColSqNorm T j` and `‖intCol TMat j‖²`. -/
theorem intTableColSqNorm_cast_eq_norm_sq {n : ℕ} (T : IntTable)
    (hr : T.numRows = n) (j : Fin n) :
    ((intTableColSqNorm T j.val : ℕ) : ℝ) =
      ‖intCol (Matrix.of fun i k : Fin n => T.entry i.val k.val) j‖ ^ 2 := by
  rw [intTableColSqNorm_eq_sum_sq, hr, List.sum_map_range, Nat.cast_sum,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [intCol, Real.norm_eq_abs, sq]

/-- Exact equality between executable `intTableMaxSqNormIdx T` and `MR07Shorten.maxSqNormIndex`. -/
theorem intTableMaxSqNormIdx_eq_maxSqNormIndex {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) :
    intTableMaxSqNormIdx T =
      (MR07Shorten.maxSqNormIndex
        (fun j k : Fin (m + 1) => (T.entry k.val j.val : ℚ))).val := by
  let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j k => (T.entry k.val j.val : ℚ)
  have hfold_eq : ∀ (l : List (Fin (m + 1))) (init : Fin (m + 1)),
      (l.map Fin.val).foldl
        (fun best j => if intTableColSqNorm T best < intTableColSqNorm T j then j else best)
        init.val =
      (l.foldl
        (fun best j =>
          if MR07Shorten.sqNormRat (S best) < MR07Shorten.sqNormRat (S j) then j else best)
        init).val := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons j rest ih =>
      intro init
      have hcmp : (intTableColSqNorm T init.val < intTableColSqNorm T j.val) ↔
          MR07Shorten.sqNormRat (S init) < MR07Shorten.sqNormRat (S j) := by
        rw [← Nat.cast_lt (α := ℚ), intTableColSqNorm_cast_eq_sqNormRat T hr init,
          intTableColSqNorm_cast_eq_sqNormRat T hr j]
      simp only [List.map_cons, List.foldl_cons]
      by_cases h : intTableColSqNorm T init.val < intTableColSqNorm T j.val
      · simp only [h, hcmp.mp h, ↓reduceIte]
        exact ih j
      · simp only [h, mt hcmp.mpr h, ↓reduceIte]
        exact ih init
  dsimp only [intTableMaxSqNormIdx, MR07Shorten.maxSqNormIndex]
  rw [hc, show List.range (m + 1) = (List.finRange (m + 1)).map Fin.val from
    (List.ext_getElem (by simp) fun _ _ _ => by simp).symm]
  exact hfold_eq (List.finRange (m + 1)) 0

/-! ### 2. Strict-PPT `ratOrthoTargetIntTable` matching `MR07Shorten.ratOrthoTarget` -/

/-- Direct `ComputableInPolyTime` certificate for `MR07Shorten.ratOrthoScale`. -/
private theorem computableInPolyTime_ratOrthoScale :
    ComputableInPolyTime (fun p : ℚ × ℚ => MR07Shorten.ratOrthoScale p.fst p.snd)
      (encProd encRat encRat) encRat := by
  have hq : ComputableInPolyTime (fun p : ℚ × ℚ => p.1 / p.2) (encProd encRat encRat) encRat :=
    rat_div' (fst _ _) (snd _ _)
  have hp := intBin_toNat.comp (rat_num.comp hq)
  have hd := rat_den.comp hq
  exact rat_div'
    (rat_natCast.comp (binary_add' (binary_sqrt' (binary_mul' (binary_mul' (const 64) hp) hd))
      (const 1)))
    (rat_mul' (const 16) (rat_natCast.comp hd))

/-- Denominator-clearing exact rational squared norm of `v : List ℚ` (first `n` coordinates),
reusing `BareissElimination.{rowDenomProd, clearRow}` and a single integer dot product. -/
private def sqNormRatList (n : ℕ) (v : List ℚ) : ℚ :=
  let D := rowDenomProd v
  let vNum := clearRow v
  Rat.divInt (ListMatrix.dotProduct n vNum vNum) ((D * D : ℕ) : ℤ)

/-- `sqNormRatList n v` equals `MR07Shorten.sqNormRat` on the zero-padded coordinates of `v`. -/
private theorem sqNormRatList_eq_sqNormRat (n : ℕ) (v : List ℚ) :
    sqNormRatList n v = MR07Shorten.sqNormRat (fun k : Fin n => v.getD k.val 0) := by
  set D := rowDenomProd v
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (rowDenomProd_pos v).ne'
  dsimp only [sqNormRatList, MR07Shorten.sqNormRat, clearRow]
  rw [Rat.divInt_eq_div, ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range,
    Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < v.length
  · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getD_eq_getElem _ _ hk]
    simp only [List.getElem_map, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [← Int.cast_mul, cast_clearRow_mem (List.getElem_mem hk)]
    change ((D : ℚ) * v[k.val] * ((D : ℚ) * v[k.val])) / ((D : ℚ) * (D : ℚ)) = v[k.val] ^ 2
    field_simp [hDQ]
  · rw [List.getD_eq_default _ _ (by simp only [List.length_map]; omega),
      List.getD_eq_default _ _ (by omega)]
    simp only [mul_zero, Int.cast_zero, zero_div, zero_pow two_ne_zero]

/-- Polynomial-time certificate for `sqNormRatList`. -/
private theorem computableInPolyTime_sqNormRatList :
    ComputableInPolyTime (fun p : ℕ × List ℚ => sqNormRatList p.fst p.snd)
      (encProd encUnary (encList encRat)) encRat := by
  have hD := rowDenomProd_computableInPolyTime.comp (snd encUnary (encList encRat))
  have hv := clearRow_computableInPolyTime.comp (snd encUnary (encList encRat))
  exact rat_divInt' (listDotProduct.comp ((fst encUnary (encList encRat)).prod (hv.prod hv)))
    (intBin_natCast.comp (binary_mul' hD hD))

/-- Build the `(T.numCols - 1) × T.numRows` `RatTable` whose rows are the columns `j ≠ iStar`
of row-major `IntTable` `T` (matching `MR07Shorten.omitRowTable`). -/
private def omitColAsRatRows (T : IntTable) (iStar : ℕ) : RatTable :=
  let m := T.numCols - 1
  ⟨m, T.numRows,
    (List.range m).map fun a =>
      let j := if a < iStar then a else a + 1
      (List.range T.numRows).map fun k => (T.entry k j : ℚ)⟩

private theorem computableInPolyTime_omitColAsRatRows :
    ComputableInPolyTime (fun p : IntTable × ℕ => omitColAsRatRows p.1 p.2)
      (encProd IntTable.enc encUnary) RatTable.enc := by
  let encP := encProd IntTable.enc encUnary
  let encPA := encProd encP encUnary
  have hm := unary_sub' (IntTable.enc_numCols_polyTime (fst IntTable.enc encUnary)) (const 1)
  have hnr := IntTable.enc_numRows_polyTime (fst IntTable.enc encUnary)
  have hp := (fst encP encUnary).comp (fst encPA encUnary)
  have ha := (snd encP encUnary).comp (fst encPA encUnary)
  exact RatTable.enc_mk_polyTime hm hnr <| mapWithInput
    (f := fun (p : IntTable × ℕ) a =>
      (List.range p.1.numRows).map fun k => (p.1.entry k (if a < p.2 then a else a + 1) : ℚ))
    (unary_range' hm) <| mapWithInput (encIn := encPA)
      (f := fun (q : (IntTable × ℕ) × ℕ) k =>
        (q.1.1.entry k (if q.2 < q.1.2 then q.2 else q.2 + 1) : ℚ))
      (unary_range' (hnr.comp (fst encP encUnary)))
      (rat_intCast.comp (listGetDWithInput (listGetDWithInput
        (IntTable.enc_rows_polyTime ((fst IntTable.enc encUnary).comp hp)) (snd encPA encUnary) [])
        (ite_decide (unary_lt' ha ((snd IntTable.enc encUnary).comp hp))
          ha (unary_add' ha (const 1))) 0))

private theorem omitColAsRatRows_eq_omitRowTable {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) (iStar : Fin (m + 1)) :
    omitColAsRatRows T iStar.val =
      MR07Shorten.omitRowTable (fun j k : Fin (m + 1) => (T.entry k.val j.val : ℚ)) iStar := by
  rcases T with ⟨numRows, numCols, rows⟩
  dsimp only at hr hc
  subst hr hc
  dsimp only [omitColAsRatRows, MR07Shorten.omitRowTable]
  rw [Nat.add_sub_cancel]
  congr 1
  refine List.ext_getElem (by simp) fun a _ ha2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun k _ _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine congrArg (fun j => ((RowTable.mk (m + 1) (m + 1) rows).entry k j : ℚ)) ?_
  symm
  by_cases hlt : a < iStar.val
  · rw [ite_eq_left hlt, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hlt)]
    rfl
  · rw [ite_eq_right hlt, Fin.succAbove_of_le_castSucc iStar ⟨a, by simpa using ha2⟩
      (Fin.le_def.mpr (Nat.le_of_not_lt hlt))]
    rfl

private def scaleRatList (ρ : ℚ) (v : List ℚ) (n : ℕ) : List ℚ :=
  (List.range n).map fun k => ρ * v.getD k 0

private theorem computableInPolyTime_scaleRatList :
    ComputableInPolyTime (fun p : (ℚ × List ℚ) × ℕ => scaleRatList p.1.1 p.1.2 p.2)
      (encProd (encProd encRat (encList encRat)) encUnary) (encList encRat) := by
  let encRL := encProd encRat (encList encRat)
  let encP := encProd encRL encUnary
  exact mapWithInput (f := fun (p : (ℚ × List ℚ) × ℕ) k => p.1.1 * p.1.2.getD k 0)
    (unary_range' (snd encRL encUnary))
    (rat_mul' (((fst encRat (encList encRat)).comp (fst encRL encUnary)).comp (fst encP encUnary))
      (listGetDWithInput (((snd encRat (encList encRat)).comp (fst encRL encUnary)).comp
        (fst encP encUnary)) (snd encP encUnary) 0))

private def ratOrthoKernelVec (T : IntTable) : List ℚ :=
  (ratKernelBasis (omitColAsRatRows T (intTableMaxSqNormIdx T))).headD []

private theorem computableInPolyTime_ratOrthoKernelVec :
    ComputableInPolyTime ratOrthoKernelVec IntTable.enc (encList encRat) :=
  listHeadDWithInput
    (ratKernelBasis_computableInPolyTime.comp
      (computableInPolyTime_omitColAsRatRows.comp
        (id'.prod computableInPolyTime_intTableMaxSqNormIdx)))
    (const [])

/-- Executable strict-PPT rational orthogonal target `t : List ℚ` for row-major `IntTable` `T`,
matching `MR07Shorten.ratOrthoTarget` entry-by-entry. -/
def ratOrthoTargetIntTable (T : IntTable) : List ℚ :=
  scaleRatList
    (MR07Shorten.ratOrthoScale
      (intTableColSqNorm T (intTableMaxSqNormIdx T) : ℚ)
      (sqNormRatList T.numRows (ratOrthoKernelVec T)))
    (ratOrthoKernelVec T)
    T.numRows

/-- Polynomial-time certificate for `ratOrthoTargetIntTable`. -/
theorem computableInPolyTime_ratOrthoTargetIntTable :
    ComputableInPolyTime ratOrthoTargetIntTable IntTable.enc (encList encRat) := by
  have hnr := IntTable.enc_numRows_polyTime (id' (encIn := IntTable.enc))
  have hsqS := rat_natCast.comp
    (computableInPolyTime_intTableColSqNorm.comp
      (id'.prod computableInPolyTime_intTableMaxSqNormIdx))
  have hsqV := computableInPolyTime_sqNormRatList.comp
    (hnr.prod computableInPolyTime_ratOrthoKernelVec)
  exact computableInPolyTime_scaleRatList.comp
    (((computableInPolyTime_ratOrthoScale.comp (hsqS.prod hsqV)).prod
      computableInPolyTime_ratOrthoKernelVec).prod hnr)

/-- Entry-by-entry equality between `ratOrthoTargetIntTable T` and `MR07Shorten.ratOrthoTarget`. -/
private theorem ratOrthoTargetIntTable_getD_eq {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1) (k : Fin (m + 1)) :
    (ratOrthoTargetIntTable T).getD k.val 0 =
      MR07Shorten.ratOrthoTarget
        (fun j i : Fin (m + 1) => (T.entry i.val j.val : ℚ)) k := by
  rcases T with ⟨nr, nc, rows⟩
  dsimp only at hr hc
  subst hr hc
  let T' : IntTable := ⟨m + 1, m + 1, rows⟩
  let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T'.entry i.val j.val : ℚ)
  dsimp only [ratOrthoTargetIntTable, ratOrthoKernelVec, scaleRatList, MR07Shorten.ratOrthoTarget]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.isLt]
  simp only [Option.map_some, Option.getD_some]
  rw [intTableMaxSqNormIdx_eq_maxSqNormIndex T' rfl rfl,
    omitColAsRatRows_eq_omitRowTable T' rfl rfl (MR07Shorten.maxSqNormIndex S),
    intTableColSqNorm_cast_eq_sqNormRat T' rfl (MR07Shorten.maxSqNormIndex S),
    sqNormRatList_eq_sqNormRat]

/-- Geometric specification of `ratOrthoTargetIntTable`: orthogonality to all columns `j ≠ iStar`
and norm window `(1 / 2) * ‖intCol TMat‖ < ‖tE‖ ≤ (9 / 16) * ‖intCol TMat‖`. -/
theorem ratOrthoTargetIntTable_spec {m : ℕ} (T : IntTable)
    (hr : T.numRows = m + 1) (hc : T.numCols = m + 1)
    (hli : LinearIndependent ℝ
      (intCol (Matrix.of fun i j : Fin (m + 1) => T.entry i.val j.val))) :
    let TMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => T.entry i.val j.val
    let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T.entry i.val j.val : ℚ)
    let iStar := MR07Shorten.maxSqNormIndex S
    let tE := MR07Shorten.toEuclidean
      (fun k : Fin (m + 1) => (ratOrthoTargetIntTable T).getD k.val 0)
    intTableMaxSqNormIdx T = iStar.val ∧
    ‖intCol TMat iStar‖ = ‖intCol TMat‖ ∧
    (∀ j, j ≠ iStar → ⟪tE, intCol TMat j⟫ = 0) ∧
    (1 / 2 : ℝ) * ‖intCol TMat‖ < ‖tE‖ ∧
    ‖tE‖ ≤ (9 / 16 : ℝ) * ‖intCol TMat‖ := by
  let TMat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j => T.entry i.val j.val
  let S : Fin (m + 1) → Fin (m + 1) → ℚ := fun j i => (T.entry i.val j.val : ℚ)
  have hcol_eq : (fun j => MR07Shorten.toEuclidean (S j)) = intCol TMat :=
    funext fun j => PiLp.ext fun i => by simp [MR07Shorten.toEuclidean, intCol, TMat, S]
  have ht_eq :
      MR07Shorten.toEuclidean (fun k : Fin (m + 1) => (ratOrthoTargetIntTable T).getD k.val 0) =
      MR07Shorten.toEuclidean (MR07Shorten.ratOrthoTarget S) :=
    congrArg MR07Shorten.toEuclidean (funext (ratOrthoTargetIntTable_getD_eq T hr hc))
  have hspec := MR07Shorten.ratOrthoTarget_spec S (hcol_eq.symm ▸ hli)
  refine ⟨intTableMaxSqNormIdx_eq_maxSqNormIndex T hr hc,
    by simpa only [hcol_eq, congrFun hcol_eq] using MR07Shorten.norm_maxSqNormIndex_eq_pi_norm S,
    fun j hj => by simpa only [ht_eq, congrFun hcol_eq] using hspec.1 j hj,
    by simpa only [ht_eq, hcol_eq] using hspec.2.1,
    by simpa only [ht_eq, hcol_eq] using hspec.2.2⟩

/-! ### 3. Strict-PPT `guardedUpdateIntTable` matching `MR07Shorten.shortenGuardedStep` -/

/-- Replace column `iStar` of row-major `IntTable` `T` with `u : List ℤ`. -/
private def replaceColIntTable (T : IntTable) (iStar : ℕ) (u : List ℤ) : IntTable :=
  ⟨T.numRows, T.numCols,
    tabulateTable T.numRows T.numCols fun i j =>
      if j = iStar then u.getD i 0 else T.entry i j⟩

/-- Computable Boolean check for `T.numRows = n ∧ T.numCols = n ∧ T.WellFormed`. -/
private def intTableIsSquareWF (n : ℕ) (T : IntTable) : Bool :=
  decide (T.numRows = n) && decide (T.numCols = n) && decide (T.rows.length = n) &&
    T.rows.all fun row => decide (row.length = n)

/-- Equivalence between `intTableIsSquareWF n T = true` and well-formed `n × n` shape. -/
private theorem intTableIsSquareWF_eq_true_iff (n : ℕ) (T : IntTable) :
    intTableIsSquareWF n T = true ↔ (T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) := by
  unfold intTableIsSquareWF RowTable.WellFormed
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h1.symm ▸ h3, fun row hrow => h2.symm ▸ h4 row hrow⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h1 ▸ h3⟩, fun row hrow => h2 ▸ h4 row hrow⟩

/-- Pure-integer squared Euclidean norm of `u : List ℤ` (first `n` entries). -/
private def vecSqNormNat (n : ℕ) (u : List ℤ) : ℕ :=
  (ListMatrix.dotProduct n u u).natAbs

/-- Executable guarded column update for the shortening loop (`IsPPTOn.iterateWith_spec`). -/
def guardedUpdateIntTable (n : ℕ) (T : IntTable) (iStar : ℕ) (u : List ℤ) : IntTable :=
  if intTableIsSquareWF n T && decide (iStar < n) && decide (u.length = n) then
    let cand := replaceColIntTable T iStar u
    if decide (vecSqNormNat n u < intTableColSqNorm T iStar) &&
        !decide (Cslib.Circuits.Rational.detRows cand.rows = 0) then
      cand
    else
      T
  else
    T

private theorem computableInPolyTime_replaceColIntTable :
    ComputableInPolyTime (fun p : (IntTable × ℕ) × List ℤ => replaceColIntTable p.1.1 p.1.2 p.2)
      (encProd (encProd IntTable.enc encUnary) (encList encIntBin)) IntTable.enc := by
  let encTI := encProd IntTable.enc encUnary
  let encP := encProd encTI (encList encIntBin)
  have hT0 := (fst IntTable.enc encUnary).comp (fst encTI (encList encIntBin))
  have hid := id' (encIn := encTableIndex encP)
  have hp := encTableIndex_ctx_polyTime encP hid
  have hi := encTableIndex_row_polyTime encP hid
  have hj := encTableIndex_col_polyTime encP hid
  exact IntTable.enc_mk_polyTime (IntTable.enc_numRows_polyTime hT0)
    (IntTable.enc_numCols_polyTime hT0)
    (computableInPolyTime_tabulateTable (IntTable.enc_numRows_polyTime hT0)
      (IntTable.enc_numCols_polyTime hT0)
      (ite_decide
        (decide_eq' hj (((snd IntTable.enc encUnary).comp (fst encTI (encList encIntBin))).comp hp))
        (listGetDWithInput ((snd encTI (encList encIntBin)).comp hp) hi 0)
        (listGetDWithInput
          (listGetDWithInput (IntTable.enc_rows_polyTime (hT0.comp hp)) hi []) hj 0)))

/-- Unconditional polynomial-time certificate for `guardedUpdateIntTable`. -/
theorem computableInPolyTime_guardedUpdateIntTable :
    ComputableInPolyTime
      (fun p : (ℕ × IntTable) × (ℕ × List ℤ) => guardedUpdateIntTable p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary IntTable.enc) (encProd encUnary (encList encIntBin)))
      IntTable.enc := by
  let encL := encProd encUnary IntTable.enc
  let encR := encProd encUnary (encList encIntBin)
  let encP := encProd encL encR
  have hn : ComputableInPolyTime (fun p : (ℕ × IntTable) × (ℕ × List ℤ) => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hT : ComputableInPolyTime (fun p : (ℕ × IntTable) × (ℕ × List ℤ) => p.1.2)
      encP IntTable.enc :=
    (snd _ _).comp (fst _ _)
  have hiS := (fst encUnary (encList encIntBin)).comp (snd encL encR)
  have hu := (snd encUnary (encList encIntBin)).comp (snd encL encR)
  have hrows := IntTable.enc_rows_polyTime hT
  have hwf : ComputableInPolyTime
      (fun p : (ℕ × IntTable) × (ℕ × List ℤ) => intTableIsSquareWF p.1.1 p.1.2) encP encBool :=
    bool_and' (bool_and' (bool_and'
        (decide_eq' (IntTable.enc_numRows_polyTime hT) hn)
        (decide_eq' (IntTable.enc_numCols_polyTime hT) hn))
      (decide_eq' (length_list' hrows) hn))
      (allWithInput (test := fun p row => decide (row.length = p.1.1)) hrows
        (decide_eq' (length_list' (snd encP (encList encIntBin)))
          (hn.comp (fst encP (encList encIntBin)))))
  have hcand := computableInPolyTime_replaceColIntTable.comp ((hT.prod hiS).prod hu)
  exact ComputableInPolyTime.ite
    (bool_and' (bool_and' hwf (unary_lt' hiS hn)) (decide_eq' (length_list' hu) hn))
    (ComputableInPolyTime.ite (bool_and'
        (binary_lt' (intBin_natAbs.comp (listDotProduct.comp (hn.prod (hu.prod hu))))
          (computableInPolyTime_intTableColSqNorm.comp (hT.prod hiS)))
        (bool_not.comp (intBin_isZero.comp
          (Cslib.Circuits.Rational.detRows_polytime.comp (IntTable.enc_rows_polyTime hcand)))))
      hcand hT) hT

private theorem replaceColIntTable_entry {T : IntTable} {iStar i j : ℕ} {u : List ℤ}
    (hi : i < T.numRows) (hj : j < T.numCols) :
    (replaceColIntTable T iStar u).entry i j = if j = iStar then u.getD i 0 else T.entry i j :=
  rowEntry_tabulateTable_of_lt _ hi hj

/-- Unconditional invariants of `guardedUpdateIntTable`: malformed inputs are returned unchanged,
and well-formed `n × n` inputs stay well-formed `n × n` with every column squared norm bounded by
`intTableMaxColSqNorm T`. -/
theorem guardedUpdateIntTable_invariants (n : ℕ) (T : IntTable) (iStar : ℕ) (u : List ℤ) :
    let T' := guardedUpdateIntTable n T iStar u
    (¬ (T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) → T' = T) ∧
    ((T.numRows = n ∧ T.numCols = n ∧ T.WellFormed) →
      T'.numRows = n ∧ T'.numCols = n ∧ T'.WellFormed ∧
      ∀ j < n, intTableColSqNorm T' j ≤ intTableMaxColSqNorm T) := by
  refine ⟨fun hmal => ?_, fun hwf => ?_⟩
  · have hwf : intTableIsSquareWF n T = false :=
      Bool.eq_false_iff.mpr fun h => hmal ((intTableIsSquareWF_eq_true_iff n T).mp h)
    simp only [guardedUpdateIntTable, hwf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [guardedUpdateIntTable]
    split_ifs with h1 h2
    · obtain ⟨hr, hc, _⟩ := hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      refine ⟨hr, hc, isTableShape_tabulateTable T.numRows T.numCols _, fun j hj => ?_⟩
      by_cases hji : j = iStar
      · subst hji
        have hcol_eq : intTableCol (replaceColIntTable T j u) j =
            (List.range n).map fun i => u.getD i 0 := by
          unfold intTableCol
          rw [show (replaceColIntTable T j u).numRows = n from hr]
          exact List.map_congr_left fun i hi =>
            (replaceColIntTable_entry (T := T) (iStar := j) (u := u)
              (hr.symm ▸ List.mem_range.mp hi) (hc.symm ▸ hj)).trans (ite_eq_left rfl)
        have hsq_eq : intTableColSqNorm (replaceColIntTable T j u) j = vecSqNormNat n u := by
          dsimp only [intTableColSqNorm, vecSqNormNat]
          rw [hcol_eq, show (replaceColIntTable T j u).numRows = n from hr,
            ListMatrix.dotProduct_eq_sum_map_range, ListMatrix.dotProduct_eq_sum_map_range]
          congr 2
          exact List.map_congr_left fun i hi => by
            rw [List.getD_eq_getElem _ _ (by simp [List.mem_range.mp hi])]
            simp only [List.getElem_map, List.getElem_range]
        exact hsq_eq.le.trans (h2.1.le.trans (intTableColSqNorm_le_max T (hc.symm ▸ h1.1.2)))
      · have hcol_eq : intTableCol (replaceColIntTable T iStar u) j = intTableCol T j :=
          List.map_congr_left fun i hi =>
            (replaceColIntTable_entry (T := T) (iStar := iStar) (u := u)
              (List.mem_range.mp hi) (hc.symm ▸ hj)).trans (ite_eq_right hji)
        change intTableColSqNorm (replaceColIntTable T iStar u) j ≤ _
        rw [intTableColSqNorm, hcol_eq]
        exact intTableColSqNorm_le_max T (hc.symm ▸ hj)
    · exact ⟨hwf.1, hwf.2.1, hwf.2.2, fun j hj => intTableColSqNorm_le_max T (hwf.2.1.symm ▸ hj)⟩
    · exact ⟨hwf.1, hwf.2.1, hwf.2.2, fun j hj => intTableColSqNorm_le_max T (hwf.2.1.symm ▸ hj)⟩

/-- Real linear independence of the columns `intCol M` is equivalent to `M.det ≠ 0`. -/
theorem linearIndependent_intCol_iff_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    LinearIndependent ℝ (intCol M) ↔ M.det ≠ 0 := by
  let MR : Matrix (Fin n) (Fin n) ℝ := M.map Int.cast
  have hdetR : MR.det = (M.det : ℝ) := by simpa [MR] using ((Int.castRingHom ℝ).map_det M).symm
  have hsum_eq (c : Fin n → ℝ) : (∑ j : Fin n, c j • intCol M j = 0) ↔ MR *ᵥ c = 0 := by
    have hcoord (i : Fin n) : (∑ j : Fin n, c j • intCol M j).ofLp i = (MR *ᵥ c) i := by
      have hlin : (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (∑ j : Fin n, c j • intCol M j)) i =
          ∑ j : Fin n, c j * (M i j : ℝ) := by
        rw [map_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          rfl
      simpa [MR, Matrix.mulVec, dotProduct, mul_comm] using hlin
    refine ⟨fun h => funext fun i => ?_, fun h => PiLp.ext fun i => ?_⟩
    · rw [← hcoord i, h]
      rfl
    · change (∑ j, c j • intCol M j).ofLp i = 0
      rw [hcoord i, h]
      rfl
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun hli hdet0 => ?_, fun hdet c hc => ?_⟩
  · obtain ⟨c, hc_ne, hmul⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [hdetR, hdet0, Int.cast_zero])
    exact hc_ne (funext (hli c ((hsum_eq c).mpr hmul)))
  · have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr (hdetR.symm ▸ Int.cast_ne_zero.mpr hdet)
    exact congrFun (by
      calc c = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
        _ = (MR⁻¹ * MR) *ᵥ c := by rw [Matrix.nonsing_inv_mul MR hunit]
        _ = MR⁻¹ *ᵥ (MR *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [(hsum_eq c).mp hc, Matrix.mulVec_zero])

private theorem vecSqNormNat_cast_eq_norm_sq (n : ℕ) (u : List ℤ) :
    ((vecSqNormNat n u : ℕ) : ℝ) =
      ‖(WithLp.toLp 2 fun i : Fin n => (u.getD i.val 0 : ℝ) : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
  dsimp only [vecSqNormNat]
  rw [ListMatrix.dotProduct_eq_sum_map_range, EuclideanSpace.norm_sq_eq, ← Int.cast_natCast,
    Int.natAbs_of_nonneg (List.sum_nonneg fun x hx =>
      let ⟨_, _, h⟩ := List.mem_map.mp hx
      h ▸ mul_self_nonneg _), List.sum_map_range, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]

/-- Exact column-by-column bridge from executable `guardedUpdateIntTable` to
`MR07Shorten.shortenGuardedStep` via `MR07.intColCast`. -/
theorem guardedUpdateIntTable_eq_shortenGuardedStep {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    (T : IntTable) (hr : T.numRows = n) (hc : T.numCols = n) (hwf : T.WellFormed)
    (iStar : Fin n) (u : List ℤ) (hu_len : u.length = n)
    (hu_mem : (WithLp.toLp 2 fun i : Fin n => (u.getD i.val 0 : ℝ) : EuclideanSpace ℝ (Fin n)) ∈
      intLattice B) :
    let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
    let T' := guardedUpdateIntTable n T iStar.val u
    let T'Mat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T'.entry i.val j.val
    let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (u.getD i.val 0 : ℝ)
    intColCast B T'Mat hB =
      MR07Shorten.shortenGuardedStep (intLattice B) (intColCast B TMat hB)
        (Fin.cast (finrank_intLattice hB).symm iStar) uE := by
  let TMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => T.entry i.val j.val
  let cand := replaceColIntTable T iStar.val u
  let candMat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => cand.entry i.val j.val
  let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => (u.getD i.val 0 : ℝ)
  let iCast : Fin (Module.finrank ℤ (intLattice B)) := Fin.cast (finrank_intLattice hB).symm iStar
  have hcand_col : intCol candMat = Function.update (intCol TMat) iStar uE := by
    funext j
    ext i
    have hent : candMat i j = if j = iStar then u.getD i.val 0 else TMat i j := by
      simpa [candMat, TMat, cand, Fin.ext_iff] using
        replaceColIntTable_entry (T := T) (iStar := iStar.val) (u := u) (hr.symm ▸ i.isLt)
          (hc.symm ▸ j.isLt)
    by_cases hji : j = iStar
    · subst hji
      simp [intCol, uE, hent]
    · simp [intCol, hent, hji]
  have hcand_cast : intColCast B candMat hB = Function.update (intColCast B TMat hB) iCast uE := by
    funext k
    simp only [intColCast, Function.comp_apply, hcand_col]
    by_cases hk : k = iCast
    · subst hk
      simp [iCast]
    · have hk' : Fin.cast (finrank_intLattice hB) k ≠ iStar := fun h =>
        hk (Fin.ext (by simpa [iCast, Fin.ext_iff] using h))
      simp [Function.update_of_ne hk, Function.update_of_ne hk']
  have hli_iff : LinearIndependent ℝ (Function.update (intColCast B TMat hB) iCast uE) ↔
      Cslib.Circuits.Rational.detRows cand.rows ≠ 0 := by
    rw [← hcand_cast, Cslib.Circuits.Rational.detRows_eq_det_of_rowEntry candMat
      (by simp [cand, replaceColIntTable, hr]) (fun _ _ => rfl),
      ← linearIndependent_intCol_iff_det_ne_zero candMat]
    exact linearIndependent_equiv (finCongr (finrank_intLattice hB))
  have hnorm_iff : vecSqNormNat n u < intTableColSqNorm T iStar.val ↔
      ‖uE‖ < ‖intColCast B TMat hB iCast‖ := by
    rw [show ‖intColCast B TMat hB iCast‖ = ‖intCol TMat iStar‖ by simp [intColCast, iCast],
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← vecSqNormNat_cast_eq_norm_sq n u,
      ← intTableColSqNorm_cast_eq_norm_sq T hr iStar, Nat.cast_lt]
  have houter :
      (intTableIsSquareWF n T && decide (iStar.val < n) && decide (u.length = n)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, intTableIsSquareWF_eq_true_iff]
    exact ⟨⟨⟨hr, hc, hwf⟩, iStar.isLt⟩, hu_len⟩
  have hcond_iff :
      (decide (vecSqNormNat n u < intTableColSqNorm T iStar.val) &&
        !decide (Cslib.Circuits.Rational.detRows cand.rows = 0)) = true ↔
      uE ∈ intLattice B ∧ ‖uE‖ < ‖intColCast B TMat hB iCast‖ ∧
        LinearIndependent ℝ (Function.update (intColCast B TMat hB) iCast uE) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    exact ⟨fun h => ⟨hu_mem, hnorm_iff.mp h.1, hli_iff.mpr h.2⟩,
      fun ⟨_, h1, h2⟩ => ⟨hnorm_iff.mpr h1, hli_iff.mp h2⟩⟩
  dsimp only [TMat, uE, iCast] at hcond_iff
  dsimp only [guardedUpdateIntTable, MR07Shorten.shortenGuardedStep]
  rw [houter]
  by_cases hcond : (decide (vecSqNormNat n u < intTableColSqNorm T iStar.val) &&
      !decide (Cslib.Circuits.Rational.detRows cand.rows = 0)) = true
  · simp only [cand, hcond, ↓reduceIte, ite_eq_left (hcond_iff.mp hcond)]
    exact hcand_cast
  · simp only [cand, hcond, Bool.false_eq_true, ↓reduceIte,
      ite_eq_right (fun h => hcond (hcond_iff.mpr h))]

/-! ### 4. Cubic `IntTable.enc` encoding-length bound for `IsPPTOn.iterateWith_spec` -/

/-- Direct cubic `IntTable.enc` encoding-length bound: any well-formed `n × n` `IntTable` `T`
whose column squared norms are at most `intTableMaxColSqNorm B₀` satisfies
`(IntTable.enc T).length ≤ 14 * ((IntTable.enc B₀).length + 1) ^ 3`. -/
theorem length_intTableEnc_le_of_colSqNorm_le {n : ℕ} {B₀ T : IntTable}
    (hBr : B₀.numRows = n) (hBc : B₀.numCols = n)
    (hTr : T.numRows = n) (hTc : T.numCols = n) (hTwf : T.WellFormed)
    (hnorm : ∀ j < n, intTableColSqNorm T j ≤ intTableMaxColSqNorm B₀) :
    (IntTable.enc T).length ≤ 14 * ((IntTable.enc B₀).length + 1) ^ 3 := by
  set L := (IntTable.enc B₀).length
  have hn_le : n ≤ L := hBr ▸ IntTable.numRows_le_length_enc B₀
  have hmaxB : intTableMaxColSqNorm B₀ ≤ n * 2 ^ (2 * L) :=
    intTableMaxColSqNorm_le B₀ fun j _ => hBr ▸ intTableColSqNorm_le_numRows_mul_two_pow B₀ j
  have hTenc : (IntTable.enc T).length ≤
      2 * n + 1 + (2 * n + 1 + n * (2 * (n * (2 * (2 * L + 2) + 1)) + 1)) := by
    have h := IntTable.length_enc_le hTwf (b := 2 * L + 2) fun i hi j hj => by
      have hsq_bound : (T.entry i j).natAbs ^ 2 < 2 ^ (4 * L) :=
        ((intTableColSqNorm_eq_sum_sq T j ▸
          List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).trans
          ((hnorm j (hTc ▸ hj)).trans hmaxB)).trans_lt
        ((Nat.mul_lt_mul_of_pos_right (hn_le.trans_lt Nat.lt_two_pow_self)
            (Nat.two_pow_pos _)).trans_le
          ((pow_add 2 L (2 * L)).symm ▸ Nat.pow_le_pow_right (by decide) (by omega)))
      have hsize : (T.entry i j).natAbs.size ≤ 2 * L := Nat.size_le.mpr <|
        (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp <| by
          simpa only [← pow_mul, mul_comm (2 * L) 2,
            show 2 * (2 * L) = 4 * L by omega] using hsq_bound
      rw [length_encIntBin]
      omega
    rwa [hTr, hTc] at h
  have hcubic : n * (2 * (n * (2 * (2 * L + 2) + 1)) + 1) ≤ L * (2 * (L * (4 * L + 5)) + 1) := by
    rw [show 2 * (2 * L + 2) + 1 = 4 * L + 5 by ring]
    exact Nat.mul_le_mul hn_le
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hn_le)) 1)
  have hexp1 : L * (2 * (L * (4 * L + 5)) + 1) = 8 * L ^ 3 + 10 * L ^ 2 + L := by ring
  have hexp2 : 14 * (L + 1) ^ 3 = 14 * L ^ 3 + 42 * L ^ 2 + 42 * L + 14 := by ring
  omega

/-- Direct `ComputableInPolyTime` certificate for `MR07Shorten.shortenRoundBound`
(via `ComputableInPolyTime.binary_log_two`). -/
theorem computableInPolyTime_shortenRoundBound :
    ComputableInPolyTime (fun p : ℕ × ℕ => MR07Shorten.shortenRoundBound p.fst p.snd)
      (encProd encUnary encNat) encUnary :=
  unary_mul' (unary_mul' (const 2) (fst _ _))
    (unary_add' (binary_log_two.comp (snd _ _)) (const 1))

end Cslib.Crypto.SIS.MR07
