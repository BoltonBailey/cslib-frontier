/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.HintDecoding
public import CslibFrontier.Foundations.Data.Code.LocalListDecoding
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Computability.Complexity.AffineDisperser.Coordinates
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.Code.SelfCorrection
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial-Time Binary-Field List Decoding and Self-Correction

This module implements executable, polynomial-time certified versions of the algebraic decoding
primitives over `Cslib.BinaryField w` (`q = 2 ^ w`) for uniform Impagliazzo–Wigderson
reconstruction [ImpagliazzoWigderson2001], [SudanTrevisanVadhan2001], [Sudan1997]:

1. **Coordinate linear algebra (`bfKernelVec`):** branch-free Gaussian elimination over
   `BinaryField w` using the multiplication table `fieldTable w`, computing a nonzero kernel vector
   whenever the homogeneous linear system has nontrivial kernel, certified in polynomial time.
2. **Closed-form Lagrange coefficient weights in characteristic 2 (`coeffWeight_eq_pow_charTwo`):**
   over `BinaryField w` (`q = 2 ^ w`), for every `1 ≤ k < q` and `s : BinaryField w`,
   `Cslib.Code.coeffWeight k s = s ^ (q - 1 - k)`.
3. **Executable Sudan–Hensel hint decoding (`bfHintDecode`, `bfLineListDecode`):** finds a
   least-`Y`-degree Sudan interpolant via `bfKernelVec`, lifts the root from hint `(τ, a)` via
   Hensel iteration (`Cslib.Code.henselValue_eq`), and achieves the same `D - d` bad-hint bound and
   average line-decoding error bound as `Cslib.Code.lineListDecode`, certified in polynomial time.
4. **Executable Lagrange self-correction (`bfSelfCorrect`):** interpolates along `R` directions at
   the first `d + 1` nonzero field nodes via `Cslib.HardnessEncoding.lagrangeVal` and returns the
   strict majority, certified in polynomial time with exponential failure amplification.

## Main definitions

* `Cslib.Complexity.bfKernelVec`: polynomial-time kernel vector finder over `BinaryField w`.
* `Cslib.Complexity.bfHintDecode`, `Cslib.Complexity.bfLineListDecode`: executable Sudan–Hensel
  hint and Reed–Muller line list decoders over `BinaryField w`.
* `Cslib.Complexity.bfSelfCorrect`: executable majority-of-lines Lagrange self-corrector.

## Main results

* `Cslib.Complexity.bfKernelVec_spec`, `Cslib.Complexity.computableInPolyTime_bfKernelVec`:
  kernel soundness, nonzeroness, and polynomial-time computability.
* `Cslib.Complexity.coeffWeight_eq_pow_charTwo`: exact power formula for `Code.coeffWeight`.
* `Cslib.Complexity.card_bfHintDecode_ne_le`, `Cslib.Complexity.computableInPolyTime_bfHintDecode`:
  at most `D - d` bad hints on a good line and polynomial-time computability.
* `Cslib.Complexity.sum_card_filter_bfLineListDecode_ne_le`: expected error bound over random
  advice points `z`.
* `Cslib.Complexity.two_pow_mul_card_filter_bfSelfCorrect_ne_le`: self-correction succeeds at
  every point simultaneously with exponentially small failure probability.
* `Cslib.Complexity.computableInPolyTime_bfLineListDecode`,
  `Cslib.Complexity.computableInPolyTime_bfSelfCorrect`: uniform polynomial-time certificates.

## References

* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
* [M. Sudan, *Decoding of Reed Solomon Codes beyond the Error-Correction Bound*][Sudan1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

open Turing Turing.MultiTapeTM Finset Polynomial Matrix
open scoped Polynomial.Bivariate

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField Cslib.HardnessEncoding Cslib.Code
open Cslib.LinearAlgebra Cslib.AffineDisperser

local notation "𝔅" => BinaryField.basis

/-! ### 1. Basic Coordinate Operations over `BinaryField w` -/

/-- Zero word of width `w`. -/
private def bfZero (w : ℕ) : List Bool := List.replicate w false

/-- Unit word `1` of width `w` (for `w ≥ 1`). -/
private def bfOne (w : ℕ) : List Bool := (true :: List.replicate w false).take w

/-- Coordinate addition (XOR) of width `w`. -/
private def bfAdd (w : ℕ) (a b : List Bool) : List Bool := BitString.listXor w [a, b]

/-- Test whether the first `w` coordinates of `a` are all `false`. -/
private def bfIsZero (w : ℕ) (a : List Bool) : Bool :=
  (List.range w).all fun j => !a.getD j false

/-- Coordinate power `a ^ e` computed by `e` table multiplications. -/
private def bfPow (tab : List (List (List Bool))) (w : ℕ) (a : List Bool) (e : ℕ) : List Bool :=
  (List.range e).foldl (fun acc _ => fieldMul tab acc a) (bfOne w)

/-- Dot product of two coordinate vectors of field elements. -/
private def bfDot (tab : List (List (List Bool))) (w : ℕ) (u v : List (List Bool)) :
    List Bool :=
  BitString.listXor w ((u.zip v).map fun p => fieldMul tab p.1 p.2)

/-- First nonzero coordinate entry of a vector of field elements, or `bfZero w`. -/
private def bfFirstNonzero (w : ℕ) (u : List (List Bool)) : List Bool :=
  (u.find? fun x => !bfIsZero w x).getD (bfZero w)

/-- Characteristic-2 natural cast: `(k : F) = if k % 2 = 1 then 1 else 0`. -/
private theorem natCast_eq_ite_charTwo {F : Type*} [Ring F] [CharP F 2] (k : ℕ) :
    (k : F) = if k % 2 = 1 then 1 else 0 := by
  rw [CharP.cast_eq_mod F 2 k]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

@[local simp] private theorem length_bfZero (w : ℕ) : (bfZero w).length = w :=
  List.length_replicate

@[local simp] private theorem length_bfOne (w : ℕ) : (bfOne w).length = w := by
  simp [bfOne]

@[local simp] private theorem length_bfAdd (w : ℕ) (a b : List Bool) : (bfAdd w a b).length = w :=
  BitString.length_listXor w [a, b]

private theorem fieldOfBits_bfZero {w : ℕ} (hw : w ≠ 0) : fieldOfBits (𝔅 hw) (bfZero w) = 0 := by
  rw [bfZero, fieldOfBits_basis]
  have h0 : (fun j : Fin w => (List.replicate w false).getD j false) = fun _ => false := by
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [h0]
  exact map_zero (BinaryField.equivBits hw).symm

private theorem fieldOfBits_bfOne {w : ℕ} (hw : w ≠ 0) : fieldOfBits (𝔅 hw) (bfOne w) = 1 := by
  rw [← fieldOfBits_one hw, fieldOfBits_basis, fieldOfBits_basis]
  congr 1
  funext ⟨j, hj⟩
  rcases j with _ | m
  · simp [bfOne, List.getD_eq_getElem?_getD, Nat.pos_of_ne_zero hw]
  · simp only [bfOne, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj,
      List.getElem?_cons_succ, List.getElem?_replicate, show m < w by omega, ↓reduceIte,
      Option.getD_some, List.getElem?_nil, Option.getD_none]

private theorem fieldOfBits_bfAdd {w : ℕ} (hw : w ≠ 0) (a b : List Bool) :
    fieldOfBits (𝔅 hw) (bfAdd w a b) = fieldOfBits (𝔅 hw) a + fieldOfBits (𝔅 hw) b := by
  rw [bfAdd, fieldOfBits_listXor]
  simp

private theorem bfIsZero_eq_true_iff {w : ℕ} (hw : w ≠ 0) (a : List Bool) :
    bfIsZero w a = true ↔ fieldOfBits (𝔅 hw) a = 0 := by
  rw [bfIsZero, List.all_eq_true, fieldOfBits_basis, ← map_zero (BinaryField.equivBits hw).symm,
    (BinaryField.equivBits hw).symm.injective.eq_iff]
  rw [show (0 : BitString w) = fun _ => false from rfl]
  constructor
  · intro h
    funext j
    have hj := h j.val (List.mem_range.2 j.isLt)
    simpa only [Bool.not_eq_true'] using hj
  · intro h j hj
    have hfj := congrFun h ⟨j, List.mem_range.1 hj⟩
    simp only [hfj, Bool.not_false]

private theorem eq_ofFn_equivBits_of_fieldOfBits {w : ℕ} (hw : w ≠ 0) {u : List Bool}
    {x : BinaryField w} (hlen : u.length = w) (heq : fieldOfBits (𝔅 hw) u = x) :
    u = List.ofFn (BinaryField.equivBits hw x) := by
  refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k hk₁ hk₂ => ?_
  rw [List.getElem_ofFn]
  have h1 := congrArg (fun a => BinaryField.equivBits hw a ⟨k, by simpa using hk₂⟩) heq
  rw [equivBits_fieldOfBits hw, List.getD_eq_getElem _ false hk₁] at h1
  exact h1

private theorem fieldOfBits_enumList_equivFin {w : ℕ} (hw : w ≠ 0) (t : BinaryField w) :
    fieldOfBits (𝔅 hw)
      ((BitString.enumList w).getD (BitString.equivFin w (BinaryField.equivBits hw t)) []) = t := by
  set idx := BitString.equivFin w (BinaryField.equivBits hw t)
  have hidx : (idx : ℕ) < (BitString.enumList w).length := by
    rw [BitString.length_enumList]; exact idx.isLt
  rw [List.getD_eq_getElem _ [] hidx]
  have hget : (BitString.enumList w)[idx.val]'hidx =
      List.ofFn ((BitString.equivFin w).symm idx) := by
    simp [BitString.enumList_eq_map_ofFn, BitString.enum_eq_ofFn]
  rw [hget, fieldOfBits_ofFn hw]
  simp [idx]

private theorem fieldOfBits_bfPow {w : ℕ} (hw : w ≠ 0) (a : List Bool) (e : ℕ) :
    fieldOfBits (𝔅 hw) (bfPow (fieldTable w) w a e) = (fieldOfBits (𝔅 hw) a) ^ e := by
  unfold bfPow
  induction e with
  | zero => simp [fieldOfBits_bfOne hw]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw), ih, pow_succ]

private theorem fieldOfBits_bfDot {w n : ℕ} (hw : w ≠ 0) {u v : List (List Bool)}
    (hu : u.length = n) (hv : v.length = n) :
    fieldOfBits (𝔅 hw) (bfDot (fieldTable w) w u v) =
      (fun i : Fin n => fieldOfBits (𝔅 hw) (u.getD i [])) ⬝ᵥ
        (fun i : Fin n => fieldOfBits (𝔅 hw) (v.getD i [])) := by
  rw [bfDot, fieldOfBits_listXor, List.map_map, dotProduct,
    List.sum_map_zip_eq_sum_fin [] [] hu hv]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact fieldOfBits_fieldMul (isMulTable_fieldTable hw) _ _

private theorem fieldOfBits_bfFirstNonzero {w m : ℕ} (hw : w ≠ 0) {u : List (List Bool)}
    (hu : u.length = m) :
    fieldOfBits (𝔅 hw) (bfFirstNonzero w u) =
      firstNonzero (fun i : Fin m => fieldOfBits (𝔅 hw) (u.getD i [])) := by
  set uf : Fin m → BinaryField w := fun i => fieldOfBits (𝔅 hw) (u.getD i [])
  unfold bfFirstNonzero
  cases hfind : u.find? fun x => !bfIsZero w x with
  | none =>
    have h0 : uf = 0 := by
      funext i
      have hi : (i : ℕ) < u.length := hu.symm ▸ i.isLt
      have hnot := List.find?_eq_none.1 hfind (u[i.val]'hi) (List.getElem_mem hi)
      simp only [uf, List.getD_eq_getElem u [] hi, Pi.zero_apply]
      rw [← bfIsZero_eq_true_iff hw]
      cases hbz : bfIsZero w (u[i.val]'hi) <;> simp_all
    rw [Option.getD_none, fieldOfBits_bfZero hw, h0, firstNonzero, firstFlags_of_eq_zero rfl]
    simp
  | some x =>
    rw [Option.getD_some]
    obtain ⟨hx_nz, idx, hidx, hx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hfind
    have hidx_m : idx < m := hu ▸ hidx
    have hnz : uf ⟨idx, hidx_m⟩ ≠ 0 := by
      simp only [uf, List.getD_eq_getElem u [] hidx, hx_eq]
      intro h0
      rw [(bfIsZero_eq_true_iff hw _).2 h0] at hx_nz
      simp at hx_nz
    have hmin : ∀ i : Fin m, i < ⟨idx, hidx_m⟩ → uf i = 0 := by
      intro i hi
      have hi_u : i.val < u.length := hu.symm ▸ i.isLt
      have hpi := hprev i.val hi
      simp only [uf, List.getD_eq_getElem u [] hi_u]
      rw [← bfIsZero_eq_true_iff hw]
      cases hbz : bfIsZero w (u[i.val]'hi_u) <;> simp_all
    obtain ⟨j', hj'nz, hj'min, hfl⟩ :=
      exists_firstFlags_eq_single (b := uf) (fun h => hnz (congrFun h ⟨idx, hidx_m⟩))
    have hjeq : j' = ⟨idx, hidx_m⟩ := by
      rcases lt_trichotomy j' ⟨idx, hidx_m⟩ with hlt | heq | hgt
      · exact absurd (hmin j' hlt) hj'nz
      · exact heq
      · exact absurd (hj'min ⟨idx, hidx_m⟩ hgt) hnz
    rw [hjeq] at hfl
    simp only [firstNonzero, hfl, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, uf, List.getD_eq_getElem u [] hidx, hx_eq]

/-! ### 2. Executable Gaussian Elimination (`bfKernelVec`) -/

/-- One row-elimination step on a coordinate basis `basis` over `BinaryField w`. -/
private def bfKernelStep (tab : List (List (List Bool))) (w n : ℕ)
    (basis : List (List (List Bool))) (a : List (List Bool)) : List (List (List Bool)) :=
  let rowVals := basis.map (bfDot tab w a)
  match (List.range n).find? fun i => !bfIsZero w (rowVals.getD i []) with
  | none => basis
  | some j =>
    let piv := basis.getD j []
    let betaInv := fieldInv tab w (rowVals.getD j [])
    (List.range n).map fun i =>
      let coeff := fieldMul tab (rowVals.getD i []) betaInv
      let vi := basis.getD i []
      (List.range n).map fun col =>
        bfAdd w (vi.getD col []) (fieldMul tab coeff (piv.getD col []))

/-- Standard unit basis of `n` vectors of length `n` over `BinaryField w`. -/
private def bfIdentityBasis (w n : ℕ) : List (List (List Bool)) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then bfOne w else bfZero w

/-- Process all rows of a homogeneous linear system to obtain a spanning kernel basis. -/
private def bfKernelBasis (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : List (List (List Bool)) :=
  rows.foldl (bfKernelStep tab w n) (bfIdentityBasis w n)

/-- **Executable kernel vector finder over `BinaryField w`**: returns the first nonzero vector in
the Gaussian-eliminated kernel basis, or the zero vector of length `n` if the kernel is trivial. -/
def bfKernelVec (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : List (List Bool) :=
  let B := bfKernelBasis tab w n rows
  match B.find? fun v => !v.all (bfIsZero w) with
  | some v => v
  | none => List.replicate n (bfZero w)

/-- Dimension invariant on a coordinate basis of `n` vectors of length `n` with `w`-bit entries. -/
private def BasisShape (w n : ℕ) (B : List (List (List Bool))) : Prop :=
  B.length = n ∧ ∀ v ∈ B, v.length = n ∧ ∀ x ∈ v, x.length = w

private theorem basisShape_bfIdentityBasis (w n : ℕ) : BasisShape w n (bfIdentityBasis w n) := by
  refine ⟨by simp [bfIdentityBasis], fun v hv => ?_⟩
  simp only [bfIdentityBasis, List.mem_map, List.mem_range] at hv
  obtain ⟨i, -, rfl⟩ := hv
  refine ⟨by simp, fun x hx => ?_⟩
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  split_ifs <;> simp

private theorem basisShape_bfKernelStep {tab : List (List (List Bool))} {w n : ℕ}
    {B : List (List (List Bool))} (hB : BasisShape w n B) (a : List (List Bool)) :
    BasisShape w n (bfKernelStep tab w n B a) := by
  unfold bfKernelStep
  dsimp only
  cases ((List.range n).find? fun i => !bfIsZero w ((B.map (bfDot tab w a)).getD i [])) with
  | none => exact hB
  | some j =>
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨i, -, rfl⟩ := hv
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨col, -, rfl⟩ := hx
    exact length_bfAdd w _ _

private theorem basisShape_bfKernelBasis (tab : List (List (List Bool))) (w n : ℕ)
    (rows : List (List (List Bool))) : BasisShape w n (bfKernelBasis tab w n rows) := by
  unfold bfKernelBasis
  suffices ∀ (rs : List (List (List Bool))) (B : List (List (List Bool))),
      BasisShape w n B → BasisShape w n (rs.foldl (bfKernelStep tab w n) B) from
    this rows _ (basisShape_bfIdentityBasis w n)
  intro rs
  induction rs with
  | nil => intro B hB; exact hB
  | cons a rs ih => intro B hB; exact ih _ (basisShape_bfKernelStep hB a)

/-- Read a coordinate basis as a family `Fin n → Fin n → BinaryField w`. -/
private noncomputable def basisOfLists {w : ℕ} (hw : w ≠ 0) (n : ℕ)
    (B : List (List (List Bool))) : Fin n → Fin n → BinaryField w :=
  fun i col => fieldOfBits (𝔅 hw) ((B.getD i []).getD col [])

private theorem basisOfLists_bfIdentityBasis {w : ℕ} (hw : w ≠ 0) (n : ℕ) :
    basisOfLists hw n (bfIdentityBasis w n) = fun i => Pi.single i 1 := by
  funext i col
  simp only [basisOfLists, bfIdentityBasis, List.getD_map_range _ [] i.isLt,
    List.getD_map_range _ [] col.isLt, Pi.single_apply]
  by_cases h : (col : ℕ) = (i : ℕ)
  · have hfi : col = i := Fin.ext h
    simp [hfi, fieldOfBits_bfOne hw]
  · have hne : (i : ℕ) ≠ (col : ℕ) := Ne.symm h
    have hfne : col ≠ i := fun hc => h (congrArg Fin.val hc)
    simp [hne, hfne, fieldOfBits_bfZero hw]

private theorem firstFlags_rowValues_of_find?_some {w n j : ℕ} (hw0 : w ≠ 0)
    {r : List (List Bool)} {rv : Fin n → BinaryField w}
    (hr : ∀ i : Fin n, fieldOfBits (𝔅 hw0) (r.getD i []) = rv i)
    (hfind : ((List.range n).find? fun i => !bfIsZero w (r.getD i [])) = some j) :
    ∃ hj_lt : j < n, firstFlags rv = Pi.single ⟨j, hj_lt⟩ 1 := by
  obtain ⟨hj_ok, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hfind
  have hj_lt : j < n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hj_idx : idx = j := by simpa [List.getElem_range] using hidx_eq
  have hj_nz : rv ⟨j, hj_lt⟩ ≠ 0 := by
    rw [← hr ⟨j, hj_lt⟩]
    intro h0
    rw [(bfIsZero_eq_true_iff hw0 _).2 h0] at hj_ok
    simp at hj_ok
  have hj_min : ∀ i : Fin n, i < ⟨j, hj_lt⟩ → rv i = 0 := by
    intro i hi
    have hpi := hprev i.val (by rw [hj_idx]; exact hi)
    rw [List.getElem_range] at hpi
    rw [← hr i, ← bfIsZero_eq_true_iff hw0]
    cases hbz : bfIsZero w (r.getD i []) <;> simp_all
  obtain ⟨j', hj'nz, hj'min, hfl⟩ :=
    exists_firstFlags_eq_single (b := rv) (fun h => hj_nz (congrFun h ⟨j, hj_lt⟩))
  have hjeq : j' = ⟨j, hj_lt⟩ := by
    rcases lt_trichotomy j' ⟨j, hj_lt⟩ with hlt | heq | hgt
    · exact absurd (hj_min j' hlt) hj'nz
    · exact heq
    · exact absurd (hj'min ⟨j, hj_lt⟩ hgt) hj_nz
  exact ⟨hj_lt, by rwa [hjeq] at hfl⟩

private theorem basisOfLists_bfKernelStep {w n : ℕ} (hw : 2 ≤ w) {a : List (List Bool)}
    (ha : a.length = n) {B : List (List (List Bool))} (hB : BasisShape w n B) :
    basisOfLists (by omega : w ≠ 0) n (bfKernelStep (fieldTable w) w n B a) =
      kernelStep (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col []))
        (basisOfLists (by omega) n B) := by
  have hw0 : w ≠ 0 := by omega
  set af : Fin n → BinaryField w := fun col => fieldOfBits (𝔅 hw0) (a.getD col [])
  set Nf : Fin n → Fin n → BinaryField w := basisOfLists hw0 n B
  have hrow (i : Fin n) :
      fieldOfBits (𝔅 hw0) ((B.map (bfDot (fieldTable w) w a)).getD i []) =
        rowValues af Nf i := by
    have hi : (i : ℕ) < B.length := hB.1.symm ▸ i.isLt
    have hvi : (B.getD i []).length = n := by
      rw [List.getD_eq_getElem B [] hi]
      exact (hB.2 _ (List.getElem_mem hi)).1
    rw [List.getD_eq_getElem _ [] (by simpa using hi), List.getElem_map,
      ← List.getD_eq_getElem B [] hi, fieldOfBits_bfDot hw0 ha hvi]
    rfl
  unfold bfKernelStep
  dsimp only
  cases hfind : ((List.range n).find? fun i =>
      !bfIsZero w ((B.map (bfDot (fieldTable w) w a)).getD i [])) with
  | none =>
    have hall0 : rowValues af Nf = 0 := by
      funext i
      have hnot := List.find?_eq_none.1 hfind i.val (List.mem_range.2 i.isLt)
      simp only [Pi.zero_apply]
      rw [← hrow i, ← bfIsZero_eq_true_iff hw0]
      cases hbz : bfIsZero w ((B.map (bfDot (fieldTable w) w a)).getD i []) <;> simp_all
    funext i col
    simp only [kernelStep, pivotVec, hall0, firstFlags_of_eq_zero rfl, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, dotProduct_zero, div_zero, sub_zero, Nf]
  | some j =>
    obtain ⟨hj_lt, hflags⟩ := firstFlags_rowValues_of_find?_some hw0 hrow hfind
    have hpiv : pivotVec af Nf = Nf ⟨j, hj_lt⟩ := by
      simp [pivotVec, hflags, Pi.single_apply]
    funext i col
    have hrowj : fieldOfBits (𝔅 hw0) ((B.map (bfDot (fieldTable w) w a)).getD j []) =
        rowValues af Nf ⟨j, hj_lt⟩ := hrow ⟨j, hj_lt⟩
    simp only [basisOfLists, List.getD_map_range _ [] i.isLt, List.getD_map_range _ [] col.isLt,
      fieldOfBits_bfAdd hw0, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
      fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0), hrow i, kernelStep, hpiv,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, CharTwo.sub_eq_add]
    change Nf i col + rowValues af Nf i *
      (fieldOfBits (𝔅 hw0) ((B.map (bfDot (fieldTable w) w a)).getD j []))⁻¹ * Nf ⟨j, hj_lt⟩ col =
      Nf i col + rowValues af Nf i * (af ⬝ᵥ Nf ⟨j, hj_lt⟩)⁻¹ * Nf ⟨j, hj_lt⟩ col
    rw [hrowj]
    rfl

private theorem basisOfLists_bfKernelBasis {w n : ℕ} (hw : 2 ≤ w) {rows : List (List (List Bool))}
    (hrows : ∀ a ∈ rows, a.length = n) :
    let hw0 : w ≠ 0 := by omega
    basisOfLists hw0 n (bfKernelBasis (fieldTable w) w n rows) =
      kernelBasis (fun (r : Fin rows.length) (col : Fin n) =>
        fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])) := by
  have hw0 : w ≠ 0 := by omega
  let A : Matrix (Fin rows.length) (Fin n) (BinaryField w) :=
    fun r col => fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])
  have hfold : ∀ (k : ℕ) (hk : k ≤ rows.length),
      basisOfLists hw0 n ((rows.take k).foldl (bfKernelStep (fieldTable w) w n)
        (bfIdentityBasis w n)) = kernelBasisUpTo A k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil, kernelBasisUpTo]
      exact basisOfLists_bfIdentityBasis hw0 n
    | succ k ih =>
      intro hk
      have hklt : k < rows.length := by omega
      rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.foldl_cons,
        List.foldl_nil, kernelBasisUpTo, dite_eq_left hklt]
      have hshape : BasisShape w n ((rows.take k).foldl (bfKernelStep (fieldTable w) w n)
          (bfIdentityBasis w n)) := basisShape_bfKernelBasis _ _ _ _
      rw [basisOfLists_bfKernelStep hw (hrows _ (List.getElem_mem hklt)) hshape, ih (by omega)]
  simpa only [bfKernelBasis, List.take_length, kernelBasis] using hfold rows.length le_rfl

private theorem bfKernelVec_ne_zero_of_exists {w n : ℕ} (hw0 : w ≠ 0)
    {rows : List (List (List Bool))}
    {A : Matrix (Fin rows.length) (Fin n) (BinaryField w)}
    (hA : ∀ (r : Fin rows.length) (col : Fin n),
      A r col = fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col []))
    (hbasis_eq : basisOfLists hw0 n (bfKernelBasis (fieldTable w) w n rows) = kernelBasis A)
    (hshape : BasisShape w n (bfKernelBasis (fieldTable w) w n rows))
    (hex : ∃ u : Fin n → BinaryField w, u ≠ 0 ∧
      ∀ a ∈ rows, (fun col : Fin n => fieldOfBits (𝔅 hw0) (a.getD col [])) ⬝ᵥ u = 0) :
    (fun col : Fin n =>
      fieldOfBits (𝔅 hw0) ((bfKernelVec (fieldTable w) w n rows).getD col [])) ≠ 0 := by
  set B := bfKernelBasis (fieldTable w) w n rows with hB_def
  obtain ⟨u, hu0, huA⟩ := hex
  have hAu : A.mulVec u = 0 := funext fun r => by
    change A r ⬝ᵥ u = 0
    rw [show A r = fun col : Fin n => fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col []) from
      funext (hA r)]
    exact huA _ (List.getElem_mem r.isLt)
  have hkv := kernelVec_ne_zero A ⟨u, hu0, hAu⟩
  have hex_nz : ∃ i : Fin n, basisOfLists hw0 n B i ≠ 0 := by
    rw [hbasis_eq]
    by_contra hall
    push Not at hall
    exact hkv (by simp [kernelVec, hall])
  obtain ⟨i, hi_nz⟩ := hex_nz
  have hi_B : i.val < B.length := hshape.1.symm ▸ i.isLt
  have hnot_all : (!((B[i.val]'hi_B).all (bfIsZero w))) = true := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    intro hall
    apply hi_nz
    funext col
    have hcol_lt : col.val < (B[i.val]'hi_B).length :=
      (hshape.2 _ (List.getElem_mem hi_B)).1.symm ▸ col.isLt
    simp only [basisOfLists, List.getD_eq_getElem B [] hi_B,
      List.getD_eq_getElem (B[i.val]'hi_B) [] hcol_lt]
    exact (bfIsZero_eq_true_iff hw0 _).1 (List.all_eq_true.1 hall _ (List.getElem_mem hcol_lt))
  obtain ⟨v, hv_find⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome (p := fun u => !u.all (bfIsZero w)).2
      ⟨B[i.val]'hi_B, List.getElem_mem hi_B, hnot_all⟩)
  have hv_ok := List.find?_some hv_find
  have hv_len : v.length = n := (hshape.2 v (List.mem_of_find?_eq_some hv_find)).1
  intro hzero
  dsimp only [bfKernelVec] at hzero
  rw [← hB_def, hv_find] at hzero
  have hall : v.all (bfIsZero w) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨col, hcol, rfl⟩ := List.mem_iff_getElem.1 hx
    have hz := congrFun hzero ⟨col, hv_len ▸ hcol⟩
    simp only [List.getD_eq_getElem v [] hcol, Pi.zero_apply] at hz
    exact (bfIsZero_eq_true_iff hw0 _).2 hz
  simp [hall] at hv_ok

/-- **Soundness and nonzeroness of `bfKernelVec`**: for any matrix `rows` of `n`-element rows over
`BinaryField w` (`w ≥ 2`), `bfKernelVec` computes a vector of length `n` in the kernel of `rows`,
and is nonzero whenever the kernel is nontrivial. -/
theorem bfKernelVec_spec {w n : ℕ} (hw : 2 ≤ w) {rows : List (List (List Bool))}
    (hrows : ∀ a ∈ rows, a.length = n) :
    let v := bfKernelVec (fieldTable w) w n rows
    let vf : Fin n → BinaryField w := fun col => fieldOfBits (𝔅 (by omega : w ≠ 0)) (v.getD col [])
    v.length = n ∧
    (∀ x ∈ v, x.length = w) ∧
    (∀ a ∈ rows, (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col [])) ⬝ᵥ vf = 0) ∧
    ((∃ u : Fin n → BinaryField w, u ≠ 0 ∧
        ∀ a ∈ rows, (fun col : Fin n => fieldOfBits (𝔅 (by omega)) (a.getD col [])) ⬝ᵥ u = 0) →
      vf ≠ 0) := by
  have hw0 : w ≠ 0 := by omega
  let A : Matrix (Fin rows.length) (Fin n) (BinaryField w) :=
    fun r col => fieldOfBits (𝔅 hw0) ((rows[r.val]'r.isLt).getD col [])
  have hbasis_eq : basisOfLists hw0 n (bfKernelBasis (fieldTable w) w n rows) = kernelBasis A :=
    basisOfLists_bfKernelBasis hw hrows
  have hshape := basisShape_bfKernelBasis (fieldTable w) w n rows
  set B := bfKernelBasis (fieldTable w) w n rows with hB_def
  have hmem_v : (bfKernelVec (fieldTable w) w n rows).length = n ∧
      (∀ x ∈ bfKernelVec (fieldTable w) w n rows, x.length = w) := by
    unfold bfKernelVec
    dsimp only
    rw [← hB_def]
    cases hfind : B.find? fun v => !v.all (bfIsZero w) with
    | none =>
      refine ⟨by simp, fun x hx => ?_⟩
      rw [List.mem_replicate] at hx
      rw [hx.2, length_bfZero]
    | some v => exact hshape.2 v (List.mem_of_find?_eq_some hfind)
  refine ⟨hmem_v.1, hmem_v.2, ?_,
    bfKernelVec_ne_zero_of_exists hw0 (fun _ _ => rfl) hbasis_eq hshape⟩
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 ha
  have hvf_ker : ∀ i : Fin n, A ⟨r, hr⟩ ⬝ᵥ basisOfLists hw0 n B i = 0 := fun i => by
    rw [hbasis_eq]
    exact congrFun (mulVec_kernelBasis A i) ⟨r, hr⟩
  unfold bfKernelVec
  dsimp only
  rw [← hB_def]
  cases hfind : B.find? fun v => !v.all (bfIsZero w) with
  | none =>
    have h0 : (fun col : Fin n => fieldOfBits (𝔅 hw0)
        ((List.replicate n (bfZero w)).getD col [])) = 0 := by
      funext col
      simp [List.getD_eq_getElem?_getD, col.isLt, fieldOfBits_bfZero hw0]
    rw [h0, dotProduct_zero]
  | some v =>
    obtain ⟨i, hi, hv_eq⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some hfind)
    have hi_n : i < n := hshape.1 ▸ hi
    have hveq : (fun col : Fin n => fieldOfBits (𝔅 hw0) (v.getD col [])) =
        basisOfLists hw0 n B ⟨i, hi_n⟩ := by
      funext col
      simp only [basisOfLists, List.getD_eq_getElem B [] hi, hv_eq]
    rw [hveq]
    exact hvf_ker ⟨i, hi_n⟩

/-! ### 3. Closed-Form `Code.coeffWeight` in Characteristic 2 and Executable Sudan–Hensel -/

private theorem sum_pow_sub_mul_pow_eq_zero_of_ne {w : ℕ} (hw : w ≠ 0) {s t : BinaryField w}
    (hs0 : s ≠ 0) (hts : t ≠ s) :
    ∑ j ∈ Finset.Ico 1 (2 ^ w), s ^ (2 ^ w - 1 - j) * t ^ j = 0 := by
  have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
  set q := 2 ^ w
  have hq2 : 2 ≤ q := Nat.le_self_pow hw 2
  have hpow_q : t ^ q = t := by rw [← hcard]; exact FiniteField.pow_card t
  have hpow_pred : s ^ (q - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one s hs0
  have hne : t + s ≠ 0 := fun h => hts <| by
    have := congrArg (· + s) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  refine mul_left_cancel₀ hne ?_
  rw [mul_zero, Finset.mul_sum]
  have htele : ∑ j ∈ Finset.Ico 1 q, (t + s) * (s ^ (q - 1 - j) * t ^ j) =
      ∑ j ∈ Finset.Ico 1 q, (s ^ (q - 1 - j) * t ^ (j + 1) + s ^ (q - j) * t ^ j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < q := (Finset.mem_Ico.1 hj).2
    rw [show q - j = (q - 1 - j) + 1 by omega, pow_succ, pow_succ]
    ring
  rw [htele, Finset.sum_add_distrib]
  have hfirst : ∑ j ∈ Finset.Ico 1 q, s ^ (q - 1 - j) * t ^ (j + 1) =
      t ^ q + ∑ j ∈ Finset.Ico 2 q, s ^ (q - j) * t ^ j := by
    rw [show Finset.Ico 1 q = insert (q - 1) (Finset.Ico 1 (q - 1)) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul,
      Nat.sub_add_cancel (by omega)]
    congr 1
    refine Finset.sum_nbij (· + 1)
      (fun j hj => by simp only [Finset.mem_Ico] at hj ⊢; omega)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun j hj => by
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩),
          by dsimp only; omega⟩)
      (fun j hj => by simp only [Finset.mem_Ico] at hj; congr 2; omega)
  have hsecond : ∑ j ∈ Finset.Ico 1 q, s ^ (q - j) * t ^ j =
      s ^ (q - 1) * t + ∑ j ∈ Finset.Ico 2 q, s ^ (q - j) * t ^ j := by
    rw [show Finset.Ico 1 q = insert 1 (Finset.Ico 2 q) by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), pow_one]
  rw [hfirst, hsecond, hpow_q, hpow_pred, one_mul]
  set S := ∑ j ∈ Finset.Ico 2 q, s ^ (q - j) * t ^ j
  calc t + S + (t + S) = (t + t) + (S + S) := by ring
    _ = 0 := by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

private theorem eval_charTwoLagrangePoly {w : ℕ} (hw : w ≠ 0) (s t : BinaryField w) :
    (C (1 + s ^ (2 ^ w - 1)) +
        ∑ j ∈ Finset.Ico 1 (2 ^ w), C (s ^ (2 ^ w - 1 - j)) * X ^ j).eval t =
      if t = s then 1 else 0 := by
  have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
  set q := 2 ^ w with hq_def
  have hq2 : 2 ≤ q := Nat.le_self_pow hw 2
  have hpow_pred {x : BinaryField w} (hx : x ≠ 0) : x ^ (q - 1) = 1 := by
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx
  simp only [eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X]
  by_cases hs0 : s = 0
  · subst hs0
    have hsum :
        ∑ j ∈ Finset.Ico 1 q, (0 : BinaryField w) ^ (q - 1 - j) * t ^ j = t ^ (q - 1) := by
      rw [Finset.sum_eq_single (q - 1)]
      · simp
      · intro j hj hjne
        have hj_lt : j < q := (Finset.mem_Ico.1 hj).2
        rw [zero_pow (by omega), zero_mul]
      · intro hnot; exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) hnot
    rw [zero_pow (by omega : q - 1 ≠ 0), add_zero, hsum]
    by_cases ht0 : t = 0
    · subst ht0; simp [zero_pow (by omega : q - 1 ≠ 0)]
    · rw [ite_eq_right ht0, hpow_pred ht0, CharTwo.add_self_eq_zero]
  · rw [hpow_pred hs0, CharTwo.add_self_eq_zero, zero_add]
    by_cases hts : t = s
    · subst hts
      rw [ite_eq_left rfl]
      have hterm (j : ℕ) (hj : j ∈ Finset.Ico 1 q) : t ^ (q - 1 - j) * t ^ j = 1 := by
        have hj_lt : j < q := (Finset.mem_Ico.1 hj).2
        rw [← pow_add, Nat.sub_add_cancel (by omega), hpow_pred hs0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        natCast_eq_ite_charTwo]
      have heven : 2 ∣ q := by
        rw [hq_def, ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hw), pow_succ']
        exact dvd_mul_right 2 _
      simp [show (q - 1) % 2 = 1 by omega]
    · rw [ite_eq_right hts]
      exact sum_pow_sub_mul_pow_eq_zero_of_ne hw hs0 hts

/-- **Closed-form Lagrange coefficient weight over `BinaryField w`**: for every `w ≥ 1`, every
`1 ≤ k < 2 ^ w`, and every `s : BinaryField w`,
`Cslib.Code.coeffWeight k s = s ^ (2 ^ w - 1 - k)`. -/
theorem coeffWeight_eq_pow_charTwo {w : ℕ} (hw : w ≠ 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hkq : k < 2 ^ w) (s : BinaryField w) :
    Code.coeffWeight k s = s ^ (2 ^ w - 1 - k) := by
  classical
  have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
  set q := 2 ^ w
  let P : Polynomial (BinaryField w) :=
    C (1 + s ^ (q - 1)) + ∑ j ∈ Finset.Ico 1 q, C (s ^ (q - 1 - j)) * X ^ j
  have hP_deg : P.degree < #(univ : Finset (BinaryField w)) := by
    rw [Finset.card_univ, hcard]
    have _ : 0 < q := Nat.two_pow_pos w
    nat_degree
    exact Nat.le_sub_one_of_lt (Finset.mem_Ico.1 ‹_›).2
  have hP_eq : P = Lagrange.basis (univ : Finset (BinaryField w)) id s := by
    rw [Lagrange.eq_interpolate (s := univ) (v := id) (Set.injOn_id _) hP_deg,
      Lagrange.interpolate_apply, Finset.sum_eq_single s]
    · simp only [id_eq, P, q, eval_charTwoLagrangePoly hw, ↓reduceIte, map_one, one_mul]
    · intro t _ hts
      simp only [id_eq, P, q, eval_charTwoLagrangePoly hw, hts, ↓reduceIte, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [Code.coeffWeight, ← hP_eq]
  simp only [P, coeff_add, coeff_C, show k ≠ 0 by omega, ↓reduceIte, zero_add,
    finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [hjk.symm]
  · intro hnot; exact absurd (Finset.mem_Ico.2 ⟨hk1, hkq⟩) hnot

/-- Explicit ordered list of monomials `(a, b)` with `b ≤ min j D` and `a + d * b ≤ D`. -/
private def bfMonomialsUpTo (d D j : ℕ) : List (ℕ × ℕ) :=
  (List.range (min j D + 1)).flatMap fun b =>
    ((List.range (D + 1)).filter fun a => decide (a + d * b ≤ D)).map fun a => (a, b)

private theorem nodup_bfMonomialsUpTo (d D j : ℕ) : (bfMonomialsUpTo d D j).Nodup := by
  unfold bfMonomialsUpTo
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.ext_iff.1 h).1, ?_⟩
  refine List.pairwise_iff_getElem.2 fun i₁ i₂ h₁ h₂ hlt x hx₁ hx₂ => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hx₁ hx₂
  obtain ⟨a₁, -, rfl⟩ := hx₁
  obtain ⟨a₂, -, hEq⟩ := hx₂
  have hb := (Prod.ext_iff.1 hEq).2
  simp only [List.getElem_range] at hb
  omega

private theorem mem_bfMonomialsUpTo_iff {d D j : ℕ} {m : ℕ × ℕ} :
    m ∈ bfMonomialsUpTo d D j ↔ m ∈ Sudan.monomialsUpTo d D j := by
  simp only [bfMonomialsUpTo, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Sudan.monomialsUpTo, Finset.mem_filter, Sudan.mem_monomials]
  constructor
  · rintro ⟨b, hb, a, ⟨ha, hle⟩, rfl⟩
    exact ⟨⟨by omega, by omega, hle⟩, by omega⟩
  · rintro ⟨⟨ha, hbD, hle⟩, hbj⟩
    exact ⟨m.2, by omega, m.1, ⟨by omega, hle⟩, rfl⟩

/-- Evaluation rows of the Sudan interpolation linear system at `Y`-degree bound `j`. -/
private def bfSudanRows (tab : List (List (List Bool))) (w d D j : ℕ)
    (wVals : List (List Bool)) : List (List (List Bool)) :=
  let pts := BitString.enumList w
  let mons := bfMonomialsUpTo d D j
  (List.range pts.length).map fun i =>
    let xi := pts.getD i []
    let wi := wVals.getD i []
    mons.map fun ab => fieldMul tab (bfPow tab w xi ab.1) (bfPow tab w wi ab.2)

/-- Candidate Sudan interpolant `(mons, coeffs)` at `Y`-degree bound `j`. -/
private def bfTryDeg (tab : List (List (List Bool))) (w d D j : ℕ)
    (wVals : List (List Bool)) : List (ℕ × ℕ) × List (List Bool) :=
  let mons := bfMonomialsUpTo d D j
  (mons, bfKernelVec tab w mons.length (bfSudanRows tab w d D j wVals))

/-- Least-`Y`-degree Sudan interpolant as `(monomials, coeffs)` over `BinaryField w`, given the
received word `wVals` ordered by `BitString.enumList w`. -/
private def bfMinDegInterpolant (tab : List (List (List Bool))) (w d D : ℕ)
    (wVals : List (List Bool)) : List (ℕ × ℕ) × List (List Bool) :=
  let ok (j : ℕ) : Bool := !(bfTryDeg tab w d D j wVals).2.all (bfIsZero w)
  match (List.range (D / d + 1)).find? ok with
  | some j => bfTryDeg tab w d D j wVals
  | none => ([], [])

/-- Evaluate the bivariate polynomial `(mons, coeffs)` at `(x, y)` over `BinaryField w`. -/
private def bfEvalBivariate (tab : List (List (List Bool))) (w : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) : List Bool :=
  BitString.listXor w ((List.range mons.length).map fun i =>
    let ab := mons.getD i (0, 0)
    fieldMul tab (coeffs.getD i []) (fieldMul tab (bfPow tab w x ab.1) (bfPow tab w y ab.2)))

/-- Evaluate `∂Q/∂Y` at `(x, y)` in characteristic 2 (`m.2 : F` is `1` iff `m.2 % 2 = 1`). -/
private def bfEvalDerivY (tab : List (List (List Bool))) (w : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) : List Bool :=
  BitString.listXor w ((List.range mons.length).map fun i =>
    let ab := mons.getD i (0, 0)
    if ab.2 % 2 = 1 then
      fieldMul tab (coeffs.getD i [])
        (fieldMul tab (bfPow tab w x ab.1) (bfPow tab w y (ab.2 - 1)))
    else bfZero w)

/-- Evaluate a univariate polynomial given by its coefficient list `hs` at `s`. -/
private def bfEvalPoly (tab : List (List (List Bool))) (w : ℕ)
    (hs : List (List Bool)) (s : List Bool) : List Bool :=
  BitString.listXor w ((List.range hs.length).map fun i =>
    fieldMul tab (hs.getD i []) (bfPow tab w s i))

/-- One Hensel-Newton step over `BinaryField w` using the exact characteristic-2 formula
`coeffWeight k s = s ^ (2 ^ w - 1 - k)`. -/
private def bfHenselStep (tab : List (List (List Bool))) (w : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ lamInv : List Bool)
    (hs : List (List Bool)) (k : ℕ) : List (List Bool) :=
  let pts := BitString.enumList w
  let num := BitString.listXor w (pts.map fun s =>
    let wt := bfPow tab w s (2 ^ w - 1 - k)
    let val := bfEvalBivariate tab w mons coeffs (bfAdd w s τ) (bfEvalPoly tab w hs s)
    fieldMul tab wt val)
  hs ++ [fieldMul tab num lamInv]

/-- Executable Hensel lifting from hint `(τ, a)` to degree `d`, evaluated at `-τ = τ`. -/
private def bfHenselValue (tab : List (List (List Bool))) (w d : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) : List Bool :=
  let lam := bfEvalDerivY tab w mons coeffs τ a
  let lamInv := fieldInv tab w lam
  let hs := (List.range d).foldl (fun acc j =>
    bfHenselStep tab w mons coeffs τ lamInv acc (j + 1)) [a]
  bfEvalPoly tab w hs τ

/-- **Executable Sudan–Hensel hint decoder over `BinaryField w`**: takes the received word `wVals`
(ordered by `BitString.enumList w`), degree `d`, weighted degree `D`, hint point `τ`, and hint
value `a`. -/
def bfHintDecode (tab : List (List (List Bool))) (w d D : ℕ)
    (wVals : List (List Bool)) (τ a : List Bool) : List Bool :=
  let mc := bfMinDegInterpolant tab w d D wVals
  bfHenselValue tab w d mc.1 mc.2 τ a

/-- Construct the bivariate polynomial in `BinaryField w[X][Y]` represented by `(mons, coeffs)`. -/
private noncomputable def polyOfList {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) : (BinaryField w)[X][Y] :=
  ∑ i : Fin mons.length,
    monomial (mons[i.val]'i.isLt).2
      (monomial (mons[i.val]'i.isLt).1 (fieldOfBits (𝔅 hw) (coeffs.getD i.val [])))

private theorem evalEval_polyOfList {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : BinaryField w) :
    (polyOfList hw mons coeffs).evalEval x y =
      ∑ i : Fin mons.length, fieldOfBits (𝔅 hw) (coeffs.getD i.val []) *
        x ^ (mons[i.val]'i.isLt).1 * y ^ (mons[i.val]'i.isLt).2 := by
  simp only [polyOfList, evalEval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [evalEval, eval_monomial, mul_assoc]

private theorem fieldOfBits_bfEvalBivariate {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) :
    fieldOfBits (𝔅 hw) (bfEvalBivariate (fieldTable w) w mons coeffs x y) =
      (polyOfList hw mons coeffs).evalEval (fieldOfBits (𝔅 hw) x) (fieldOfBits (𝔅 hw) y) := by
  rw [bfEvalBivariate, fieldOfBits_listXor, List.map_map, List.sum_map_range, evalEval_polyOfList]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem mons (0, 0) i.isLt,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw), fieldOfBits_bfPow hw, mul_assoc]

private theorem fieldOfBits_bfEvalDerivY {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) :
    fieldOfBits (𝔅 hw) (bfEvalDerivY (fieldTable w) w mons coeffs x y) =
      (derivative (polyOfList hw mons coeffs)).evalEval
        (fieldOfBits (𝔅 hw) x) (fieldOfBits (𝔅 hw) y) := by
  rw [bfEvalDerivY, fieldOfBits_listXor, List.map_map, List.sum_map_range]
  simp only [polyOfList, derivative_sum, derivative_monomial, evalEval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem mons (0, 0) i.isLt,
    evalEval, eval_monomial, eval_mul, eval_natCast, eval_pow, eval_C]
  set ab := mons[i.val]'i.isLt
  rw [natCast_eq_ite_charTwo]
  by_cases hodd : ab.2 % 2 = 1
  · simp only [hodd, ↓reduceIte, fieldOfBits_fieldMul (isMulTable_fieldTable hw),
      fieldOfBits_bfPow hw, one_mul, mul_assoc]
  · simp only [hodd, ↓reduceIte, fieldOfBits_bfZero hw, zero_mul, mul_zero]

private theorem fieldOfBits_bfEvalPoly {w : ℕ} (hw : w ≠ 0)
    (hs : List (List Bool)) (s : List Bool) :
    fieldOfBits (𝔅 hw) (bfEvalPoly (fieldTable w) w hs s) =
      ∑ i : Fin hs.length, fieldOfBits (𝔅 hw) (hs.getD i.val []) *
        (fieldOfBits (𝔅 hw) s) ^ i.val := by
  rw [bfEvalPoly, fieldOfBits_listXor, List.map_map, List.sum_map_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, fieldOfBits_fieldMul (isMulTable_fieldTable hw),
    fieldOfBits_bfPow hw]

private theorem fieldOfBits_bfHenselStep_last {w k : ℕ} (hw : 2 ≤ w) (hk : k + 1 < 2 ^ w)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool)
    {hs_k : List (List Bool)} (hlen_k : hs_k.length = k + 1)
    (hget_k : ∀ i : Fin (k + 1),
      fieldOfBits (𝔅 (by omega : w ≠ 0)) (hs_k.getD i.val []) =
        Code.henselSeq (polyOfList (by omega) mons coeffs)
          (fieldOfBits (𝔅 (by omega)) τ) (fieldOfBits (𝔅 (by omega)) a)
          ((derivative (polyOfList (by omega) mons coeffs)).evalEval
            (fieldOfBits (𝔅 (by omega)) τ) (fieldOfBits (𝔅 (by omega)) a)) i.val) :
    let hw0 : w ≠ 0 := by omega
    let lamInv := fieldInv (fieldTable w) w (bfEvalDerivY (fieldTable w) w mons coeffs τ a)
    fieldOfBits (𝔅 hw0) ((bfHenselStep (fieldTable w) w mons coeffs τ lamInv hs_k (k + 1)).getD
        (k + 1) []) =
      Code.henselSeq (polyOfList hw0 mons coeffs) (fieldOfBits (𝔅 hw0) τ)
        (fieldOfBits (𝔅 hw0) a)
        ((derivative (polyOfList hw0 mons coeffs)).evalEval
          (fieldOfBits (𝔅 hw0) τ) (fieldOfBits (𝔅 hw0) a)) (k + 1) := by
  have hw0 : w ≠ 0 := by omega
  set Q := polyOfList hw0 mons coeffs
  set τf := fieldOfBits (𝔅 hw0) τ
  set af := fieldOfBits (𝔅 hw0) a
  set lamf := (derivative Q).evalEval τf af
  have hlam : fieldOfBits (𝔅 hw0) (fieldInv (fieldTable w) w
      (bfEvalDerivY (fieldTable w) w mons coeffs τ a)) = lamf⁻¹ := by
    rw [fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0), fieldOfBits_bfEvalDerivY hw0]
  unfold bfHenselStep
  dsimp only
  rw [List.getD_eq_getElem _ [] (by simp [hlen_k]),
    List.getElem_append_right (by omega)]
  simp only [hlen_k, Nat.sub_self, List.getElem_singleton]
  rw [fieldOfBits_fieldMul (isMulTable_fieldTable hw0), hlam, fieldOfBits_listXor,
    List.map_map, Code.henselSeq, Code.henselCoeff, CharTwo.neg_eq, div_eq_mul_inv]
  congr 1
  rw [BitString.enumList_eq_map_ofFn, List.map_map,
    ← List.sum_toFinset _ (BitString.nodup_enum w)]
  have huniv : (BitString.enum w).toFinset = Finset.univ := by ext; simp
  rw [huniv]
  refine Finset.sum_equiv (BinaryField.equivBits hw0).symm (fun _ => by simp) fun s _ => ?_
  simp only [Function.comp_apply, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_bfPow hw0, fieldOfBits_bfEvalBivariate hw0, fieldOfBits_bfAdd hw0,
    fieldOfBits_bfEvalPoly hw0, fieldOfBits_ofFn hw0,
    coeffWeight_eq_pow_charTwo hw0 (by omega : 1 ≤ k + 1) hk]
  apply congrArg (_ * ·)
  apply congrArg (Q.evalEval _)
  rw [Code.eval_henselTrunc, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (finCongr hlen_k) (fun _ => by simp) fun r _ => ?_
  have hgr := hget_k (finCongr hlen_k r)
  simp only [finCongr_apply, Fin.val_cast] at hgr ⊢
  rw [hgr]
  rfl

private theorem foldl_bfHenselStep_spec {w d : ℕ} (hw : 2 ≤ w) (hd : d < 2 ^ w)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) :
    let hw0 : w ≠ 0 := by omega
    let lamInv := fieldInv (fieldTable w) w (bfEvalDerivY (fieldTable w) w mons coeffs τ a)
    let hs := (List.range d).foldl (fun acc j =>
      bfHenselStep (fieldTable w) w mons coeffs τ lamInv acc (j + 1)) [a]
    hs.length = d + 1 ∧ ∀ i : Fin (d + 1),
      fieldOfBits (𝔅 hw0) (hs.getD i.val []) =
        Code.henselSeq (polyOfList hw0 mons coeffs) (fieldOfBits (𝔅 hw0) τ)
          (fieldOfBits (𝔅 hw0) a)
          ((derivative (polyOfList hw0 mons coeffs)).evalEval
            (fieldOfBits (𝔅 hw0) τ) (fieldOfBits (𝔅 hw0) a)) i.val := by
  have hw0 : w ≠ 0 := by omega
  let lamInv := fieldInv (fieldTable w) w (bfEvalDerivY (fieldTable w) w mons coeffs τ a)
  induction d with
  | zero => exact ⟨rfl, fun _ => by simp [Code.henselSeq]⟩
  | succ k ih =>
    obtain ⟨hlen_k, hget_k⟩ := ih (by omega)
    set hs_k := (List.range k).foldl (fun acc j =>
      bfHenselStep (fieldTable w) w mons coeffs τ lamInv acc (j + 1)) [a]
    have hstep_eq : (List.range (k + 1)).foldl (fun acc j =>
        bfHenselStep (fieldTable w) w mons coeffs τ lamInv acc (j + 1)) [a] =
        bfHenselStep (fieldTable w) w mons coeffs τ lamInv hs_k (k + 1) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hstep_eq]
    refine ⟨by simp [bfHenselStep, hlen_k], fun i => ?_⟩
    by_cases hilast : i.val < k + 1
    · have hlt_len : i.val < hs_k.length := hlen_k.symm ▸ hilast
      unfold bfHenselStep
      rw [List.getD_eq_getElem _ [] (by simp [hlen_k]; omega),
        List.getElem_append_left hlt_len, ← List.getD_eq_getElem hs_k [] hlt_len]
      exact hget_k ⟨i.val, hilast⟩
    · have hi_eq : i.val = k + 1 := by omega
      rw [hi_eq]
      exact fieldOfBits_bfHenselStep_last hw hd mons coeffs τ a hlen_k hget_k

private theorem fieldOfBits_bfHenselValue {w d : ℕ} (hw : 2 ≤ w) (hd : d < 2 ^ w)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) :
    fieldOfBits (𝔅 (by omega : w ≠ 0)) (bfHenselValue (fieldTable w) w d mons coeffs τ a) =
      Code.henselValue (polyOfList (by omega) mons coeffs)
        (fieldOfBits (𝔅 (by omega)) τ) (fieldOfBits (𝔅 (by omega)) a) d := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hlen_d, hget_d⟩ := foldl_bfHenselStep_spec hw hd mons coeffs τ a
  unfold bfHenselValue
  dsimp only
  rw [fieldOfBits_bfEvalPoly hw0, Code.henselValue, Code.eval_henselTrunc,
    CharTwo.neg_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (finCongr hlen_d) (fun _ => by simp) fun i _ => ?_
  have hgi := hget_d (finCongr hlen_d i)
  simp only [finCongr_apply, Fin.val_cast] at hgi ⊢
  rw [hgi]

private theorem bfSudanRows_length {tab : List (List (List Bool))} {w d D j : ℕ}
    {wVals : List (List Bool)} :
    ∀ a ∈ bfSudanRows tab w d D j wVals, a.length = (bfMonomialsUpTo d D j).length := by
  intro a ha
  simp only [bfSudanRows, List.mem_map, List.mem_range] at ha
  obtain ⟨_, -, rfl⟩ := ha
  simp

private theorem polyOfList_bfMonomialsUpTo_wd_and_deg {w d D j : ℕ} (hw0 : w ≠ 0)
    (coeffs : List (List Bool)) :
    Sudan.WeightedDegreeLE d D (polyOfList hw0 (bfMonomialsUpTo d D j) coeffs) ∧
      (polyOfList hw0 (bfMonomialsUpTo d D j) coeffs).natDegree ≤ j := by
  constructor
  · intro a b hab
    rw [polyOfList, finsetSum_coeff, finsetSum_coeff] at hab
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply] at hi
    by_cases hb : (bfMonomialsUpTo d D j)[i.val].2 = b
    · simp only [hb, ↓reduceIte, Polynomial.coeff_monomial, Finsupp.single_apply] at hi
      by_cases ha : (bfMonomialsUpTo d D j)[i.val].1 = a
      · have hmem := mem_bfMonomialsUpTo_iff.1 (List.getElem_mem i.isLt)
        rw [Sudan.monomialsUpTo, Finset.mem_filter, Sudan.mem_monomials] at hmem
        have h1 : (bfMonomialsUpTo d D j)[i.val].1 + d * (bfMonomialsUpTo d D j)[i.val].2 ≤ D :=
          hmem.1.2.2
        rwa [ha, hb] at h1
      · simp only [Ne.symm ha, ↓reduceIte] at hi; exact absurd rfl hi
    · simp only [Ne.symm hb, ↓reduceIte, coeff_zero] at hi; exact absurd rfl hi
  · refine natDegree_le_iff_coeff_eq_zero.2 fun b hb => ?_
    ext a
    rw [polyOfList, finsetSum_coeff, finsetSum_coeff, coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hbi : (bfMonomialsUpTo d D j)[i.val].2 = b
    · have hmem := mem_bfMonomialsUpTo_iff.1 (List.getElem_mem i.isLt)
      rw [Sudan.monomialsUpTo, Finset.mem_filter] at hmem
      have hle : (bfMonomialsUpTo d D j)[i.val].2 ≤ j := hmem.2
      omega
    · simp only [Ne.symm hbi, ↓reduceIte, coeff_zero]

private theorem polyOfList_bfTryDeg_vanish {w d D j : ℕ} (hw : 2 ≤ w)
    (wVals : List (List Bool)) (t : BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let mc := bfTryDeg (fieldTable w) w d D j wVals
    (polyOfList hw0 mc.1 mc.2).evalEval t
      (fieldOfBits (𝔅 hw0) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])) =
      0 := by
  have hw0 : w ≠ 0 := by omega
  have hsp := bfKernelVec_spec hw (bfSudanRows_length (tab := fieldTable w) (w := w) (d := d)
    (D := D) (j := j) (wVals := wVals))
  set idx := BitString.equivFin w (BinaryField.equivBits hw0 t)
  have hmem_row :
      ((bfMonomialsUpTo d D j).map fun ab =>
        fieldMul (fieldTable w) (bfPow (fieldTable w) w ((BitString.enumList w).getD idx []) ab.1)
          (bfPow (fieldTable w) w (wVals.getD idx []) ab.2)) ∈
      bfSudanRows (fieldTable w) w d D j wVals :=
    List.mem_map.2 ⟨idx, List.mem_range.2 (by rw [BitString.length_enumList]; exact idx.isLt), rfl⟩
  have hdot := hsp.2.2.1 _ hmem_row
  dsimp only
  rw [evalEval_polyOfList]
  convert hdot using 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun col _ => ?_
  rw [List.getD_eq_getElem ((bfMonomialsUpTo d D j).map _) []
    (by simpa only [List.length_map, bfTryDeg] using col.isLt)]
  simp only [List.getElem_map, bfTryDeg, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_bfPow hw0, idx, fieldOfBits_enumList_equivFin hw0 t]
  ring

private theorem dotProduct_bfSudanRows_eq_zero_of_isInterpolant {w d D j : ℕ} (hw0 : w ≠ 0)
    (wVals : List (List Bool)) {Q₀ : (BinaryField w)[X][Y]}
    (hsupp : ∀ a b, (Q₀.coeff b).coeff a ≠ 0 → (a, b) ∈ bfMonomialsUpTo d D j)
    (hQ₀_van : ∀ t : BinaryField w,
      Q₀.evalEval t
        (fieldOfBits (𝔅 hw0) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw0 t)) []))
        = 0) :
    let mons := bfMonomialsUpTo d D j
    let u : Fin mons.length → BinaryField w := fun col =>
      (Q₀.coeff (mons[col.val]'col.isLt).2).coeff (mons[col.val]'col.isLt).1
    ∀ row ∈ bfSudanRows (fieldTable w) w d D j wVals,
      (fun col : Fin mons.length => fieldOfBits (𝔅 hw0) (row.getD col [])) ⬝ᵥ u = 0 := by
  intro mons u row hrow
  simp only [bfSudanRows, List.mem_map, List.mem_range] at hrow
  obtain ⟨idx, hidx, rfl⟩ := hrow
  set t : BinaryField w := (BinaryField.equivBits hw0).symm
    ((BitString.equivFin w).symm ⟨idx, BitString.length_enumList w ▸ hidx⟩)
  have hidx_t : (BitString.equivFin w (BinaryField.equivBits hw0 t) : ℕ) = idx := by simp [t]
  have hQ0_van : Q₀.evalEval t
      (fieldOfBits (𝔅 hw0) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])) =
      0 := hQ₀_van t
  rw [Sudan.eq_bivariateOf (M := Sudan.monomialsUpTo d D j)
    (fun a b hab => mem_bfMonomialsUpTo_iff.1 (hsupp a b hab)), Sudan.evalEval_bivariateOf]
    at hQ0_van
  rw [← hQ0_van, dotProduct]
  have htoFin : mons.toFinset = Sudan.monomialsUpTo d D j := by
    ext m
    simp [mons, mem_bfMonomialsUpTo_iff]
  rw [← htoFin, List.sum_toFinset _ (nodup_bfMonomialsUpTo d D j), ← Fin.sum_univ_getElem]
  refine Finset.sum_equiv (finCongr (List.length_map _)).symm (fun _ => by simp) fun col _ => ?_
  rw [List.getD_eq_getElem _ [] (by simp [mons])]
  simp only [List.getElem_map, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_bfPow hw0, u, finCongr_symm, finCongr_apply, Fin.val_cast]
  have hxi : fieldOfBits (𝔅 hw0) ((BitString.enumList w).getD idx []) = t := by
    rw [← hidx_t]
    exact fieldOfBits_enumList_equivFin hw0 t
  rw [hxi]
  simp only [hidx_t]
  ring

private theorem bfTryDeg_ne_zero_of_isInterpolant {w d D j : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (wVals : List (List Bool)) {Q₀ : (BinaryField w)[X][Y]}
    (hQ₀ : Sudan.IsInterpolant id (fun t =>
      fieldOfBits (𝔅 (by omega : w ≠ 0))
        (wVals.getD (BitString.equivFin w (BinaryField.equivBits (by omega) t)) [])) d D Q₀)
    (hdeg₀ : Q₀.natDegree ≤ j) :
    (!((bfTryDeg (fieldTable w) w d D j wVals).2.all (bfIsZero w))) = true := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hQ₀_nz, hQ₀_wd, hQ₀_van⟩ := hQ₀
  have hsp := bfKernelVec_spec hw (bfSudanRows_length (tab := fieldTable w) (w := w) (d := d)
    (D := D) (j := j) (wVals := wVals))
  let mons := bfMonomialsUpTo d D j
  let u : Fin mons.length → BinaryField w := fun col =>
    (Q₀.coeff (mons[col.val]'col.isLt).2).coeff (mons[col.val]'col.isLt).1
  have hsupp : ∀ a b, (Q₀.coeff b).coeff a ≠ 0 → (a, b) ∈ mons := fun a b hab => by
    rw [mem_bfMonomialsUpTo_iff, Sudan.monomialsUpTo, Finset.mem_filter, Sudan.mem_monomials]
    have hwd := hQ₀_wd a b hab
    have hble : b ≤ j :=
      (le_natDegree_of_ne_zero fun h => hab (by rw [h, coeff_zero])).trans hdeg₀
    exact ⟨⟨by omega, by nlinarith, hwd⟩, hble⟩
  have hu_nz : u ≠ 0 := by
    obtain ⟨b, hb⟩ : ∃ b, Q₀.coeff b ≠ 0 :=
      not_forall.1 fun h => hQ₀_nz (by
        ext b : 2
        simp [h b])
    obtain ⟨a, ha⟩ : ∃ a, (Q₀.coeff b).coeff a ≠ 0 :=
      not_forall.1 fun h => hb (by
        ext a
        simp [h a])
    obtain ⟨col, hcol, hcol_eq⟩ := List.mem_iff_getElem.1 (hsupp a b ha)
    intro hu0
    have := congrFun hu0 ⟨col, hcol⟩
    simp only [u, hcol_eq, Pi.zero_apply] at this
    exact ha this
  have hu_ker := dotProduct_bfSudanRows_eq_zero_of_isInterpolant hw0 wVals hsupp hQ₀_van
  have hvf_nz := hsp.2.2.2 ⟨u, hu_nz, hu_ker⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hall
  apply hvf_nz
  funext col
  have hcol_lt : col.val < (bfTryDeg (fieldTable w) w d D j wVals).2.length :=
    hsp.1.symm ▸ col.isLt
  change fieldOfBits (𝔅 hw0) ((bfTryDeg (fieldTable w) w d D j wVals).2.getD col []) = 0
  rw [List.getD_eq_getElem _ [] hcol_lt]
  exact (bfIsZero_eq_true_iff hw0 _).1 (List.all_eq_true.1 hall _ (List.getElem_mem hcol_lt))

private theorem polyOfList_ne_zero_of_not_all_bfIsZero {w d D j : ℕ} (hw0 : w ≠ 0)
    {coeffs : List (List Bool)} (hlen : coeffs.length = (bfMonomialsUpTo d D j).length)
    (hnz : (!(coeffs.all (bfIsZero w))) = true) :
    polyOfList hw0 (bfMonomialsUpTo d D j) coeffs ≠ 0 := by
  intro hQ0
  have hall : coeffs.all (bfIsZero w) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨col, hcol, rfl⟩ := List.mem_iff_getElem.1 hx
    have hcol_m : col < (bfMonomialsUpTo d D j).length := hlen ▸ hcol
    have hcoeff0 : (((polyOfList hw0 (bfMonomialsUpTo d D j) coeffs).coeff
        ((bfMonomialsUpTo d D j)[col]'hcol_m).2).coeff
        ((bfMonomialsUpTo d D j)[col]'hcol_m).1) = 0 := by rw [hQ0]; simp
    rw [polyOfList, finsetSum_coeff, finsetSum_coeff] at hcoeff0
    rw [Finset.sum_eq_single ⟨col, hcol_m⟩] at hcoeff0
    · simp only [Polynomial.coeff_monomial, Finsupp.single_apply, ↓reduceIte,
        List.getD_eq_getElem _ [] hcol] at hcoeff0
      exact (bfIsZero_eq_true_iff hw0 _).2 hcoeff0
    · intro i _ hine
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
      by_cases hb : (bfMonomialsUpTo d D j)[i.val].2 = (bfMonomialsUpTo d D j)[col].2
      · simp only [hb, ↓reduceIte, Polynomial.coeff_monomial, Finsupp.single_apply]
        by_cases ha : (bfMonomialsUpTo d D j)[i.val].1 = (bfMonomialsUpTo d D j)[col].1
        · exfalso
          exact hine (Fin.ext ((List.Nodup.getElem_inj_iff (nodup_bfMonomialsUpTo d D j)).1
            (Prod.ext ha hb)))
        · simp only [Ne.symm ha, ↓reduceIte]
      · simp only [Ne.symm hb, ↓reduceIte, coeff_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp [hall] at hnz

private theorem bfMinDegInterpolant_isMinInterpolant {w d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (wVals : List (List Bool)) :
    let hw0 : w ≠ 0 := by omega
    let wf : BinaryField w → BinaryField w := fun t =>
      fieldOfBits (𝔅 hw0) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])
    let mc := bfMinDegInterpolant (fieldTable w) w d D wVals
    let Q := polyOfList hw0 mc.1 mc.2
    Sudan.IsInterpolant id wf d D Q ∧
      ∀ Q', Sudan.IsInterpolant id wf d D Q' → Q.natDegree ≤ Q'.natDegree := by
  have hw0 : w ≠ 0 := by omega
  let wf : BinaryField w → BinaryField w := fun t =>
    fieldOfBits (𝔅 hw0) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])
  obtain ⟨Q₀, hQ₀⟩ := Sudan.exists_isInterpolant id wf (by rwa [BinaryField.card hw0])
  have hQ₀_deg : Q₀.natDegree ≤ D / d :=
    (Nat.le_div_iff_mul_le hd).2 hQ₀.weightedDegree_le.natDegree_mul_le
  have hfound_isSome : ((List.range (D / d + 1)).find? fun j =>
      !(bfTryDeg (fieldTable w) w d D j wVals).2.all (bfIsZero w)).isSome :=
    List.find?_isSome.2 ⟨Q₀.natDegree, List.mem_range.2 (Nat.lt_succ_of_le hQ₀_deg),
      bfTryDeg_ne_zero_of_isInterpolant hw hd wVals hQ₀ le_rfl⟩
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.1 hfound_isSome
  have hmc_eq : bfMinDegInterpolant (fieldTable w) w d D wVals =
      bfTryDeg (fieldTable w) w d D j₀ wVals := by
    simp only [bfMinDegInterpolant, hj₀]
  have hsp := bfKernelVec_spec hw (bfSudanRows_length (tab := fieldTable w) (w := w) (d := d)
    (D := D) (j := j₀) (wVals := wVals))
  have hQ_nz : polyOfList hw0 (bfTryDeg (fieldTable w) w d D j₀ wVals).1
      (bfTryDeg (fieldTable w) w d D j₀ wVals).2 ≠ 0 :=
    polyOfList_ne_zero_of_not_all_bfIsZero hw0 hsp.1
      (List.find?_some (p := fun j =>
        !(bfTryDeg (fieldTable w) w d D j wVals).2.all (bfIsZero w)) hj₀)
  have hwd_deg := polyOfList_bfMonomialsUpTo_wd_and_deg (d := d) (D := D) (j := j₀) hw0
    (bfTryDeg (fieldTable w) w d D j₀ wVals).2
  dsimp only
  refine ⟨⟨hmc_eq ▸ hQ_nz, hmc_eq ▸ hwd_deg.1,
    fun t => hmc_eq ▸ polyOfList_bfTryDeg_vanish hw wVals t⟩, fun Q' hQ' => ?_⟩
  have hQ_le_j0 : (polyOfList hw0 (bfMinDegInterpolant (fieldTable w) w d D wVals).1
      (bfMinDegInterpolant (fieldTable w) w d D wVals).2).natDegree ≤ j₀ :=
    hmc_eq ▸ hwd_deg.2
  by_contra hlt
  push Not at hlt
  obtain ⟨_, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hj₀
  have hj_idx : idx = j₀ := by simpa [List.getElem_range] using hidx_eq
  have hp := hprev Q'.natDegree (by omega)
  rw [List.getElem_range, Bool.not_not] at hp
  have hnz := bfTryDeg_ne_zero_of_isInterpolant hw hd wVals hQ' le_rfl
  rw [hp] at hnz
  cases hnz

/-- **Executable Sudan–Hensel hint decoding is correct at all but at most `D - d` hint points.** -/
theorem card_bfHintDecode_ne_le {w d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (hD : D < 2 ^ w)
    (wVals : List (List Bool)) {P : (BinaryField w)[X]} (hP : P.natDegree ≤ d)
    (hagree : D < #{t : BinaryField w |
      P.eval t = fieldOfBits (𝔅 (by omega : w ≠ 0))
        (wVals.getD (BitString.equivFin w (BinaryField.equivBits (by omega) t)) [])}) :
    #{τ : BinaryField w |
      fieldOfBits (𝔅 (by omega : w ≠ 0))
        (bfHintDecode (fieldTable w) w d D wVals
          (List.ofFn (BinaryField.equivBits (by omega) τ))
          (List.ofFn (BinaryField.equivBits (by omega) (P.eval τ)))) ≠ P.eval 0} ≤ D - d := by
  classical
  have hw0 : w ≠ 0 := by omega
  set mc := bfMinDegInterpolant (fieldTable w) w d D wVals with hmc_def
  set Q := polyOfList hw0 mc.1 mc.2 with hQ_def
  obtain ⟨hQ_interp, hQ_min⟩ := bfMinDegInterpolant_isMinInterpolant hw hd hn wVals
  rw [← hmc_def, ← hQ_def] at hQ_interp hQ_min
  obtain ⟨S, hQS, hS0, hSdeg⟩ := Sudan.exists_eq_mul_eval_ne_zero Function.injective_id
    hQ_interp hQ_min hP hagree
  have hQP : Q.eval P = 0 := by
    rw [hQS, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hd_lt : d < 2 ^ w := by
    have h1 : d ≤ D := by
      by_contra hgt
      push Not at hgt
      have hmon : #(Sudan.monomials d D) ≤ D + 1 := by
        refine (Finset.card_le_card (t := (Finset.range (D + 1)).image fun a => (a, 0))
            fun ab hab => ?_).trans (Finset.card_image_le.trans (by simp))
        obtain ⟨ha, -, hle⟩ := Sudan.mem_monomials.1 hab
        have hb0 : ab.2 = 0 := by nlinarith
        exact Finset.mem_image.2 ⟨ab.1, Finset.mem_range.2 (by omega), Prod.ext rfl hb0.symm⟩
      omega
    omega
  refine (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hS0 fun τ hτ => ?_).trans hSdeg
  by_contra hne
  have hlam : (derivative Q).evalEval τ (P.eval τ) ≠ 0 := by
    simpa only [hQS, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      evalEval_add, evalEval_mul, evalEval_sub, evalEval_X, evalEval_C, sub_self, zero_mul,
      add_zero, ← eval_eval_eq_evalEval] using hne
  have hhv := Code.henselValue_eq hQ_interp.weightedDegree_le
    (by rwa [BinaryField.card hw0]) hP hQP hlam
  have hbf : fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D wVals
      (List.ofFn (BinaryField.equivBits hw0 τ))
      (List.ofFn (BinaryField.equivBits hw0 (P.eval τ)))) = P.eval 0 := by
    unfold bfHintDecode
    dsimp only
    rw [← hmc_def, fieldOfBits_bfHenselValue hw hd_lt, fieldOfBits_ofFn hw0,
      fieldOfBits_ofFn hw0, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hhv
  exact (Finset.mem_filter.1 hτ).2 hbf

/-! ### 4. Executable Line List Decoding and Self-Correction -/

/-- **Executable Reed–Muller local line list decoder over `BinaryField w`**: queries `evalG` at
all `2 ^ w` points on the normalized line through `pt` and advice point `z`, and runs
`bfHintDecode` with hint `a` at `c = firstNonzero (z - pt)`. -/
def bfLineListDecode (tab : List (List (List Bool))) (w m d D : ℕ)
    (evalG : List (List Bool) → List Bool) (z : List (List Bool)) (a : List Bool)
    (pt : List (List Bool)) : List Bool :=
  let diff := (List.range m).map fun i => bfAdd w (z.getD i []) (pt.getD i [])
  let c := bfFirstNonzero w diff
  let cInv := fieldInv tab w c
  let v := diff.map fun x => fieldMul tab cInv x
  let wVals := (BitString.enumList w).map fun t =>
    evalG ((List.range m).map fun i => bfAdd w (pt.getD i []) (fieldMul tab t (v.getD i [])))
  bfHintDecode tab w d D wVals c a

/-- Canonical coordinate encoding of a point `x : Fin m → BinaryField w`. -/
@[expose] noncomputable def pointToLists {w m : ℕ} (hw : w ≠ 0) (x : Fin m → BinaryField w) :
    List (List Bool) :=
  List.ofFn fun i => List.ofFn (BinaryField.equivBits hw (x i))

/-- Decode a coordinate list back to `Fin m → BinaryField w`. -/
@[expose] noncomputable def listsToPoint {w : ℕ} (m : ℕ) (hw : w ≠ 0) (xs : List (List Bool)) :
    Fin m → BinaryField w :=
  fun i => fieldOfBits (𝔅 hw) (xs.getD i [])

theorem listsToPoint_pointToLists {w m : ℕ} (hw : w ≠ 0) (x : Fin m → BinaryField w) :
    listsToPoint m hw (pointToLists hw x) = x := by
  funext i
  rw [listsToPoint, pointToLists, List.getD_eq_getElem _ [] (by simp [i.isLt]),
    List.getElem_ofFn, fieldOfBits_ofFn hw, AddEquiv.symm_apply_apply]

private theorem fieldOfBits_bfLineListDecode_eq_bfHintDecode {w m d D : ℕ} (hw : 2 ≤ w)
    (p : (Fin m → BinaryField w) → BinaryField w) (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys)
    (x z : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let c := firstNonzero (z - x)
    let v := c⁻¹ • (z - x)
    let wVals := (BitString.enumList w).map fun t =>
      evalG (pointToLists hw0 (x + fieldOfBits (𝔅 hw0) t • v))
    fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) =
      fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D wVals
        (List.ofFn (BinaryField.equivBits hw0 c))
        (List.ofFn (BinaryField.equivBits hw0 (p (x + c • v))))) := by
  intro hw0 c v wVals
  set diff := (List.range m).map fun i =>
    bfAdd w ((pointToLists hw0 z).getD i []) ((pointToLists hw0 x).getD i [])
  have hc_eq : fieldOfBits (𝔅 hw0) (bfFirstNonzero w diff) = c := by
    rw [fieldOfBits_bfFirstNonzero (m := m) hw0 (by simp [diff])]
    congr 1; funext i
    have hx_i := congrFun (listsToPoint_pointToLists hw0 x) i
    have hz_i := congrFun (listsToPoint_pointToLists hw0 z) i
    simp only [diff, List.getD_map_range _ [] i.isLt, fieldOfBits_bfAdd hw0, listsToPoint] at *
    rw [hx_i, hz_i, Pi.sub_apply, CharTwo.sub_eq_add]
  have hlen_c : (bfFirstNonzero w diff).length = w := by
    unfold bfFirstNonzero
    cases hfn : (diff.find? fun u => !bfIsZero w u) with
    | none => simp
    | some u =>
      have hu := List.mem_of_find?_eq_some hfn
      simp only [diff, List.mem_map, List.mem_range] at hu
      obtain ⟨_, -, rfl⟩ := hu
      exact length_bfAdd w _ _
  have hc_word : bfFirstNonzero w diff = List.ofFn (BinaryField.equivBits hw0 c) :=
    eq_ofFn_equivBits_of_fieldOfBits hw0 hlen_c hc_eq
  have hwVals_eq :
      ((BitString.enumList w).map fun t =>
        evalG ((List.range m).map fun i =>
          bfAdd w ((pointToLists hw0 x).getD i [])
            (fieldMul (fieldTable w) t
              ((diff.map fun u =>
                fieldMul (fieldTable w) (fieldInv (fieldTable w) w (bfFirstNonzero w diff)) u).getD
                i [])))) = wVals := by
    refine List.map_congr_left fun t _ => hevalG_ext _ _ ?_
    funext i
    rw [listsToPoint_pointToLists hw0]
    have hx_i : fieldOfBits (𝔅 hw0) ((pointToLists hw0 x).getD i []) = x i :=
      congrFun (listsToPoint_pointToLists hw0 x) i
    have hz_i : fieldOfBits (𝔅 hw0) ((pointToLists hw0 z).getD i []) = z i :=
      congrFun (listsToPoint_pointToLists hw0 z) i
    have hget_v : (diff.map fun u =>
          fieldMul (fieldTable w) (fieldInv (fieldTable w) w (bfFirstNonzero w diff)) u).getD i [] =
        fieldMul (fieldTable w) (fieldInv (fieldTable w) w (bfFirstNonzero w diff))
          (bfAdd w ((pointToLists hw0 z).getD i []) ((pointToLists hw0 x).getD i [])) := by
      rw [List.getD_eq_getElem _ [] (by simp [diff, i.isLt]), List.getElem_map]
      simp only [diff, List.getElem_map, List.getElem_range]
    simp only [listsToPoint, List.getD_map_range _ [] i.isLt, fieldOfBits_bfAdd hw0,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw0), hget_v,
      fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0),
      hc_eq, hx_i, hz_i, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      CharTwo.sub_eq_add, v]
  have hxcv : x + c • v = z := by simp only [c, v, firstNonzero_smul_inv_smul, add_sub_cancel]
  unfold bfLineListDecode
  dsimp only
  change fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D _ (bfFirstNonzero w diff) _) = _
  rw [hwVals_eq, hc_word, hxcv]

private theorem card_normDirs_le {w m : ℕ} (hw0 : w ≠ 0) :
    (#(univ.filter fun v : Fin m → BinaryField w => firstNonzero v = 1) : ℝ) ≤
      ((2 ^ w : ℝ) ^ m - 1) / ((2 ^ w : ℝ) - 1) := by
  classical
  let F := BinaryField w
  let normDirs : Finset (Fin m → F) := univ.filter fun v => firstNonzero v = 1
  have h1 : #normDirs * (Fintype.card F - 1) ≤ Fintype.card F ^ m - 1 := by
    have h := card_le_card_of_injOn (s := normDirs ×ˢ (univ.erase (0 : F)))
      (t := (univ : Finset (Fin m → F)).erase 0) (fun vc => vc.2 • vc.1)
      (fun vc hvc => by
        simp only [coe_product, Set.mem_prod, mem_coe, normDirs, mem_filter, mem_univ, true_and,
          mem_erase, ne_eq, and_true] at hvc ⊢
        exact fun h0 => (smul_eq_zero.1 h0).elim hvc.2 fun h0 =>
          one_ne_zero (hvc.1.symm.trans (firstNonzero_eq_zero_iff.2 h0)))
      (fun vc hvc vc' hvc' heq => by
        simp only [coe_product, Set.mem_prod, mem_coe, normDirs, mem_filter, mem_univ, true_and,
          mem_erase, ne_eq, and_true] at hvc hvc' heq
        have hc : vc.2 = vc'.2 := by
          simpa only [firstNonzero_smul, hvc.1, hvc'.1, mul_one] using congrArg firstNonzero heq
        rw [hc] at heq
        exact Prod.ext (smul_right_injective _ hvc'.2 heq) hc)
    rwa [card_product, card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ,
      card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [BinaryField.card hw0] at h1
  have h2w : (1 : ℝ) < 2 ^ w := by exact_mod_cast Nat.one_lt_two_pow hw0
  rw [le_div_iff₀ (sub_pos.2 h2w)]
  have h1R : (#normDirs : ℝ) * ((2 ^ w - 1 : ℕ) : ℝ) ≤ ((2 ^ w) ^ m - 1 : ℕ) := by
    exact_mod_cast h1
  rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub (Nat.one_le_pow _ _ (by positivity))] at h1R
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h1R

private theorem card_goodLine_bfLineListDecode_ne_le {w m d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (hDq : D < 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys)
    (x : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let A : Finset (Fin m → BinaryField w) :=
      {y | fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y)) = p y}
    #{z : Fin m → BinaryField w | z ≠ x ∧ D < lineAgree A x (z - x) ∧
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x} ≤
      #(univ.filter fun v : Fin m → BinaryField w => firstNonzero v = 1) * (D - d) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let F := BinaryField w
  let A : Finset (Fin m → F) := {y | fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y)) = p y}
  let normDirs : Finset (Fin m → F) := univ.filter fun v => firstNonzero v = 1
  let bad (v : Fin m → F) : Finset F :=
    {τ | fieldOfBits (𝔅 hw0) (bfHintDecode (fieldTable w) w d D
      ((BitString.enumList w).map fun t =>
        evalG (pointToLists hw0 (x + fieldOfBits (𝔅 hw0) t • v)))
      (List.ofFn (BinaryField.equivBits hw0 τ))
      (List.ofFn (BinaryField.equivBits hw0 (p (x + τ • v))))) ≠ p x}
  calc _ ≤ #((normDirs.filter fun v => D < lineAgree A x v).sigma bad) := by
        refine card_le_card_of_injOn
          (fun z => ⟨(firstNonzero (z - x))⁻¹ • (z - x), firstNonzero (z - x)⟩)
          (fun z hz => ?_) (fun z _ z' _ heq => ?_)
        · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
          obtain ⟨hne, hD, hdec⟩ := hz
          have hl : firstNonzero (z - x) ≠ 0 :=
            firstNonzero_eq_zero_iff.not.2 (sub_ne_zero.2 hne)
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, normDirs, mem_univ,
            true_and, bad]
          rw [fieldOfBits_bfLineListDecode_eq_bfHintDecode hw p evalG hevalG_ext x z] at hdec
          exact ⟨⟨by rw [firstNonzero_smul, inv_mul_cancel₀ hl],
            by rwa [lineAgree_smul A _ _ (inv_ne_zero hl)]⟩, hdec⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rw [← sub_left_inj (a := x), ← firstNonzero_smul_inv_smul (u := z - x),
            heq.1, heq.2, firstNonzero_smul_inv_smul]
    _ = ∑ v ∈ normDirs.filter fun v => D < lineAgree A x v, #(bad v) := card_sigma _ _
    _ ≤ ∑ _v ∈ normDirs.filter fun v => D < lineAgree A x v, (D - d) := by
        refine Finset.sum_le_sum fun v hv => ?_
        obtain ⟨P, hPdeg, hPeval⟩ := exists_natDegree_le_eval_eq_of_mem_reedMuller hp x v
        have hpx : p x = P.eval 0 := by rw [hPeval, zero_smul, add_zero]
        have heq_set : #{t : F | P.eval t = fieldOfBits (𝔅 hw0)
            (((BitString.enumList w).map fun s =>
              evalG (pointToLists hw0 (x + fieldOfBits (𝔅 hw0) s • v))).getD
              (BitString.equivFin w (BinaryField.equivBits hw0 t)) [])} = lineAgree A x v := by
          refine congrArg Finset.card (Finset.ext fun t => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
          set idx := BitString.equivFin w (BinaryField.equivBits hw0 t)
          have hidx : (idx : ℕ) < (BitString.enumList w).length := by
            rw [BitString.length_enumList]; exact idx.isLt
          rw [List.getD_eq_getElem _ [] (by simp), List.getElem_map,
            ← List.getD_eq_getElem (BitString.enumList w) [] hidx,
            fieldOfBits_enumList_equivFin hw0 t, hPeval, eq_comm]
        have hcard_bd := card_bfHintDecode_ne_le hw hd hn hDq _ hPdeg
          (heq_set.symm ▸ (Finset.mem_filter.1 hv).2)
        simpa only [bad, hPeval, hpx] using hcard_bd
    _ ≤ #normDirs * (D - d) := by
        rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_filter_le _ _)

private theorem card_filter_bfLineListDecode_ne_pt_le {w m d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (hDq : D < 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys)
    (x : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let g : (Fin m → BinaryField w) → BinaryField w :=
      fun y => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y))
    let A : Finset (Fin m → BinaryField w) := {y | g y = p y}
    let normDirs : Finset (Fin m → BinaryField w) := univ.filter fun v => firstNonzero v = 1
    #{z : Fin m → BinaryField w |
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x} ≤
      1 + #{u : Fin m → BinaryField w | u ≠ 0 ∧ (lineAgree A x u : ℝ) ≤ (D : ℝ)} +
        #normDirs * (D - d) := by
  classical
  intro hw0 g A normDirs
  have hsub : ({z : Fin m → BinaryField w |
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x} : Finset _) ⊆
      ({x} : Finset _) ∪ ({z | z ≠ x ∧ lineAgree A x (z - x) ≤ D} : Finset _) ∪
        ({z | z ≠ x ∧ D < lineAgree A x (z - x) ∧
          fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
            (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
            (pointToLists hw0 x)) ≠ p x} : Finset _) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton, ← not_le] at hz ⊢
    tauto
  have hshift : #{z : Fin m → BinaryField w | z ≠ x ∧ lineAgree A x (z - x) ≤ D} =
      #{u : Fin m → BinaryField w | u ≠ 0 ∧ (lineAgree A x u : ℝ) ≤ (D : ℝ)} := by
    simp only [card_eq_sum_ones, sum_filter]
    exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => by
      simp [Equiv.subRight_apply, sub_ne_zero]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans_eq (by rw [card_singleton, hshift]))
    (card_goodLine_bfLineListDecode_ne_le hw hd hn hDq hp evalG hevalG_ext x)))

/-- **Expected error of `bfLineListDecode` over random advice points `z`**: exact analogue of
`LocalListDecoding.sum_card_filter_lineListDecode_ne_le` for the executable decoder. -/
theorem sum_card_filter_bfLineListDecode_ne_le {w m d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (hDq : D < 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys : List (List Bool),
      listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys → evalG xs = evalG ys) :
    let hw0 : w ≠ 0 := by omega
    let g : (Fin m → BinaryField w) → BinaryField w :=
      fun x => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 x))
    (∑ z : Fin m → BinaryField w,
      #{x : Fin m → BinaryField w |
        fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
          (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
          (pointToLists hw0 x)) ≠ p x} : ℝ) ≤
      (2 ^ w : ℝ) ^ m +
        #{xu : (Fin m → BinaryField w) × (Fin m → BinaryField w) |
          xu.2 ≠ 0 ∧ (lineAgree {y | g y = p y} xu.1 xu.2 : ℝ) ≤ (D : ℝ)} +
        (2 ^ w : ℝ) ^ m * (((2 ^ w : ℝ) ^ m - 1) / ((2 ^ w : ℝ) - 1) * (D - d : ℕ)) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let F := BinaryField w
  let g : (Fin m → F) → F := fun x => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 x))
  let A : Finset (Fin m → F) := {y | g y = p y}
  let normDirs : Finset (Fin m → F) := univ.filter fun v => firstNonzero v = 1
  have hswap : (∑ z : Fin m → F, #{x : Fin m → F |
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x}) =
      ∑ x : Fin m → F, #{z : Fin m → F |
        fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
          (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
          (pointToLists hw0 x)) ≠ p x} := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hS₂ : (∑ x : Fin m → F, #{u : Fin m → F | u ≠ 0 ∧ (lineAgree A x u : ℝ) ≤ (D : ℝ)}) =
      #{xu : (Fin m → F) × (Fin m → F) | xu.2 ≠ 0 ∧ (lineAgree A xu.1 xu.2 : ℝ) ≤ (D : ℝ)} := by
    simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have htot : (∑ z : Fin m → F, #{x : Fin m → F |
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x}) ≤
      (2 ^ w) ^ m + #{xu : (Fin m → F) × (Fin m → F) |
        xu.2 ≠ 0 ∧ (lineAgree A xu.1 xu.2 : ℝ) ≤ (D : ℝ)} +
      (2 ^ w) ^ m * (#normDirs * (D - d)) := by
    rw [hswap]
    refine (Finset.sum_le_sum fun x _ =>
      show #{z : Fin m → F |
          fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
            (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
            (pointToLists hw0 x)) ≠ p x} ≤
        1 + #{u : Fin m → F | u ≠ 0 ∧ (lineAgree A x u : ℝ) ≤ (D : ℝ)} +
          #normDirs * (D - d) from
        card_filter_bfLineListDecode_ne_pt_le hw hd hn hDq hp evalG hevalG_ext x).trans ?_
    simp only [F, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, BinaryField.card hw0, smul_eq_mul, mul_one, hS₂]
    exact le_rfl
  have htotR : (∑ z : Fin m → F, (#{x : Fin m → F |
      fieldOfBits (𝔅 hw0) (bfLineListDecode (fieldTable w) w m d D evalG
        (pointToLists hw0 z) (List.ofFn (BinaryField.equivBits hw0 (p z)))
        (pointToLists hw0 x)) ≠ p x} : ℝ)) ≤
      (2 ^ w : ℝ) ^ m +
        #{xu : (Fin m → F) × (Fin m → F) | xu.2 ≠ 0 ∧ (lineAgree A xu.1 xu.2 : ℝ) ≤ (D : ℝ)} +
        (2 ^ w : ℝ) ^ m * ((#normDirs : ℝ) * (D - d : ℕ)) := by
    exact_mod_cast htot
  have hnd := card_normDirs_le (m := m) hw0
  refine htotR.trans ?_
  gcongr

/-- Canonical `d + 1` distinct nonzero coordinate nodes of `BinaryField w`. -/
private def bfNonzeroNodes (w d : ℕ) : List (List Bool) :=
  ((BitString.enumList w).filter fun x => !bfIsZero w x).take (d + 1)

/-- Executable Lagrange interpolation along a single direction `dir` through `pt` using nodes
`nodes`. -/
private def bfLagrangeDecode (tab : List (List (List Bool))) (w m : ℕ)
    (nodes : List (List Bool)) (evalG : List (List Bool) → List Bool)
    (pt dir : List (List Bool)) : List Bool :=
  BitString.listXor w (nodes.map fun ν =>
    let wt := lagrangeVal tab w nodes ν (bfZero w)
    let val := evalG ((List.range m).map fun i =>
      bfAdd w (pt.getD i []) (fieldMul tab ν (dir.getD i [])))
    fieldMul tab wt val)

/-- Strict majority element of a list of `w`-bit words, or `bfZero w` if none occurs strictly more
than half the time. -/
private def bfMajority (w : ℕ) (vals : List (List Bool)) : List Bool :=
  (vals.find? fun u => decide (vals.length / 2 < vals.count u)).getD (bfZero w)

/-- **Executable majority-of-lines Lagrange self-corrector over `BinaryField w`**. -/
def bfSelfCorrect (tab : List (List (List Bool))) (w m d : ℕ)
    (evalG : List (List Bool) → List Bool) (dirs : List (List (List Bool)))
    (pt : List (List Bool)) : List Bool :=
  let nodes := bfNonzeroNodes w d
  bfMajority w (dirs.map fun dir => bfLagrangeDecode tab w m nodes evalG pt dir)

private theorem bfMajority_eq_of_strict_majority {w : ℕ} {vals : List (List Bool)} {y : List Bool}
    (h : vals.length / 2 < vals.count y) : bfMajority w vals = y := by
  have hy_mem : y ∈ vals := List.count_pos_iff.1 (by omega)
  have hsome : (vals.find? fun u => decide (vals.length / 2 < vals.count u)).isSome :=
    List.find?_isSome.2 ⟨y, hy_mem, decide_eq_true h⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
  have hu_gt : vals.length / 2 < vals.count u :=
    of_decide_eq_true (List.find?_some (p := fun z => decide (vals.length / 2 < vals.count z)) hu)
  have hu_eq : u = y := by
    by_contra hne
    have hdisj : ∀ l : List (List Bool),
        l.count u + l.count y = l.countP (fun z => decide (z = u ∨ z = y)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.count_cons, List.count_cons, List.countP_cons]
        by_cases hau : a = u
        · subst hau
          have h1 : (a == a) = true := beq_self_eq_true a
          have h2 : (a == y) = false := beq_false_of_ne hne
          have h3 : decide (a = a ∨ a = y) = true := decide_eq_true (Or.inl rfl)
          rw [h1, h2, h3]
          simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          omega
        · by_cases hay : a = y
          · subst hay
            have h1 : (a == u) = false := beq_false_of_ne (Ne.symm hne)
            have h2 : (a == a) = true := beq_self_eq_true a
            have h3 : decide (a = u ∨ a = a) = true := decide_eq_true (Or.inr rfl)
            rw [h1, h2, h3]
            simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
            omega
          · have h1 : (a == u) = false := beq_false_of_ne hau
            have h2 : (a == y) = false := beq_false_of_ne hay
            have h3 : decide (a = u ∨ a = y) = false :=
              decide_eq_false (not_or.2 ⟨hau, hay⟩)
            rw [h1, h2, h3]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            exact ih
    have hsum : vals.count u + vals.count y ≤ vals.length := by
      rw [hdisj vals]
      exact List.countP_le_length
    omega
  simp only [bfMajority, hu, Option.getD_some, hu_eq]

/-- Decode a `k`-bit block of a random string as a direction in `(BinaryField w)^m`. -/
@[expose] def bitsToPoint (w m : ℕ) (bs : List Bool) : List (List Bool) :=
  (List.range m).map fun i => BitString.listBlock w bs i

private theorem length_filter_nonzero_enumList {w : ℕ} (hw0 : w ≠ 0) :
    ((BitString.enumList w).filter fun u => !bfIsZero w u).length = 2 ^ w - 1 := by
  classical
  rw [BitString.enumList_eq_map_ofFn, List.filter_map, List.length_map]
  have hcard : ((BitString.enum w).filter fun u => !bfIsZero w (List.ofFn u)).length =
      #(Finset.univ.erase (0 : BinaryField w)) := by
    rw [← List.toFinset_card_of_nodup ((BitString.nodup_enum w).filter _)]
    refine Finset.card_nbij' (fun u => (BinaryField.equivBits hw0).symm u)
      (fun a => BinaryField.equivBits hw0 a) (fun u hu => ?_) (fun a ha => ?_)
      (fun u _ => AddEquiv.apply_symm_apply _ u) (fun a _ => AddEquiv.symm_apply_apply _ a)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, BitString.mem_enum, true_and,
        Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
      intro h0
      have : fieldOfBits (𝔅 hw0) (List.ofFn u) = 0 := by rw [fieldOfBits_ofFn hw0, h0]
      rw [(bfIsZero_eq_true_iff hw0 _).2 this] at hu
      simp at hu
    · simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, List.mem_toFinset,
        List.mem_filter, BitString.mem_enum, true_and] at ha ⊢
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro h0
      have := (bfIsZero_eq_true_iff hw0 _).1 h0
      rw [fieldOfBits_ofFn hw0, AddEquiv.symm_apply_apply] at this
      exact ha this
  change ((BitString.enum w).filter fun u => !bfIsZero w (List.ofFn u)).length = 2 ^ w - 1
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, BinaryField.card hw0]

private theorem fieldOfBits_lagrangeNum_bfNodes {w d : ℕ} (hw0 : w ≠ 0)
    {nodes : List (List Bool)} (hnodes_len : nodes.length = d + 1) (hnodes_nodup : nodes.Nodup)
    (i : Fin (d + 1)) (t : List Bool) :
    fieldOfBits (𝔅 hw0)
      (lagrangeNum (fieldTable w) w nodes (nodes[i.val]'(hnodes_len.symm ▸ i.isLt)) t) =
      ∏ j ∈ Finset.univ.erase i,
        (fieldOfBits (𝔅 hw0) t -
          fieldOfBits (𝔅 hw0) (nodes[j.val]'(hnodes_len.symm ▸ j.isLt))) := by
  classical
  have hi_n : i.val < nodes.length := hnodes_len.symm ▸ i.isLt
  rw [lagrangeNum, fieldOfBits_foldl_ite (isMulTable_fieldTable hw0) (· = nodes[i.val]'hi_n),
    fieldOfBits_one hw0, one_mul, ← List.prod_toFinset _ (hnodes_nodup.filter _)]
  refine Finset.prod_nbij'
    (fun u => if hu : u ∈ nodes then
      ⟨nodes.idxOf u, hnodes_len ▸ List.idxOf_lt_length_of_mem hu⟩ else ⟨0, Nat.succ_pos d⟩)
    (fun j => nodes[j.val]'(hnodes_len.symm ▸ j.isLt)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
      decide_eq_false_iff_not, Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢
    rw [dite_eq_left hu.1]
    intro hEq
    apply hu.2
    have hval := congrArg Fin.val hEq
    have hlt := List.idxOf_lt_length_of_mem hu.1
    rw [← List.getElem_idxOf hlt]
    congr 1
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true,
      List.mem_toFinset, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hj ⊢
    exact ⟨List.getElem_mem _,
      fun heq => hj (Fin.ext ((List.Nodup.getElem_inj_iff hnodes_nodup).1 heq))⟩
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter] at hu
    rw [dite_eq_left hu.1]
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hu.1)
  · intro j _
    have hj_mem : nodes[j.val]'(hnodes_len.symm ▸ j.isLt) ∈ nodes := List.getElem_mem _
    rw [dite_eq_left hj_mem]
    ext
    exact hnodes_nodup.idxOf_getElem _ (hnodes_len.symm ▸ j.isLt)
  · intro u hu
    simp only [List.mem_toFinset, List.mem_filter] at hu
    rw [dite_eq_left hu.1, fieldOfBits_listXor]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      CharTwo.sub_eq_add]
    change fieldOfBits (𝔅 hw0) t + fieldOfBits (𝔅 hw0) u =
      fieldOfBits (𝔅 hw0) t +
        fieldOfBits (𝔅 hw0) (nodes[nodes.idxOf u]'(List.idxOf_lt_length_of_mem hu.1))
    rw [List.getElem_idxOf]

private theorem fieldOfBits_bfLagrangeDecode {w m d : ℕ} (hw : 2 ≤ w) (hd : d + 2 ≤ 2 ^ w)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys) :
    let hw0 : w ≠ 0 := by omega
    ∃ ν : Fin (d + 1) ↪ BinaryField w, (∀ i, ν i ≠ 0) ∧
      ∀ x v : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x) (pointToLists hw0 v)) =
        Code.lagrangeDecode ν (fun y => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y))) x v := by
  classical
  have hw0 : w ≠ 0 := by omega
  set nodes := bfNonzeroNodes w d with hnodes_def
  have hnodes_len : nodes.length = d + 1 := by
    rw [hnodes_def, bfNonzeroNodes, List.length_take, length_filter_nonzero_enumList hw0,
      min_eq_left (by omega)]
  have hnodes_nodup : nodes.Nodup := ((BitString.nodup_enumList w).filter _).take
  have hnodes_sub : ∀ u ∈ nodes, u.length = w ∧ fieldOfBits (𝔅 hw0) u ≠ 0 := fun u hu => by
    have hm := List.mem_filter.1 (List.mem_of_mem_take hu)
    refine ⟨BitString.mem_enumList.1 hm.1, fun h0 => ?_⟩
    have := (bfIsZero_eq_true_iff hw0 u).2 h0
    simp [this] at hm
  let ν : Fin (d + 1) ↪ BinaryField w :=
    ⟨fun i => fieldOfBits (𝔅 hw0) (nodes[i.val]'(hnodes_len.symm ▸ i.isLt)), fun i j hij => by
      have hi : i.val < nodes.length := by omega
      have hj : j.val < nodes.length := by omega
      have heq_w : nodes[i.val]'hi = nodes[j.val]'hj :=
        (eq_ofFn_equivBits_of_fieldOfBits hw0 (hnodes_sub _ (List.getElem_mem hi)).1 hij).trans
          (eq_ofFn_equivBits_of_fieldOfBits hw0 (hnodes_sub _ (List.getElem_mem hj)).1 rfl).symm
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnodes_nodup).1 heq_w)⟩
  refine ⟨ν, fun i => (hnodes_sub _ (List.getElem_mem (hnodes_len.symm ▸ i.isLt))).2,
    fun x v => ?_⟩
  rw [bfLagrangeDecode, fieldOfBits_listXor, List.map_map, ← Fin.sum_univ_getElem,
    Code.lagrangeDecode]
  refine Finset.sum_equiv (finCongr (by simp [hnodes_len])) (fun _ => by simp) fun i _ => ?_
  set i' : Fin (d + 1) := finCongr (by simp [hnodes_len]) i
  simp only [List.getElem_map, Function.comp_apply,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw0)]
  congr 1
  · change fieldOfBits (𝔅 hw0) (lagrangeVal (fieldTable w) w nodes
        (nodes[i'.val]'(hnodes_len.symm ▸ i'.isLt)) (bfZero w)) = Code.lagrangeWeight ν i'
    rw [lagrangeVal, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
      fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0),
      fieldOfBits_lagrangeNum_bfNodes hw0 hnodes_len hnodes_nodup i',
      fieldOfBits_lagrangeNum_bfNodes hw0 hnodes_len hnodes_nodup i',
      fieldOfBits_bfZero hw0, Code.lagrangeWeight, Lagrange.eval_basis,
      Finset.prod_div_distrib, div_eq_mul_inv]
    rfl
  · congr 1
    refine hevalG_ext _ _ ?_
    funext k
    rw [listsToPoint_pointToLists hw0]
    simp only [listsToPoint, List.getD_map_range _ [] k.isLt, fieldOfBits_bfAdd hw0,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw0), Pi.add_apply, Pi.smul_apply, smul_eq_mul, ν]
    have hxk := congrFun (listsToPoint_pointToLists hw0 x) k
    have hvk := congrFun (listsToPoint_pointToLists hw0 v) k
    simp only [listsToPoint] at hxk hvk
    rw [hxk, hvk]
    rfl

private theorem bfLagrangeDecode_bitsToPoint_eq {w m d : ℕ} (hw0 : w ≠ 0)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m hw0 xs = listsToPoint m hw0 ys → evalG xs = evalG ys)
    (x : Fin m → BinaryField w) (u : BitString (m * w)) :
    let ptEquiv : BitString (m * w) ≃ (Fin m → BinaryField w) :=
      (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
    bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (pointToLists hw0 (ptEquiv u)) := by
  intro ptEquiv
  have hbits_to_pt : listsToPoint m hw0 (bitsToPoint w m (List.ofFn u)) = ptEquiv u := by
    funext i
    simp only [listsToPoint, bitsToPoint, List.getD_map_range _ [] i.isLt, BitString.listBlock_ofFn,
      fieldOfBits_ofFn hw0, ptEquiv, BitString.pointEquiv_symm_apply]
    rfl
  unfold bfLagrangeDecode
  apply congrArg (BitString.listXor w)
  refine List.map_congr_left fun _ _ => congrArg (fieldMul (fieldTable w) _) (hevalG_ext _ _ ?_)
  funext k
  simp only [listsToPoint, List.getD_map_range _ [] k.isLt, fieldOfBits_bfAdd hw0,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw0)]
  have h1 := congrFun hbits_to_pt k
  have h2 := congrFun (listsToPoint_pointToLists hw0 (ptEquiv u)) k
  simp only [listsToPoint] at h1 h2
  rw [h1, h2]

private theorem two_mul_le_three_mul_card_bfLagrangeDecode_eq {w m d : ℕ} (hw : 2 ≤ w)
    (hd : d + 2 ≤ 2 ^ w) {p : (Fin m → BinaryField w) → BinaryField w}
    (hp : p ∈ reedMuller (BinaryField w) m d) (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys)
    (herr : 3 * ((d + 1) * #{y : Fin m → BinaryField w |
      fieldOfBits (𝔅 (by omega : w ≠ 0)) (evalG (pointToLists (by omega) y)) ≠ p y}) ≤
      2 ^ (m * w))
    (x : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    2 * 2 ^ (m * w) ≤ 3 * #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 (p x))} := by
  classical
  have hw0 : w ≠ 0 := by omega
  let g : (Fin m → BinaryField w) → BinaryField w :=
    fun y => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y))
  obtain ⟨ν, hν, hlag⟩ := fieldOfBits_bfLagrangeDecode hw hd evalG hevalG_ext
  let ptEquiv : BitString (m * w) ≃ (Fin m → BinaryField w) :=
    (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
  have hbij : #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) ≠
        List.ofFn (BinaryField.equivBits hw0 (p x))} ≤
      #{v : Fin m → BinaryField w |
        fieldOfBits (𝔅 hw0) (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x) (pointToLists hw0 v)) ≠ p x} := by
    refine Finset.card_le_card_of_injOn ptEquiv (fun u hu => ?_) ptEquiv.injective.injOn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    intro hEq
    apply hu
    rw [bfLagrangeDecode_bitsToPoint_eq hw0 evalG hevalG_ext x u]
    exact eq_ofFn_equivBits_of_fieldOfBits hw0 (BitString.length_listXor w _) hEq
  have hbad_u : #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) ≠
        List.ofFn (BinaryField.equivBits hw0 (p x))} ≤
      (d + 1) * #{y : Fin m → BinaryField w | g y ≠ p y} :=
    hbij.trans (by simpa only [hlag x] using Code.card_lagrangeDecode_ne_le ν hν hp g x)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (BitString (m * w))))
    (fun u => bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
      (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
      List.ofFn (BinaryField.equivBits hw0 (p x)))
  rw [Finset.card_univ, BitString.card] at hsplit
  change #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 (p x))} +
    #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) ≠
        List.ofFn (BinaryField.equivBits hw0 (p x))} = 2 ^ (m * w) at hsplit
  dsimp only [g] at hbad_u
  omega

private theorem two_pow_mul_card_filter_bfSelfCorrect_ne_pt_le {w m d e : ℕ} (hw : 2 ≤ w)
    (hd : d + 2 ≤ 2 ^ w) {p : (Fin m → BinaryField w) → BinaryField w}
    (hp : p ∈ reedMuller (BinaryField w) m d) (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys)
    (herr : 3 * ((d + 1) * #{y : Fin m → BinaryField w |
      fieldOfBits (𝔅 (by omega : w ≠ 0)) (evalG (pointToLists (by omega) y)) ≠ p y}) ≤
      2 ^ (m * w))
    (x : Fin m → BinaryField w) :
    let hw0 : w ≠ 0 := by omega
    let R := 2 * (6 * (m * w + e + 4))
    2 ^ (m * w + e + 4) * #{r : BitString (R * (m * w)) |
      fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
        ((List.range R).map fun j =>
          bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
        (pointToLists hw0 x)) ≠ p x} ≤
      2 ^ (R * (m * w)) := by
  classical
  have hw0 : w ≠ 0 := by omega
  set R_half := 6 * (m * w + e + 4)
  set R := 2 * R_half
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := m * w)
    (e := m * w + e + 4) (R := R_half) rfl
    (fun u : BitString (m * w) =>
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 (p x)))
    (two_mul_le_three_mul_card_bfLagrangeDecode_eq hw hd hp evalG hevalG_ext herr x)
  refine (Nat.mul_le_mul_left _ (Finset.card_le_card fun r hr => ?_)).trans hmaj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  by_contra hgt
  push Not at hgt
  apply hr
  have hcount_gt :
      (((List.range R).map fun j =>
          bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j)).map
        (fun dir => bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x) dir)).length / 2 <
      (((List.range R).map fun j =>
          bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j)).map
        (fun dir => bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x) dir)).count (List.ofFn (BinaryField.equivBits hw0 (p x))) := by
    rw [List.length_map, List.length_map, List.length_range, List.map_map,
      List.count_eq_countP, List.countP_map, List.countP_range_eq_card_filter]
    rw [show R / 2 = R_half by dsimp only [R]; omega]
    convert hgt using 2
    refine Finset.filter_congr fun j _ => ?_
    simp only [Function.comp_apply, beq_iff_eq, BitString.listBlock_ofFn]
  have hbm := bfMajority_eq_of_strict_majority (w := w) hcount_gt
  unfold bfSelfCorrect
  rw [hbm, fieldOfBits_ofFn hw0, AddEquiv.symm_apply_apply]

/-- **Exponentially reliable self-correction over ALL points of `(BinaryField w)^m`**:
if `evalG` disagrees with a degree-`d` Reed–Muller codeword `p` on at most `1 / (3 * (d + 1))` of
the domain (`3 * (d + 1) * Δ ≤ 2 ^ (m * w)`), then choosing `R = 2 * (6 * (m * w + e + 4))`
independent random directions (`(R * (m * w))` random bits) makes `bfSelfCorrect` equal `p` at
**every** point `x ∈ (BinaryField w)^m` simultaneously except on at most a `2 ^ (-(e + 4))`
fraction of direction tuples. -/
theorem two_pow_mul_card_filter_bfSelfCorrect_ne_le {w m d e : ℕ} (hw : 2 ≤ w) (hd : d + 2 ≤ 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys)
    (herr : 3 * ((d + 1) * #{y : Fin m → BinaryField w |
      fieldOfBits (𝔅 (by omega : w ≠ 0)) (evalG (pointToLists (by omega) y)) ≠ p y}) ≤
      2 ^ (m * w)) :
    let hw0 : w ≠ 0 := by omega
    let R := 2 * (6 * (m * w + e + 4))
    2 ^ (e + 4) * #{r : BitString (R * (m * w)) |
      ∃ x : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
          ((List.range R).map fun j =>
            bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
          (pointToLists hw0 x)) ≠ p x} ≤
      2 ^ (R * (m * w)) := by
  classical
  have hw0 : w ≠ 0 := by omega
  set R := 2 * (6 * (m * w + e + 4))
  have hsub : Finset.univ.filter (fun r : BitString (R * (m * w)) =>
      ∃ x : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
          ((List.range R).map fun j =>
            bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
          (pointToLists hw0 x)) ≠ p x) ⊆
      Finset.univ.biUnion fun x : Fin m → BinaryField w =>
        Finset.univ.filter fun r : BitString (R * (m * w)) =>
          fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
            ((List.range R).map fun j =>
              bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
            (pointToLists hw0 x)) ≠ p x := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hr ⊢
    exact hr
  have hunion : 2 ^ (m * w + e + 4) * #{r : BitString (R * (m * w)) |
      ∃ x : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
          ((List.range R).map fun j =>
            bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
          (pointToLists hw0 x)) ≠ p x} ≤
      2 ^ (m * w) * 2 ^ (R * (m * w)) := by
    calc 2 ^ (m * w + e + 4) * _
        ≤ 2 ^ (m * w + e + 4) * ∑ x : Fin m → BinaryField w,
            #{r : BitString (R * (m * w)) |
              fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
                ((List.range R).map fun j =>
                  bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
                (pointToLists hw0 x)) ≠ p x} :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ x : Fin m → BinaryField w, 2 ^ (m * w + e + 4) *
            #{r : BitString (R * (m * w)) |
              fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
                ((List.range R).map fun j =>
                  bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
                (pointToLists hw0 x)) ≠ p x} := Finset.mul_sum ..
      _ ≤ ∑ _x : Fin m → BinaryField w, 2 ^ (R * (m * w)) :=
          Finset.sum_le_sum fun x _ =>
            two_pow_mul_card_filter_bfSelfCorrect_ne_pt_le hw hd hp evalG hevalG_ext herr x
      _ = 2 ^ (m * w) * 2 ^ (R * (m * w)) := by
          simp [Fintype.card_fin, BinaryField.card hw0, ← pow_mul, mul_comm w m]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (m * w))
  calc 2 ^ (m * w) * (2 ^ (e + 4) * _) = 2 ^ (m * w + e + 4) * _ := by
        rw [← mul_assoc, ← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (m * w) * 2 ^ (R * (m * w)) := hunion

/-! ### 5. Uniform Polynomial-Time Certificates -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Zero word is polynomial-time in unary width. -/
@[local fun_prop]
private theorem computableInPolyTime_bfZero {w : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun x => bfZero (w x)) input encBits := by
  polytime [bfZero]

/-- Unit word is polynomial-time in unary width. -/
@[local fun_prop]
private theorem computableInPolyTime_bfOne {w : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun x => bfOne (w x)) input encBits := by
  polytime [bfOne]

/-- Coordinate addition is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfAdd {w : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime a input encBits)
    (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun x => bfAdd (w x) (a x) (b x)) input encBits := by
  polytime [bfAdd]

/-- Zero test is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfIsZero {w : α → ℕ} {a : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime (fun x => bfIsZero (w x) (a x)) input encBool := by
  polytime [bfIsZero]

/-- Coordinate exponentiation is polynomial-time in the unary exponent. -/
@[local fun_prop]
private theorem computableInPolyTime_bfPow {tab : α → List (List (List Bool))} {w e : α → ℕ}
    {a : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (ha : ComputableInPolyTime a input encBits)
    (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun x => bfPow (tab x) (w x) (a x) (e x)) input encBits := by
  unfold bfPow
  have hstep : ComputableInPolyTime
      (fun q : ((List (List (List Bool)) × List Bool) × List Bool) × ℕ =>
        fieldMul q.1.1.1 q.1.2 q.1.1.2)
      (encProd (encProd (encProd encTable encBits) encBits) encUnary) encBits := by
    fun_prop
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := fun x => (tab x, a x)) (list := fun x => List.range (e x))
    (init := fun x => bfOne (w x))
    (step := fun p acc _ => fieldMul p.1 acc p.2)
    (htab.prod ha) (by fun_prop) (by fun_prop) hstep
    (fun x _ state => state.length ≤ w x + (tab x).length)
    (fun x => by simp [bfOne])
    (fun x _ _ _ _ _ => by simp)
    (size := fun x => w x + (tab x).length) (by growth_poly)
    (fun x _ state _ h => by simpa only [encBits_apply] using h)).1

/-- Coordinate dot product is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfDot {tab : α → List (List (List Bool))} {w : α → ℕ}
    {u v : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hu : ComputableInPolyTime u input (encList encBits))
    (hv : ComputableInPolyTime v input (encList encBits)) :
    ComputableInPolyTime (fun x => bfDot (tab x) (w x) (u x) (v x)) input encBits := by
  polytime [bfDot]

/-- First nonzero coordinate entry is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfFirstNonzero {w : α → ℕ} {u : α → List (List Bool)}
    (hw : ComputableInPolyTime w input encUnary)
    (hu : ComputableInPolyTime u input (encList encBits)) :
    ComputableInPolyTime (fun x => bfFirstNonzero (w x) (u x)) input encBits := by
  polytime [bfFirstNonzero]

/-- Standard unit basis is polynomial-time in unary width and dimension. -/
@[local fun_prop]
private theorem computableInPolyTime_bfIdentityBasis {w n : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => bfIdentityBasis (w x) (n x)) input encTable := by
  polytime [bfIdentityBasis]

/-- One Gaussian elimination step is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfKernelStep {tab : α → List (List (List Bool))} {w n : α → ℕ}
    {basis : α → List (List (List Bool))} {a : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hbasis : ComputableInPolyTime basis input encTable)
    (ha : ComputableInPolyTime a input (encList encBits)) :
    ComputableInPolyTime (fun x => bfKernelStep (tab x) (w x) (n x) (basis x) (a x))
      input encTable := by
  let rowVals (x : α) := (basis x).map (bfDot (tab x) (w x) (a x))
  let bodyFn (x : α) (j : ℕ) : List (List (List Bool)) :=
    let piv := (basis x).getD j []
    let betaInv := fieldInv (tab x) (w x) ((rowVals x).getD j [])
    (List.range (n x)).map fun i =>
      let coeff := fieldMul (tab x) ((rowVals x).getD i []) betaInv
      let vi := (basis x).getD i []
      (List.range (n x)).map fun col =>
        bfAdd (w x) (vi.getD col []) (fieldMul (tab x) coeff (piv.getD col []))
  have hpiv : ComputableInPolyTime
      (fun x => (List.range (n x)).find? fun i => !bfIsZero (w x) ((rowVals x).getD i []))
      input (encOption encUnary) := by polytime [rowVals]
  convert optionElimWithInput (body := bodyFn) hpiv hbasis (by polytime [bodyFn, rowVals]) using 1
  funext x
  unfold bfKernelStep
  dsimp only [rowVals, bodyFn]
  cases ((List.range (n x)).find? fun i =>
      !bfIsZero (w x) (((basis x).map (bfDot (tab x) (w x) (a x))).getD i [])) <;> rfl

/-- Encoding-length upper bound for any basis satisfying `BasisShape w n`. -/
private theorem length_encTable_of_basisShape {w n : ℕ} {B : List (List (List Bool))}
    (hB : BasisShape w n B) :
    (encTable B).length ≤ n * (2 * (n * (2 * w + 1)) + 1) := by
  refine (length_encList_le (encList encBits) B (b := n * (2 * w + 1)) fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ hB.1.le)
  have hvB := hB.2 v hv
  exact (length_encList_le encBits v (b := w) fun u hu => by
    simpa only [encBits_apply] using (hvB.2 u hu).le).trans (Nat.mul_le_mul_right _ hvB.1.le)

/-- Parameters for the Gaussian elimination kernel fold: multiplication table, field width,
and ambient dimension. -/
private structure KernelPar where
  tab : List (List (List Bool))
  width : ℕ
  dim : ℕ

private enc_structure encKernelPar : KernelPar where
  tab : encTable,
  width : encUnary,
  dim : encUnary

/-- Kernel basis computation is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfKernelBasis {tab : α → List (List (List Bool))}
    {w n : α → ℕ} {rows : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input encTable) :
    ComputableInPolyTime (fun x => bfKernelBasis (tab x) (w x) (n x) (rows x)) input encTable := by
  unfold bfKernelBasis
  have hstep : ComputableInPolyTime
      (fun q : (KernelPar × List (List (List Bool))) × List (List Bool) =>
        bfKernelStep q.1.1.tab q.1.1.width q.1.1.dim q.1.2 q.2)
      (encProd (encProd encKernelPar encTable) (encList encBits)) encTable := by
    fun_prop
  exact (foldlWith_spec (encA := encList encBits) (encL := encTable)
    (par := fun x => KernelPar.mk (tab x) (w x) (n x)) (list := rows)
    (init := fun x => bfIdentityBasis (w x) (n x))
    (step := fun p basis a => bfKernelStep p.tab p.width p.dim basis a)
    (by fun_prop) hrows (by fun_prop) hstep
    (fun x _ state => BasisShape (w x) (n x) state)
    (fun x => basisShape_bfIdentityBasis (w x) (n x))
    (fun _ _ _ _ _ h => basisShape_bfKernelStep h _)
    (size := fun x => n x * (2 * (n x * (2 * w x + 1)) + 1)) (by growth_poly)
    (fun _ _ _ _ h => length_encTable_of_basisShape h)).1

/-- Kernel vector finder is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfKernelVec {tab : α → List (List (List Bool))} {w n : α → ℕ}
    {rows : α → List (List (List Bool))}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hrows : ComputableInPolyTime rows input encTable) :
    ComputableInPolyTime (fun x => bfKernelVec (tab x) (w x) (n x) (rows x))
      input (encList encBits) := by
  have hfind : ComputableInPolyTime
      (fun x => (bfKernelBasis (tab x) (w x) (n x) (rows x)).find? fun v => !v.all (bfIsZero (w x)))
      input (encOption (encList encBits)) := by polytime
  convert optionGetDWithInput hfind
      (by polytime : ComputableInPolyTime (fun x => List.replicate (n x) (bfZero (w x)))
        input (encList encBits)) using 1
  funext x
  unfold bfKernelVec
  dsimp only
  cases ((bfKernelBasis (tab x) (w x) (n x) (rows x)).find? fun v =>
      !v.all (bfIsZero (w x))) <;> rfl

/-- Framed list of bivariate monomial exponent pairs `(a, b)` in unary. -/
private abbrev encMonomialList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encUnary encUnary)

/-- Framed input paired with a framed list of `w`-bit field coordinates. -/
abbrev encInputPoint {α : Type} (input : α ↪ List Bool) : α × List (List Bool) ↪ List Bool :=
  encProd input (encList encBits)

/-- Ordered Sudan monomial list is polynomial-time in unary parameters. -/
@[local fun_prop]
private theorem computableInPolyTime_bfMonomialsUpTo {d D j : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => bfMonomialsUpTo (d x) (D x) (j x))
      input encMonomialList := by
  polytime [bfMonomialsUpTo]

/-- Computing `2 ^ w` in unary when `2 ^ w` is polynomially bounded in input length. -/
private theorem computableInPolyTime_two_pow_of_polyBounded {w : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x)) :
    ComputableInPolyTime (fun x => 2 ^ w x) input encUnary := by
  have henum := bitsEnumList_of_polyBounded hw h2w
  have hlen : ComputableInPolyTime (fun x => (BitString.enumList (w x)).length) input encUnary := by
    polytime
  simpa only [BitString.length_enumList] using hlen

/-- Candidate Sudan interpolant at fixed `Y`-degree bound `j` is polynomial-time. -/
private theorem computableInPolyTime_bfTryDeg {tab : α → List (List (List Bool))}
    {w d D : α → ℕ} {wVals : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hwVals : ComputableInPolyTime wVals input (encList encBits)) :
    ComputableInPolyTime (fun p : α × ℕ => bfTryDeg (tab p.1) (w p.1) (d p.1) (D p.1) p.2
      (wVals p.1)) (encProd input encUnary) (encProd encMonomialList (encList encBits)) := by
  have henum := bitsEnumList_of_polyBounded hw h2w
  have _ : ComputableInPolyTime (fun p : α × ℕ => BitString.enumList (w p.1))
      (encProd input encUnary) (encList encBits) := henum.comp (fst _ _)
  unfold bfTryDeg
  refine prod (by polytime) (computableInPolyTime_bfKernelVec
    (by polytime) (by polytime) (by polytime) ?_)
  unfold bfSudanRows
  refine mapWithInput (encA := encUnary) (by polytime)
    (mapWithInput (encA := encProd encUnary encUnary) (by polytime) ?_)
  have _ : ComputableInPolyTime
      (fun q : ((α × ℕ) × ℕ) × ℕ × ℕ => BitString.enumList (w q.1.1.1))
      (encProd (encProd (encProd input encUnary) encUnary) (encProd encUnary encUnary))
      (encList encBits) := henum.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  polytime

/-- Least-`Y`-degree Sudan interpolant is polynomial-time when `2 ^ w` is polynomially bounded. -/
private theorem computableInPolyTime_bfMinDegInterpolant {tab : α → List (List (List Bool))}
    {w d D : α → ℕ} {wVals : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hwVals : ComputableInPolyTime wVals input (encList encBits)) :
    ComputableInPolyTime (fun x => bfMinDegInterpolant (tab x) (w x) (d x) (D x) (wVals x))
      input (encProd encMonomialList (encList encBits)) := by
  have htry := computableInPolyTime_bfTryDeg htab hw h2w hd hD hwVals
  have hfind : ComputableInPolyTime (fun x =>
      (List.range (D x / d x + 1)).find? fun j =>
        !(bfTryDeg (tab x) (w x) (d x) (D x) j (wVals x)).2.all (bfIsZero (w x)))
      input (encOption encUnary) := by polytime
  convert optionElimWithInput
      (body := fun x j => bfTryDeg (tab x) (w x) (d x) (D x) j (wVals x))
      hfind (const ([], [])) htry using 1
  funext x
  unfold bfMinDegInterpolant
  dsimp only
  cases ((List.range (D x / d x + 1)).find? fun j =>
      !(bfTryDeg (tab x) (w x) (d x) (D x) j (wVals x)).2.all (bfIsZero (w x))) <;> rfl

/-- Bivariate polynomial evaluation is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfEvalBivariate {tab : α → List (List (List Bool))}
    {w : α → ℕ} {mons : α → List (ℕ × ℕ)} {coeffs : α → List (List Bool)} {x y : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hmons : ComputableInPolyTime mons input encMonomialList)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encBits))
    (hx : ComputableInPolyTime x input encBits)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime
      (fun a => bfEvalBivariate (tab a) (w a) (mons a) (coeffs a) (x a) (y a))
      input encBits := by
  polytime [bfEvalBivariate]

/-- Bivariate `Y`-derivative evaluation is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfEvalDerivY {tab : α → List (List (List Bool))}
    {w : α → ℕ} {mons : α → List (ℕ × ℕ)} {coeffs : α → List (List Bool)} {x y : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hmons : ComputableInPolyTime mons input encMonomialList)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encBits))
    (hx : ComputableInPolyTime x input encBits)
    (hy : ComputableInPolyTime y input encBits) :
    ComputableInPolyTime
      (fun a => bfEvalDerivY (tab a) (w a) (mons a) (coeffs a) (x a) (y a))
      input encBits := by
  polytime [bfEvalDerivY]

/-- Univariate polynomial evaluation is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfEvalPoly {tab : α → List (List (List Bool))} {w : α → ℕ}
    {hs : α → List (List Bool)} {s : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hhs : ComputableInPolyTime hs input (encList encBits))
    (hs' : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => bfEvalPoly (tab a) (w a) (hs a) (s a)) input encBits := by
  polytime [bfEvalPoly]

/-- Parameters for the Hensel lifting fold in `computableInPolyTime_bfHenselFold`. -/
private structure HenselPar where
  tab : List (List (List Bool))
  width : ℕ
  mons : List (ℕ × ℕ)
  coeffs : List (List Bool)
  tau : List Bool
  lamInv : List Bool
  pts : List (List Bool)
  fieldSize : ℕ

private enc_structure encHenselPar : HenselPar where
  tab : encTable,
  width : encUnary,
  mons : encMonomialList,
  coeffs : (encList encBits),
  tau : encBits,
  lamInv : encBits,
  pts : (encList encBits),
  fieldSize : encUnary

/-- One Hensel lifting fold step parameterized by `HenselPar`. -/
private def bfHenselFoldStep (p : HenselPar) (acc : List (List Bool)) (j : ℕ) : List (List Bool) :=
  let num := BitString.listXor p.width (p.pts.map fun s =>
    let wt := bfPow p.tab p.width s (p.fieldSize - 1 - (j + 1))
    let val := bfEvalBivariate p.tab p.width p.mons p.coeffs
      (bfAdd p.width s p.tau) (bfEvalPoly p.tab p.width acc s)
    fieldMul p.tab wt val)
  acc ++ [fieldMul p.tab num p.lamInv]

/-- The Hensel lifting coefficient fold is polynomial-time when `2 ^ w` is polynomially bounded. -/
private theorem computableInPolyTime_bfHenselFold {par : α → HenselPar} {d : α → ℕ}
    {a : α → List Bool}
    (hpar : ComputableInPolyTime par input encHenselPar)
    (hd : ComputableInPolyTime d input encUnary)
    (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime (fun x => (List.range (d x)).foldl (bfHenselFoldStep (par x)) [a x])
      input (encList encBits) := by
  have hstep : ComputableInPolyTime
      (fun q : (HenselPar × List (List Bool)) × ℕ => bfHenselFoldStep q.1.1 q.1.2 q.2)
      (encProd (encProd encHenselPar (encList encBits)) encUnary) (encList encBits) := by
    unfold bfHenselFoldStep
    fun_prop
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (par := par) (list := fun x => List.range (d x)) (init := fun x => [a x])
    (step := bfHenselFoldStep) hpar (by fun_prop) (by fun_prop) hstep
    (fun x consumed state => state.length = consumed.length + 1 ∧
      ∀ u ∈ state, u.length ≤ (a x).length + (par x).tab.length)
    (fun x => ⟨rfl, fun u hu => by simp only [List.mem_singleton] at hu; subst hu; omega⟩)
    (fun x consumed state value _ h => by
      refine ⟨by simp [bfHenselFoldStep, h.1], fun u hu => ?_⟩
      simp only [bfHenselFoldStep, List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact h.2 u hu
      · simp)
    (size := fun x => (d x + 1) * (2 * ((a x).length + (par x).tab.length) + 1))
    (by growth_poly) (fun x consumed state hpref h => by
      have hclen : consumed.length ≤ d x := by
        simpa only [List.length_range] using hpref.length_le
      exact (length_encList_le encBits state (b := (a x).length + (par x).tab.length)
        fun u hu => by simpa only [encBits_apply] using h.2 u hu).trans
        (Nat.mul_le_mul_right _ (by omega)))).1

/-- Hensel lifting is polynomial-time when `2 ^ w` is polynomially bounded. -/
private theorem computableInPolyTime_bfHenselValue {tab : α → List (List (List Bool))}
    {w d : α → ℕ} {mons : α → List (ℕ × ℕ)} {coeffs : α → List (List Bool)}
    {τ a : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hd : ComputableInPolyTime d input encUnary)
    (hmons : ComputableInPolyTime mons input encMonomialList)
    (hcoeffs : ComputableInPolyTime coeffs input (encList encBits))
    (hτ : ComputableInPolyTime τ input encBits)
    (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime
      (fun x => bfHenselValue (tab x) (w x) (d x) (mons x) (coeffs x) (τ x) (a x))
      input encBits := by
  have henum : ComputableInPolyTime (fun x => BitString.enumList (w x)) input (encList encBits) :=
    bitsEnumList_of_polyBounded hw h2w
  have hq : ComputableInPolyTime (fun x => 2 ^ w x) input encUnary :=
    computableInPolyTime_two_pow_of_polyBounded hw h2w
  let par (x : α) : HenselPar :=
    { tab := tab x
      width := w x
      mons := mons x
      coeffs := coeffs x
      tau := τ x
      lamInv := fieldInv (tab x) (w x)
        (bfEvalDerivY (tab x) (w x) (mons x) (coeffs x) (τ x) (a x))
      pts := BitString.enumList (w x)
      fieldSize := 2 ^ w x }
  have hpar : ComputableInPolyTime par input encHenselPar := by
    dsimp only [par]
    fun_prop
  have hfold := computableInPolyTime_bfHenselFold hpar hd ha
  have hres : ComputableInPolyTime (fun x => bfEvalPoly (tab x) (w x)
      ((List.range (d x)).foldl (bfHenselFoldStep (par x)) [a x]) (τ x)) input encBits := by
    fun_prop
  convert hres using 1
  funext x
  rfl

/-- Executable Sudan–Hensel hint decoder is polynomial-time when `2 ^ w` is polynomially bounded. -/
theorem computableInPolyTime_bfHintDecode {tab : α → List (List (List Bool))}
    {w d D : α → ℕ} {wVals : α → List (List Bool)} {τ a : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hwVals : ComputableInPolyTime wVals input (encList encBits))
    (hτ : ComputableInPolyTime τ input encBits)
    (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime (fun x => bfHintDecode (tab x) (w x) (d x) (D x) (wVals x) (τ x) (a x))
      input encBits := by
  unfold bfHintDecode
  have hmc := computableInPolyTime_bfMinDegInterpolant htab hw h2w hd hD hwVals
  exact computableInPolyTime_bfHenselValue htab hw h2w hd hmc.fst' hmc.snd' hτ ha

/-- **Executable Reed–Muller line list decoder is polynomial-time**, uniformly in any oracle
`evalG` certified jointly with the input, when `2 ^ w` is polynomially bounded. -/
theorem computableInPolyTime_bfLineListDecode {tab : α → List (List (List Bool))}
    {w m d D : α → ℕ} {evalG : α → List (List Bool) → List Bool}
    {z pt : α → List (List Bool)} {a : α → List Bool}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hevalG : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (hz : ComputableInPolyTime z input (encList encBits))
    (ha : ComputableInPolyTime a input encBits)
    (hpt : ComputableInPolyTime pt input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfLineListDecode (tab x) (w x) (m x) (d x) (D x) (evalG x) (z x) (a x) (pt x))
      input encBits := by
  unfold bfLineListDecode
  have _ := bitsEnumList_of_polyBounded hw h2w
  have hc : ComputableInPolyTime
      (fun x => bfFirstNonzero (w x) ((List.range (m x)).map fun i =>
        bfAdd (w x) ((z x).getD i []) ((pt x).getD i []))) input encBits := by
    polytime
  have hwVals : ComputableInPolyTime (fun x => (BitString.enumList (w x)).map fun t =>
      evalG x ((List.range (m x)).map fun i =>
        bfAdd (w x) ((pt x).getD i []) (fieldMul (tab x) t
          ((((List.range (m x)).map fun i => bfAdd (w x) ((z x).getD i []) ((pt x).getD i [])).map
            fun u => fieldMul (tab x) (fieldInv (tab x) (w x)
              (bfFirstNonzero (w x) ((List.range (m x)).map fun i =>
                bfAdd (w x) ((z x).getD i []) ((pt x).getD i [])))) u).getD i []))))
      input (encList encBits) := by
    polytime
  exact computableInPolyTime_bfHintDecode htab hw h2w hd hD hwVals hc ha

/-- Canonical nonzero nodes are polynomial-time when `2 ^ w` is polynomially bounded. -/
private theorem computableInPolyTime_bfNonzeroNodes {w d : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun x => bfNonzeroNodes (w x) (d x)) input (encList encBits) := by
  have _ := bitsEnumList_of_polyBounded hw h2w
  polytime [bfNonzeroNodes]

/-- Executable Lagrange decoding along a direction is polynomial-time. -/
private theorem computableInPolyTime_bfLagrangeDecode {tab : α → List (List (List Bool))}
    {w m : α → ℕ} {nodes : α → List (List Bool)} {evalG : α → List (List Bool) → List Bool}
    {pt dir : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hnodes : ComputableInPolyTime nodes input (encList encBits))
    (hevalG : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (hpt : ComputableInPolyTime pt input (encList encBits))
    (hdir : ComputableInPolyTime dir input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfLagrangeDecode (tab x) (w x) (m x) (nodes x) (evalG x) (pt x) (dir x))
      input encBits := by
  polytime [bfLagrangeDecode]

/-- Strict majority over a list of bit words is polynomial-time. -/
@[local fun_prop]
private theorem computableInPolyTime_bfMajority {w : α → ℕ} {vals : α → List (List Bool)}
    (hw : ComputableInPolyTime w input encUnary)
    (hvals : ComputableInPolyTime vals input (encList encBits)) :
    ComputableInPolyTime (fun x => bfMajority (w x) (vals x)) input encBits := by
  polytime [bfMajority]

/-- **Executable Lagrange self-correction is polynomial-time**, uniformly in any oracle `evalG`
certified jointly with the input, when `2 ^ w` is polynomially bounded. -/
theorem computableInPolyTime_bfSelfCorrect {tab : α → List (List (List Bool))}
    {w m d : α → ℕ} {evalG : α → List (List Bool) → List Bool}
    {dirs : α → List (List (List Bool))} {pt : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hevalG : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (hdirs : ComputableInPolyTime dirs input encTable)
    (hpt : ComputableInPolyTime pt input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfSelfCorrect (tab x) (w x) (m x) (d x) (evalG x) (dirs x) (pt x))
      input encBits := by
  unfold bfSelfCorrect
  have hnodes := computableInPolyTime_bfNonzeroNodes hw h2w hd
  exact computableInPolyTime_bfMajority hw (mapWithInput hdirs
    (computableInPolyTime_bfLagrangeDecode (by polytime) (by polytime) (by polytime)
      (hnodes.comp (fst _ _)) (hevalG.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
      (by polytime) (by polytime)))

/-- Decoding a raw bit block into a point in `(BinaryField w)^m` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bitsToPoint {w m : α → ℕ} {bs : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hbs : ComputableInPolyTime bs input encBits) :
    ComputableInPolyTime (fun x => bitsToPoint (w x) (m x) (bs x)) input (encList encBits) := by
  polytime [bitsToPoint, BitString.listBlock]

end PolyTime

end Cslib.Complexity
