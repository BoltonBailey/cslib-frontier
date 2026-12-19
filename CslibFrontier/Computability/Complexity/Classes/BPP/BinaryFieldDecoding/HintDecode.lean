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
public import CslibFrontier.Foundations.Data.Code.HintDecoding
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Internal
import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Kernel
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Complexity.HardnessEncoding.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.GetD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-!
# Characteristic-2 Lagrange Weights and Executable Sudan–Hensel Hint Decoding

Establishes the exact characteristic-2 power formula for `Cslib.Code.coeffWeight` over
`Cslib.BinaryField w` (`Cslib.Complexity.coeffWeight_eq_pow_charTwo`), implements executable
Sudan–Hensel hint decoding (`Cslib.Complexity.bfHintDecode`) via coordinate Gaussian elimination
and Newton lifting, proves the `D - d` bad-hint bound (`Cslib.Complexity.card_bfHintDecode_ne_le`),
and certifies uniform polynomial-time computability
(`Cslib.Complexity.computableInPolyTime_bfHintDecode`).

## Main definitions

* `Cslib.Complexity.bfHintDecode`: executable Sudan–Hensel hint decoder over `BinaryField w`.

## Main results

* `Cslib.Complexity.coeffWeight_eq_pow_charTwo`: exact power formula for `Code.coeffWeight`.
* `Cslib.Complexity.card_bfHintDecode_ne_le`: at most `D - d` bad hints on a good line.
* `Cslib.Complexity.computableInPolyTime_bfHintDecode`: uniform polynomial-time certificate.

## References

* [M. Sudan, *Decoding of Reed Solomon Codes beyond the Error-Correction Bound*][Sudan1997]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

open Turing Turing.MultiTapeTM Finset Polynomial
open scoped Polynomial.Bivariate

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField Cslib.HardnessEncoding Cslib.Code
open BinaryFieldDecoding.Internal

local notation "𝔅" => BinaryField.basis

/-! ### 1. Closed-Form `Code.coeffWeight` in Characteristic 2 -/

/-- **Closed-form Lagrange coefficient weight over `BinaryField w`**: for every `w ≥ 1`, every
`1 ≤ k < 2 ^ w`, and every `s : BinaryField w`,
`Cslib.Code.coeffWeight k s = s ^ (2 ^ w - 1 - k)`. -/
theorem coeffWeight_eq_pow_charTwo {w : ℕ} (hw : w ≠ 0) {k : ℕ} (hk1 : 1 ≤ k)
    (hkq : k < 2 ^ w) (s : BinaryField w) :
    Code.coeffWeight k s = s ^ (2 ^ w - 1 - k) := by
  classical
  have hcard : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw
  set q := 2 ^ w
  have hq2 : 2 ≤ q := Nat.le_self_pow hw 2
  let P : (BinaryField w)[X] := 1 + (X + C s) ^ (q - 1)
  have hP_eval (t : BinaryField w) : P.eval t = if t = s then 1 else 0 := by
    simp only [P, eval_add, eval_one, eval_pow, eval_X, eval_C]
    by_cases hts : t = s
    · subst hts
      simp [CharTwo.add_self_eq_zero, zero_pow (by omega : q - 1 ≠ 0)]
    · have hne : t + s ≠ 0 := fun h => hts (CharTwo.add_eq_zero.1 h)
      rw [ite_eq_right hts, ← hcard, FiniteField.pow_card_sub_one_eq_one _ hne,
        CharTwo.add_self_eq_zero]
  have hP_deg : P.degree < #(univ : Finset (BinaryField w)) := by
    rw [Finset.card_univ, hcard]
    nat_degree
  have hP_eq : P = Lagrange.basis (univ : Finset (BinaryField w)) id s := by
    rw [Lagrange.eq_interpolate (s := univ) (v := id) (Set.injOn_id _) hP_deg,
      Lagrange.interpolate_apply,
      Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ hts => by simp [hP_eval, hts]]
    simp [hP_eval]
  have hexp : (X + C s) ^ (q - 1) = ∑ j ∈ range q, C (s ^ (q - 1 - j)) * X ^ j := by
    refine mul_right_cancel₀ (X_add_C_ne_zero s) ?_
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q), add_pow_char_pow (p := 2) (n := w),
      ← CharTwo.sub_eq_add, ← geom_sum₂_mul, CharTwo.sub_eq_add]
    exact congrArg (· * (X + C s)) (Finset.sum_congr rfl fun j _ => by rw [← map_pow, mul_comm])
  rw [Code.coeffWeight, ← hP_eq,
    show P = 1 + ∑ j ∈ range q, C (s ^ (q - 1 - j)) * X ^ j from congrArg (1 + ·) hexp,
    coeff_add, coeff_one, ite_eq_right (by omega : k ≠ 0), zero_add, finsetSum_coeff,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hkq) fun j _ hjk => by
      simp only [coeff_C_mul_X_pow, ite_eq_right hjk.symm]]
  simp only [coeff_C_mul_X_pow, ↓reduceIte]

/-! ### 2. Executable Sudan–Hensel Hint Decoder (`bfHintDecode`) -/

private abbrev encMonomialList : List (ℕ × ℕ) ↪ List Bool :=
  encList (encProd encUnary encUnary)

private def bfMonomialsUpTo (d D j : ℕ) : List (ℕ × ℕ) :=
  (List.range (min j D + 1)).flatMap fun b =>
    ((List.range (D + 1)).filter fun a => decide (a + d * b ≤ D)).map fun a => (a, b)

private def bfSudanRows (tab : List (List (List Bool))) (pts : List (List Bool)) (d D j : ℕ)
    (wVals : List (List Bool)) : List (List (List Bool)) :=
  let mons := bfMonomialsUpTo d D j
  (List.range pts.length).map fun i =>
    let xi := pts.getD i []
    let wi := wVals.getD i []
    mons.map fun ab => fieldMul tab (powerWord tab xi ab.1) (powerWord tab wi ab.2)

private def bfTryDeg (tab : List (List (List Bool))) (pts : List (List Bool)) (w d D j : ℕ)
    (wVals : List (List Bool)) : List (ℕ × ℕ) × List (List Bool) :=
  let mons := bfMonomialsUpTo d D j
  (mons, bfKernelVec tab w mons.length (bfSudanRows tab pts d D j wVals))

private def bfMinDegInterpolant (tab : List (List (List Bool))) (w d D : ℕ)
    (wVals : List (List Bool)) : List (ℕ × ℕ) × List (List Bool) :=
  let pts := BitString.enumList w
  ((List.range (D / d + 1)).find? fun j =>
    !(bfTryDeg tab pts w d D j wVals).2.all (bfIsZero w)).elim ([], []) fun j =>
    bfTryDeg tab pts w d D j wVals

private def bfEvalBivariate (tab : List (List (List Bool))) (w : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) : List Bool :=
  BitString.listXor w ((List.range mons.length).map fun i =>
    let ab := mons.getD i (0, 0)
    fieldMul tab (coeffs.getD i []) (fieldMul tab (powerWord tab x ab.1) (powerWord tab y ab.2)))

private def bfEvalDerivY (tab : List (List (List Bool))) (w : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) : List Bool :=
  BitString.listXor w ((List.range mons.length).map fun i =>
    let ab := mons.getD i (0, 0)
    if ab.2 % 2 = 1 then
      fieldMul tab (coeffs.getD i [])
        (fieldMul tab (powerWord tab x ab.1) (powerWord tab y (ab.2 - 1)))
    else bfZero w)

private def bfEvalPoly (tab : List (List (List Bool))) (w : ℕ)
    (hs : List (List Bool)) (s : List Bool) : List Bool :=
  BitString.listXor w ((List.range hs.length).map fun i =>
    fieldMul tab (hs.getD i []) (powerWord tab s i))

/-- Parameters for the Hensel lifting fold. -/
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

private def mkHenselPar (tab : List (List (List Bool))) (w : ℕ) (mons : List (ℕ × ℕ))
    (coeffs : List (List Bool)) (τ a : List Bool) : HenselPar :=
  { tab := tab, width := w, mons := mons, coeffs := coeffs, tau := τ,
    lamInv := fieldInv tab w (bfEvalDerivY tab w mons coeffs τ a),
    pts := BitString.enumList w, fieldSize := 2 ^ w }

private def bfHenselStep (p : HenselPar) (acc : List (List Bool)) (j : ℕ) : List (List Bool) :=
  let num := BitString.listXor p.width (p.pts.map fun s =>
    let wt := powerWord p.tab s (p.fieldSize - 1 - (j + 1))
    let val := bfEvalBivariate p.tab p.width p.mons p.coeffs
      (bfAdd p.width s p.tau) (bfEvalPoly p.tab p.width acc s)
    fieldMul p.tab wt val)
  acc ++ [fieldMul p.tab num p.lamInv]

private def bfHenselValue (tab : List (List (List Bool))) (w d : ℕ)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) : List Bool :=
  bfEvalPoly tab w ((List.range d).foldl (bfHenselStep (mkHenselPar tab w mons coeffs τ a)) [a]) τ

/-- **Executable Sudan–Hensel hint decoder over `BinaryField w`**: takes the received word `wVals`
(ordered by `BitString.enumList w`), degree `d`, weighted degree `D`, hint point `τ`, and hint
value `a`. -/
def bfHintDecode (tab : List (List (List Bool))) (w d D : ℕ)
    (wVals : List (List Bool)) (τ a : List Bool) : List Bool :=
  let mc := bfMinDegInterpolant tab w d D wVals
  bfHenselValue tab w d mc.1 mc.2 τ a

/-! ### 3. Algebraic Correctness of `bfHintDecode` -/

private noncomputable def wordOfList {w : ℕ} (hw : w ≠ 0) (wVals : List (List Bool))
    (t : BinaryField w) : BinaryField w :=
  fieldOfBits (𝔅 hw) (wVals.getD (BitString.equivFin w (BinaryField.equivBits hw t)) [])

private noncomputable def coeffOfList {w : ℕ} (hw : w ≠ 0) (mons : List (ℕ × ℕ))
    (coeffs : List (List Bool)) (m : ℕ × ℕ) : BinaryField w :=
  if m ∈ mons then fieldOfBits (𝔅 hw) (coeffs.getD (mons.idxOf m) []) else 0

private noncomputable def polyOfList {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) : (BinaryField w)[X][Y] :=
  ∑ i : Fin mons.length,
    monomial (mons[i.val]'i.isLt).2
      (monomial (mons[i.val]'i.isLt).1 (fieldOfBits (𝔅 hw) (coeffs.getD i.val [])))

private theorem nodup_bfMonomialsUpTo (d D j : ℕ) : (bfMonomialsUpTo d D j).Nodup := by
  unfold bfMonomialsUpTo
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ => (List.nodup_range.filter _).map fun _ _ h => (Prod.ext_iff.1 h).1, ?_⟩
  refine List.pairwise_iff_getElem.2 fun i₁ i₂ h₁ h₂ hlt x hx₁ hx₂ => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_range] at hx₁ hx₂
  obtain ⟨_, -, rfl⟩ := hx₁
  obtain ⟨_, -, hEq⟩ := hx₂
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

private theorem toFinset_bfMonomialsUpTo (d D j : ℕ) :
    (bfMonomialsUpTo d D j).toFinset = Sudan.monomialsUpTo d D j := by
  ext m
  simp [mem_bfMonomialsUpTo_iff]

private theorem polyOfList_eq_bivariateOf {w : ℕ} (hw : w ≠ 0) {mons : List (ℕ × ℕ)}
    (hnodup : mons.Nodup) (coeffs : List (List Bool)) :
    polyOfList hw mons coeffs = Sudan.bivariateOf mons.toFinset (coeffOfList hw mons coeffs) := by
  symm
  rw [Sudan.bivariateOf, List.sum_toFinset _ hnodup, ← Fin.sum_univ_getElem, polyOfList]
  refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
  simp only [List.getElem_map, coeffOfList, List.getElem_mem, ↓reduceIte, hnodup.idxOf_getElem]
  rfl

private theorem evalEval_polyOfList {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : BinaryField w) :
    (polyOfList hw mons coeffs).evalEval x y =
      ∑ i : Fin mons.length, fieldOfBits (𝔅 hw) (coeffs.getD i.val []) *
        x ^ (mons[i.val]'i.isLt).1 * y ^ (mons[i.val]'i.isLt).2 := by
  simp only [polyOfList, evalEval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ => by simp [evalEval, eval_monomial, mul_assoc]

private theorem fieldOfBits_bfEvalBivariate {w : ℕ} (hw : w ≠ 0)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (x y : List Bool) :
    fieldOfBits (𝔅 hw) (bfEvalBivariate (fieldTable w) w mons coeffs x y) =
      (polyOfList hw mons coeffs).evalEval (fieldOfBits (𝔅 hw) x) (fieldOfBits (𝔅 hw) y) := by
  rw [bfEvalBivariate, fieldOfBits_listXor, List.map_map, List.sum_map_range, evalEval_polyOfList]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem mons (0, 0) i.isLt,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw), fieldOfBits_powerWord hw, mul_assoc]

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
  rw [CharP.cast_eq_mod (BinaryField w) 2]
  rcases Nat.mod_two_eq_zero_or_one (mons[i.val]'i.isLt).2 with h | h
  · simp [h, fieldOfBits_bfZero hw]
  · simp [h, fieldOfBits_fieldMul (isMulTable_fieldTable hw), fieldOfBits_powerWord hw, mul_assoc]

private theorem fieldOfBits_bfEvalPoly {w : ℕ} (hw : w ≠ 0)
    (hs : List (List Bool)) (s : List Bool) :
    fieldOfBits (𝔅 hw) (bfEvalPoly (fieldTable w) w hs s) =
      ∑ i : Fin hs.length, fieldOfBits (𝔅 hw) (hs.getD i.val []) *
        (fieldOfBits (𝔅 hw) s) ^ i.val := by
  rw [bfEvalPoly, fieldOfBits_listXor, List.map_map, List.sum_map_range]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simp only [Function.comp_apply, fieldOfBits_fieldMul (isMulTable_fieldTable hw),
    fieldOfBits_powerWord hw]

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
    fieldOfBits (𝔅 hw0) ((bfHenselStep (mkHenselPar (fieldTable w) w mons coeffs τ a) hs_k k).getD
        (k + 1) []) =
      Code.henselSeq (polyOfList hw0 mons coeffs) (fieldOfBits (𝔅 hw0) τ)
        (fieldOfBits (𝔅 hw0) a)
        ((derivative (polyOfList hw0 mons coeffs)).evalEval
          (fieldOfBits (𝔅 hw0) τ) (fieldOfBits (𝔅 hw0) a)) (k + 1) := by
  have hw0 : w ≠ 0 := by omega
  unfold bfHenselStep mkHenselPar
  dsimp only
  rw [List.getD_eq_getElem _ [] (by simp [hlen_k]), List.getElem_append_right (by omega)]
  simp only [hlen_k, Nat.sub_self, List.getElem_singleton]
  rw [fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_fieldInv hw (isMulTable_fieldTable hw0), fieldOfBits_bfEvalDerivY hw0,
    fieldOfBits_listXor, List.map_map, Code.henselSeq, Code.henselCoeff, CharTwo.neg_eq,
    div_eq_mul_inv]
  congr 1
  rw [BitString.enumList_eq_map_ofFn, List.map_map,
    ← List.sum_toFinset _ (BitString.nodup_enum w),
    show (BitString.enum w).toFinset = Finset.univ by
      ext
      simp]
  refine Finset.sum_equiv (BinaryField.equivBits hw0).symm (fun _ => by simp) fun s _ => ?_
  simp only [Function.comp_apply, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_powerWord hw0, fieldOfBits_bfEvalBivariate hw0, fieldOfBits_bfAdd hw0,
    fieldOfBits_bfEvalPoly hw0, fieldOfBits_ofFn hw0,
    coeffWeight_eq_pow_charTwo hw0 (by omega : 1 ≤ k + 1) hk]
  congr 2
  rw [Code.eval_henselTrunc, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (finCongr hlen_k) (fun _ => by simp) fun r _ => ?_
  have hgr := hget_k (finCongr hlen_k r)
  simp only [finCongr_apply, Fin.val_cast] at hgr ⊢
  rw [hgr]
  rfl

private theorem foldl_bfHenselStep_spec {w d : ℕ} (hw : 2 ≤ w) (hd : d < 2 ^ w)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) :
    let hw0 : w ≠ 0 := by omega
    let hs := (List.range d).foldl (bfHenselStep (mkHenselPar (fieldTable w) w mons coeffs τ a)) [a]
    hs.length = d + 1 ∧ ∀ i : Fin (d + 1),
      fieldOfBits (𝔅 hw0) (hs.getD i.val []) =
        Code.henselSeq (polyOfList hw0 mons coeffs) (fieldOfBits (𝔅 hw0) τ)
          (fieldOfBits (𝔅 hw0) a)
          ((derivative (polyOfList hw0 mons coeffs)).evalEval
            (fieldOfBits (𝔅 hw0) τ) (fieldOfBits (𝔅 hw0) a)) i.val := by
  induction d with
  | zero => exact ⟨rfl, fun _ => by simp [Code.henselSeq]⟩
  | succ k ih =>
    obtain ⟨hlen_k, hget_k⟩ := ih (by omega)
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [bfHenselStep, hlen_k], fun i => ?_⟩
    by_cases hilast : i.val < k + 1
    · have hlt : i.val < ((List.range k).foldl
          (bfHenselStep (mkHenselPar (fieldTable w) w mons coeffs τ a)) [a]).length :=
        hlen_k.symm ▸ hilast
      rw [bfHenselStep, List.getD_eq_getElem _ [] (by
        simp only [List.length_append, List.length_singleton, hlen_k]
        omega), List.getElem_append_left hlt, ← List.getD_eq_getElem _ [] hlt]
      exact hget_k ⟨i.val, hilast⟩
    · rw [show i.val = k + 1 by omega]
      exact fieldOfBits_bfHenselStep_last hw hd mons coeffs τ a hlen_k hget_k

private theorem fieldOfBits_bfHenselValue {w d : ℕ} (hw : 2 ≤ w) (hd : d < 2 ^ w)
    (mons : List (ℕ × ℕ)) (coeffs : List (List Bool)) (τ a : List Bool) :
    fieldOfBits (𝔅 (by omega : w ≠ 0)) (bfHenselValue (fieldTable w) w d mons coeffs τ a) =
      Code.henselValue (polyOfList (by omega) mons coeffs)
        (fieldOfBits (𝔅 (by omega)) τ) (fieldOfBits (𝔅 (by omega)) a) d := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hlen_d, hget_d⟩ := foldl_bfHenselStep_spec hw hd mons coeffs τ a
  unfold bfHenselValue
  rw [fieldOfBits_bfEvalPoly hw0, Code.henselValue, Code.eval_henselTrunc,
    CharTwo.neg_eq, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_equiv (finCongr hlen_d) (fun _ => by simp) fun i _ => ?_
  have hgi := hget_d (finCongr hlen_d i)
  simp only [finCongr_apply, Fin.val_cast] at hgi ⊢
  rw [hgi]

private theorem bfSudanRows_length {tab : List (List (List Bool))} {pts : List (List Bool)}
    {d D j : ℕ} {wVals : List (List Bool)} :
    ∀ a ∈ bfSudanRows tab pts d D j wVals, a.length = (bfMonomialsUpTo d D j).length := by
  intro a ha
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 ha
  simp

private theorem dotProduct_bfSudanRow_eq_sum {w d D j : ℕ} (hw0 : w ≠ 0)
    (wVals : List (List Bool)) (t : BinaryField w)
    (u : Fin (bfMonomialsUpTo d D j).length → BinaryField w) :
    let idx := BitString.equivFin w (BinaryField.equivBits hw0 t)
    let row := (bfMonomialsUpTo d D j).map fun ab =>
      fieldMul (fieldTable w) (powerWord (fieldTable w) ((BitString.enumList w).getD idx []) ab.1)
        (powerWord (fieldTable w) (wVals.getD idx []) ab.2)
    (fun col : Fin (bfMonomialsUpTo d D j).length => fieldOfBits (𝔅 hw0) (row.getD col [])) ⬝ᵥ u =
      ∑ col : Fin (bfMonomialsUpTo d D j).length,
        u col * t ^ ((bfMonomialsUpTo d D j)[col.val]'col.isLt).1 *
          (wordOfList hw0 wVals t) ^ ((bfMonomialsUpTo d D j)[col.val]'col.isLt).2 := by
  intro idx row
  refine Finset.sum_congr rfl fun col _ => ?_
  dsimp only
  rw [List.getD_eq_getElem row [] (by simpa only [row, List.length_map] using col.isLt)]
  simp only [row, List.getElem_map, fieldOfBits_fieldMul (isMulTable_fieldTable hw0),
    fieldOfBits_powerWord hw0, idx, fieldOfBits_enumList_equivFin hw0 t, wordOfList]
  ring

private theorem polyOfList_bfMonomialsUpTo_wd_and_deg {w d D j : ℕ} (hw0 : w ≠ 0)
    (coeffs : List (List Bool)) :
    Sudan.WeightedDegreeLE d D (polyOfList hw0 (bfMonomialsUpTo d D j) coeffs) ∧
      (polyOfList hw0 (bfMonomialsUpTo d D j) coeffs).natDegree ≤ j := by
  rw [polyOfList_eq_bivariateOf hw0 (nodup_bfMonomialsUpTo d D j), toFinset_bfMonomialsUpTo]
  refine ⟨Sudan.weightedDegreeLE_bivariateOf (Finset.filter_subset _ _) _,
    natDegree_le_iff_coeff_eq_zero.2 fun b hb => ?_⟩
  ext a
  rw [Sudan.coeff_coeff_bivariateOf, coeff_zero, ite_eq_right]
  intro hmem
  exact absurd (Finset.mem_filter.1 hmem).2 (not_le.2 hb)

private theorem bfTryDeg_ne_zero_of_isInterpolant {w d D j : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (wVals : List (List Bool)) {Q₀ : (BinaryField w)[X][Y]}
    (hQ₀ : Sudan.IsInterpolant id (wordOfList (by omega : w ≠ 0) wVals) d D Q₀)
    (hdeg₀ : Q₀.natDegree ≤ j) :
    (!((bfTryDeg (fieldTable w) (BitString.enumList w) w d D j wVals).2.all (bfIsZero w))) =
      true := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨hQ₀_nz, hQ₀_wd, hQ₀_van⟩ := hQ₀
  have hsp := bfKernelVec_spec hw (bfSudanRows_length (tab := fieldTable w)
    (pts := BitString.enumList w) (d := d) (D := D) (j := j) (wVals := wVals))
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
    intro hu0
    apply hQ₀_nz
    ext b a
    by_contra hab
    obtain ⟨col, hcol, hcol_eq⟩ := List.mem_iff_getElem.1 (hsupp a b (by simpa using hab))
    exact hab (by simpa only [u, hcol_eq, Pi.zero_apply, coeff_zero] using congrFun hu0 ⟨col, hcol⟩)
  have hu_ker : ∀ row ∈ bfSudanRows (fieldTable w) (BitString.enumList w) d D j wVals,
      (fun col : Fin mons.length => fieldOfBits (𝔅 hw0) (row.getD col [])) ⬝ᵥ u = 0 := by
    intro row hrow
    simp only [bfSudanRows, List.mem_map, List.mem_range] at hrow
    obtain ⟨idx, hidx, rfl⟩ := hrow
    set t : BinaryField w := (BinaryField.equivBits hw0).symm
      ((BitString.equivFin w).symm ⟨idx, BitString.length_enumList w ▸ hidx⟩)
    have hidx_t : (BitString.equivFin w (BinaryField.equivBits hw0 t) : ℕ) = idx := by simp [t]
    have hQ0_t := hQ₀_van t
    rw [Sudan.eq_bivariateOf (M := Sudan.monomialsUpTo d D j)
      (fun a b hab => mem_bfMonomialsUpTo_iff.1 (hsupp a b hab)), Sudan.evalEval_bivariateOf,
      ← toFinset_bfMonomialsUpTo, List.sum_toFinset _ (nodup_bfMonomialsUpTo d D j),
      ← Fin.sum_univ_getElem] at hQ0_t
    have hsum_eq :
        ∑ col : Fin mons.length, u col * t ^ (mons[col.val]'col.isLt).1 *
          (wordOfList hw0 wVals t) ^ (mons[col.val]'col.isLt).2 = 0 := by
      rw [← hQ0_t]
      refine Finset.sum_equiv (finCongr (List.length_map _)).symm (fun _ => by simp) fun col _ => ?_
      simp only [u, List.getElem_map, finCongr_symm, finCongr_apply, Fin.val_cast]
      rfl
    simpa only [hidx_t] using (dotProduct_bfSudanRow_eq_sum hw0 wVals t u).trans hsum_eq
  dsimp only [bfTryDeg]
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, all_bfIsZero_iff_vec_eq_zero hw0 hsp.1]
  exact hsp.2.2.2 ⟨u, hu_nz, hu_ker⟩

private theorem bfMinDegInterpolant_isMinInterpolant {w d D : ℕ} (hw : 2 ≤ w) (hd : 1 ≤ d)
    (hn : 2 ^ w < #(Sudan.monomials d D)) (wVals : List (List Bool)) :
    let hw0 : w ≠ 0 := by omega
    let mc := bfMinDegInterpolant (fieldTable w) w d D wVals
    let Q := polyOfList hw0 mc.1 mc.2
    Sudan.IsInterpolant id (wordOfList hw0 wVals) d D Q ∧
      ∀ Q', Sudan.IsInterpolant id (wordOfList hw0 wVals) d D Q' → Q.natDegree ≤ Q'.natDegree := by
  have hw0 : w ≠ 0 := by omega
  obtain ⟨Q₀, hQ₀⟩ :=
    Sudan.exists_isInterpolant id (wordOfList hw0 wVals) (by rwa [BinaryField.card hw0])
  have hQ₀_deg : Q₀.natDegree ≤ D / d :=
    (Nat.le_div_iff_mul_le hd).2 hQ₀.weightedDegree_le.natDegree_mul_le
  let test (j : ℕ) : Bool :=
    !(bfTryDeg (fieldTable w) (BitString.enumList w) w d D j wVals).2.all (bfIsZero w)
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := test).2
    ⟨Q₀.natDegree, List.mem_range.2 (by omega : Q₀.natDegree < D / d + 1),
      bfTryDeg_ne_zero_of_isInterpolant hw hd wVals hQ₀ le_rfl⟩)
  let mons := bfMonomialsUpTo d D j₀
  let mc₀ := bfTryDeg (fieldTable w) (BitString.enumList w) w d D j₀ wVals
  have hmc_eq : bfMinDegInterpolant (fieldTable w) w d D wVals = mc₀ := by
    dsimp only [test] at hj₀
    simp only [bfMinDegInterpolant, hj₀, Option.elim_some, mc₀]
  have hsp := bfKernelVec_spec hw (bfSudanRows_length (tab := fieldTable w)
    (pts := BitString.enumList w) (d := d) (D := D) (j := j₀) (wVals := wVals))
  have hQ_nz : polyOfList hw0 mc₀.1 mc₀.2 ≠ 0 := fun hQ0 => by
    have hnodup := nodup_bfMonomialsUpTo d D j₀
    have hnz : test j₀ = true := List.find?_some (p := test) hj₀
    simp only [test, bfTryDeg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      all_bfIsZero_iff_vec_eq_zero hw0 hsp.1] at hnz
    refine hnz (funext fun col => ?_)
    have hm_mem : mons[col.val]'col.isLt ∈ mons := List.getElem_mem col.isLt
    have hc := congrArg (fun P : (BinaryField w)[X][Y] =>
      (P.coeff (mons[col.val]'col.isLt).2).coeff (mons[col.val]'col.isLt).1) hQ0
    simpa only [mc₀, bfTryDeg, polyOfList_eq_bivariateOf hw0 hnodup, Sudan.coeff_coeff_bivariateOf,
      ite_eq_left (List.mem_toFinset.2 hm_mem), coeffOfList, ite_eq_left hm_mem,
      hnodup.idxOf_getElem col.val col.isLt, coeff_zero, Pi.zero_apply, mons] using hc
  have hQ_van (t : BinaryField w) :
      (polyOfList hw0 mc₀.1 mc₀.2).evalEval t (wordOfList hw0 wVals t) = 0 := by
    set idx := BitString.equivFin w (BinaryField.equivBits hw0 t)
    have hmem_row : (mons.map fun ab =>
        fieldMul (fieldTable w) (powerWord (fieldTable w) ((BitString.enumList w).getD idx []) ab.1)
          (powerWord (fieldTable w) (wVals.getD idx []) ab.2)) ∈
        bfSudanRows (fieldTable w) (BitString.enumList w) d D j₀ wVals :=
      List.mem_map.2 ⟨idx.val, List.mem_range.2 (by
        rw [BitString.length_enumList]
        exact idx.isLt), rfl⟩
    dsimp only [mc₀, bfTryDeg]
    rw [evalEval_polyOfList, ← dotProduct_bfSudanRow_eq_sum hw0 wVals t]
    exact hsp.2.2.1 _ hmem_row
  have hwd_deg := polyOfList_bfMonomialsUpTo_wd_and_deg (d := d) (D := D) (j := j₀) hw0 mc₀.2
  dsimp only
  rw [hmc_eq]
  refine ⟨⟨hQ_nz, hwd_deg.1, hQ_van⟩, fun Q' hQ' => ?_⟩
  have hQ_le : (polyOfList hw0 mc₀.1 mc₀.2).natDegree ≤ j₀ := hwd_deg.2
  by_contra hlt
  obtain ⟨_, idx, _, hidx_eq, hprev⟩ := List.find?_eq_some_iff_getElem.1 hj₀
  have hj_idx : idx = j₀ := by simpa [List.getElem_range] using hidx_eq
  have hp := hprev Q'.natDegree (by omega)
  rw [List.getElem_range, Bool.not_not] at hp
  have hnz := bfTryDeg_ne_zero_of_isInterpolant hw hd wVals hQ' le_rfl
  rw [hp] at hnz
  exact Bool.false_ne_true hnz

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
    by_contra hge
    have hmon : #(Sudan.monomials d D) ≤ D + 1 := by
      refine (Finset.card_le_card (t := (Finset.range (D + 1)).image fun a => (a, 0))
          fun ab hab => ?_).trans (Finset.card_image_le.trans (by simp))
      obtain ⟨ha, -, hle⟩ := Sudan.mem_monomials.1 hab
      exact Finset.mem_image.2 ⟨ab.1, Finset.mem_range.2 (by omega),
        Prod.ext rfl (by nlinarith : 0 = ab.2)⟩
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

/-! ### 4. Uniform Polynomial-Time Certificate -/

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

private theorem computableInPolyTime_bfTryDeg {tab : α → List (List (List Bool))}
    {pts wVals : α → List (List Bool)} {w d D j : α → ℕ}
    (htab : ComputableInPolyTime tab input encTable)
    (hpts : ComputableInPolyTime pts input (encList encBits))
    (hw : ComputableInPolyTime w input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hwVals : ComputableInPolyTime wVals input (encList encBits)) :
    ComputableInPolyTime (fun x => bfTryDeg (tab x) (pts x) (w x) (d x) (D x) (j x) (wVals x))
      input (encProd encMonomialList (encList encBits)) := by
  polytime [bfTryDeg, bfSudanRows, bfMonomialsUpTo]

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
  have henum := bitsEnumList_of_polyBounded hw h2w
  have hq : ComputableInPolyTime (fun x => 2 ^ w x) input encUnary := by
    simpa only [BitString.length_enumList] using (by polytime : ComputableInPolyTime
      (fun x => (BitString.enumList (w x)).length) input encUnary)
  have htry := computableInPolyTime_bfTryDeg (htab.comp (fst _ _)) (henum.comp (fst _ _))
    (hw.comp (fst _ _)) (hd.comp (fst _ _)) (hD.comp (fst _ _)) (snd input encUnary)
    (hwVals.comp (fst _ _))
  have hmc : ComputableInPolyTime (fun x => bfMinDegInterpolant (tab x) (w x) (d x) (D x) (wVals x))
      input (encProd encMonomialList (encList encBits)) := by
    unfold bfMinDegInterpolant
    exact optionElimWithInput (encB := encUnary)
      (body := fun x j => bfTryDeg (tab x) (BitString.enumList (w x)) (w x) (d x) (D x) j (wVals x))
      (by polytime) (const ([], [])) htry
  have hmons := hmc.fst'
  have hcoeffs := hmc.snd'
  have hlam := (fun {mons coeffs} (_ : ComputableInPolyTime mons input encMonomialList)
      (_ : ComputableInPolyTime coeffs input (encList encBits)) =>
      (by polytime [bfEvalDerivY] : ComputableInPolyTime (fun x => fieldInv (tab x) (w x)
        (bfEvalDerivY (tab x) (w x) (mons x) (coeffs x) (τ x) (a x))) input encBits))
    hmons hcoeffs
  let par (x : α) : HenselPar :=
    let mc := bfMinDegInterpolant (tab x) (w x) (d x) (D x) (wVals x)
    mkHenselPar (tab x) (w x) mc.1 mc.2 (τ x) (a x)
  have hpar : ComputableInPolyTime par input encHenselPar := by
    dsimp only [par, mkHenselPar]
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (HenselPar × List (List Bool)) × ℕ => bfHenselStep q.1.1 q.1.2 q.2)
      (encProd (encProd encHenselPar (encList encBits)) encUnary) (encList encBits) := by
    polytime [bfHenselStep, bfEvalBivariate, bfEvalPoly]
  have hfold : ComputableInPolyTime
      (fun x => (List.range (d x)).foldl (bfHenselStep (par x)) [a x])
      input (encList encBits) :=
    (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
      (par := par) (list := fun x => List.range (d x)) (init := fun x => [a x])
      (step := bfHenselStep) hpar (by polytime) (by polytime) hstep
      (fun x consumed state => state.length = consumed.length + 1 ∧
        ∀ u ∈ state, u.length ≤ (a x).length + (par x).tab.length)
      (fun x => ⟨rfl, fun u hu => by
        rw [List.mem_singleton.1 hu]
        exact Nat.le_add_right _ _⟩)
      (fun x _ _ _ _ h => ⟨by simp [bfHenselStep, h.1], fun u hu => by
        simp only [bfHenselStep, List.mem_append, List.mem_singleton] at hu
        exact hu.elim (h.2 u) fun hu => hu ▸ by simp⟩)
      (size := fun x => (d x + 1) * (2 * ((a x).length + (par x).tab.length) + 1))
      (by growth_poly) (fun x _ state hpref h =>
        (length_encList_le encBits state (b := (a x).length + (par x).tab.length)
          fun u hu => by simpa only [encBits_apply] using h.2 u hu).trans
          (Nat.mul_le_mul_right _ (h.1.le.trans (Nat.add_le_add_right
            (by simpa only [List.length_range] using hpref.length_le) 1))))).1
  exact (fun {hs} (_ : ComputableInPolyTime hs input (encList encBits)) =>
    (by polytime [bfEvalPoly] : ComputableInPolyTime
      (fun x => bfEvalPoly (tab x) (w x) (hs x) (τ x)) input encBits)) hfold

end PolyTime

end Cslib.Complexity
