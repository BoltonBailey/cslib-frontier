/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.DigitCodes
public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.MaskTable
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.Nat.OfDigits

/-!
# Packing a wanted output's digits

The binary mask selects inner positions. At each remaining position, consume one digit
from each compressed base-three offset and emit their row-major base-ten digit.
All three numberings put the first coordinate in the least significant place.

## Main definitions

* `QueryDigits.pack`: the arithmetic recurrence computed by the native query encoder.

## Main results

* `QueryDigits.pack_lt`: the packed word occupies at most the original number of digits.
* `QueryDigits.pack_outStrOfPos`: packing the deterministic table mask and compressed row/column
  offsets recovers the flat base-10 output code of `outStrOfPos`.

This recurrence and its elementary bounds are original implementation mathematics.
-/

@[expose] public section

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.QueryDigits

open Cslib.ForMathlib.Nat (ofDigits_finFunctionFinEquiv)

/-- Pack a binary level mask and two compressed base-three offsets into output digits.
Unused high bits and high offset digits are ignored after the specified depth. -/
def pack : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | L + 1, mask, row, col =>
    if mask % 2 = 0 then
      3 * (row % 3) + col % 3 + 10 * pack L (mask / 2) (row / 3) (col / 3)
    else 9 + 10 * pack L (mask / 2) row col

/-- Packing never needs a supplied bound on a partial accumulator or residual input. -/
theorem pack_lt (L mask row col : ℕ) : pack L mask row col < 10 ^ L := by
  induction L generalizing mask row col with
  | zero => simp [pack]
  | succ L ih =>
    have hr := Nat.mod_lt row (by decide : 0 < 3)
    have hc := Nat.mod_lt col (by decide : 0 < 3)
    have ho := ih (mask / 2) (row / 3) (col / 3)
    have hi := ih (mask / 2) row col
    simp only [pack, pow_succ]
    split <;> omega

private theorem pack_output_list (zs : List OutVar) :
    pack zs.length (Nat.ofDigits 2 (zs.map fun z => if z.IsInner then 1 else 0))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.rowIndex.val))
      (Nat.ofDigits 3 ((zs.filter fun z => ¬z.IsInner).map fun z => z.colIndex.val)) =
      Nat.ofDigits 10 (zs.map fun z => (DigitCodes.outputDigits.symm z).val) := by
  induction zs with
  | nil => simp [pack]
  | cons z zs ih =>
    cases z with
    | z i j =>
      have hout : (DigitCodes.outputDigits.symm (.z i j)).val = 3 * i.val + j.val := by
        decide +revert
      simpa [pack, OutVar.IsInner, OutVar.rowIndex, OutVar.colIndex, Nat.ofDigits,
        Nat.add_mul_mod_self_left, Nat.add_mul_div_left, Nat.mod_eq_of_lt i.isLt,
        Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt j.isLt,
        hout] using congrArg (fun t => 3 * i.val + j.val + 10 * t) ih
    | z0 =>
      have hin : (DigitCodes.outputDigits.symm .z0).val = 9 := by decide
      simpa [pack, OutVar.IsInner, Nat.ofDigits, Nat.add_mul_mod_self_left,
        Nat.add_mul_div_left, hin] using ih

private theorem outer_list {L m : ℕ} (w : OutStr L) (h : (innerSetO w).card = m)
    (f : OutVar → Fin 3) :
    ((List.ofFn w).filter fun z => ¬z.IsInner).map (fun z => (f z).val) =
      List.ofFn (fun k => (f (w ((innerSetO w)ᶜ.orderEmbOfFin
        (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ h) k))).val) := by
  rw [Finset.ofFn_orderEmbOfFin (innerSetO w)ᶜ
    (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ h) (fun i => (f (w i)).val),
    Finset.sort_eq_filter_finRange,
    List.ofFn_eq_map, List.filter_map, List.map_map]
  simp only [Function.comp_def, innerSetO, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Packing the deterministic table mask and compressed row/column offsets recovers the flat
base-10 output code of `outStrOfPos` in least-significant-first order. -/
theorem pack_outStrOfPos {L m : ℕ} (hm : m ≤ L) (I J : ℕ) :
    pack L (MaskTable.selectedMask
      (blockOf (MaskTable.layout hm) I, blockOf (MaskTable.layout hm) J)).val
      (I % N0 L m) (J % N0 L m) =
      (finFunctionFinEquiv fun ℓ =>
        DigitCodes.outputDigits.symm (outStrOfPos (MaskTable.layout hm) I J ℓ)).val := by
  let lay := MaskTable.layout hm
  let w := outStrOfPos lay I J
  have h : (innerSetO w).card = m := by
    simpa only [w, outStrOfPos, innerSetO_outStrOf] using lay.table_card _
  have hm' : Nat.ofDigits 2 ((List.ofFn w).map fun z => if z.IsInner then 1 else 0) =
      (MaskTable.selectedMask (blockOf lay I, blockOf lay J)).val := by
    rw [List.map_ofFn]
    calc
      _ = Nat.ofDigits 2 (List.ofFn fun i =>
          ((if i ∈ innerSetO w then 1 else 0) : Fin 2).val) := by
        congr 2 with i : 1
        by_cases hi : (w i).IsInner <;> simp [innerSetO, hi]
      _ = (MaskTable.maskCode (innerSetO w)).val := ofDigits_finFunctionFinEquiv _
      _ = _ := by
        rw [show innerSetO w = MaskTable.maskSet (MaskTable.selectedMask _) from
          innerSetO_outStrOf _ _ _ _]
        exact congrArg Fin.val (MaskTable.maskCode_maskSet _)
  have hcoord (f : OutVar → Fin 3) (v : Fin (N0 L m))
      (hf : (fun k => f (w ((innerSetO w)ᶜ.orderEmbOfFin
        (Cslib.ForMathlib.Finset.card_compl_of_card_eq _ h) k))) = finFunctionFinEquiv.symm v) :
      Nat.ofDigits 3 (((List.ofFn w).filter fun z => ¬z.IsInner).map fun z => (f z).val) =
        v.val := by
    rw [outer_list w h f, ofDigits_finFunctionFinEquiv, hf]
    exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply v)
  have hr := hcoord OutVar.rowIndex (offsetOf L m I) (rowO_outStrOf _ _ _ _ h)
  have hc := hcoord OutVar.colIndex (offsetOf L m J) (colO_outStrOf _ _ _ _ h)
  have ho : Nat.ofDigits 10 ((List.ofFn w).map fun z => (DigitCodes.outputDigits.symm z).val) =
      (finFunctionFinEquiv fun ℓ => DigitCodes.outputDigits.symm (w ℓ)).val := by
    rw [List.map_ofFn]
    exact ofDigits_finFunctionFinEquiv (fun ℓ => DigitCodes.outputDigits.symm (w ℓ))
  simpa only [List.length_ofFn, hm', hr, hc, ho, offsetOf] using pack_output_list (List.ofFn w)

end Cslib.Algorithms.MatrixMultiplication.Schonhage.QueryDigits
