/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Shared Internal Coordinate Primitives for Binary-Field Decoding

Privately imported coordinate helpers (`bfZero`, `bfAdd`, `bfIsZero`), their `fieldOfBits`
interpretations, `BitString.enumList` decoding, and polynomial-time certificates shared across
`Kernel`, `HintDecode`, `LineListDecode`, and `SelfCorrect`. Omitted from the public umbrella
barrel `CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding`.
-/

public section

namespace Cslib.Complexity.BinaryFieldDecoding.Internal

open Cslib Cslib.BitString Cslib.BinaryField
open Turing.MultiTapeTM ComputableInPolyTime

local notation "𝔅" => BinaryField.basis

/-- Zero coordinate word of width `w`. -/
@[expose] def bfZero (w : ℕ) : List Bool := List.replicate w false

/-- Coordinate addition (XOR) of width `w`. -/
@[expose] def bfAdd (w : ℕ) (a b : List Bool) : List Bool := BitString.listXor w [a, b]

/-- Test whether the first `w` coordinates of `a` are all `false`. -/
@[expose] def bfIsZero (w : ℕ) (a : List Bool) : Bool :=
  (List.range w).all fun j => !a.getD j false

/-- Width of `bfZero w`. -/
theorem length_bfZero (w : ℕ) : (bfZero w).length = w := List.length_replicate

/-- Width of `bfAdd w a b`. -/
theorem length_bfAdd (w : ℕ) (a b : List Bool) : (bfAdd w a b).length = w :=
  BitString.length_listXor w [a, b]

/-- `bfZero w` decodes to `0` in `BinaryField w`. -/
theorem fieldOfBits_bfZero {w : ℕ} (hw : w ≠ 0) : fieldOfBits (𝔅 hw) (bfZero w) = 0 := by
  rw [bfZero, fieldOfBits_basis,
    show (fun j : Fin w => (List.replicate w false).getD j false) = (0 : BitString w) from
      funext fun j => by
        change (List.replicate w false).getD j false = false
        simp [List.getD_eq_getElem?_getD, j.isLt]]
  exact map_zero (BinaryField.equivBits hw).symm

/-- `bfAdd w a b` decodes to the sum of `a` and `b` in `BinaryField w`. -/
theorem fieldOfBits_bfAdd {w : ℕ} (hw : w ≠ 0) (a b : List Bool) :
    fieldOfBits (𝔅 hw) (bfAdd w a b) = fieldOfBits (𝔅 hw) a + fieldOfBits (𝔅 hw) b := by
  rw [bfAdd, fieldOfBits_listXor]
  simp

/-- `bfIsZero w a = true` iff `a` decodes to `0` in `BinaryField w`. -/
theorem bfIsZero_eq_true_iff {w : ℕ} (hw : w ≠ 0) (a : List Bool) :
    bfIsZero w a = true ↔ fieldOfBits (𝔅 hw) a = 0 := by
  rw [bfIsZero, List.all_eq_true, fieldOfBits_basis, ← map_zero (BinaryField.equivBits hw).symm,
    (BinaryField.equivBits hw).symm.injective.eq_iff,
    show (0 : BitString w) = fun _ => false from rfl]
  constructor
  · intro h
    funext j
    simpa only [Bool.not_eq_true'] using h j.val (List.mem_range.2 j.isLt)
  · intro h j hj
    simp only [congrFun h ⟨j, List.mem_range.1 hj⟩, Bool.not_false]

/-- `!bfIsZero w a = true` iff `a` decodes to a nonzero element of `BinaryField w`. -/
theorem not_bfIsZero_eq_true_iff {w : ℕ} (hw : w ≠ 0) (a : List Bool) :
    (!bfIsZero w a) = true ↔ fieldOfBits (𝔅 hw) a ≠ 0 := by
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, bfIsZero_eq_true_iff hw]

/-- A length-`n` list of coordinate words is all `bfIsZero w` iff its decoded vector is `0`. -/
theorem all_bfIsZero_iff_vec_eq_zero {w n : ℕ} (hw0 : w ≠ 0) {v : List (List Bool)}
    (hv : v.length = n) :
    v.all (bfIsZero w) = true ↔
      (fun col : Fin n => fieldOfBits (𝔅 hw0) (v.getD col [])) = 0 := by
  rw [List.all_eq_true, funext_iff]
  constructor
  · intro h col
    have hlt : col.val < v.length := hv.symm ▸ col.isLt
    rw [List.getD_eq_getElem v [] hlt]
    exact (bfIsZero_eq_true_iff hw0 _).1 (h _ (List.getElem_mem hlt))
  · intro h x hx
    obtain ⟨col, hcol, rfl⟩ := List.mem_iff_getElem.1 hx
    have hz := h ⟨col, hv ▸ hcol⟩
    rw [List.getD_eq_getElem v [] hcol] at hz
    exact (bfIsZero_eq_true_iff hw0 _).2 hz

/-- Looking up `t` at its binary index in `BitString.enumList w` decodes back to `t`. -/
theorem fieldOfBits_enumList_equivFin {w : ℕ} (hw : w ≠ 0) (t : BinaryField w) :
    fieldOfBits (𝔅 hw)
      ((BitString.enumList w).getD (BitString.equivFin w (BinaryField.equivBits hw t)) []) = t := by
  rw [BitString.enumList_eq_ofFn, List.getD_ofFn, fieldOfBits_ofFn hw, Equiv.symm_apply_apply,
    AddEquiv.symm_apply_apply]

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Zero word is polynomial-time in unary width. -/
@[fun_prop]
theorem computableInPolyTime_bfZero {w : α → ℕ} (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun x => bfZero (w x)) input encBits := by
  polytime [bfZero]

/-- Coordinate addition is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfAdd {w : α → ℕ} {a b : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary) (ha : ComputableInPolyTime a input encBits)
    (hb : ComputableInPolyTime b input encBits) :
    ComputableInPolyTime (fun x => bfAdd (w x) (a x) (b x)) input encBits := by
  polytime [bfAdd]

/-- Zero test is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bfIsZero {w : α → ℕ} {a : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary) (ha : ComputableInPolyTime a input encBits) :
    ComputableInPolyTime (fun x => bfIsZero (w x) (a x)) input encBool := by
  polytime [bfIsZero]

end PolyTime

end Cslib.Complexity.BinaryFieldDecoding.Internal
