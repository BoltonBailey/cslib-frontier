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
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Coordinate Point Encodings over `BinaryField w`

Canonical coordinate-list conversions between points `Fin m → Cslib.BinaryField w`, raw bit blocks,
and framed polynomial-time input-point encodings, shared by binary-field local list decoding and
self-correction.

## Main definitions

* `Cslib.Complexity.pointToLists`: canonical coordinate encoding of a point in `(BinaryField w)^m`.
* `Cslib.Complexity.listsToPoint`: decode a coordinate list to `Fin m → BinaryField w`.
* `Cslib.Complexity.bitsToPoint`: slice a raw bit string into `m` blocks of width `w`.
* `Cslib.Complexity.encInputPoint`: framed input paired with a framed list of `w`-bit coordinates.

## Main results

* `Cslib.Complexity.listsToPoint_pointToLists`: `listsToPoint` is a left inverse to `pointToLists`.
* `Cslib.Complexity.computableInPolyTime_bitsToPoint`: `bitsToPoint` is polynomial-time.
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField
open Turing.MultiTapeTM ComputableInPolyTime

local notation "𝔅" => BinaryField.basis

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

/-- Decode a `k`-bit block of a random string as a direction in `(BinaryField w)^m`. -/
@[expose] def bitsToPoint (w m : ℕ) (bs : List Bool) : List (List Bool) :=
  (List.range m).map fun i => BitString.listBlock w bs i

/-- Framed input paired with a framed list of `w`-bit field coordinates. -/
abbrev encInputPoint {α : Type} (input : α ↪ List Bool) : α × List (List Bool) ↪ List Bool :=
  encProd input (encList encBits)

/-- Decoding a raw bit block into a point in `(BinaryField w)^m` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bitsToPoint {α : Type} {input : α ↪ List Bool}
    {w m : α → ℕ} {bs : α → List Bool}
    (hw : ComputableInPolyTime w input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hbs : ComputableInPolyTime bs input encBits) :
    ComputableInPolyTime (fun x => bitsToPoint (w x) (m x) (bs x)) input (encList encBits) := by
  polytime [bitsToPoint, BitString.listBlock]

end Cslib.Complexity
