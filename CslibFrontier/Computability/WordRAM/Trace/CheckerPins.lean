/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedVertex
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native truth-table pins for the trivalent public graph

One fixed decoder selects an eight-bit mask for the actual De Morgan gate, fan-out
junction, copy, or boundary check. The signed checker reads those bits in low-first
truth-table order.

## Main results

* `test_gate`: the local table tests the actual interpretation of a public Boolean gate.
* `Kind.mask_pin`: every binary digit selects the intended packed truth-table pin.
* `maskCode_exec`: the fixed native decoder selects any mask within nineteen ticks.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open Circuits.Boolean

/-- Local truth tables of Boolean gate, junction, and boundary checks. -/
inductive Kind where
  | constantFalse
  | constantTrue
  | negation
  | conjunction
  | disjunction
  | copyOutput
  | junction
  | copyBoundary
  | checkTrue
  | unused
  deriving DecidableEq

/-- Interpret a literal Boolean gate as its local check with its output at port two. -/
@[expose] def Kind.gate : Circuits.Boolean.Op → Kind
  | .const false => .constantFalse
  | .const true => .constantTrue
  | .not => .negation
  | .and => .conjunction
  | .or => .disjunction

/-- The gate predicates use the first two ports as operands and the third for the result.
The copy and boundary variants constrain only their named ports. -/
@[expose] def Kind.test : Kind → BitString 3 → Bool
  | .constantFalse, bits => !bits 2
  | .constantTrue, bits => bits 2
  | .negation, bits => (!bits 0) == bits 2
  | .conjunction, bits => (bits 0 && bits 1) == bits 2
  | .disjunction, bits => (bits 0 || bits 1) == bits 2
  | .copyOutput, bits => bits 0 == bits 2
  | .junction, bits => (bits 0 == bits 1) && (bits 0 == bits 2)
  | .copyBoundary, bits => bits 0 == bits 1
  | .checkTrue, bits => bits 0
  | .unused, _ => true

/-- An input-copy check equates its first and third ports. -/
@[simp]
theorem Kind.test_copyOutput (bits : BitString 3) :
    Kind.copyOutput.test bits = (bits 0 == bits 2) := rfl

/-- A junction check equates its first port with both remaining ports. -/
@[simp]
theorem Kind.test_junction (bits : BitString 3) :
    Kind.junction.test bits = ((bits 0 == bits 1) && (bits 0 == bits 2)) := rfl

/-- An output-boundary check equates its first two ports. -/
@[simp]
theorem Kind.test_copyBoundary (bits : BitString 3) :
    Kind.copyBoundary.test bits = (bits 0 == bits 1) := rfl

/-- Each literal gate truth table tests the actual De Morgan operation. -/
theorem test_gate (op : Circuits.Boolean.Op) (bits : BitString 3) :
    (Kind.gate op).test bits =
      (interpretation op (fun j => bits (Fin.castLE ((arity_le_two op).trans (by decide)) j))
        == bits 2) := by
  cases op with
  | const b => cases b <;> cases h : bits 2 <;> simp [Kind.gate, Kind.test, interpretation, h]
  | not => rfl
  | and => rfl
  | or => rfl

/-- Opcode of a vertex check in the native literal pin routine. -/
@[expose] def Kind.tag : Kind → ℕ
  | .constantFalse => 0
  | .constantTrue => 1
  | .negation => 2
  | .conjunction => 3
  | .disjunction => 4
  | .copyOutput => 5
  | .junction => 6
  | .copyBoundary => 7
  | .checkTrue => 8
  | .unused => 9

/-- Literal eight-bit pin mask for each check, with the first truth-table entry in the low bit. -/
def Kind.mask : Kind → ℕ
  | .constantFalse => 15
  | .constantTrue => 240
  | .negation => 90
  | .conjunction => 135
  | .disjunction => 225
  | .copyOutput => 165
  | .junction => 129
  | .copyBoundary => 153
  | .checkTrue => 170
  | .unused => 255

/-- The native masks are exactly the truth-table fields read by the packed signed checker. -/
theorem Kind.mask_eq (k : Kind) : k.mask = (BitString.equivFin 8 (vertexTable k.test)).val := by
  cases k <;> decide

/-- Every literal mask is an eight-bit word. -/
theorem Kind.mask_le (k : Kind) : k.mask ≤ 255 := by cases k <;> decide

/-- Each binary digit of the emitted mask is the corresponding physical truth-table pin. -/
@[simp]
theorem Kind.mask_pin (k : Kind) (j : Fin 8) :
    k.mask.testBit j.val = vertexTable k.test j := by
  rw [k.mask_eq, BitString.testBit_equivFin]

private abbrev opcode : Fin 11 := 0

/-- Destination register of the literal checker pin mask. -/
abbrev mask : Fin 11 := 1

private def tests : List (Fin 11 × ℕ) :=
  [(2, 15), (3, 240), (4, 90), (5, 135), (6, 225), (7, 165), (8, 129), (9, 153), (10, 170)]

/-- One fixed native decoder selects the literal truth-table pins. -/
def maskCode : Code .exact 11 :=
  tests.foldr (fun (r, v) next => .branch (.eq opcode r) (.op (.const mask v)) next)
    (.op (.const mask 255))

/-- Initialize one selected table opcode and the fixed comparison constants. -/
@[expose] def initial (k : Kind) (m : ℕ → ℕ) : Data 11 :=
  ⟨![k.tag, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8], m⟩

/-- All gate, copy, junction and boundary masks are selected in at most nineteen ticks. -/
theorem maskCode_exec (w : ℕ) (k : Kind) (m : ℕ → ℕ) (hfit : Fits w 255) :
    ExecWithin w maskCode (initial k m) ((initial k m).set mask k.mask) 19 := by
  cases k <;> refine WP.execWithin ?_ <;>
    wram_exec [maskCode, tests, List.foldr, initial, Kind.tag, Kind.mask, hfit] <;>
    rfl

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins
