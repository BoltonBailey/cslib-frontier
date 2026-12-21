/-
Copyright (c) 2026 Christian Reitwiessner, Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryField
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryFieldHorner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryIrreducible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryModulus
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.CodeArithmetic
meta import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BinaryFieldHorner
meta import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
meta import Mathlib.Data.Nat.Log

/-!
# Binary-field, irreducible-modulus, binary-log, and multiplication-facade tests

Consolidated executable, boundary, and `fun_prop` tests for binary-field arithmetic, Horner
evaluation, modulus search, binary `clog`, and multiplication automation.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BinaryFieldHorner

open Turing Turing.BinaryField

/-- The native evaluator supplies linear workspace through an ordinary import. -/
example :
    MultiTapeTM.ComputableInSpaceWithOutput HornerInput.evaluate encHornerInput encCoefficients
    (fun p => (encHornerInput p).length) :=
  HornerInput.evaluate_inSpace

/-- The evaluator's public equation determines the result of a request with no blocks. -/
example : (Turing.BinaryField.HornerInput.mk [true, true, true] [true, false] 9 0).evaluate =
    [] := by
  rw [Turing.BinaryField.HornerInput.evaluate_eq]
  exact Cslib.BinaryField.hornerBits_eq_iterate 2
    (Cslib.BinaryField.fieldMulMod [true, true, true]) [true, false]
    (fun i => Cslib.BitString.lowBits 2 (9 >>> (2 * i))) 0

-- The packed blocks encode `1 + X·t`. At `t = X`, this reduces to `X` modulo `X² + X + 1`.
set_option linter.hashCommand false in
#guard (Turing.BinaryField.HornerInput.mk [true, true, true] [false, true] 9 2).evaluate ==
  [false, true]

end CslibFrontierTests.Merged.BinaryFieldHorner

namespace CslibFrontierTests.Merged.BinaryFieldPower

-- This module only supplies regression tests.

namespace CslibFrontierTests.BinaryFieldPower

open Cslib Cslib.BinaryField Turing.MultiTapeTM

-- In GF(4), X has order three. The exponent 2^41 + 3 has remainder two modulo three,
-- and reversing its digits gives remainder one. The extra coordinate is ignored.
example :
    let table := powerMulTable [true, true, true]
    powerWordBinary table [false, true, true] (2 ^ 41 + 3) = [true, true] ∧
      powerWordBinary table [] 0 = [true] := by
  decide +kernel

example : ComputableInPolyTime
    (fun e => powerWordBinary (powerMulTable [true, true, true]) [false, true] e)
    encNat encBits := by
  fun_prop

end CslibFrontierTests.BinaryFieldPower

end CslibFrontierTests.Merged.BinaryFieldPower

namespace CslibFrontierTests.Merged.BinaryFieldSpace

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.BinaryField Cslib.BinaryField

-- At degree one, X has root zero and X + 1 has root one after reduction.
set_option linter.hashCommand false in
#guard findPrimitiveCode 1 == none && findPrimitiveCode 2 == some 3

-- X * X = X + 1 modulo X² + X + 1.
example : fieldMulMod [true, true, true] [false, true] [false, true] =
    [true, true] := by decide

-- Missing high coefficients are zero, and overlong inputs are truncated to the degree.
example : fieldMulMod [true, true, true] [true] [true, false, true] =
    [true, false] := by decide

example : fieldMulMod [] [true] [true] = [] := by decide

example : ComputableInSpaceWithOutput
    (fun p : MulInput => fieldMulMod p.modulus p.right p.left)
    encMulInput encCoefficients (fun p => (encMulInput p).length) := by
  have hid : ComputableInSpaceWithOutput (fun p : MulInput => p) encMulInput encMulInput
      (fun p => (encMulInput p).length) := of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)
  exact budget_comp_linear fieldMulMod_inSpace
    (encMulInput_mk_budget (encMulInput_modulus_budget hid)
      (encMulInput_right_budget hid) (encMulInput_left_budget hid))

-- X² reduces to X + 1 modulo X² + X + 1.
example : Cslib.modBits [true, true, true] [false, false, true] = [true, true] := by decide

-- Even short dividends produce the degree-sized word, while degree zero produces none.
example : Cslib.modBits [true, true, true] [true] = [true, false] := by decide
example : Cslib.modBits [true] [true, false, true] = [] := by decide
example : Cslib.modBits [] [true, false, true] = [] := by decide

-- The certificate also covers malformed nonmonic words under the evaluator's total semantics.
example : (Cslib.modBits [true, false, false] [false, false, true]).length ≤ 2 := by decide

-- Preserve the supplied modulus across two native scalar calls with different input records.
example : ComputableInSpaceWithOutput
    (fun p : MulInput => Cslib.modBits p.modulus (fieldMulMod p.modulus p.left p.right))
    encMulInput encCoefficients (fun p => (encMulInput p).length) := by
  have hid : ComputableInSpaceWithOutput (fun p : MulInput => p) encMulInput encMulInput
      (fun p => (encMulInput p).length) := of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)
  exact budget_comp_linear
    (g := fun p : RemainderInput => Cslib.modBits p.modulus p.dividend) modBits_inSpace
    (encRemainderInput_mk_budget (encMulInput_modulus_budget hid) fieldMulMod_inSpace)

end CslibFrontierTests.Merged.BinaryFieldSpace

namespace CslibFrontierTests.Merged.BinaryIrreducibleSpace

open Cslib Turing.BinaryField Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

-- X² + X + 1 is irreducible; X² + 1 has divisor X + 1.
example : isIrreducibleCode 7 = true := by decide
example : isIrreducibleCode 5 = false := by decide
example : divisorPasses 5 3 = false := by decide
example : divisorPasses 7 3 = true := by decide

-- Zero/one divisors pass the degree guard; candidate zero/one still fails irreducibility.
example : divisorPasses 0 0 = true := by decide
example : isIrreducibleCode 0 = false := by decide
example : isIrreducibleCode 1 = false := by decide

-- The live cursor advances even when the accumulated answer has become false.
example : (trialRun ⟨5, 2, 2⟩).good = false ∧ (trialRun ⟨5, 2, 2⟩).divisor = 4 := by decide
example : (trialRun ⟨7, 2, 2⟩).good = true := by decide
example : (trialRun ⟨5, 3, 0⟩).good = true ∧ (trialRun ⟨5, 3, 0⟩).divisor = 3 := by decide

-- Compose binary successor arithmetic with the actual native irreducibility test.
example : ComputableInSpaceWithOutput (fun n : ℕ => isIrreducibleCode (n + 1))
    encNat encBool (fun n => (encNat n).length) := by
  have hid : ComputableInSpaceWithOutput (fun n : ℕ => n) encNat encNat
      (fun n => (encNat n).length) := of_inO (ComputableInOWithOutput.of_eq fun _ => rfl)
  exact budget_comp_linear isIrreducibleCode_inSpace (budget_natSucc hid)

-- The returned native register record can be consumed through its named accumulator field.
example : ComputableInSpaceWithOutput (fun p : TrialInput => (trialRun p).good)
    encTrialInput encBool (fun p => (encTrialInput p).length) :=
  encTrialState_good_budget trialRun_inSpace

end CslibFrontierTests.Merged.BinaryIrreducibleSpace

namespace CslibFrontierTests.Merged.BinaryModulusSpace

namespace CslibFrontierTests.BinaryModulusSpace

open Cslib Cslib.BinaryField Turing.BinaryField
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- A passing candidate zero is kept as a successful answer. -/
example : Cslib.findCode (fun _ => true) 0 3 = some 0 := rfl

/-- Degree three chooses the first passing code, 11, in little-endian order. -/
example : modulusBitsScan 3 = [true, true, false, true] := by
  rw [modulusBitsScan_eq_findCode]
  decide

/-- There is no irreducible code of degree zero, so the total search returns an empty word. -/
example : modulusBitsScan 0 = [] := by
  rw [modulusBitsScan_eq_findCode]
  decide

/-- Native modulus search can retain the degree in the same linear space bound. -/
example :
    ComputableInSpaceWithOutput (fun w => (w, modulusBitsScan w)) encNat (encProd encNat encBits)
      (fun w => w + 1) := by
  have hin : (fun w => (encNat w).length) ≼ fun w => w + 1 :=
    .of_le fun w => (length_encNat_le_self w).trans (Nat.le_succ w)
  exact budget_prod (budget_id hin) modulusBitsScan_inSpace

end CslibFrontierTests.BinaryModulusSpace

end CslibFrontierTests.Merged.BinaryModulusSpace

namespace CslibFrontierTests.Merged.BinaryClog

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

-- Ceiling logarithms distinguish exact powers from their next integers and handle zero/one.
/-- info: [0, 0, 1, 2, 2, 3, 3, 3, 3, 4] -/
#guard_msgs in
#eval (List.range 10).map (Nat.clog 2)

-- Ceiling logarithms distinguish exact powers from their next integers, handle zero/one, and
-- separate ceiling from floor at non-powers.
example :
    (Nat.clog 2 1024 = 10 ∧ Nat.clog 2 1025 = 11 ∧
      (encNat 1024).length = 11 ∧ (encUnary (Nat.clog 2 1024)).length = 10) ∧
    (2 ^ Nat.clog 2 3 = 4 ∧ 2 ^ Nat.clog 2 4 = 4 ∧
      2 ^ Nat.clog 2 0 = 1 ∧ 2 ^ Nat.clog 2 1 = 1) ∧
    (¬ 3 ≤ 2 ^ Nat.log 2 3 ∧ 3 ≤ 2 ^ Nat.clog 2 3) ∧
    ((encNat (Nat.clog 2 0)).length = 0 ∧ (encNat (Nat.clog 2 1)).length = 0 ∧
      (encNat (Nat.clog 2 1024)).length = 4 ∧ (encNat (Nat.clog 2 1025)).length = 4) := by
  decide

-- Binary-output frontends return `encNat` words and compose cleanly with `binary_two_pow`,
-- `fun_prop`, and `binary_add`.
example :
    ComputableInPolyTime (fun B : ℕ => 2 ^ Nat.clog 2 B) encNat encNat ∧
      ComputableInPolyTime (fun n : ℕ => Nat.clog 2 (Nat.clog 2 n)) encNat encNat ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => Nat.clog 2 (p.1 + p.2))
        (encProd encNat encNat) encNat ∧
      ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < 2 ^ p.2))
        (encProd encUnary encUnary) encBool :=
  ⟨binary_two_pow.comp binary_clog_two, by fun_prop, binary_clog_two_nat' binary_add, by fun_prop⟩

end CslibFrontierTests.Merged.BinaryClog

namespace CslibFrontierTests.Merged.BinaryMultiplicationFacade

open Turing.MultiTapeTM

example {α : Type} {input : α ↪ List Bool} {left right : α → ℕ}
    (hl : ComputableInPolyTime left input encNat)
    (hr : ComputableInPolyTime right input encNat) :
    ComputableInPolyTime (fun a => left a * right a) input encNat := by
  fail_if_success (clear hr; fun_prop)
  fail_if_success (clear hl; fun_prop)
  fun_prop

example : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * p.2)
    (encProd encNat encNat) encNat := by
  fun_prop

end CslibFrontierTests.Merged.BinaryMultiplicationFacade

namespace CslibFrontierTests.BinaryFieldCoordinates

open Cslib Cslib.BinaryField

-- The least linear modulus is X. The root therefore represents zero.
example : (equivFin (by decide : 1 ≠ 0) (AdjoinRoot.root (leastIrreducible 1))).val = 0 := by
  have h : leastIrreducible 1 = polyOfCode 2 := by
    rw [← polyOfCode_leastIrreducibleCode (B := 4) (by decide) (by decide),
      show leastIrreducibleCode 4 1 = 2 by decide +kernel]
  have hz : AdjoinRoot.root (leastIrreducible 1) = 0 := by
    rw [← AdjoinRoot.mk_X, ← polyOfCode_two, ← h, AdjoinRoot.mk_self]
  rw [hz, val_equivFin_zero]

private theorem modulus_two : leastIrreducible 2 = polyOfCode 7 := by
  rw [← polyOfCode_leastIrreducibleCode (B := 8) (by decide) (by decide),
    show leastIrreducibleCode 8 2 = 7 by decide +kernel]

-- With the high bit set, shifting the root requires a reduction.
example :
    (equivFin (by decide : 2 ≠ 0)
      (AdjoinRoot.root (leastIrreducible 2) * AdjoinRoot.root (leastIrreducible 2))).val = 3 := by
  rw [val_equivFin_mul_root _ modulus_two, val_equivFin_root (by decide : 1 < 2)]
  decide +kernel

-- Shifting one needs no reduction.
example :
    (equivFin (by decide : 2 ≠ 0) (1 * AdjoinRoot.root (leastIrreducible 2))).val = 2 := by
  rw [val_equivFin_mul_root _ modulus_two, val_equivFin_one]
  decide +kernel

-- A six-bit product crosses the modulus degree. Compute the modulus by bounded search.
example :
    let α := AdjoinRoot.root (leastIrreducible 6)
    (equivFin (by decide : 6 ≠ 0) ((α ^ 5 + α) * α)).val = 7 := by
  have h := (polyOfCode_leastIrreducibleCode (B := 128) (p := 6) (by decide) (by decide)).symm
  dsimp only
  rw [val_equivFin_mul _ h, val_equivFin_add, val_equivFin_pow _ h,
    val_equivFin_root (by decide : 1 < 6)]
  decide +kernel

end CslibFrontierTests.BinaryFieldCoordinates
