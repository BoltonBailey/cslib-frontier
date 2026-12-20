/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KeyedSort
meta import CslibFrontier.Computability.Circuit.Boolean.KeyedSort
import CslibFrontier.Computability.Circuit.Evaluation
meta import CslibFrontier.Computability.Circuit.Evaluation
meta import CslibFrontierTests.CircuitMaterialize

/-!
# Computed-key sorting clients

A parity key is computed from two bits; the third bit is unrelated payload. Exhaustive
checks compare recomputed keys and complete records against independent list sorting.
Boundary cases include empty keys, empty records, zero sorting depth and nonuniform gate costs.
The exhaustive check evaluates the 64-lane compiled circuit, which `eval64_laneBit_eq_eval` and
`chunkInputs64_laneBit` prove equal to `Circuit.eval interpretation` on every input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.KeyedSort

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontierTests.CircuitMaterialize

private def parityKey : Circuit signature 3 1 :=
  ((Formula.input (0 : Fin 3)).xor (Formula.input 1)).toCircuit

example (x : BitString 12) :
    Monotone (fun j => toLex (parityKey.eval interpretation
      (BitString.block ((keyedSortCircuit parityKey 2 true).eval interpretation x) j))) :=
  monotone_keyedSortCircuit parityKey 2 x

example : (keyedSortCircuit parityKey 2 true).size = 212 := by
  have h := four_mul_size_keyedSortCircuit parityKey 2 true
  have hk : parityKey.size = 5 := by
    simp only [parityKey, Formula.size_toCircuit, Formula.xor, Formula.or, Formula.and,
      Formula.not, Formula.size_gate, Formula.size_input, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  rw [hk] at h
  simp only [Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte] at h
  omega

example : ∀ ascending : Bool, ∀ x : BitString 3,
    (keyedSortCircuit parityKey 0 ascending).eval interpretation x = x := by
  dsimp only [BitonicSort.arity]
  decide +kernel

example (depth : ℕ) (ascending : Bool) :
    (keyedSortCircuit (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin 0))
      depth ascending).size = 0 := by
  have h := four_mul_size_keyedSortCircuit
    (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin 0)) depth ascending
  simpa using h

-- Empty record bodies still incur the cost of their nonempty temporary keys and comparisons.
example : (keyedSortCircuit (Circuit.oneGate (.const true) (Fin.elim0 : Fin 0 → Fin 0))
    1 true).size = 16 := by
  have h := four_mul_size_keyedSortCircuit
    (Circuit.oneGate (.const true) (Fin.elim0 : Fin 0 → Fin 0)) 1 true
  simp only [Circuit.size_oneGate, Nat.add_zero, Nat.one_ne_zero, ↓reduceIte] at h
  omega

example : (keyedSortCircuit (Circuit.oneGate (.const true) (Fin.elim0 : Fin 0 → Fin 0))
    1 true).evalVector interpretation Fin.elim0 = #v[] := rfl

-- The constructor computes keys even at depth zero, when their outputs are then discarded.
/-- info: 5 -/
#guard_msgs in
#eval (keyedSortCircuit parityKey 0 false).size

-- Empty keys preserve all records but need not preserve their original order.
/-- info: #[false, false, false, true, true, true, true, false] -/
#guard_msgs in
#eval
  let c := keyedSortCircuit (Circuit.wiring signature (Fin.elim0 : Fin 0 → Fin 2)) 2 true
  (c.evalVector interpretation ![false, false, false, true, true, false, true, true]).toArray

-- Constant, NOT, AND and OR gates have distinct prices; key computation is charged four times.
/-- info: 916 -/
#guard_msgs in
#eval (keyedSortCircuit parityKey 2 false).program.cost fun
  | .const false => 11
  | .const true => 13
  | .not => 7
  | .and => 3
  | .or => 5

-- All 4096 inputs of four three-bit records, in both directions: 8192 checks.
-- The reference key uses Boolean XOR directly, independently of the compiled key circuit.
/-- info: true -/
#guard_msgs in
#eval
  [false, true].all fun ascending =>
    let c := compileBoolCircuit (keyedSortCircuit parityKey 2 ascending)
    c.allInputs64 fun raw outs lane =>
      let inKey := fun i => raw.testBit (3 * i) ^^ raw.testBit (3 * i + 1)
      let outBit := fun idx => laneBit outs[idx]! lane
      let outKey := fun i => outBit (3 * i) ^^ outBit (3 * i + 1)
      let inVal := fun i => (raw >>> (3 * i)) &&& 7
      let outVal := fun i =>
        (outBit (3 * i)).toNat + 2 * (outBit (3 * i + 1)).toNat + 4 * (outBit (3 * i + 2)).toNat
      let inKeys := [inKey 0, inKey 1, inKey 2, inKey 3]
      let outKeys := [outKey 0, outKey 1, outKey 2, outKey 3]
      let sortedKeys := inKeys.mergeSort (· ≤ ·)
      let inVals := [inVal 0, inVal 1, inVal 2, inVal 3]
      let outVals := [outVal 0, outVal 1, outVal 2, outVal 3]
      outKeys == (if ascending then sortedKeys else sortedKeys.reverse) &&
        outVals.mergeSort (· ≤ ·) == inVals.mergeSort (· ≤ ·)

end CslibFrontierTests.KeyedSort
