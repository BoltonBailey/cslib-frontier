/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Computability.Circuit.Boolean.DuplicateFlags
meta import CslibFrontier.Computability.Circuit.Evaluation
meta import CslibFrontierTests.CircuitMaterialize

/-!
# Duplicate detection clients

Compare the circuit with a direct search through the original input, including unsorted keys,
repeated complete records, arbitrary key selectors, empty keys and singleton arrays. Exhaustive
checks evaluate the 64-lane compiled circuit, which `eval64_laneBit_eq_eval` and
`chunkInputs64_laneBit` prove equal to `Circuit.eval interpretation` on every input.
-/

namespace CslibFrontierTests.DuplicateFlags

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontierTests.CircuitMaterialize

example {r k : ℕ} (key : Fin k → Fin r) (d : ℕ)
    (x : BitString (BitonicSort.arity d * r)) (i : Fin (BitonicSort.arity d)) :
    (duplicateFlagsCircuit key d).eval interpretation x i = true ↔
      ∃ j, j ≠ i ∧ BitString.block x j ∘ key = BitString.block x i ∘ key :=
  eval_duplicateFlagsCircuit_iff key d x i

-- Every four-record input with three bits per record. The key reads positions 2 then 0;
-- the unselected payload bit must not affect which original positions receive true.
/-- info: true -/
#guard_msgs in
#eval
  let c := compileBoolCircuit (duplicateFlagsCircuit (![2, 0] : Fin 2 → Fin 3) 2)
  c.allInputs64 fun raw outs lane =>
    Nat.all 4 fun i _ =>
      let b2 := raw.testBit (3 * i + 2)
      let b0 := raw.testBit (3 * i)
      laneBit outs[i]! lane == Nat.any 4 fun j _ =>
        j != i && raw.testBit (3 * j + 2) == b2 && raw.testBit (3 * j) == b0

-- Repeated selectors are allowed; the same one-bit keys still determine the duplicates.
/-- info: true -/
#guard_msgs in
#eval
  let c := compileBoolCircuit (duplicateFlagsCircuit (fun _ : Fin 2 => (0 : Fin 1)) 2)
  c.allInputs64 fun raw outs lane =>
    Nat.all 4 fun i _ =>
      let bi := raw.testBit i
      laneBit outs[i]! lane == Nat.any 4 fun j _ => j != i && raw.testBit j == bi

-- Empty keys all agree, including on zero-width records; singleton arrays have no duplicates.
/-- info: (#[true, true, true, true], #[false], true) -/
#guard_msgs in
#eval
  let emptyKey : Fin 0 → Fin 0 := Fin.elim0
  let cSingleton := compileBoolCircuit (duplicateFlagsCircuit (![2, 0] : Fin 2 → Fin 3) 0)
  (((duplicateFlagsCircuit emptyKey 2).evalVector interpretation Fin.elim0).toArray,
    ((duplicateFlagsCircuit emptyKey 0).evalVector interpretation Fin.elim0).toArray,
    cSingleton.allInputs64 fun _ outs lane => !laneBit outs[0]! lane)

-- The already-sorted detector also admits the empty array, with no gates.
example : (adjacentDuplicateCircuit (Fin.elim0 : Fin 0 → Fin 2 → Fin 0)).size = 0 := by
  simp only [adjacentDuplicateCircuit, adjacentEqualityCircuit, Circuit.size_comp, Circuit.size_pi,
    Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]

-- The exact formula charges constants even when there are no comparisons or key bits.
example : (duplicateFlagsCircuit (Fin.elim0 : Fin 0 → Fin 0) 0).size = 2 := by
  rw [size_duplicateFlagsCircuit]
  rfl

example : (duplicateFlagsCircuit (![2, 0] : Fin 2 → Fin 3) 2).size = 272 := by
  rw [size_duplicateFlagsCircuit]
  rfl

-- Nonuniform weights distinguish the two constants, negations, AND gates and OR gates.
/-- info: (272, 814) -/
#guard_msgs in
#eval
  let cost : signature.Op → ℕ := fun
    | .const false => 7
    | .const true => 11
    | .not => 5
    | .and => 2
    | .or => 3
  let c := duplicateFlagsCircuit (![2, 0] : Fin 2 → Fin 3) 2
  (c.size, c.program.cost cost)

end CslibFrontierTests.DuplicateFlags
