/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Probabilistic

/-! Tests for decomposable probabilistic circuits, through an ordinary import: a circuit computing
`2 (x 0 ∧ x 1)` with a negative weight, its decomposability, and its simulation by a syntactically
multilinear circuit computing the multilinear representative of `x 0 ∧ x 1`. -/

public section

namespace CslibFrontierTests.ProbabilisticCircuit

open Cslib Cslib.Circuits Cslib.Circuits.Probabilistic BitString

/-- `(3 · x 0 - 1 · x 0) · x 1`, with leaves for the identity, a weighted sum with a negative
weight, and a product. -/
def andCircuit : Circuit (signature ℚ) 2 1 where
  program := (Cslib.Circuits.Program.empty : Cslib.Circuits.Program (signature ℚ) 2 0)
    |>.gate ⟨Op.leaf fun b => if b then 1 else 0, ![Wire.input 0]⟩
    |>.gate ⟨Op.leaf fun b => if b then 1 else 0, ![Wire.input 1]⟩
    |>.gate ⟨Op.sum 3 (-1), ![Wire.gate 0, Wire.gate 0]⟩
    |>.gate ⟨Op.mul, ![Wire.gate 2, Wire.gate 1]⟩
  outputs := fun _ => Wire.gate 3

theorem andCircuit_decomposable : andCircuit.program.IsDecomposableAt (· = .mul) := by
  decide

theorem andCircuit_eval (x : Fin 2 → Bool) :
    andCircuit.eval (interpretation ℚ) (bitPoint x) 0 = 2 * bitVal ℚ (x 0 && x 1) := by
  change ((3 : ℚ) * (0 * (1 - bitVal ℚ (x 0)) + 1 * bitVal ℚ (x 0)) +
    -1 * (0 * (1 - bitVal ℚ (x 0)) + 1 * bitVal ℚ (x 0))) *
      (0 * (1 - bitVal ℚ (x 1)) + 1 * bitVal ℚ (x 1)) = _
  cases x 0 <;> cases x 1 <;> norm_num [bitVal]

example : ∃ A : Circuit (arithSignature ℚ) 2 1, A.IsSyntacticallyMultilinear ∧
    (A.ComputesMultilinear fun x => x 0 && x 1) ∧ A.size ≤ 5 * andCircuit.size + 2 :=
  exists_syntacticallyMultilinear andCircuit_decomposable two_ne_zero andCircuit_eval

end CslibFrontierTests.ProbabilisticCircuit
