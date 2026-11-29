/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/
module
-- upstream: local-only (shared real circuit regression tests)

import CslibFrontier.Logics.RealArithmetic.CircuitEquation

/-! The second gate reads the same square wire twice. -/

set_option linter.privateModule false

namespace CslibFrontierTests.RealCircuitEquation

open Cslib.Circuits Cslib.Logic.RealArithmetic

private def doubledSquare : Program (arithSignature ℤ) 1 2 :=
  ((Program.empty : Program (arithSignature ℤ) 1 0).gate
    ⟨ArithOp.mul, fun _ => .input 0⟩).gate ⟨ArithOp.add, fun _ => .gate 0⟩

example (x : ℝ) :
    Fin.append (fun _ : Fin 1 => x) ![x * x, x * x + x * x] ∈
      doubledSquare.realGateGuard.solutionSet := by
  rw [Program.append_mem_realGateGuard_iff]
  funext i
  fin_cases i <;> rfl

-- The two shared gates are universally quantified under the guard, with the input fixed.
example (x : Fin 1 → ℝ) :
    x ∈ (doubledSquare.realUniversalMatrix (r := 1) (s := 0)
      (.eqZero (.var 2))).existsForallSolutionSet ↔ x 0 = 0 := by
  rw [Program.mem_realUniversalMatrix_iff]
  change (∀ _ : Fin 0 → ℝ, x 0 * x 0 + x 0 * x 0 = 0) ↔ _
  constructor
  · intro h
    have hz := h Fin.elim0
    simpa [← two_mul] using hz
  · intro hx y
    simp [hx]

end CslibFrontierTests.RealCircuitEquation
