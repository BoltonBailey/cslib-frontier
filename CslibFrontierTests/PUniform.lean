/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Circuit.Boolean.PUniform
import CslibFrontier.Computability.Circuit.Boolean.SanthanamWilliams
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for P-uniform circuit families

A concrete P-uniform family (one constant-`true` gate on `n` inputs), a language it decides in
`PUniformSIZE`, and a use of the Santhanam–Williams theorem at fixed `k` and `c`, through ordinary
imports.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PUniform

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM Filter

/-- One gate computing the constant `true`, on `n` inputs. -/
private def trueGate (n : ℕ) : Circuit signature n 1 :=
  Circuit.oneGate (σ := signature) (Op.const true) Fin.elim0

/-- The family of constant-`true` gates is P-uniform. -/
private theorem pUniform_trueGate : PUniform trueGate := by
  have hn : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  exact Circuit.computableCircuitCode_of_computableInPolyTime
    (Circuit.computableInPolyTime_code_oneGate (σ := signature) (encOp := encOp)
      (Op.const true) hn fun j => Fin.elim0 j)

/-- The language of all words is decided by P-uniform circuits with one gate. -/
example : (Set.univ : Language Bool) ∈ PUniformSIZE fun _ => 1 :=
  ⟨trueGate, pUniform_trueGate, Eventually.of_forall fun n =>
    ⟨le_of_eq (by simp [trueGate]), fun x => ⟨fun _ => trivial, fun _ => rfl⟩⟩⟩

/-- A concrete instance of the headline theorem: some language in `P` is not decided by P-uniform
circuits with `5 (n + 1) ^ 2` gates. -/
example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
    L ∉ PUniformSIZE fun n => 5 * (n + 1) ^ 2 :=
  let ⟨L, hL, h⟩ := exists_mem_P_notMem_PUniformSIZE 2
  ⟨L, hL, h 5⟩

end CslibFrontierTests.PUniform
