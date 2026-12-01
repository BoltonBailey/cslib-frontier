/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunkFixtures
-- `import all`: the kernel evaluates the parsers and checkers of `Text` and the step `stepTop` of
-- `Redundance`, whose bodies are not exposed, to decide the acceptance of the fixtures.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Text

/-! Decided clients of the enumeration count with shrunk variables (`solx x1 *x2 ;`, VeriPB at
revision `f50be284`, beyond the VeriPB/CakePB documentation of 22 June 2026 and CakePB): the
acceptance of the compressed enumeration of the clause `x1 ∨ x2 ∨ x3 ∨ x4` (four `solx` steps
for `15` projections), of the cover of `y ↔ (x1 ∨ x2)` by three subcubes, and of the kernel
proofs that VeriPB elaborates from its tests `solution_excluding_shrunk*`, and the rejection of
the cube `*x1 *x2` and of `solution_excluding_shrunk_wrong_count`, are checked by
`decide +kernel`, and the soundness theorem of `ENUMERATION_COMPLETE` is applied to them.

Without shrunk variables, every accepted proof for the clause needs at least `15` `solx` steps,
as each counts `1` (`Cslib.Logic.PL.VeriPB.TopStep.count`,
`Cslib.Logic.PL.VeriPB.logCount_runTop`). -/

set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text

/-- The compressed enumeration of `x1 ∨ x2 ∨ x3 ∨ x4` is accepted with
`ENUMERATION_COMPLETE 15 : 6`. -/
theorem clause4_accepted : checkOPB clause4Opb clause4Pbp = some (.enumComplete 15 6) := by
  decide +kernel

-- So the clause has exactly `15` projected solutions.
example : ∃ I P, parseOPB clause4Opb = some I ∧ I.preserved = some P ∧
    (projections I.constraints P).encard = 15 :=
  encard_eq_of_checkOPB_enumComplete (out := none) clause4_accepted

/-- The cover of `y ↔ (x1 ∨ x2)` by the subcubes `~x1 ~x2`, `x1 *x2` and `~x1 x2` is accepted
with `ENUMERATION_COMPLETE 4 : 7`. -/
theorem tseitin_accepted : checkOPB tseitinOpb tseitinPbp = some (.enumComplete 4 7) := by
  decide +kernel

/-- The single cube `*x1 *x2` is rejected: no value of `y` works for all four projections. -/
theorem tseitinCube_rejected : checkOPB tseitinOpb tseitinCube = none := by
  decide +kernel

/-- The kernel proofs that VeriPB elaborates from its four accepted tests are accepted, with
VeriPB's counts `5`, `4`, `6` and `2`. -/
theorem veripb_shrunk_accepted :
    checkOPB shrunkOpb shrunkElab = some (.enumComplete 5 5) ∧
      checkOPB shrunkAllPreservedOpb shrunkAllPreservedElab = some (.enumComplete 4 2) ∧
      checkOPB shrunkPropagationOpb shrunkPropagationElab = some (.enumComplete 6 7) ∧
      checkOPB shrunkRepeatedOpb shrunkRepeatedElab = some (.enumComplete 2 3) := by
  decide +kernel

/-- `solution_excluding_shrunk_wrong_count`, in the kernel form, is rejected: the count is `5`,
not `2`. -/
theorem veripb_shrunk_wrongCount_rejected :
    checkOPB shrunkWrongCountOpb shrunkWrongCountElab = none := by
  decide +kernel

-- So `x1 + x2 + x3 >= 1` and `~x1 + x2 >= 1` have exactly `5` projected solutions.
example : ∃ I P, parseOPB shrunkOpb = some I ∧ I.preserved = some P ∧
    (projections I.constraints P).encard = 5 :=
  encard_eq_of_checkOPB_enumComplete (out := none) veripb_shrunk_accepted.1

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
