/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBProofText
import CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunkFixtures
-- `#guard` evaluates the checkers and the fixtures at compile time.
public meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
public meta import CslibFrontierTests.Logics.Propositional.VeriPBProofText
public meta import CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunkFixtures

/-! `solx` with shrunk variables (`solx x1 *x2 ;`), as VeriPB checks it at revision `f50be284`,
beyond the VeriPB/CakePB documentation (22 June 2026 edition) and CakePB `438b8f8`, in the text
front end of the kernel checker:

* the test instances `solution_excluding_shrunk*` of the VeriPB repository: the kernel proofs
  that `veripb --elaborate` writes for the four accepted ones are accepted with VeriPB's counts,
  and the rejected ones are rejected, including `solution_excluding_shrunk_wrong_count` in the
  kernel form;
* the one-clause family `x1 ∨ … ∨ xn` with `n` compressed `solx` steps, for `n = 40` (VeriPB
  verifies `1099511627775` solutions; a count off by one is rejected);
* the error cases of VeriPB (a shrunk variable not preserved, assigned, or a literal), the rules
  unchanged for `solx` (no objective, no unchecked deletion), and `*x` only in `solx`;
* the printer of `CslibFrontierTests.Logics.Propositional.VeriPBProofText`, read back.

CakePB `438b8f8` fails to parse every `solx` with a shrunk variable (`unable to parse line`), so
these proofs are checked by VeriPB and by this checker only. VeriPB also propagates the literals
of a solution, and accepts `ENUMERATION_COMPLETE n` without the contradiction; the kernel format,
and this checker, do neither, so the proofs as VeriPB's tests write them are rejected unless they
are already in the kernel format. -/

set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Text
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### VeriPB's tests -/

-- The kernel proofs elaborated by VeriPB are accepted, with VeriPB's counts.
#guard checkOPB shrunkOpb shrunkElab == some (.enumComplete 5 5)
#guard checkOPB shrunkAllPreservedOpb shrunkAllPreservedElab == some (.enumComplete 4 2)
#guard checkOPB shrunkPropagationOpb shrunkPropagationElab == some (.enumComplete 6 7)
#guard checkOPB shrunkRepeatedOpb shrunkRepeatedElab == some (.enumComplete 2 3)
-- So is `ENUMERATION_PARTIAL` with the same count; as in VeriPB, the count must match.
#guard checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 5") ==
  some (.enumPartial 5)
#guard (checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 4")).isNone
#guard (checkOPB shrunkOpb (shrunkElab.replace "COMPLETE 5 : 5" "PARTIAL 6")).isNone
-- `solution_excluding_shrunk_wrong_count` in the kernel form: the first `solx` counts `4`, so the
-- count is `5`, not `2` (VeriPB rejects).
#guard (checkOPB shrunkWrongCountOpb shrunkWrongCountElab).isNone
#guard shrunkWrongCountElab == shrunkElab.replace "COMPLETE 5" "COMPLETE 2"
#guard checkOPB shrunkWrongCountOpb shrunkElab == some (.enumComplete 5 5)
-- As VeriPB's tests write them, the accepted proofs need propagation (`solx;`, or literals that
-- satisfy a constraint only after propagation) or name no contradiction: not kernel proofs.
#guard (checkOPB shrunkOpb shrunkPbp).isNone
#guard (checkOPB shrunkAllPreservedOpb shrunkAllPreservedPbp).isNone
#guard (checkOPB shrunkPropagationOpb shrunkPropagationPbp).isNone
#guard (checkOPB shrunkRepeatedOpb shrunkRepeatedPbp).isNone
-- With the contradiction named, `solution_excluding_shrunk_all_preserved` is a kernel proof: the
-- exclusion of `solx x2 *x1 *x3` is the contradiction `0 >= 1`, numbered `2`.
#guard checkOPB shrunkAllPreservedOpb (shrunkAllPreservedPbp.replace "COMPLETE 4;"
  "COMPLETE 4 : 2;") == some (.enumComplete 4 2)
-- VeriPB's rejected tests are rejected.
#guard (checkOPB shrunkAssignedOpb shrunkAssignedPbp).isNone
#guard (checkOPB shrunkLiteralOpb shrunkLiteralPbp).isNone
#guard (checkOPB shrunkNotPreservedOpb shrunkNotPreservedPbp).isNone
#guard (checkOPB shrunkNotSatisfiedOpb shrunkNotSatisfiedPbp).isNone
#guard (checkOPB shrunkObjectiveOpb shrunkObjectivePbp).isNone
#guard (checkOPB shrunkPreservedUnassignedOpb shrunkPreservedUnassignedPbp).isNone
#guard (checkOPB shrunkPropagatedOpb shrunkPropagatedPbp).isNone
#guard (checkOPB shrunkWrongCountOpb shrunkWrongCountPbp).isNone
#guard (checkOPB shrunkInSolOpb shrunkInSolPbp).isNone
#guard (checkOPB shrunkInSoliOpb shrunkInSoliPbp).isNone
-- Without their shrunk variables, the proofs of `sol` and `soli` are accepted: the rejection is
-- that of `*x2`.
#guard checkOPB shrunkInSolOpb (shrunkInSolPbp.replace " *x2" "") == some .noClaim
#guard checkOPB shrunkInSoliOpb (shrunkInSoliPbp.replace "x1 *x2" "x1 ~x2") == some .noClaim

/-! ### Error cases and the unchanged rules -/

/-- A proof of one `solx` line `l` for `shrunkOpb` with no claim. -/
def oneSolx (l : String) : String :=
  s!"pseudo-Boolean proof version 3.0\nf 2;\n{l}\noutput NONE;\nconclusion NONE;\n" ++
    "end pseudo-Boolean proof;\n"

#guard checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;") == some .noClaim
-- The order of the items does not matter.
#guard checkOPB shrunkOpb (oneSolx "solx x2 *x3 *x1;") == some .noClaim
-- A shrunk variable assigned by the solution (VeriPB's `SolutionShrunkVarAssigned`).
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x2;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 ~x3 *x3;")).isNone
-- A preserved variable neither assigned nor shrunk.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2;")).isNone
-- A shrunk literal, or a starred token that is not a variable, does not parse.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *~x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 **x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 * x3;")).isNone
-- A literal must satisfy the constraints whatever the shrunk variables are: `x1 x3` with `x2`
-- shrunk fails `~x1 + x2 >= 1` at `x2 = 0`.
#guard (checkOPB shrunkOpb (oneSolx "solx x1 *x2 x3;")).isNone
-- Not after an unchecked deletion (VeriPB and the rule without shrunk variables reject).
#guard (checkOPB shrunkOpb (oneSolx "delc 2;\nsolx *x1 x2 *x3;")).isNone
-- A variable shrunk twice counts once (VeriPB's `solution_excluding_shrunk_repeated`), so this
-- count is `4 + 1`.
#guard checkOPB shrunkOpb (shrunkElab.replace "solx x2 *x1 *x3;" "solx x2 *x1 *x3 *x1;") ==
  some (.enumComplete 5 5)
-- The exclusion of a `solx` with shrunk variables excludes its whole subcube: logging a point
-- of it afterwards is rejected.
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;\nsolx x1 x2 x3;")).isNone
#guard (checkOPB shrunkOpb (oneSolx "solx *x1 x2 *x3;\nsolx ~x1 x2 *x3;")).isNone

/-! ### The one-clause family -/

/-- The name `xi`. -/
def var (i : ℕ) : String := s!"x{i}"

/-- The clause `x1 ∨ … ∨ xn`, preserving every variable. -/
def clauseOpb (n : ℕ) : String :=
  s!"* #variable= {n} #constraint= 1\npreserved: " ++
    " ".intercalate ((List.range n).map (var ∘ (· + 1))) ++ " ;\n" ++
    String.join ((List.range n).map fun i => s!"1 {var (i + 1)} ") ++ ">= 1 ;\n"

/-- The compressed enumeration of `clauseOpb n` claiming `c` solutions: for `i = 1, …, n`,
`solx ~x1 … ~x(i-1) xi *x(i+1) … *xn`, counting `2 ^ (n - i)`, and the contradiction `n + 2`
by `rup`. -/
def clausePbp (n c : ℕ) : String :=
  "pseudo-Boolean proof version 3.0\nf 1 ;\n" ++
    String.join ((List.range n).map fun i =>
      "solx " ++ " ".intercalate ((List.range n).map fun j =>
        if j < i then "~" ++ var (j + 1) else if j = i then var (j + 1) else "*" ++ var (j + 1))
        ++ " ;\n") ++
    s!"rup >= 1 ;\noutput NONE ;\nconclusion ENUMERATION_COMPLETE {c} : {n + 2} ;\n" ++
    "end pseudo-Boolean proof ;\n"

#guard clauseOpb 4 == clause4Opb
#guard clausePbp 4 15 == clause4Pbp
-- `n = 40`: `2 ^ 40 - 1` projections in `40` steps (VeriPB verifies it).
#guard checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40 - 1)) == some (.enumComplete (2 ^ 40 - 1) 42)
-- A count off by one is rejected (VeriPB rejects it).
#guard (checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40 - 2))).isNone
#guard (checkOPB (clauseOpb 40) (clausePbp 40 (2 ^ 40))).isNone

/-! ### The cover respecting an auxiliary variable -/

#guard checkOPB tseitinOpb tseitinPbp == some (.enumComplete 4 7)
#guard (checkOPB tseitinOpb tseitinCube).isNone
#guard (checkOPB tseitinOpb (tseitinCube.replace "x3 ;" "~x3 ;")).isNone

/-! ### Printing and reading back -/

/-- The kernel steps of `tseitinPbp`, with the shrunk variable `x2` of the second `solx`, and the
hints of the closing `rup` that `veripb --elaborate` writes. -/
def tseitinSteps : List TopStep :=
  [.solx [(0, false), (1, false), (2, false)], .solx [(0, true), (2, true)] [1],
    .solx [(0, false), (1, true), (2, true)], .step (.rup ⟨[], 1⟩ [.id 5, .id 6, .id 4])]

-- The printer writes `*x2`, and the parser reads the steps back.
#guard stepText (.solx [(0, true), (2, true)] [1]) == "solx x1 x3 *x2 ;\n"
#guard (parseProof 3 3 (pbpText 3 ⟨tseitinSteps, .enumComplete 4 7⟩)).map
    (fun P => (reprStr P.steps, P.conclusion)) == some (reprStr tseitinSteps, .enumComplete 4 7)
-- The printed proof checks.
#guard checkOPB tseitinOpb (pbpText 3 ⟨tseitinSteps, .enumComplete 4 7⟩) ==
  some (.enumComplete 4 7)

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
