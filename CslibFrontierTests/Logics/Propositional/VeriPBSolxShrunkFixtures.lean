/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init

/-! Fixtures for `solx` with shrunk variables, which VeriPB supports at revision `f50be284` (beyond
the VeriPB/CakePB documentation, 22 June 2026 edition, and CakePB `438b8f8`).

The instances and proofs `shrunk*` are the test instances `solution_excluding_shrunk*` and
`solution_shrunk_sol*` of the VeriPB repository at that revision (`tests/instances/correct/version3`
and `tests/instances/incorrect/version3`, MIT/Apache-2.0), copied verbatim; the `…Elab` proofs are
the kernel proofs that `veripb --elaborate` writes for the accepted ones, with the propagated
literals spelled out and the contradiction of `ENUMERATION_COMPLETE` named. The clients
`clause4`, `clause40` and `tseitin` are written for this test. They are shared by the `#guard`
tests of `CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk` and the decided clients of
`CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunkDecide`. -/

@[expose] public section

namespace CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk

/-- The instance `correct/version3/solution_excluding_shrunk.opb`. -/
def shrunkOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk.pbp`. -/
def shrunkPbp : String := "pseudo-Boolean proof version 3.0
f 2;
% Excludes the 4 solutions with x2 = 1.
solx *x1 x2 *x3;
% The remaining solution ~x1 ~x2 x3 is obtained by propagation.
solx;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 5;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk.pbp`. -/
def shrunkElab : String := "pseudo-Boolean proof version 3.0
f 2;
solx x2 *x1 *x3;
solx ~x1 ~x2 x3;
rup >= 1 : 3 2 1 4;
output NONE ;
conclusion ENUMERATION_COMPLETE 5 : 5;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_all_preserved.opb`. -/
def shrunkAllPreservedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x3 ;
1 x2 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_all_preserved.pbp`. -/
def shrunkAllPreservedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% All preserved variables are shrunk, so the excluding constraint is the contradiction `>= 1`.
solx x2 *x1 *x3;
output NONE;
conclusion ENUMERATION_COMPLETE 4;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_all_preserved.pbp`. -/
def shrunkAllPreservedElab : String := "pseudo-Boolean proof version 3.0
f 1;
solx x2 *x1 *x3;
output NONE ;
conclusion ENUMERATION_COMPLETE 4 : 2;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_propagation.opb`. -/
def shrunkPropagationOpb : String := "* #variable= 4 #constraint= 3
preserved: x1 x2 x3 x4 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
1 ~x2 1 x4 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_propagation.pbp`. -/
def shrunkPropagationPbp : String := "pseudo-Boolean proof version 3.0
f 3;
% The quick check fails as x4 is unassigned, but x4 is propagated to true.
solx *x1 x2 *x3;
% The first solx excluded the 4 solutions with x2 = 1 (and hence x4 = 1).
rup 1 ~x2 >= 1 ;
% The quick check fails as ~x1 x2 is not satisfied, but x1 is propagated to false.
solx ~x2 x3 *x4;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 6;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_propagation.pbp`. -/
def shrunkPropagationElab : String := "pseudo-Boolean proof version 3.0
f 3;
solx x2 x4 *x1 *x3;
rup 1 ~x2 >= 1 : ~ 4 3;
solx ~x1 ~x2 x3 *x4;
rup >= 1 : 5 2 1 6;
output NONE ;
conclusion ENUMERATION_COMPLETE 6 : 7;
end pseudo-Boolean proof;
"

/-- The instance `correct/version3/solution_excluding_shrunk_repeated.opb`. -/
def shrunkRepeatedOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `correct/version3/solution_excluding_shrunk_repeated.pbp`. -/
def shrunkRepeatedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Marking a variable as shrunk more than once has no additional effect.
solx x1 *x2 *x2;
rup >= 1 ;
output NONE;
conclusion ENUMERATION_COMPLETE 2;
end pseudo-Boolean proof;
"

/-- Elaborated by `veripb --elaborate` from `solution_excluding_shrunk_repeated.pbp`. -/
def shrunkRepeatedElab : String := "pseudo-Boolean proof version 3.0
f 1;
solx x1 *x2 *x2;
rup >= 1 : 2 1;
output NONE ;
conclusion ENUMERATION_COMPLETE 2 : 3;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_assigned.opb`. -/
def shrunkAssignedOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_assigned.pbp`. -/
def shrunkAssignedPbp : String := "pseudo-Boolean proof version 3.0
f 2;
solx *x1 x2 *x2 *x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_literal.opb`. -/
def shrunkLiteralOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_literal.pbp`. -/
def shrunkLiteralPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Only variables, not literals, can be marked as shrunk.
solx x1 *~x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_not_preserved.opb`. -/
def shrunkNotPreservedOpb : String := "* #variable= 2 #constraint= 1
preserved: x1 ;
1 x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_not_preserved.pbp`. -/
def shrunkNotPreservedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Only preserved variables can be shrunk, but x2 is not preserved.
solx x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_not_satisfied.opb`. -/
def shrunkNotSatisfiedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_not_satisfied.pbp`. -/
def shrunkNotSatisfiedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% The constraint is not satisfied if x1 and x2 are both false.
solx *x1 *x2 ~x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_objective.opb`. -/
def shrunkObjectiveOpb : String := "* #variable= 3 #constraint= 1
min: 1 x1 1 x2 ;
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_objective.pbp`. -/
def shrunkObjectivePbp : String := "pseudo-Boolean proof version 3.0
f 1;
% solx is not allowed when the problem has an objective, also with shrunk variables.
solx x3 *x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_preserved_unassigned.opb`. -/
def shrunkPreservedUnassignedOpb : String := "* #variable= 3 #constraint= 1
preserved: x1 x2 x3 ;
1 x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_preserved_unassigned.pbp`. -/
def shrunkPreservedUnassignedPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% The preserved variable x3 is neither assigned (even after propagation) nor marked as shrunk.
solx x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_propagated.opb`. -/
def shrunkPropagatedOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_propagated.pbp`. -/
def shrunkPropagatedPbp : String := "pseudo-Boolean proof version 3.0
f 2;
% ~x2 propagates ~x1, but x1 is marked as shrunk.
solx *x1 ~x2 *x3;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_excluding_shrunk_wrong_count.opb`. -/
def shrunkWrongCountOpb : String := "* #variable= 3 #constraint= 2
preserved: x1 x2 x3 ;
1 x1 1 x2 1 x3 >= 1 ;
1 ~x1 1 x2 >= 1 ;
"

/-- The proof `incorrect/version3/solution_excluding_shrunk_wrong_count.pbp`. -/
def shrunkWrongCountPbp : String := "pseudo-Boolean proof version 3.0
f 2;
solx *x1 x2 *x3;
solx;
rup >= 1 ;
output NONE;
% The first solx excludes 4 solutions, so 5 solutions are enumerated.
conclusion ENUMERATION_COMPLETE 2;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_shrunk_sol.opb`. -/
def shrunkInSolOpb : String := "* #variable= 2 #constraint= 1
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_shrunk_sol.pbp`. -/
def shrunkInSolPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Shrunk variables are only allowed in solx.
sol x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The instance `incorrect/version3/solution_shrunk_soli.opb`. -/
def shrunkInSoliOpb : String := "* #variable= 2 #constraint= 1
min: 1 x2 ;
1 x1 >= 1 ;
"

/-- The proof `incorrect/version3/solution_shrunk_soli.pbp`. -/
def shrunkInSoliPbp : String := "pseudo-Boolean proof version 3.0
f 1;
% Shrunk variables are only allowed in solx.
soli x1 *x2;
output NONE;
conclusion NONE;
end pseudo-Boolean proof;
"

/-- The clause `x1 ∨ x2 ∨ x3 ∨ x4`, preserving every variable: `15` projected solutions. -/
def clause4Opb : String := "* #variable= 4 #constraint= 1
preserved: x1 x2 x3 x4 ;
1 x1 1 x2 1 x3 1 x4 >= 1 ;
"

/-- The compressed enumeration of `clause4Opb`: `solx ~x1 … ~x(i-1) xi *x(i+1) … *x4` for
`i = 1, …, 4`, counting `8 + 4 + 2 + 1`, then `rup` of the contradiction `6` from the four
exclusions. -/
def clause4Pbp : String := "pseudo-Boolean proof version 3.0
f 1 ;
solx x1 *x2 *x3 *x4 ;
solx ~x1 x2 *x3 *x4 ;
solx ~x1 ~x2 x3 *x4 ;
solx ~x1 ~x2 ~x3 x4 ;
rup >= 1 ;
output NONE ;
conclusion ENUMERATION_COMPLETE 15 : 6 ;
end pseudo-Boolean proof ;
"

/-- `y ↔ (x1 ∨ x2)`, with `y` the auxiliary `x3` outside the preserved set `{x1, x2}`: all
four projections are solutions. -/
def tseitinOpb : String := "* #variable= 3 #constraint= 3
preserved: x1 x2 ;
1 ~x3 1 x1 1 x2 >= 1 ;
1 x3 1 ~x1 >= 1 ;
1 x3 1 ~x2 >= 1 ;
"

/-- The cover by three subcubes, `~x1 ~x2` with `~y`, `x1 *x2` and `~x1 x2` with `y`, counting
`1 + 2 + 1`, then `rup` of the contradiction `7`. -/
def tseitinPbp : String := "pseudo-Boolean proof version 3.0
f 3 ;
solx ~x1 ~x2 ~x3 ;
solx x1 *x2 x3 ;
solx ~x1 x2 x3 ;
rup >= 1 ;
output NONE ;
conclusion ENUMERATION_COMPLETE 4 : 7 ;
end pseudo-Boolean proof ;
"

/-- The cube `*x1 *x2` with `y`: rejected, as no single value of `y` works (with `~y`, VeriPB
propagates `~x1`). -/
def tseitinCube : String := "pseudo-Boolean proof version 3.0
f 3 ;
solx *x1 *x2 x3 ;
output NONE ;
conclusion NONE ;
end pseudo-Boolean proof ;
"

/-- `solution_excluding_shrunk_wrong_count` in the kernel form: `shrunkElab` claiming `2`. -/
def shrunkWrongCountElab : String := "pseudo-Boolean proof version 3.0
f 2;
solx x2 *x1 *x3;
solx ~x1 ~x2 x3;
rup >= 1 : 3 2 1 4;
output NONE ;
conclusion ENUMERATION_COMPLETE 2 : 5;
end pseudo-Boolean proof;
"

end CslibFrontierTests.Logics.Propositional.VeriPBSolxShrunk
