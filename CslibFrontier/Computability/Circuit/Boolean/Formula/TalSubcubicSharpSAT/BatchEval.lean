/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.BranchBounds
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.FinalStage
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Params
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.ShrinkRound
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Trajectory

/-!
# Batch evaluation and semantic `#SAT` preservation for Tal's subcubic `#FormulaSAT` algorithm

Re-exports the public semantic and complexity interface of Tal's subcubic `#FormulaSAT` batch
evaluation pipeline (`Params`, `FinalStage`, `ShrinkRound`, `Trajectory`, `BranchBounds`).
-/
