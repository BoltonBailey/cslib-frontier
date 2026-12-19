/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Base
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Body
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Frame
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Oracle
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.TryC

/-!
# Explicit-stack Turing-machine body for `evalHPV`

Umbrella module re-exporting the explicit-stack multi-tape Turing-machine lowering of `evalHPV`
across five focused submodules:

* `CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Frame`: return
  record `HPVRet`, call-stack frame `HPVFrame`, ancestor oracle environment `oracleEnv`, budget
  `hpvBodyBudget`, width-capped step `stepAdvanceTMMin`, and mode-entry constructors.
* `CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Base`: Base Mode
  execution loop `baseRun`, dispatch step `baseBody`, word-size bounds, and `baseBody_inSpace`.
* `CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Oracle`:
  stack-scanning ancestor oracle `oracleDispatch`, unfolding lemmas, and `oracleBody_inSpace`.
* `CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.TryC`: Case 2
  (`tryC2Body`) and Case 1 (`tryC1Body`, `tryC1StartCode` via `Cslib.findCode`) dispatch steps,
  specifications, and space certificates `tryC2Body_inSpace`, `tryC1Body_inSpace`.
* `CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine.Body`: top-level
  recursive body `hpvBody`, unfolding lemmas `hpvBody_oracle`/`hpvBody_eq`, and `hpvBody_inSpace`
  for `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`.
-/
