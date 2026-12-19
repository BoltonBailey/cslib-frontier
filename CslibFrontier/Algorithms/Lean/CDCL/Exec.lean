/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Trail
public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Levels
public import CslibFrontier.Algorithms.Lean.CDCL.Exec.Analysis
public import CslibFrontier.Algorithms.Lean.CDCL.Exec.State
public import CslibFrontier.Algorithms.Lean.DPLL

/-! # The state and moves of the CDCL solver

Umbrella module re-exporting the executable CDCL solver state (`Cslib.Algorithms.Lean.CDCL.Exec`),
an instance of abstract DPLL with learning (`Cslib.Algorithms.Lean.CDCL.Step`), split into four
focused submodules:

* `Exec.Trail`: `XEntry`, `XTrail`, dual-array `ATrail` with segment algebra and fold lemmas, and
  `Reasons` with partial- and total-model root entailment.
* `Exec.Levels`: decision-level navigation (`XTrail.root`, `ATrail.rootPos`, `Split`,
  `XTrail.split`, `ATrail.newestDecision`, `ATrail.IsNewest`, `XTrail.dropLevels`, `ATrail.cutPos`).
* `Exec.Analysis`: MiniSat-style first-UIP conflict analysis (`Marks`, `Learned`, `analyzeGo`,
  `analyze`) and decision-free refutation (`Refutation`, `refuteGo`, `refute`).
* `Exec.State`: list-backed specification state (`ExecL`, `ExecL.Inv`), array-backed state
  (`Exec`, `Exec.Inv`), and move specifications (`afterConflict_spec`, `propagate_spec`,
  `decide_spec`, `restart_inv`, `forget_inv`).

## References

* [R. Nieuwenhuis, A. Oliveras, C. Tinelli, *Solving SAT and SAT Modulo Theories: From an Abstract
  Davis–Putnam–Logemann–Loveland Procedure to DPLL(T)*][NieuwenhuisOliverasTinelli2006], §2.4–2.5
-/
