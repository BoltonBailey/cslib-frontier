/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Defs
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Execution
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Soundness
public import CslibFrontier.Computability.Interactive.GKR.Verifier.Time

/-!
# Native word-level GKR verifier

Umbrella module re-exporting the GKR word verifier definitions (`Verifier.Defs`), soundness and
completeness (`Verifier.Soundness`), oracle-PPT/native clocks and `IP` membership
(`Verifier.Time`), and honest-prover/query/transcript execution properties (`Verifier.Execution`).
-/
