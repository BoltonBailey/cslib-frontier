/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BSS.Trace.SymRat
public import CslibFrontier.Computability.BSS.Trace.Extraction

/-!
# Symbolic rational tracing, circuit synthesis, and rational extraction for `AlgTree`

Umbrella module re-exporting the symbolic rational fraction engine and equality-branching symbolic
trace extraction ([Strassen1973b; Burgisser2000]):

* `CslibFrontier.Computability.BSS.Trace.SymRat`: formal polynomial fractions (`SymRat`),
  concrete/symbolic matching (`RatValsMatch`), division-free degree steps, and the reusable
  simultaneous arithmetic circuit `Synthesis` engine (`bssTraceStateSet`).
* `CslibFrontier.Computability.BSS.Trace.Extraction`: unified prime-ideal trace
  (`AlgTree.traceMod`), division-free `2 ^ mulDepth` degree bounds, and generic-path /
  Schwartz–Zippel rational extraction.

## References

* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (division elimination)
-/
