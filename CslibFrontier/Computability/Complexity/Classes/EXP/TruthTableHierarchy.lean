/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.BTTNonSparse
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.OneTTCollapse
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Separations

/-!
# The Polynomial-Time Truth-Table Completeness Hierarchy on `E` and `EXP`

Public barrel re-exporting the completeness-hierarchy theorems on `E` and `EXP`:

* `CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Defs`:
  `PolyTimeKTruthTableHard`, `PolyTimeKTruthTableComplete`, `PolyTimeBTTHard`,
  `PolyTimeTruthTableHard`, and `PolyTimeTruthTableComplete`.
* `CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.OneTTCollapse`:
  Homer–Kurtz–Royer (1993) collapse of `≤ᵖ_{1-tt}` hardness to `≤ᵖₘ` hardness on `E` and `EXP`.
* `CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.BTTNonSparse`:
  Buhrman–Homer (1992) / Watanabe (1987) unconditional `≤ᵖ_{btt}` non-sparseness of `E` and `EXP`.
* `CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Separations`:
  Watanabe (1987) strict separations `≤ᵖ_{k-tt} ⊊ ≤ᵖ_{(k+1)-tt}`, `≤ᵖ_{btt} ⊊ ≤ᵖ_{tt}`, and
  `≤ᵖ_{tt} ⊊ ≤ᵖ_T` on `E` and `EXP`.

## References

* [O. Watanabe, *A comparison of polynomial time completeness notions*][Watanabe1987]
* [H. Buhrman, S. Homer, *Superpolynomial Circuits, Almost Sparse Oracles and the Exponential
  Hierarchy*][BuhrmanHomer1992]
* [S. Homer, S. A. Kurtz, J. S. Royer, *On 1-truth-table-hard languages*][HomerKurtzRoyer1993]
-/
