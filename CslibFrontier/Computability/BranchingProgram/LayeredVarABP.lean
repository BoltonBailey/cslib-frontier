/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Basic
public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Composition
public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Constructors
public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.Paths
public import CslibFrontier.Computability.BranchingProgram.LayeredVarABP.ToABP

/-!
# Ring-independent layered variable algebraic branching programs

Umbrella module re-exporting the ring-independent layered variable ABP library:

1. `Basic`: `Cslib.BranchingPrograms.LayeredVarABP`, canonical source/sink vertices, structural
   measures (`width`, `vertexCount`, `edgeCount`), weighted matrix-product semantics
   (`stepMatrixAt`, `prefixVecAt`, `layerProdAt`, `evalAt`), and universal polynomial semantics
   (`stepMatrix`, `prefixVec`, `layerProd`, `eval`, `eval_map`, `aeval_eval`, `eval_eval`).
2. `Paths`: source-to-sink vertex paths (`Path`), path-sum characterizations
   (`evalAt_eq_sum_paths`, `eval_eq_sum_paths`), degree homogeneity (`isHomogeneous_eval`,
   `totalDegree_eval_le`), and layer reversal (`reverse`).
3. `Constructors`: variable renaming (`rename`), width-`1` constructors (`zero`, `singleVar`,
   `monomial`), and width padding (`padWidth`).
4. `Composition`: series composition (`concat`) and parallel sum (`add`).
5. `ToABP`: exact conversion into `Cslib.BranchingPrograms.ABP` (`toABP`, `edgeCount_toABP`,
   `eval_toABP`, `eval_toABP_X`).
-/
