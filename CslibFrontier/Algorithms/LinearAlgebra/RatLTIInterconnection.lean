/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Foundations.Analysis.ODE.Interconnection

/-!
# Series and parallel connections of rational LTI models

The executable counterparts of `Cslib.ForMathlib.LTISystem.series` and
`Cslib.ForMathlib.LTISystem.parallel` on the rational models
`Cslib.LinearAlgebra.RatLTI` of the impulse-response certificates. `RatLTI.series` and
`RatLTI.parallel` compute the rows of the block realizations, with the products recomputed by the
kernel-reducible `rowsMul`, so that the existing checkers (`EnergyCert`, `DecayCert`, ...) run on
the composite model by `decide +kernel`. The state `Fin (n₁ + n₂)` lists the states of the first
model, then those of the second. The rows of each block matrix are those of
`Cslib.RowTable.ofMatrix`, read back by `Cslib.LinearAlgebra.ofLists_rows_ofMatrix`.

## Padding and truncation

As everywhere in the rational layer, a model's rows are read at its declared dimensions by
`Mathlib.Tactic.Matrix.ofLists`: a missing row or entry reads as `0`, and extra rows or entries
are ignored. `RatLTI.series` and `RatLTI.parallel` read their arguments the same way, so a
malformed argument behaves as its padded and truncated matrix, which is also what
`RatLTI.toSystem` reads. The composite always has exactly the declared shape, `n₁ + n₂` rows of
`n₁ + n₂` entries for `A` and so on (`rowsMap₂` pads and truncates `D` of a parallel connection
to `p` rows of `m` entries). Hence `RatLTI.toSystem_series` and `RatLTI.toSystem_parallel` need
no shape hypothesis, while a shape check on the composite (`Cslib.LinearAlgebra.RatLTI.check`) says
nothing about the shapes of the parts.

Read over `ℝ` (`RatLTI.toSystem`), the composite is the real interconnection of the real parts,
with its state `Fin n₁ ⊕ Fin n₂` relabelled by `finSumFinEquiv` (`RatLTI.toSystem_series`,
`RatLTI.toSystem_parallel`). Relabelling the state preserves the transfer function and the
response kernel (`Cslib.ForMathlib.LTISystem.transferFunction_reindexState`,
`Cslib.ForMathlib.LTISystem.responseKernel_reindexState`), so a certificate accepted for the
composite model is a statement about the real interconnection.

## Main definitions

* `Cslib.LinearAlgebra.RatLTI.series`, `Cslib.LinearAlgebra.RatLTI.parallel`

## Main results

* `Cslib.LinearAlgebra.RatLTI.toSystem_series`, `Cslib.LinearAlgebra.RatLTI.toSystem_parallel`
-/

public section

open Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.LTISystem (reindexState)

namespace Cslib.LinearAlgebra.RatLTI

variable {n₁ n₂ m p q : ℕ}

/-- The **series connection** of rational models, the output of `G₁` driving `G₂`: the rows of
`A = [[A₁, 0], [B₂ C₁, A₂]]`, `B = [[B₁], [B₂ D₁]]`, `C = [D₂ C₁, C₂]` and `D = D₂ D₁`, with the
states of `G₁` first. -/
@[expose] def series (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ p q) : RatLTI (n₁ + n₂) m q where
  A := (RowTable.ofMatrix ((fromBlocks (ofLists n₁ n₁ G₁.A) 0
    (ofLists n₂ n₁ (rowsMul n₂ p n₁ G₂.B G₁.C)) (ofLists n₂ n₂ G₂.A)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm)).rows
  B := (RowTable.ofMatrix ((fromRows (ofLists n₁ m G₁.B)
    (ofLists n₂ m (rowsMul n₂ p m G₂.B G₁.D))).submatrix finSumFinEquiv.symm id)).rows
  C := (RowTable.ofMatrix ((fromCols (ofLists q n₁ (rowsMul q p n₁ G₂.D G₁.C))
    (ofLists q n₂ G₂.C)).submatrix id finSumFinEquiv.symm)).rows
  D := (RowTable.ofMatrix (ofLists q m (rowsMul q p m G₂.D G₁.D))).rows

/-- The **parallel connection** of rational models with the same input and output: the rows of
`A = [[A₁, 0], [0, A₂]]`, `B = [[B₁], [B₂]]`, `C = [C₁, C₂]` and `D = D₁ + D₂`, with the states of
`G₁` first. -/
@[expose] def parallel (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ m p) : RatLTI (n₁ + n₂) m p where
  A := (RowTable.ofMatrix ((fromBlocks (ofLists n₁ n₁ G₁.A) 0 0
    (ofLists n₂ n₂ G₂.A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)).rows
  B := (RowTable.ofMatrix ((fromRows (ofLists n₁ m G₁.B) (ofLists n₂ m G₂.B)).submatrix
    finSumFinEquiv.symm id)).rows
  C := (RowTable.ofMatrix ((fromCols (ofLists p n₁ G₁.C) (ofLists p n₂ G₂.C)).submatrix id
    finSumFinEquiv.symm)).rows
  D := rowsMap₂ (· + ·) p m G₁.D G₂.D

/-- **The rational series connection computes the real one.** Read over `ℝ`, the series
connection of two rational models is the series connection of their real systems, with the state
`Fin n₁ ⊕ Fin n₂` relabelled as `Fin (n₁ + n₂)`. -/
theorem toSystem_series (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ p q) :
    (G₁.series G₂).toSystem =
      reindexState finSumFinEquiv (Cslib.ForMathlib.LTISystem.series G₁.toSystem G₂.toSystem) := by
  have map_mul {k l o : ℕ} (M : Matrix (Fin k) (Fin l) ℚ) (N : Matrix (Fin l) (Fin o) ℚ) :
      (M * N).map ((↑) : ℚ → ℝ) = M.map (↑) * N.map (↑) :=
    Matrix.map_mul (f := Rat.castHom ℝ)
  simp only [toSystem, series, reindexState, Cslib.ForMathlib.LTISystem.series,
    ofLists_rows_ofMatrix, ofLists_rowsMul, ← submatrix_map, fromBlocks_map, fromRows_map,
    fromCols_map, Matrix.map_zero _ Rat.cast_zero, map_mul]

/-- **The rational parallel connection computes the real one.** Read over `ℝ`, the parallel
connection of two rational models is the parallel connection of their real systems, with the
state `Fin n₁ ⊕ Fin n₂` relabelled as `Fin (n₁ + n₂)`. -/
theorem toSystem_parallel (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ m p) :
    (G₁.parallel G₂).toSystem =
      reindexState finSumFinEquiv
        (Cslib.ForMathlib.LTISystem.parallel G₁.toSystem G₂.toSystem) := by
  simp only [toSystem, parallel, reindexState, Cslib.ForMathlib.LTISystem.parallel,
    ofLists_rows_ofMatrix, ofLists_rowsMap₂, ← submatrix_map, fromBlocks_map, fromRows_map,
    fromCols_map, Matrix.map_zero _ Rat.cast_zero]
  exact congrArg _ (Matrix.map_add _ Rat.cast_add _ _)

end Cslib.LinearAlgebra.RatLTI
