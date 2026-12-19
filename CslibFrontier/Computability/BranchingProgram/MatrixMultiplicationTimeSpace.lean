/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Encodings
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.RankProperty
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Labeled
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Ordered
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.Schoolbook
public import CslibFrontier.Computability.BranchingProgram.MatrixMultiplicationTimeSpace.MultiTapeTM

/-!
# Time–space lower bounds for finite-field matrix multiplication

This umbrella module re-exports the six focused submodules proving unconditional
`T · S = Ω(n³)` time–space lower bounds (uniformly `n² · p ≤ C · T · S` for multiplying an
`n × n` matrix by an `n × p` matrix) over every finite field `F` (including `ZMod 2`), reusing
`Cslib.BranchingPrograms.MultiOutputBranchingProgram` and native `Turing.MultiTapeTM` compilation
from `CslibFrontier.Computability.BranchingProgram.BorodinCookSorting` ([BorodinCook1982]),
following [Grigoriev1976], [Yesha1984], and [Abrahamson1991]:

* `MatrixMultiplicationTimeSpace.Encodings`: canonical disjoint-sum input pairing (`matPairInput`),
  row-major output flattening (`rowMajorList`), and flat `ZMod 2` binary encodings
  (`encodeMatBits`, `encodeMatPair`).
* `MatrixMultiplicationTimeSpace.RankProperty`: the division-free `(h, c)`-submatrix rank property
  (`HasSubmatrixRankProperty`), deterministic instantiation on totally regular matrices
  (`hasSubmatrixRankProperty_of_isTotallyRegular`, [Valiant1977]), and all-finite-field
  probabilistic existence (`exists_hasSubmatrixRankProperty`).
* `MatrixMultiplicationTimeSpace.Labeled`: arbitrary-order labeled and finite-coin randomized
  branching-program lower bounds (`C = 96`) and the totally regular sharpening (`C = 12`).
* `MatrixMultiplicationTimeSpace.Ordered`: unlabeled ordered row-major stream lower bounds
  (`C = 144`).
* `MatrixMultiplicationTimeSpace.Schoolbook`: matching schoolbook streaming upper bound
  (`exists_schoolbook_matMul_program`) in `T = 2 * n ^ 3` queries and DAG size
  `1 + n ^ 3 * (q + q ^ 2)`.
* `MatrixMultiplicationTimeSpace.MultiTapeTM`: native binary `Turing.MultiTapeTM` write-only
  `ZMod 2` lower bounds (`Turing.MultiTapeTM.matMul_timeSpace_lower_bound` and
  `Turing.MultiTapeTM.matMul_linearSpace_lower_bound`, `C = 144`).

## References

* [K. R. Abrahamson, *Time-space tradeoffs for algebraic problems on general sequential
  machines*][Abrahamson1991]
* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*][BorodinCook1982]
* [D. Yu. Grigoriev, *An application of separability and independence notions for proving lower
  bounds of circuit complexity*][Grigoriev1976]
* [L. G. Valiant, *Graph-Theoretic Arguments in Low-Level Complexity*][Valiant1977]
* [Y. Yesha, *Time-space tradeoffs for matrix multiplication and the discrete Fourier transform on
  any general sequential random-access computer*][Yesha1984]
-/
