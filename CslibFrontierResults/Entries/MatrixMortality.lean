/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.PostCorrespondence.MatrixMortality

/-! # Collected results: undecidability of matrix mortality -/

register_result "matrix-mortality-undecidability" where
  title := "Mortality of 3 × 3 integer matrices is undecidable"
  topic := "computability"
  original := true
  sources := []
  theorems := [
    Cslib.MatrixMortality.not_computablePred_isMortal
  ]
  corollaries := [
    Cslib.MatrixMortality.isMortal_mortalityMatrices_iff,
    Cslib.MatrixMortality.halting_manyOneReducible_isMortal,
    Cslib.MatrixMortality.not_computablePred_isMortal_of_three_le,
    Cslib.MatrixMortality.computablePred_isMortal_one
  ]
  review := .recorded
  scope := "Independent formulation of the undecidability of 3 × 3 integer matrix mortality \
    (background: [Paterson1970]; exact correspondence with Paterson's construction is not \
    claimed): it is not a computable predicate (Mathlib ComputablePred) whether a finite list of \
    3 × 3 integer matrices has a nonempty product, repetitions allowed, equal to the zero \
    matrix. The same holds for n × n matrices for each n ≥ 3, by padding with zeros. The \
    proof is a many-one reduction from Post's correspondence problem over Bool yielding two \
    matrices per domino (or m + 1 matrices for an MPCP instance with m non-start dominoes). No \
    bound on the number of matrices is proved, and 2 × 2 matrices are not treated."
