/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.Basic
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.CoherenceAndOMP
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.NullSpace
public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence.SimplexSharpness

/-!
# Null-Space Property, Mutual Coherence, Basis Pursuit, OMP, and Simplex Threshold Sharpness

Umbrella barrel re-exporting the four strictly zero-`Complex` (`assert_not_exists Complex`)
submodules under `NullSpaceAndCoherence/` for deterministic compressed sensing on `Fin N → ℝ`:

* `NullSpaceAndCoherence.Basic`: coordinate `ℓ₁`/`ℓ₂` norms (`l1Norm`, `l2NormSq`, `l2Norm`),
  `restrictSupport`, `IsSparse`, `bestSparseErrL1`, `topSupport`, Stechkin's `1 / (2 √s)` tail
  bound (`l2Norm_compl_topSupport_le`), and shell-partitioning `ℓ₂`-to-`ℓ₁` inequalities
  (`exists_shell_partition_l2_sum_le`) ([FoucartRauhut2013]).
* `NullSpaceAndCoherence.NullSpace`: Basis Pursuit specifications (`IsBasisPursuitSol`,
  `IsNoisyBasisPursuitSol`), exact and robust Null-Space Properties (`HasNullSpaceProperty`,
  `HasL1RobustNSP`, `HasRobustNSP`), `HasRIP`, the Cohen–Dahmen–DeVore equivalence
  (`hasNullSpaceProperty_iff_basisPursuit_unique`), and instance-optimal stable/noisy `ℓ₁`/`ℓ₂`
  recovery bounds ([CohenDahmenDeVore2009], [FoucartRauhut2013]).
* `NullSpaceAndCoherence.CoherenceAndOMP`: `HasUnitCols`, `HasNonzeroCols`, `colInner`,
  `mutualCoherence`, Gershgorin coherence-to-RIP bridge (`hasRIP_of_mutualCoherence`),
  coherence-to-robust-NSP / unique Basis Pursuit recovery, noncomputable support-restricted least
  squares (`leastSquaresOnSupport`), Orthogonal Matching Pursuit (`OMPState`, `ompStep`, `ompRun`),
  and Tropp's exact `s`-step OMP recovery theorem (`ompRun_exact_recovery`) ([DonohoElad2003],
  [GribonvalNielsen2003], [Tropp2004], [FoucartRauhut2013]). The definition of `mutualCoherence` is
  normalized and covers any nonzero columns; these recovery theorems assume `HasUnitCols A`.
* `NullSpaceAndCoherence.SimplexSharpness`: orthonormal Helmert rows (`helmertRows`), the
  `(2s - 1) × (2s)` regular-simplex equiangular tight frame (`simplexSensingMatrix`), unit-column
  and exact `1 / (2s - 1)` mutual coherence proofs, and simultaneous Basis Pursuit / OMP failure
  at `2 s = 1 + μ(A)⁻¹` (`simplexSensingMatrix_sharp_failure`) ([DonohoElad2003], [Tropp2004],
  [FoucartRauhut2013]).

## Design notes

* Lightweight coordinate definitions (`l1Norm`, `l2NormSq`, `l2Norm`, `restrictSupport`) on
  `Fin N → ℝ` are used rather than `EuclideanSpace ℝ (Fin N)` / `WithLp` so the module remains
  strictly real (`assert_not_exists Complex`), interoperates directly with `Matrix.mulVec`, and
  stays distinct from the uniform-expectation `Cslib.lpNorm` in
  `CslibFrontier.Foundations.Analysis.LpNorm`.
* `leastSquaresOnSupport`, `ompStep`, and `ompRun` are `noncomputable` mathematical
  specifications over `ℝ`, not executable algorithms or runtime bounds.

## References

* [CohenDahmenDeVore2009]
* [DonohoElad2003]
* [FoucartRauhut2013]
* [GribonvalNielsen2003]
* [Tropp2004]
-/

assert_not_exists Complex
