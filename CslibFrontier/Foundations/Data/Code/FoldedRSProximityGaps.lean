/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GeneralizedSingleton
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.CorrelatedAgreement
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Counterexamples
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.FoldedWronskian
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.GridInjection
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.HasseWronskian
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.ListRecovery
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.LowRateRegime
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.MutualProximity
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Polymatroid

/-!
# Folded Reed–Solomon Polymatroid List Decoding and Mutual Proximity Gaps

Umbrella module re-exporting the all-characteristic theory of weighted polymatroid list decoding,
capacity-achieving mutual proximity gaps, adaptive zero-loss weighted mutual correlated agreement,
and converse barriers for Folded Reed–Solomon (FRS) and univariate multiplicity codes over
arbitrary fields (including infinite rational function fields).

This development complements the unfolded Reed–Solomon unique-decoding and Johnson-bound proximity
gaps in `CslibFrontier/Foundations/Data/Code/ProximityGap/` (`Cslib.Code.reedSolomon`), reuses
canonical `Cslib.Code.hasseJet` and `Fintype.piFinset`, and bridges both `foldedRS` (at `s = 1`)
and the unfolded Frobenius-norm RS counterexample directly to `Cslib.Code.reedSolomon`.

## Submodule structure

* `Defs`: `FRSParams`, `frsEval`, `foldedRS`, `PolyFamily`, `MStar`, `IsHereditarilyBounded`,
  Guruswami–Wang / IKS / point-sampling parameters, and bridges to `Cslib.Code.reedSolomon`,
  `Cslib.Code.hasseJet`, and `hammingDist`.
* `FoldedWronskian` & `HasseWronskian` (backed by internal `Echelon`): double-echelon
  folded-Wronskian and Hasse–Wronskian nullity bounds, exact tightness at `k = s + 1`, and
  characteristic-`p` separation for multiplicity codes.
* `Polymatroid` & `ListRecovery`: weighted all-field polymatroid subspace-agreement theorem,
  tightness, exact dimension-`2` weighted `ℓ`-list-recovery bound, and product-grid barriers.
* `GeneralizedSingleton`: sharpened weighted average-radius generalized Singleton bounds for FRS
  and univariate multiplicity codes, plus exact tightness at `k = s + 1`.
* `GridInjection`, `IteratedShrinkage`, & `LowRateRegime`: non-uniform product-grid
  Schwartz–Zippel, iterated folded-Wronskian kernel shrinkage, sub-coordinate injection counts,
  polynomial low-rate error strictly beyond the Johnson bound, and analytic exponent dominance.
* `CorrelatedAgreement` (backed by internal `SymbolicGW`, `GWLinearSystem`, `GWCramerExtract`):
  capacity-achieving mutual correlated agreement via IKS and point sampling for arbitrary
  `F`-linearly independent multivariate polynomial families (affine subspaces, curves, multilinear
  hypercube folding).
* `CanonicalList` & `MutualProximity`: generalized-Singleton finiteness and size bound on the
  canonical correlated list `canonicalList P u t`, exact agreement-set-preserving mutual
  list-stability bijection, universal adaptive zero-loss weighted MCA, one-round capacity-regime
  IOPP batching soundness, and out-of-domain unique list-collapse bound.
* `Counterexamples`: all-characteristic Frobenius-norm unfolded RS curve past the rate-form
  Johnson threshold `1 - √(k / n)` (and past the exact distance-form Johnson bound `1 - √(1 - δ)`
  for `2 ≤ ℓ` and the `q^2`-ary Johnson bound `J_{q^2}(δ)` for `3 ≤ ℓ`, with `ℓ = 1` staying
  inside `1 - √(1 - δ)` and `ℓ = 2` inside `J_{q^2}(δ)`, including `Cslib.Code.reedSolomon`
  bridges) and large-field degree-`ℓ` FRS false-witness lower bound.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
* [I. S. Reed, G. Solomon, *Polynomial codes over certain finite fields*][ReedSolomon1960]
* [S. Srivastava, *List Decoding of Folded Reed–Solomon Codes*][Srivastava2025]
-/
