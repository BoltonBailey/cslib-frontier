/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.StrassenSpectrum.Interpolation

/-!
# Strassen Semirings, Asymptotic Spectra, and Spectral Interpolation

Umbrella re-export module for the general abstract theory of Strassen preordered semirings, their
compact Hausdorff asymptotic spectra, `A`-decomposability, `A`-good functions, the `A`-cover
property, spectral interpolation, path-connectedness, contractibility, log-convexity, and
asymptotic rank/subrank bounds following Section 2 (pp. 12–20) of [VranaZuiddam2026], organized
into three focused submodules under `CslibFrontier.Foundations.Algebra.StrassenSpectrum`:

* `StrassenSpectrum.Basic`: `StrassenSemiring`, `SpectralPoint`, compact Hausdorff pointwise
  topology, `IsADecomp`, `aLength`, `asymptoticALength`, `IsADecomposable` with Fekete limit
  Equation (2), and `IsAGood` (Section 2 intro & Section 2.1, pp. 12–13).
* `StrassenSpectrum.Extension`: `wSubrank`, `wRank`, `spectralVal`, Lemmas 2.5–2.6, and all six
  parts of Theorem 2.4 (`spectralPointOfAGood`, `SpectralPoint.eq_of_eqOn_A`; Section 2.2,
  pp. 14–16).
* `StrassenSpectrum.Interpolation`: `HasACoverProperty`, `geomAvg`, Lemma 2.9, all six parts of
  Theorem 2.10 (`spectralInterp`, `restrictAHomeomorph`, `continuous_spectralInterp_joint`),
  Corollaries 2.11–2.13 (`isPathConnected_evalTuple`, `evalImage_eq_Icc`,
  `contractibleSpace_spectralPoint`, `convex_log_evalA`), and Section 2.5 (`subrank`, `rank`,
  `asymptoticSubrank`, `asymptoticRank`, Fekete limits, `log_spectralInterp_convexOn`,
  `spectralInterp_le_geomAvg`; Sections 2.3–2.5, pp. 16–20).

Compared to `Cslib.SemiringSpectrum.points`
(`CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Extension`), which studies monotone
homomorphisms `T →+* ℝ≥0` as a set over partially ordered semirings (with character existence and
asymptotic comparison assuming `∀ x ≠ 0, 1 ≤ x`), `StrassenSemiring` works over a general
Archimedean `Preorder` without antisymmetry or `∀ s ≠ 0, 1 ≤ s` (covering `NNReal` and preordered
tensor semirings directly, with `1 ≤ s` assumed only for `tendsto_subrank_rpow` in Section 2.5)
and bundles `SpectralPoint S` as a compact Hausdorff space for interpolation and contractibility.

## Main definitions

* `Cslib.Algebra.StrassenSpectrum.StrassenSemiring`, `Cslib.Algebra.StrassenSpectrum.SpectralPoint`,
  `Cslib.Algebra.StrassenSpectrum.IsADecomp`, `Cslib.Algebra.StrassenSpectrum.aLength`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticALength`,
  `Cslib.Algebra.StrassenSpectrum.IsADecomposable`, `Cslib.Algebra.StrassenSpectrum.IsAGood`.
* `Cslib.Algebra.StrassenSpectrum.wSubrank`, `Cslib.Algebra.StrassenSpectrum.wRank`,
  `Cslib.Algebra.StrassenSpectrum.spectralVal`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood`.
* `Cslib.Algebra.StrassenSpectrum.HasACoverProperty`, `Cslib.Algebra.StrassenSpectrum.geomAvg`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp`, `Cslib.Algebra.StrassenSpectrum.contractionMap`,
  `Cslib.Algebra.StrassenSpectrum.restrictAHomeomorph`, `Cslib.Algebra.StrassenSpectrum.evalTuple`,
  `Cslib.Algebra.StrassenSpectrum.evalImage`, `Cslib.Algebra.StrassenSpectrum.subrank`,
  `Cslib.Algebra.StrassenSpectrum.rank`, `Cslib.Algebra.StrassenSpectrum.asymptoticSubrank`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticRank`.

## Main results

* `Cslib.Algebra.StrassenSpectrum.SpectralPoint.instCompactSpace`,
  `Cslib.Algebra.StrassenSpectrum.IsADecomposable.tendsto_aLength`.
* `Cslib.Algebra.StrassenSpectrum.spectralVal_sandwich`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_wSubrank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_wRank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_decomp_bounds`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_eq_of_mem`,
  `Cslib.Algebra.StrassenSpectrum.le_spectralPointOfAGood`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_le`,
  `Cslib.Algebra.StrassenSpectrum.spectralPointOfAGood_unique`.
* `Cslib.Algebra.StrassenSpectrum.isAGood_geomAvg_of_hasACoverProperty`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_zero`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_one`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_on_A`,
  `Cslib.Algebra.StrassenSpectrum.continuous_spectralInterp`,
  `Cslib.Algebra.StrassenSpectrum.continuous_spectralInterp_joint`,
  `Cslib.Algebra.StrassenSpectrum.isPathConnected_evalTuple`,
  `Cslib.Algebra.StrassenSpectrum.evalImage_eq_Icc`,
  `Cslib.Algebra.StrassenSpectrum.contractibleSpace_spectralPoint`,
  `Cslib.Algebra.StrassenSpectrum.convex_log_evalA`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_rank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.tendsto_subrank_rpow`,
  `Cslib.Algebra.StrassenSpectrum.asymptoticSubrank_le_spectralPoint_le_asymptoticRank`,
  `Cslib.Algebra.StrassenSpectrum.log_spectralInterp_convexOn`,
  `Cslib.Algebra.StrassenSpectrum.spectralInterp_le_geomAvg`.

## References

* [VranaZuiddam2026]: P. Vrana and J. Zuiddam, *The asymptotic spectrum of tensors is connected*,
  arXiv:2611.34664v1 (2026), Section 2, pp. 12–20.
* [Strassen1988]: V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384
  (1988), 102–152 (secondary citation via [VranaZuiddam2026]).
-/
