/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.HasseDeriv
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.KakeyaAndMergers
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.WolffHairbrush

/-!
# Finite-Field Kakeya Sets and the Method of Multiplicities

Umbrella module re-exporting characteristic-free multivariate Hasse derivatives, vanishing
multiplicities, and their applications to the polynomial and multiplicity methods over finite
fields:

* `HasseDeriv`: multivariate Hasse derivatives (`mvHasseDeriv`) over any commutative semiring via
  `MvPolynomial.shift`, Taylor-shift identity (`coeff_shift_eq_eval_mvHasseDeriv`), Leibniz rule,
  composition rule, and homogeneous-component compatibility [DvirKoppartySarafSudan2013].
* `Multiplicity`: vanishing order (`VanishesToOrder`), exact vanishing multiplicity
  (`vanishingMult`), univariate curve root-multiplicity bounds, Extended Schwartz–Zippel with
  multiplicities (`sum_vanishingMult_piFinset_le`, extending [Schwartz1980] and [Zippel1979]), and
  multiplicity interpolation (`exists_ne_zero_forall_vanishesToOrder`)
  [DvirKoppartySarafSudan2013].
* `KakeyaAndMergers`: finite-field Kakeya sets (`IsKakeyaSet`), exact finite-multiplicity and
  sharp DKSS bounds (`card_kakeya_mul_choose_ge`, `card_kakeya_ge_dkss`, recovering [Dvir2009]),
  Dvir–Wigderson Lagrange curve mergers (`lagrangeCurvePoly`, `lagrangeCurveMerger`)
  [DvirWigderson2011], the DKSS Curve-Kakeya bound (`card_curveKakeya_ge_dkss`), and the seeded
  affine curve-merger bad-seed bound (`card_badSeeds_affineCurveMerger_le`).
* `WolffHairbrush`: directed line families (`DirectedLineFamily`) and the finite-field Wolff
  hairbrush bound (`card_hairbrush_ge_wolff`), following [Wolff1999] and [MockenhauptTao2004].

## Main definitions

* `Cslib.Combinatorics.Kakeya.mvHasseDeriv`: multivariate Hasse derivative of order `α`.
* `Cslib.Combinatorics.Kakeya.VanishesToOrder`: vanishing to multiplicity at least `m` at `a`.
* `Cslib.Combinatorics.Kakeya.vanishingMult`: exact vanishing multiplicity of `P` at `a`.
* `Cslib.Combinatorics.Kakeya.IsKakeyaSet`: finite-field Kakeya set.
* `Cslib.Combinatorics.Kakeya.DirectedLineFamily`: line family with pairwise distinct directions.
* `Cslib.Combinatorics.Kakeya.lagrangeCurveMerger`: Dvir–Wigderson Lagrange curve merger.

## Main results

* `Cslib.Combinatorics.Kakeya.coeff_shift_eq_eval_mvHasseDeriv`: Taylor-shift identity.
* `Cslib.Combinatorics.Kakeya.sum_vanishingMult_piFinset_le`: Extended Schwartz–Zippel lemma.
* `Cslib.Combinatorics.Kakeya.card_kakeya_mul_choose_ge`,
  `Cslib.Combinatorics.Kakeya.card_kakeya_ge_dkss`: finite-multiplicity and sharp Kakeya bounds.
* `Cslib.Combinatorics.Kakeya.card_hairbrush_ge_wolff`: finite-field Wolff hairbrush bound.
* `Cslib.Combinatorics.Kakeya.card_curveKakeya_ge_dkss`: DKSS Curve-Kakeya lower bound.
* `Cslib.Combinatorics.Kakeya.card_badSeeds_affineCurveMerger_le`: seeded affine curve-merger
  bad-seed bound.

## References

* [Z. Dvir, *On the Size of Kakeya Sets in Finite Fields*][Dvir2009]
* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [Z. Dvir and A. Wigderson, *Kakeya Sets, New Mergers, and Old Extractors*][DvirWigderson2011]
* [G. Mockenhaupt and T. Tao, *Restriction and Kakeya Phenomena for Finite
  Fields*][MockenhauptTao2004]
* [J. T. Schwartz, *Fast Probabilistic Algorithms for Verification of Polynomial
  Identities*][Schwartz1980]
* [T. H. Wolff, *Recent Work Connected with the Kakeya Problem*][Wolff1999]
* [R. Zippel, *Probabilistic Algorithms for Sparse Polynomials*][Zippel1979]
-/
