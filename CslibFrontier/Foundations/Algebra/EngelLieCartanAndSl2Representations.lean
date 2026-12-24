/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Engel
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Lie
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Cartan
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Weyl
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.ClebschGordan
public import CslibFrontier.Foundations.Algebra.EngelLieCartan.QBinomialUnimodality

/-!
# Engel, Lie, Cartan's Criteria, `sl_2(K)` Theory, and Gaussian `q`-Binomial Unimodality

Umbrella module re-exporting the classical finite-dimensional Lie algebra and `sl_2(K)`
representation theory development under `CslibFrontier/Foundations/Algebra/EngelLieCartan/`,
strictly over pure algebra (`assert_not_exists Real`, `assert_not_exists Complex`).

## Submodules

* `CslibFrontier.Foundations.Algebra.EngelLieCartan.Engel`: all-field matrix strict
  upper-triangularization and sharp dimension/nilpotency class on `strictUpperTri`.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.Lie`: Lie's upper-triangularization theorem over
  algebraically closed characteristic-zero fields paired with all-prime modular counterexamples.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.Cartan`: two-sided trace and Killing-form
  solvability criteria, perfection and simple-ideal decomposition under Mathlib's
  `LieAlgebra.IsSemisimple` plus the characteristic-zero `LieAlgebra.HasTrivialRadical` corollary
  (via Cartan's criterion and J. Dieudonné's 1953 non-degenerate invariant-form theorem), and
  explicit witnesses on `sl_2(K)`, `strictUpperTri K 3`, and `sl_3(F₃)`.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Basic`: `Sl2Rep` Chevalley-triple API,
  equivalence with Mathlib `LieModule`s, standard irreducibles, ladders, and the Casimir operator.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.Sl2Weyl`: Weyl's complete reducibility, Hard
  Lefschetz symmetry and unimodality, and classification of finite-dimensional irreducibles.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.ClebschGordan`: Leibniz tensor product and
  Clebsch–Gordan decomposition.
* `CslibFrontier.Foundations.Algebra.EngelLieCartan.QBinomialUnimodality`: Gaussian `q`-binomial
  coefficients, `BoxPartition`, and Sylvester–Stanley–Proctor unimodality.

## Main results

* `Cslib.Algebra.LieAndSl2.engel_matrix_triangularization`,
  `Cslib.Algebra.LieAndSl2.engel_strictUpperTri_sharp`: Engel's theorem and sharp nilpotency bounds.
* `Cslib.Algebra.LieAndSl2.lie_solvable_triangularization`,
  `Cslib.Algebra.LieAndSl2.lie_theorem_fails_every_prime_char`: Lie's theorem in characteristic zero
  and all-prime modular counterexamples.
* `Cslib.Algebra.LieAndSl2.cartan_matrix_solvable_iff_trace_eq_zero`,
  `Cslib.Algebra.LieAndSl2.cartan_isSolvable_iff_killingForm_eq_zero`,
  `Cslib.Algebra.LieAndSl2.semisimple_derivedSeries_one_eq_top_and_decomp`,
  `Cslib.Algebra.LieAndSl2.hasTrivialRadical_derivedSeries_one_eq_top_and_decomp`,
  `Cslib.Algebra.LieAndSl2.cartan_sl2_heisenberg_and_sl3_charThree_witnesses`: Cartan's criteria,
  `LieAlgebra.IsSemisimple` and characteristic-zero `LieAlgebra.HasTrivialRadical` simple-ideal
  decompositions, and explicit witnesses.
* `Cslib.Algebra.LieAndSl2.Sl2Rep`, `Cslib.Algebra.LieAndSl2.sl2StdRep`,
  `Cslib.Algebra.LieAndSl2.sl2Rep_weyl_lefschetz_and_classification`,
  `Cslib.Algebra.LieAndSl2.sl2_clebsch_gordan_decomposition`: finite-dimensional `sl_2(K)`
  representation theory.
* `Cslib.Algebra.LieAndSl2.qBinomCoeff`, `Cslib.Algebra.LieAndSl2.BoxPartition`,
  `Cslib.Algebra.LieAndSl2.sylvester_stanley_qBinomCoeff_unimodal`: Gaussian `q`-binomial
  unimodality.

## Implementation notes

* Every submodule carries `assert_not_exists Real` and `assert_not_exists Complex` to guarantee a
  purely algebraic dependency footprint.
-/

assert_not_exists Real
assert_not_exists Complex
