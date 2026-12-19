/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.GradedMultiplicity
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.AssociatedGraded
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.KrullDimension

/-!
# Graded Poincaré Series, Hilbert–Samuel Polynomials, and Dimension Steps

Umbrella module re-exporting the unregistered foundational algebraic step infrastructure
(`assert_not_exists Real`, `assert_not_exists Complex`; after `[AtiyahMacdonald1969]`,
`[Matsumura1986]`, `[Eisenbud1995]`, and `[Hartshorne1977]`; bibliographic metadata only—primary
books were not inspected locally, so no chapter, theorem, or page locators are attributed here
and no `CslibFrontierResults/` entries are claimed) in
`Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`, split across four dependency-ordered
submodules:

* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre`: graded lengths
  `gradedLength`, formal Poincaré series `poincareSeries`, induced gradings on homogeneous
  submodules and quotients (`homogSubmodulePiece`, `homogQuotPiece`), finite-length pieces
  (`finite_gradedPiece`), and the Artinian-base Hilbert–Serre rationality steps
  (`hilbert_serre_poincareSeries`, `hilbert_serre_of_finiteType`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.GradedMultiplicity`: canonical pole
  order `hilbertPoleOrder`, numerator `hilbertNumerator`, multiplicity `hilbertMultiplicity`,
  graded Hilbert polynomial `gradedHilbertPoly`, exact-sequence additivity
  (`hilbertMultiplicity_add_of_exact`), and algebraic regular-element / regular-sequence
  multiplicity scaling steps (not the geometric intersection-multiplicity Bézout theorem:
  `hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular`,
  `hilbertPoleOrder_and_multiplicity_quot_of_isRegular`,
  `hilbertPoleOrder_and_multiplicity_mvPolynomial_quot_of_isRegular`,
  `length_and_finrank_mvPolynomial_quot_of_isRegular`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.AssociatedGraded`: associated graded
  modules (`AssocGraded`, `assocGradedPiece`), Hilbert–Samuel function and polynomial
  (`hilbertSamuelFunc`, `hilbertSamuelPoly`, `samuelDim`, `samuelMultiplicity`), Artin–Rees
  stability, filtration independence (`hilbertSamuel_filtration_independence`), positivity
  (`samuelMultiplicity_pos_of_dim_pos`), and exactness additivity (`hilbertSamuel_add_of_exact`).
* `CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.KrullDimension`: regular-element
  dimension reduction (`samuelDim_quot_nonZeroDivisor_eq`) and the four-way
  Krull–Chevalley–Samuel dimension step (`krull_chevalley_samuel_dimension_theorem`).

## Main definitions

All public definitions from the four submodules above are re-exported unchanged in
`Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`.

## Main results

All public theorems from the four submodules above are re-exported unchanged in
`Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969]
  (bibliographic metadata only).
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986] (bibliographic metadata only).
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* [Eisenbud1995]
  (bibliographic metadata only).
* R. Hartshorne, *Algebraic Geometry* [Hartshorne1977] (bibliographic metadata only).
-/

assert_not_exists Real
assert_not_exists Complex
