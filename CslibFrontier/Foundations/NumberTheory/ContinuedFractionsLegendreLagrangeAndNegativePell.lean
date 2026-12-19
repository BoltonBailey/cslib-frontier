/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs
public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.DiophantineApprox
public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.NegativePell
public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.RationalCF
public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.SqrtCF

/-!
# Continued Fractions, Lamé, Lagrange, Legendre, Borel, Hurwitz, `√D`, and Negative Pell

Umbrella re-export module for the strictly zero-`Real`, zero-`Complex`, computable (`0`
`noncomputable` public declarations) formalization of rational continued fractions, Diophantine
approximation, periodic `√D` continued fractions, and the negative Pell equation:

* `Defs`: computable rational CF, continuant, Euclid step, and periodic `√D` CF definitions.
* `RationalCF`: canonical `∃!` `ratCF` bijection, continuant determinant/sandwich/Fibonacci laws,
  and Lamé's (1844) sharp Fibonacci bound.
* `DiophantineApprox`: Lagrange best approximation, Legendre's `(2 q²)⁻¹` criterion, Borel's
  two-convergent theorem, and Hurwitz's sharp `5 (r - p / q)² q⁴ < 1` theorem.
* `SqrtCF`: Lagrange's (1770) periodic `√D` expansion, central palindrome, and norm law.
* `NegativePell`: fundamental positive Pell, negative Pell `iff Odd (sqrtCFPeriod D)`, Legendre's
  `p ≡ 1 (mod 4)` theorem, `q ≡ 3 (mod 4)` obstruction, and the `D = 34` Hasse counterexample.

## Main results

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.existsUnique_canonical_ratCF`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConv_det_coprime_sandwich_and_fib`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lame_euclidSteps_fib_bound_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_best_approximation_rat`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.legendre_convergent_of_lt_inv_two_sq_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.borel_two_convergent_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.hurwitz_three_convergent_five_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_periodic_palindrome_and_norm`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_fundamental_pell`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.negative_pell_solvable_iff_odd_period`
* `negative_pell_prime_one_mod_four_and_hasse_thirty_four`

## Implementation notes

Shared cross-module proof invariants live in `Internal`, which is imported privately by the
submodules and omitted from this umbrella's public re-exports.

## References

* G. Lamé, C. R. Acad. Sci. Paris 19 (1844), 867–870.
* J.-L. Lagrange, Miscellanea Taurinensia 4 (1773); Hist. Acad. Berlin 24 (1770);
  *Traité de la résolution des équations numériques* (1798).
* A.-M. Legendre, Hist. Acad. Roy. Sci. Paris 1785 (1788); *Essai sur la théorie des nombres*
  (1798).
* A. Hurwitz, Math. Ann. 39 (1891), 279–284; É. Borel, J. Math. Pures Appl. (5) 9 (1903),
  329–375.
-/

public section

assert_not_exists Real
assert_not_exists Complex
