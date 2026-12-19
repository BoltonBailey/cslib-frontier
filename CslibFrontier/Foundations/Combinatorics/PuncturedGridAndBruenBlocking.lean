/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.BallSerra
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.BruenBlocking
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridMinProd
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridNonzeroLocus
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.HyperplaneCovers
public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.SchauzLason

/-!
# Quantitative Combinatorial Nullstellensatz, Punctured Grids, and Bruen Blocking Sets

Umbrella module re-exporting the characteristic-free quantitative and multiplicity refinements of
the Combinatorial Nullstellensatz, punctured grids, and `AG(n, q)` blocking sets:

* `PuncturedGridAndBruenBlocking.SchauzLason`: `vanishesToOrder_prod_ge` and the
  denominator-cleared Schauz–Lasoń grid formula `coeff_mul_prod_diff_eq_sum_grid`.
* `PuncturedGridAndBruenBlocking.BallSerra`: Ball–Serra (2009, Theorem 4.1) subgrid-punctured
  Hasse multiplicity degree lower bound `ballSerra_punctured_grid_totalDegree`.
* `PuncturedGridAndBruenBlocking.GridMinProd`: `gridMinProd`,
  `gridMinProd_le_prod_and_attained`, and `gridMinProd_const`.
* `PuncturedGridAndBruenBlocking.GridNonzeroLocus`: Hasse-multiplicity extension of the
  Alon–Füredi / BCPS (2018, §2 & Thm. 1.2) grid nonzero-locus bound
  `gridMinProd_le_card_not_vanishesToOrder`.
* `PuncturedGridAndBruenBlocking.HyperplaneCovers`: `alonFuredi_multiplicity_hyperplane_cover`,
  `two_pow_le_card_booleanCube_uncovered`, and `bruen_punctured_hyperplane_cover`.
* `PuncturedGridAndBruenBlocking.BruenBlocking`:
  `exists_tight_punctured_hyperplane_cover_one_and_two`, `bruen_brouwerSchrijver_blocking_set`,
  and `exists_tight_brouwerSchrijver_blocking_set`.

## References

* A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory Ser.
  A 24(2), 1978, pp. 251–253.
* A. A. Bruen, *Polynomial multiplicities over finite fields and intersection sets*, J. Combin.
  Theory Ser. A 60(1), 1992, pp. 19–33.
* N. Alon and Z. Füredi, *Covering the cube by affine hyperplanes*, European J. Combin. 14(2),
  1993, pp. 79–83.
* U. Schauz, *Algebraically solvable problems: describing polynomials as equivalent to explicit
  solutions*, Electron. J. Combin. 15(1), 2008, R10, Theorem 3.2.
* S. Ball and O. Serra, *Punctured combinatorial Nullstellensätze*, Combinatorica 29(5), 2009,
  pp. 511–522, Theorem 4.1.
* M. Lasoń, *A generalization of Combinatorial Nullstellensatz*, Electron. J. Combin. 17(1),
  2010, N32, Theorem 3.
* A. Bishnoi, P. L. Clark, A. Potukuchi, and J. R. Schmitt, *On zeros of a polynomial in a finite
  grid*, Combin. Probab. Comput. 27(3), 2018, pp. 310–333, Section 2 and Theorem 1.2.
-/
