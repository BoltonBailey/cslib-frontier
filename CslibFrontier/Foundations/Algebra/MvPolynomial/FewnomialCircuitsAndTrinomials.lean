/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.GaleCircuits
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.CircuitAttainment
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.BetaTrinomial
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.BivariateTrinomials
public import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.KushnirenkoCounterexample

/-!
# Real Fewnomial Simplex and Circuit Bounds, Bivariate Trinomials, and Kushnirenko Counterexamples

Umbrella module re-exporting the elementary, Sard-free degree-independent zero bounds and matching
extremal polynomial systems on the positive orthant `ℝ_{>0}^n`:

1. **Gale logarithmic master functions and Bihan fewnomial circuits** (`GaleCircuits`,
   `ScaleCascade`, `CircuitAttainment`): every non-stationary 1D Gale logarithmic master function
   on the positivity chamber of `n + 1` affine forms has at most `n + 1` zeros. By logarithmic
   Gale duality, `n` real-exponent fewnomials in `n` positive variables supported on `n + 1`
   (simplex) or `n + 2` (circuit) monomials have at most `1` or `n + 1` Jacobian-nondegenerate
   common zeros in `ℝ_{>0}^n`, independent of all exponents and degrees, and `n + 1` is attained
   with equality for every `n ≥ 1` in `MvPolynomial (Fin n) ℝ`.
2. **Bivariate real trinomials and Kushnirenko's conjecture** (`BetaTrinomial`,
   `BivariateTrinomials`, `KushnirenkoCounterexample`): every identically-nonzero 3-term Beta
   trinomial on `(0, 1)` and every pair of real-exponent trinomials in `ℝ_{>0}^2` has at most `5`
   nondegenerate common zeros. The degree-`6` Dickenstein–Rojas–Rusek–Shih system attains exact
   equality `5 > (3 - 1)^2 = 4`, lifting by decoupled block sums to
   `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n` nondegenerate positive zeros in `MvPolynomial (Fin n) ℝ`
   for every `n ≥ 2`.

**REFEREE WATCH:** Requires mandatory independent human mathematician referee review before
any external citation or novelty claim.

AI-agent assisted formalization; NOT human peer review.

## Main results

* `Cslib.ForMathlib.MvPolynomial.ncard_zeros_galeLogMaster_le`: `≤ n + 1` zero bound for
  non-stationary 1D Gale logarithmic master functions on open positivity chambers (in
  `GaleCircuits`).
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le`: `≤ 1` nondegenerate
  positive zero bound for `n × (n + 1)` real-exponent fewnomial simplex systems (in
  `GaleCircuits`).
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le`: `≤ n + 1` nondegenerate
  positive zero bound for `n × (n + 2)` real-exponent fewnomial circuit systems (in
  `GaleCircuits`).
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le`: degree-independent
  `≤ n + 1` nondegenerate positive zero bound for `MvPolynomial (Fin n) ℝ` systems supported on
  `≤ n + 2` monomials (in `GaleCircuits`).
* `Cslib.ForMathlib.MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq`: exact `= n + 1`
  attainment in `MvPolynomial (Fin n) ℝ` for every `n ≥ 1` (in `CircuitAttainment`).
* `Cslib.ForMathlib.MvPolynomial.ncard_zeros_betaTrinomial_le`: sharp `≤ 5` zero bound for
  identically-nonzero real-exponent Beta trinomials on `(0, 1)` (in `BetaTrinomial`).
* `Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le`: sharp `≤ 5`
  nondegenerate positive zero bound for bivariate real-exponent trinomial systems in `ℝ_{>0}^2` (in
  `BivariateTrinomials`).
* `Cslib.ForMathlib.MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five`: exact `= 5`
  nondegenerate positive zeros for `drrsTrinomialSys` (in `KushnirenkoCounterexample`).
* `Cslib.ForMathlib.MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq`: existence of `n`
  trinomials in `MvPolynomial (Fin n) ℝ` with `5 ^ (n / 2) * 2 ^ (n % 2) > 2 ^ n` nondegenerate
  positive zeros for every `n ≥ 2` (in `KushnirenkoCounterexample`).

## Implementation notes

The five public-API submodules (`GaleCircuits`, `CircuitAttainment`, `BetaTrinomial`,
`BivariateTrinomials`, `KushnirenkoCounterexample`) and their two internal support modules
(`RolleBounds`, `ScaleCascade`) live under
`CslibFrontier/Foundations/Algebra/MvPolynomial/FewnomialCircuits/`. This umbrella re-exports the
five public-API submodules via `public import` without expanding the transitive public import cone,
so downstream modules importing `FewnomialCircuitsAndTrinomials` continue to access every public
definition and theorem in the `Cslib.ForMathlib.MvPolynomial` namespace.

## References

* A. G. Khovanskii, *Dokl. Akad. Nauk SSSR* 1980 [exact locator not verified offline].
* F. Bihan, *J. London Math. Soc.* 75(1):116-132, 2007 (arXiv:math/0509219, Theorem A p. 2,
  Proposition 2.1 p. 7, Theorem 3.7 p. 17).
* B. Haas, *Beiträge Algebra Geom.* 2002 [exact locator not verified offline].
* T.-Y. Li, J. M. Rojas, and X. Wang, *Discrete Comput. Geom.* 30 (2003), 379-414
  (arXiv:math/0212178, Theorem 1 p. 2, Lemma 2 p. 11, pp. 13-16).
* A. Dickenstein, J. M. Rojas, K. Rusek, and J. Shih, *Moscow Math. J.* 7(3):425-452, 2007
  (arXiv:math/0609485, Theorem 1.1, p. 4).
-/
