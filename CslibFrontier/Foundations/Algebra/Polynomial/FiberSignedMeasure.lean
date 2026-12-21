/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.FiberSignedMeasure.CorrelationMeasure

/-!
# Pseudorandom Fiber Signed Measures and the Correlation Lemma

Umbrella re-export module for the subset-sum fiber Gram-matrix and signed-measure correlation
engine from Sections 3.1 and 4 (pp. 12–13 & 22–26) of Ball, Podolskii, and Prior
[BallPodolskiiPrior2026].

## Module organization

* `CslibFrontier.Foundations.Algebra.Polynomial.FiberSignedMeasure.GramFiber`: small-subset bounds
  (Equation (31)), residue fibers `fiber`, character and Gram matrices `fiberCharMatrix` and
  `fiberGramMatrix`, the exact Frobenius-deviation average and invertible-fiber weight existence
  (**Lemma 17**, Equation (32)), Hadamard determinant bounds (**Equation (30)**), and the
  degree-bounded rational fiber signed measure `fiberSignedMeasure` (**Equations (33)–(34)**).
* `CslibFrontier.Foundations.Algebra.Polynomial.FiberSignedMeasure.CorrelationMeasure`: paired
  carry weights `carryWeights`, sign linear forms `signLinearForm` (Equations (6) & (35)),
  level-set signed measures `levelMeasure` (Equation (36)), polynomial dependence on the level
  residue (**Lemma 18**, Equation (37)), finite-difference correlation measures
  `rationalCorrelationMeasure` (**Proposition 16**), and the prime-modulus **Correlation Lemma**
  (**Lemma 5**, Equations (5) & (7)–(8)), reusing
  `Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge` (**Lemma 19**) from
  `CslibFrontier.Foundations.NumberTheory.PrimeCounting`.

## References

* [M. Ball, V. Podolskii, M. Prior, *Quasipolynomial-size Private Simultaneous Messages, Improved
  PIR and LDC*][BallPodolskiiPrior2026], Sections 3.1 and 4 (pp. 12–13 & 22–26).
-/
