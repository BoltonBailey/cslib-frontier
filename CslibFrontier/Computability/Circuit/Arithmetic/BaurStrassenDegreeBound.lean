/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.DegreeBound
public import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.NonscalarGradient
public import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Symmetric

/-!
# Strassen's degree bound and Baur–Strassen lower bounds

Umbrella module re-exporting Strassen's graded subalgebra degree bound, smooth-fibre Bézout
specialization, nonscalar reverse-mode differentiation, power-map and power-sum `Ω(n log d)`
lower bounds, and elementary symmetric / multipoint-evaluation `Ω(n log n)` lower bounds:

* `CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.DegreeBound`:
  nonscalar cost monotonicity, Strassen's graded subalgebra slice `Program.graphPiece`, the
  `2 ^ nonscalarMulCost * choose (t + n) n` dimension bound, the field and integral-domain
  degree lower bounds, and smooth-fibre Bézout bounds.
* `CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.NonscalarGradient`:
  nonscalar reverse-mode differentiation (`Circuit.exists_gradient_nonscalarMulCost`), power-map
  and single power-sum `Ω(n log d)` lower bounds.
* `CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Symmetric`:
  Artin's symmetric basis `Ω(n log n)` lower bounds for elementary symmetric tuples and multipoint
  evaluation, plus standalone division-free `Ω(m log m)` lower bounds for a single elementary
  symmetric polynomial.

## References

* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
* [W. Baur and V. Strassen, *The complexity of partial derivatives*][BaurStrassen1983]
* [P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*,
  Chapter 8][BurgisserClausenShokrollahi1997]
-/
