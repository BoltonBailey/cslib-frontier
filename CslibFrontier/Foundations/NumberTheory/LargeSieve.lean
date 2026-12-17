/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.LargeSieve.HilbertInequality
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.Multiplicative
public import CslibFrontier.Foundations.NumberTheory.LargeSieve.Arithmetic

/-!
# Classical Additive, Multiplicative, and Arithmetic Large Sieve Inequalities

Umbrella module re-exporting foundational step infrastructure (toward downstream analytic number
theory consumers and `CslibFrontierResults/` registration tracked in `#17923`) for Montgomery and
Vaughan's Hilbert and periodic Hilbert inequalities together with the additive, arithmetic,
multiplicative, and Dirichlet polynomial large sieve inequalities:

* `CslibFrontier.Foundations.NumberTheory.LargeSieve.HilbertInequality`: Montgomery–Vaughan's
  ordinary (`π / δ`) and periodic (`1 / δ`) Hilbert inequalities via Montgomery–Vaughan's
  Hermitian-eigenvector partial-fraction identity.
* `CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive`: duality for finite-sum matrix
  kernels, the primal and dual additive large sieve inequalities with constant `N + δ⁻¹`, and
  the `N + Q ^ 2` Farey fraction specialization.
* `CslibFrontier.Foundations.NumberTheory.LargeSieve.Multiplicative`: the multiplicative large
  sieve over primitive Dirichlet characters with constant `N + Q ^ 2` and the uniform-spacing
  Montgomery–Vaughan mean-value bound for Dirichlet polynomials.
* `CslibFrontier.Foundations.NumberTheory.LargeSieve.Arithmetic`: Montgomery's squarefree local
  avoidance lower bound, the arithmetic large sieve, the harmonic vs. squarefree inverse-totient
  comparison, large-sieve interval prime bounds, and the prime-level large-sieve inequality
  `|S| * (1 + |P| / 2) ≤ N + Q ^ 2` for sets without quadratic non-residues modulo primes in `P`.

## References

* [Davenport2000]
* [IwaniecKowalski2004]
* [Linnik1941]
* [Montgomery1968]
* [MontgomeryVaughan1974]
-/
