/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.IdealMoebius
public import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.Buchstab
public import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.FundamentalLemma

/-!
# Zero-Dimensional Combinatorial Sieves in Number Fields

Umbrella module re-exporting Zaman (2015) Section 2 ([Zaman2015], pp. 7–11), comprising the
ideal Möbius identities, the combinatorial Rosser–Buchstab Buchstab iterations, and Theorem 2.1
(the Fundamental Lemma for Zero-Dimensional Number-Field Sieves):

* `CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.IdealMoebius`: divisor-sum
  orthogonality `(2.1)`–`(2.2)` and squarefree prime-product expansions using
  `UniqueFactorizationMonoid.moebius`.
* `CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.Buchstab`: norm-respecting prime
  orderings `(2.6)`, Rosser–Buchstab truncation chains `(2.7)` and sieve weights `rosserWeight`,
  sieve inequalities `(2.3)`–`(2.4)` (with `(2.3)` formulated over divisors of `(n, P(z))`), and
  exact Buchstab identities `(2.8)`–`(2.13)`.
* `CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve.FundamentalLemma`: support vanishing
  for Rosser weights `λ_d^± = 0` (`N d ≥ D`), zero-dimensional density `(2.5)` (`κ = 0`), vanishing
  and symmetric-polynomial bounds on `V_n(z)`, hyperbolic-series remainder bounds `E₁(C; τ)` and
  `E₀(C; τ)` with explicit exponential decay, and Theorem 2.1 (`(2.14)`).

## Implementation notes

Every declaration lives in `Cslib.NumberTheory.ZeroDimensionalSieve`, so importing this umbrella
re-exports the complete Section 2 public API.
-/
