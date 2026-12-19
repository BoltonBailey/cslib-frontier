/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Core Definitions for Restricted Sumsets and Multivariate Vandermonde Polynomials

Core definitions shared across the Alon–Nathanson–Ruzsa, Dias da Silva–Hamidoune, Erdős–Heilbronn,
Alon list-Snevily, and Olson subset-sum formalization in
`CslibFrontier.Foundations.Combinatorics.Additive.DiasDaSilvaHamidouneAndRestrictedSumsets`.

## Main definitions

* `Cslib.Combinatorics.Additive.weightedPolyRestrictedSumset`,
  `Cslib.Combinatorics.Additive.polyRestrictedSumset`: polynomial-restricted linear combinations.
* `Cslib.Combinatorics.Additive.restrictedSumset`, `Cslib.Combinatorics.Additive.restrictedKSumset`,
  `Cslib.Combinatorics.Additive.weightedRestrictedKSumset`: binary, `k`-fold, and weighted `k`-fold
  restricted sumsets.
* `Cslib.Combinatorics.Additive.finsetSubsetSums`: full subset-sum set `Σ(A)`.
* `Cslib.Combinatorics.Additive.vandermondeMvPoly`: multivariate Vandermonde polynomial
  `∏_{i < j} (X_j - X_i)`.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open scoped BigOperators

/-- Weighted polynomial-restricted sumset `{ ∑ i, α i * a i | a ∈ ∏ i, A i, eval a Q ≠ 0 }`. -/
@[expose] def weightedPolyRestrictedSumset {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
    (α : Fin k → K) (A : Fin k → Finset K) (Q : MvPolynomial (Fin k) K) : Finset K :=
  ((Fintype.piFinset A).filter fun a => MvPolynomial.eval a Q ≠ 0).image
    fun a => ∑ i : Fin k, α i * a i

/-- Unweighted polynomial-restricted sumset `{ ∑ i, a i | a ∈ ∏ i, A i, eval a Q ≠ 0 }`. -/
@[expose] def polyRestrictedSumset {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
    (A : Fin k → Finset K) (Q : MvPolynomial (Fin k) K) : Finset K :=
  ((Fintype.piFinset A).filter fun a => MvPolynomial.eval a Q ≠ 0).image
    fun a => ∑ i : Fin k, a i

/-- Binary restricted sumset `A ˆ+ B = { a + b | a ∈ A, b ∈ B, a ≠ b }`. -/
@[expose] def restrictedSumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) : Finset G :=
  ((A ×ˢ B).filter fun p => p.fst ≠ p.snd).image fun p => p.fst + p.snd

/-- `k`-fold restricted sumset `k^∧ A = { ∑ x ∈ T, x | T ⊆ A, T.card = k }`. -/
@[expose] def restrictedKSumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : Finset G :=
  (A.powersetCard k).image fun T => ∑ x ∈ T, x

/-- Weighted `k`-fold restricted sumset `{ ∑ i, α i * a i | a : Fin k → A injective }`. -/
@[expose] def weightedRestrictedKSumset {R : Type*} [CommSemiring R] [DecidableEq R] {k : ℕ}
    (α : Fin k → R) (A : Finset R) : Finset R :=
  ((Fintype.piFinset fun _ : Fin k => A).filter fun a =>
    ∀ i j : Fin k, i ≠ j → a i ≠ a j).image fun a => ∑ i : Fin k, α i * a i

/-- Full subset-sum set `Σ(A) = { ∑ x ∈ T, x | T ⊆ A }`. -/
@[expose] def finsetSubsetSums {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) : Finset G :=
  A.powerset.image fun T => ∑ x ∈ T, x

/-- Multivariate Vandermonde polynomial `∏_{i < j} (X_j - X_i)` in `k` variables. -/
@[expose] noncomputable def vandermondeMvPoly (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin k) R :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

end Cslib.Combinatorics.Additive
