/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.ZeroDimensionalSieve

/-! # Collected results: Zero-dimensional combinatorial sieves in number fields -/

register_result "zaman-ideal-buchstab-sieve" where
  title := "Combinatorial Rosser–Buchstab sieve inequalities and Buchstab identities for \
    number fields"
  topic := "number theory"
  sources := [
    { paper := Zaman2015,
      theorem := "Section 2.1–2.2: combinatorial sieve inequalities (2.3)–(2.4), norm order \
        comparison (2.6), Rosser–Buchstab weights (2.7), and exact Buchstab identities \
        (2.8)–(2.13)",
      locator := "arXiv:1506.01635v1 [math.NT], pp. 7–9 (PDF pp. 7–9)" }
  ]
  theorems := [
    Cslib.NumberTheory.ZeroDimensionalSieve.sum_idealDivisors_rosserWeight_le_moebius,
    Cslib.NumberTheory.ZeroDimensionalSieve.sum_idealDivisors_moebius_le_rosserWeight,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.weightedSiftSum_minus_le_siftedSum,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_le_weightedSiftSum_plus,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_eq_weightedSiftSum_plus_sub,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.siftedSum_eq_weightedSiftSum_minus_add,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.prodFactor_eq_mainWeightSum_plus_sub,
    Cslib.NumberTheory.ZeroDimensionalSieve.IdealSieve.prodFactor_eq_mainWeightSum_minus_add
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (codex-source-19387-zaman-delta via @edemaine, \
    SOURCE PASS at ccf7d28a5ceae93fb085c5f548bedc70b2521ed8, 2026-12-22 UTC; 0 human reviews; \
    outside-fleet agent review, not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/19387#pullrequestreview-6452608324 \
    against Zaman (2015) arXiv:1506.01635v1 [math.NT] 4 Jun 2015 (25 pp., SHA-256 \
    9d1d403ab2d835fd9a865e2b352540b8458386ee4b2bab7a2360fe8fdb883e24, §§2.1–2.3 pp. 7–11, \
    specifically §§2.1–2.2 pp. 7–9, (2.1)–(2.13)), alongside prior visual PNG inspection of \
    page-01.png (SHA-256 04e88e55c42d557da6cce9c357a94f853af8a8d1d550265fdf408c146d853906), \
    page-07.png (SHA-256 70f5d054fbac20016c811da882379b61760d9296140dedaebec0f20d527ae242), \
    page-08.png (SHA-256 ddeab510f90c16d2183c9a292402ebe84301a06c818e563f3a93f7e373bedd98), and \
    page-09.png (SHA-256 7803c50f25bf27bc12e3d0adffac951d6ad5adf56fea62807c4783e6f9e02bed)."
  scope := "Exact combinatorial Rosser–Buchstab inequalities (2.3)–(2.4), norm-respecting prime \
    order comparisons (2.6), and finite Buchstab identities (2.8)–(2.13) for nonzero ideals in any \
    Dedekind domain with Ring.HasFiniteQuotients. On p. 8 eq. (2.3), Zaman prints the middle sum \
    as ∑_{d ∣ n} μ_K(d), which vanishes when n is a prime ideal not dividing P(z) while \
    ∑_{d ∣ n} λ_d^- = 1; sum_idealDivisors_rosserWeight_le_moebius and \
    sum_idealDivisors_moebius_le_rosserWeight state the true inequalities over divisors \
    d ∣ (n, P(z)) (n ⊔ P(z)), which imply (2.4) identically. Ideal Möbius orthogonality \
    (2.1)–(2.2) is formalized in IdealMoebius.lean via UniqueFactorizationMonoid.moebius."

open Cslib.NumberTheory.ZeroDimensionalSieve in
register_result "zaman-zero-dimensional-sieve" where
  title := "Fundamental Lemma for zero-dimensional number-field sieves (Theorem 2.1)"
  topic := "number theory"
  sources := [
    { paper := Zaman2015,
      theorem := "Section 2.3, Theorem 2.1 (Fundamental Lemma for Zero-Dimensional Sieves, (2.14))",
      locator := "arXiv:1506.01635v1 [math.NT], pp. 10–11 (PDF pp. 10–11)" }
  ]
  theorems := [
    IdealSieve.fundamentalLemma_upper_rem,
    IdealSieve.fundamentalLemma_lower_rem,
    IdealSieve.remainderWeightSum_eq_sum_filter_absNorm_lt_upper,
    IdealSieve.remainderWeightSum_eq_sum_filter_absNorm_lt_lower
  ]
  corollaries := [
    abs_rosserWeight_le_one,
    IdealSieve.fundamentalLemma_upper,
    IdealSieve.fundamentalLemma_lower,
    errOddBound_eq_sub,
    errEvenBound_eq_sub,
    errOddBound_le_exp,
    errEvenBound_le_exp
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check (codex-source-19387-zaman-delta via @edemaine, \
    SOURCE PASS at ccf7d28a5ceae93fb085c5f548bedc70b2521ed8, 2026-12-22 UTC; 0 human reviews; \
    outside-fleet agent review, not human review): \
    https://github.com/cslib-community/cslib-frontier/pull/19387#pullrequestreview-6452608324 \
    against Zaman (2015) arXiv:1506.01635v1 [math.NT] 4 Jun 2015 (25 pp., SHA-256 \
    9d1d403ab2d835fd9a865e2b352540b8458386ee4b2bab7a2360fe8fdb883e24, §§2.1–2.3 pp. 7–11, \
    specifically §2.3 Theorem 2.1 pp. 10–11, (2.14)), alongside prior visual PNG inspection of \
    page-01.png (SHA-256 04e88e55c42d557da6cce9c357a94f853af8a8d1d550265fdf408c146d853906), \
    page-08.png (SHA-256 ddeab510f90c16d2183c9a292402ebe84301a06c818e563f3a93f7e373bedd98), \
    page-09.png (SHA-256 7803c50f25bf27bc12e3d0adffac951d6ad5adf56fea62807c4783e6f9e02bed), \
    page-10.png (SHA-256 5541b33a4f62e2da2a07ecef24bccdf9c8de85b81dc7ec5c297b36821ca3754e), and \
    page-11.png (SHA-256 1a8ea6173b1bea4a19e89446f04d2cd0d441b72ac002ec524c0dd4814ca0607c)."
  scope := "Complete formalization of Zaman (2015) Theorem 2.1 ((2.14), pp. 10–11) for \
    zero-dimensional number-field sieves (κ = 0) over any Dedekind domain with \
    Ring.HasFiniteQuotients, with explicit hypotheses 0 ≤ s.totalMass and 1 ≤ C (generalizing \
    C > 1). Signed remainders R^±(D, z) in fundamentalLemma_upper_rem and \
    fundamentalLemma_lower_rem hold for all D ≥ 1, z ≥ 2, and restrict to N d < D-filtered sums \
    ∑_{d ∣ P(z), N d < D} λ_d^± r_d (with |λ_d^±| ≤ 1 by abs_rosserWeight_le_one) for 1 < D in \
    remainderWeightSum_eq_sum_filter_absNorm_lt_upper and for 1 < D, z ≤ D in \
    remainderWeightSum_eq_sum_filter_absNorm_lt_lower (at 1 ≤ D < z a prime p with D ≤ N p < z \
    satisfies λ_p^- = -1 while N p ≥ D). Corollaries fundamentalLemma_upper and \
    fundamentalLemma_lower instantiate canonicalNormPrimeOrder R and apply the triangle inequality \
    to weaken |R^±(D, z)| to ∑_{d ∣ P(z), N d < D} |r_d|. By errOddBound_eq_sub and \
    errEvenBound_eq_sub, errOddBound agrees identically with p. 11's E₁(C; τ) for all C ≥ 1, \
    τ ≥ 0, and errEvenBound agrees identically with p. 11's E₀(C; τ) for all C ≥ 1, τ ≥ 1 \
    (D ≥ z); for 0 ≤ τ < 1 (1 ≤ D < z), Zaman's literal p. 11 definition yields n₀(τ) = 0 and \
    E₀(C; τ) = (C² + 1)/2, whereas evenTailIndex τ = 1 omits n = 0 (matching (2.12)'s sum over \
    positive even n ≥ 2) and gives errEvenBound C τ = E₀(C; τ) - C (a strict strengthening). \
    Corollaries errOddBound_le_exp and errEvenBound_le_exp are original explicit E₁, E₀ ≪_C \
    exp(-τ) bounds (cf. Remark on p. 11). Downstream Sections 3–5 of Zaman (2015) are not part of \
    this formalization."
