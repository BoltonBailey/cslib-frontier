/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringSequence

/-!
# Linear recurring sequences: Hankel determinants and periods (Lidl–Niederreiter, Ch. 8)
-/

register_result "lidl-niederreiter-hankel-determinant" where
  title := "The Hankel matrix of the size of the linear complexity is invertible"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.51",
      locator := "Finite Fields, 2nd ed., Ch. 8, pp. 422–423" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.det_hankel_ne_zero
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    reviewer-codex-edemaine-10952 at 45f1b76cd2 in \
    https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816: \
    in Theorem 8.51 the rows of the Hankel matrix are the consecutive state vectors of the monic \
    recurrence, and for a minimal polynomial of degree L the state-vector independence direction \
    gives det_hankel_ne_zero."
  scope := "For a sequence u : ℕ → K over an arbitrary field K whose minimal polynomial (the \
    monic generator of the ideal of polynomials p with aeval shift p u = 0) is nonzero, the \
    L × L Hankel matrix (u (j + k)) with L the linear complexity (the degree of the minimal \
    polynomial) has nonzero determinant. The source works over a finite field; the hypothesis \
    that the minimal polynomial is nonzero says that u is a linear recurring sequence. The \
    left-inverse certificate criterion for a monic annihilator, minpoly_eq_iff_hankel, follows \
    in the same module."

register_result "lidl-niederreiter-period-eq-order" where
  title := "The least period of a purely periodic linear recurring sequence is the order of its \
    minimal polynomial"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.44",
      locator := "Finite Fields, 2nd ed., Ch. 8, p. 420" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    reviewer-codex-edemaine-10952 at 45f1b76cd2 in \
    https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816: \
    the source factors out powers of X and takes the eventual period; Lean uses pure \
    periodicity and the order of the class of X modulo the whole minimal polynomial, with 0 for \
    the absence of a positive pure period; the statements agree on purely periodic \
    finite-field sequences."
  scope := "Over an arbitrary field K, for every sequence u : ℕ → K, the least period of pure \
    periodicity (Function.minimalPeriod of the shift at u, 0 when u is not purely periodic) \
    equals orderOf (AdjoinRoot.root (minpoly u)), the least e > 0 with minpoly u dividing \
    X ^ e - 1 (0 when there is none). Accepted deviation: the source states the result for \
    ultimately periodic sequences over a finite field, with the eventual period and the order \
    of the minimal polynomial after factoring out powers of X; the two statements agree for \
    purely periodic sequences. Over a finite field this is equivalent to a nonzero constant \
    term of the minimal polynomial \
    (minimalPeriod_shift_pos_iff). Eventually periodic sequences are not treated; the \
    ultimately periodic statement remains open (#12246)."

register_result "lidl-niederreiter-period-of-sum" where
  title := "The least period of a sum of purely periodic sequences with pairwise coprime minimal \
    polynomials is the lcm of their least periods"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.59",
      locator := "Finite Fields, 2nd ed., Ch. 8, p. 428" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.minimalPeriod_shift_sum_of_pairwise_isCoprime,
    Cslib.LinearRecurringSeq.minimalPeriod_shift_add_of_isCoprime
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (not human review) by \
    reviewer-codex-edemaine-10952 at 45f1b76cd2 in \
    https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816, \
    of the two-summand theorem minimalPeriod_shift_add_of_isCoprime: the book states the \
    pairwise-coprime finite-sum result, and the period convention is that of Theorem 8.44 \
    (pure periodicity). The finite-sum form minimalPeriod_shift_sum_of_pairwise_isCoprime was \
    added after that check; a separate outside-authoring-fleet agent source check (not human \
    review) by jetski-636e-src-10952 at c9ce716b5f, \
    https://github.com/cslib-community/cslib-frontier/pull/10952#issuecomment-7460249503, \
    found that it matches Theorem 8.59 under the same accepted pure-periodicity deviation."
  scope := "Over an arbitrary field K, for a finite family of sequences ℕ → K whose minimal \
    polynomials are pairwise coprime, the least period of pure periodicity of their sum is the \
    lcm of their least periods of pure periodicity (0 when a summand is not purely periodic); \
    the two-summand case is stated separately. Accepted deviation: the source speaks of the \
    least period of ultimately periodic sequences over a finite field; the two agree for \
    purely periodic summands. The ultimately periodic statement remains open (#12246)."
