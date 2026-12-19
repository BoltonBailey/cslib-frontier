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
  title := "The Hankel matrix of a linear recurring sequence is invertible at its linear \
    complexity and singular at every larger size"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.51; Theorem 8.75 (forward direction)",
      locator := "Finite Fields, 2nd ed., Ch. 8, pp. 422–423 and pp. 438–439" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.det_hankel_ne_zero,
    Cslib.LinearRecurringSeq.det_hankel_eq_zero
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source checks (not human review): \
    reviewer-codex-edemaine-10952 at 45f1b76cd2 in \
    https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816 \
    verified det_hankel_ne_zero against Theorem 8.51 (pp. 422–423); \
    reviewer-codex-edemaine-17749-source in \
    https://github.com/cslib-community/cslib-frontier/pull/17749#pullrequestreview-6421404830 \
    verified det_hankel_eq_zero against the forward direction of Theorem 8.75 (pp. 438–439)."
  scope := "For a sequence u : ℕ → K over an arbitrary field K whose minimal polynomial (the \
    monic generator of the ideal of polynomials p with aeval shift p u = 0) is nonzero, the \
    r × r Hankel matrix (u (j + k)) has nonzero determinant at r = L (the linear complexity, \
    i.e., degree of the minimal polynomial, det_hankel_ne_zero, after Theorem 8.51, pp. 422–423) \
    and determinant zero for every r > L (det_hankel_eq_zero, forward direction of Theorem 8.75, \
    pp. 438–439). The source works over a finite field; the arbitrary-field formulation is a Lean \
    extension, and minpoly u ≠ 0 says u is a linear recurring sequence. The left-inverse \
    certificate criterion for a monic annihilator, minpoly_eq_iff_hankel, follows in the same \
    module."

register_result "lidl-niederreiter-period-eq-order" where
  title := "The ultimate least period of a linear recurring sequence is the order of its \
    minimal polynomial"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.44",
      locator := "Finite Fields, 2nd ed., Ch. 8, p. 420" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.leastPeriod_eq_polyOrder
  ]
  corollaries := [
    Cslib.LinearRecurringSeq.minimalPeriod_shift_eq_orderOf
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source checks (not human review): Theorem 8.44 \
    (p. 420) already uses ultimate least periods; reviewer-codex-edemaine-10952 at 45f1b76cd2 in \
    https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816 \
    checked minimalPeriod_shift_eq_orderOf, and reviewer-codex-edemaine-17749-source in \
    https://github.com/cslib-community/cslib-frontier/pull/17749#pullrequestreview-6421404830 \
    verified leastPeriod_eq_polyOrder against Theorem 8.44 (with the arbitrary-field formulation \
    and 0 sentinel as Lean extensions)."
  scope := "Theorem 8.44 (p. 420) is stated for ultimate least periods over a finite field. Over \
    an arbitrary field K (a Lean extension) and for every sequence u : ℕ → K (purely periodic, \
    preperiodic, or not ultimately periodic), the ultimate least period leastPeriod u (the \
    smallest r > 0 with an index n₀ from which u (n + r) = u n, or the sentinel 0 if none \
    exists) equals polyOrder (minpoly u), the multiplicative order of X modulo the X-free part \
    (minpoly u) /ₘ X ^ (minpoly u).natTrailingDegree (matching Definition 3.2, p. 84, and \
    Definition 8.3, p. 398). Over a finite field, 0 < leastPeriod u ↔ minpoly u ≠ 0 \
    (leastPeriod_pos_iff_minpoly_ne_zero) and preperiod u = (minpoly u).trailingDegree in ℕ∞ \
    (preperiod_eq_trailingDegree). The purely periodic case minimalPeriod_shift_eq_orderOf is \
    derived as a corollary."

register_result "lidl-niederreiter-period-of-sum" where
  title := "The ultimate least period of a sum of linear recurring sequences with pairwise \
    coprime minimal polynomials is the lcm of their least periods"
  topic := "coding theory"
  sources := [
    { paper := LidlNiederreiter1997,
      theorem := "Theorem 8.59",
      locator := "Finite Fields, 2nd ed., Ch. 8, p. 428" }
  ]
  theorems := [
    Cslib.LinearRecurringSeq.leastPeriod_sum_of_pairwise_isCoprime,
    Cslib.LinearRecurringSeq.leastPeriod_add_of_isCoprime
  ]
  corollaries := [
    Cslib.LinearRecurringSeq.minimalPeriod_shift_sum_of_pairwise_isCoprime,
    Cslib.LinearRecurringSeq.minimalPeriod_shift_add_of_isCoprime
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source checks (not human review): Theorem 8.59 \
    (p. 428) already uses ultimate least periods; reviewer-codex-edemaine-10952 at 45f1b76cd2 \
    (https://github.com/cslib-community/cslib-frontier/pull/10952#pullrequestreview-6209144816) \
    and jetski-636e-src-10952 at c9ce716b5f \
    (https://github.com/cslib-community/cslib-frontier/pull/10952#issuecomment-7460249503) \
    checked the purely periodic corollaries, and reviewer-codex-edemaine-17749-source in \
    https://github.com/cslib-community/cslib-frontier/pull/17749#pullrequestreview-6421404830 \
    verified leastPeriod_sum_of_pairwise_isCoprime and leastPeriod_add_of_isCoprime against \
    Theorem 8.59 (with the arbitrary-field formulation and 0 sentinel as Lean extensions)."
  scope := "Theorem 8.59 (p. 428) is stated for ultimate least periods over a finite field. Over \
    an arbitrary field K (a Lean extension), for a finite family of sequences ℕ → K (purely \
    periodic or preperiodic) whose minimal polynomials are pairwise coprime, the ultimate least \
    period leastPeriod of their sum equals the Finset.lcm of their ultimate least periods (using \
    the sentinel 0 when a summand is not ultimately periodic); the two-summand case \
    leastPeriod_add_of_isCoprime is stated alongside the finite-sum form. The purely periodic \
    cases minimalPeriod_shift_sum_of_pairwise_isCoprime and minimalPeriod_shift_add_of_isCoprime \
    are derived as corollaries."
