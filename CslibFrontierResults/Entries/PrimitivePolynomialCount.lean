/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomialCount

/-!
# Primitive polynomials in finite fields
-/

register_result "finite-field-primitive-polynomial-count" where
  title := "Monic primitive polynomials and their number in each positive degree"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Proposition 7.17 and Theorem 7.18",
      locator := "Ch. 7, §7.4, pp. 228–229" }
  ]
  theorems := [
    Cslib.isPrimitivePolynomial_iff_exists_minpoly_eq,
    Cslib.totient_eq_mul_ncard_isPrimitivePolynomial
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-source-edemaine-19126 checked Roth, Introduction to Coding \
    Theory, Cambridge 2006, corrected reprint 2007, printed pp. 227–229. Verified the \
    order criterion, minimal polynomial characterization and count in positive degree. See \
    https://github.com/cslib-community/cslib-frontier/pull/19126#pullrequestreview-6428874696"
  scope := "For a finite field L extending F, the monic primitive polynomials \
    of degree [L : F] are exactly the minimal polynomials of generators of the \
    multiplicative group of L. For any finite field F of size q and positive degree r, \
    r times the number of such degree-r polynomials is Euler's totient of q^r - 1. \
    Both source statements specify monicity, included here in the predicate. The order \
    of the quotient root plus one is compared with q^r, and the count is cross-multiplied \
    by the positive degree."
