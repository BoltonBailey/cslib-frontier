/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Algebra.Polynomial.Euclid

/-!
# Polynomial approximation by Euclid’s algorithm
-/

register_result "polynomial-euclid-approximation" where
  title := "Extended Euclid and bounded polynomial approximation"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Lemma 6.2 and Propositions 6.3–6.4",
      locator := "Ch. 6, §6.4, pp. 191–194, Figure 6.1 and (6.14)" }
  ]
  theorems := [
    Cslib.PolynomialEuclid.bezout,
    Cslib.PolynomialEuclid.degree_identity,
    Cslib.PolynomialEuclid.exists_approximation,
    Cslib.PolynomialEuclid.existsUnique_crossing,
    Cslib.PolynomialEuclid.stopIndex_spec,
    Cslib.PolynomialEuclid.approximation_at_half
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by roth6_euclid_sources on 2026-12-21 \
    (0 human reviews). Checked row indices, (C1)–(C3), the zero numerator extension \
    on p. 193, crossing and scalar normalization. Source row i is Lean row i + 1. \
    https://github.com/cslib-community/cslib-frontier/pull/20369"
  scope := "Over any field with deg b < deg a, the trace has the Bézout and degree identities \
    through the first zero remainder. Coprime t, r with nonzero t, a dividing t b - r and \
    deg t + deg r < deg a arise up to a common nonzero scalar at the stated row. Under the \
    separate half-degree bounds, the first crossing uniquely specifies the row."
