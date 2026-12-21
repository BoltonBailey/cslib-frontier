/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ConvolutionalGenerator

/-!
# Characterize non-catastrophic polynomial generators by maximal minors
-/

register_result "convolutional-generator-minors" where
  title := "Non-catastrophic polynomial generators by maximal minors"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 14.5",
      locator := "Ch. 14, §14.8, pp. 497–498, (14.44)" }
  ]
  theorems := [
    Cslib.Code.nonCatastrophic_iff_gcd_eq_X_pow
  ]
  review := .agentReviewed
  reviewNote := "Independent agent minor14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/00beef16aebd50c9f158b989a8e91340f5ef22f3"
  scope := "Over any field, a polynomial matrix has the property that polynomial output \
    implies polynomial input exactly when the normalized gcd of its full-row \
    minors is a power of X, including exponent zero. Full rank follows from the \
    criterion."
