/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ConvolutionalBasis
import CslibFrontier.Foundations.Data.Code.NonCatastrophicResponse

/-!
# Preserve the series span with a non-catastrophic polynomial generator
-/

register_result "convolutional-generator-existence" where
  title := "Existence of a non-catastrophic polynomial generator"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 14.6",
      locator := "Ch. 14, §14.5, pp. 477–478 and §14.8, pp. 499–500" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.exists_nonCatastrophic_generator
  ]
  corollaries := [Cslib.Code.exists_nonCatastrophic_generator]
  review := .agentReviewed
  reviewNote := "Independent agent basis14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/2911c1ebe45cee29e0e62b0688fd85ab0025203e"
  scope := "Every lossless linear state machine over a finite field has a non-catastrophic \
    polynomial generator with the same input and output widths, independent rows \
    and exactly the same outputs from zero. No construction time bound."
