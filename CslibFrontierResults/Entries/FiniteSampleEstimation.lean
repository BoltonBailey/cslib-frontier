/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Probability.FiniteSampleInformation.Estimation

/-!
# Fixed-sample unbiased estimation
-/

register_result "fixed-sample-unbiased-estimation" where
  title := "Polynomial characterization of fixed-sample unbiased estimability"
  topic := "probability"
  sources := [
    { paper := Kong2027, theorem := "Proposition 2.4", locator := "STOC submission 152, PDF p. 7" }
  ]
  theorems := [
    Cslib.Probability.FiniteSampleInformation.Estimation.unbiased_iff_polynomialOnSimplex
  ]
  review := .agentReviewed
  reviewNote := "reviewer-codex-edemaine checked Definition 2.3 and Proposition 2.4 on PDF p. 7 \
    of the Kong2027 manuscript against Unbiased, PolynomialOnSimplex and expectation_eq_sum in \
    https://github.com/cslib-community/cslib-frontier/pull/9701#pullrequestreview-6121727556."
  scope := "A statistic takes exactly d independent samples from a common law on a finite \
    alphabet and may have any real value. Its mean agrees with the functional at every point of \
    the simplex, including the boundary, exactly when the functional has a polynomial \
    representation there of total degree at most d. Kong credits Hoeffding1984."
