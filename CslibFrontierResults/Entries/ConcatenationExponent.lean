/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.ConcatenationExponent

/-!
# The real-rate optimization for concatenation
-/

register_result "positive-concatenation-exponent" where
  title := "Positive maximum of the concatenation exponent at positive designed rates"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Maximization and positivity in (12.15)",
      locator := "Ch. 12, §12.5, pp. 380–381, substitution after (12.14) and (12.15)" }
  ]
  theorems := [Cslib.Code.exists_max_concatExponent]
  review := .agentReviewed
  reviewNote := "Independent agent source check by expo_source on 2026-12-20 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/20128#issuecomment-7900242390"
  scope := "For integer q ≥ 2, 0 ≤ p < 1−1/q and 0 < R < C, an interior rate maximizes the \
    scalar expression on [R,C]. Entropy is normalized by log q. At zero crossover the inner \
    exponent is extended by 1−r. This establishes no code construction or runtime bound."
