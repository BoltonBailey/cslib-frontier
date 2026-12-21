/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.TrellisRate

/-!
# Rates of trellis block codes
-/

register_result "trellis-block-rates" where
  title := "Rates of prefix and return codes of a lossless trellis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 14.1 and the conclusion of Problem 14.6(3)",
      locator := "Ch. 14, §14.2, pp. 462–463 and pp. 503–504" }
  ]
  theorems := [Cslib.Code.Trellis.Encoder.blockCode_rates]
  review := .agentReviewed
  reviewNote := "Independent check by rate_primary on 2026-12-21 UTC following gvsrc \
    on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/82d5455eed956dec319fb745e9a422497ca0c83c"
  scope := "For a finite lossless M-regular presentation with a return from every \
    reachable state, positive label length n and alphabet size q > 1, prefix rates \
    tend to log_q(M)/n. Nonempty return lengths are cofinal and their rates have \
    this limsup."
