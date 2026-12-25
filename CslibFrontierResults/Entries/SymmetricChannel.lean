/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.SymmetricChannel

/-!
# Inner codes for the q-ary symmetric channel
-/

register_result "qary-symmetric-inner-code" where
  title := "A linear inner code on the q-ary symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Existence of a linear inner code below capacity",
      locator := "Ch. 12, §12.5, pp. 378–379, using the exponent of §4.7, pp. 117–118" }
  ]
  theorems := [Cslib.Code.exists_linear_qarySymmetric_error_le]
  review := .agentReviewed
  reviewNote := "Independent source check by qsc_delta_source after qsc_source on 2026-12-21 \
    UTC against Roth's \
    corrected 2007 reprint (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/17266a02c6d9f2d56e37dd819063a62a03ddc418"
  scope := "One injective linear encoder works for all messages and every nearest decoder. \
    For positive crossover below 1−1/q and r < 1−Hq(p), the error is at most \
    q^(−n E_q(p,r)) for any k ≤ rn, including n = k = 0. At p = 0 we use \
    exponent 1−r. The ensemble average and fraction of good codes are the entry \
    shannon-linear-codes-average; the search cost is separate."
