/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Trellis.Viterbi

/-!
# Minimum-cost paths in finite trellises
-/

register_result "trellis-viterbi" where
  title := "Minimum-cost decoding on finite trellises"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Viterbi algorithm, Figure 14.10",
      locator := "Ch. 14, §14.3.2, pp. 467–469" }
  ]
  theorems := [
    Cslib.Code.Trellis.viterbi_optimal,
    Cslib.Code.Trellis.viterbi_eq_none_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent source check by vit_source on 2026-12-20 following \
    gmdsrc on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/44df9841aa8b9d95d2f996498052dd4fb27bdec0"
  scope := "For linearly ordered costs with left-monotone addition, the backward algorithm \
    returns an optimal path whenever one exists. Even for a preorder with decidable strict \
    comparison, it fails exactly when no path reaches an accepted endpoint. Costs are supplied \
    directly. No likelihood or running time claim."
