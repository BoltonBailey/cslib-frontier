/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Zyablov

/-!
# The Zyablov bound
-/

register_result "zyablov-bound" where
  title := "The Zyablov bound by linear concatenation"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Zyablov bound",
      locator := "Ch. 12, §12.3, pp. 372–373, (12.5)" }
  ]
  theorems := [Cslib.Code.exists_linearConcatCode_zyablov]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent codex-edemaine-source-20169 checked Roth §12.3, (12.5) \
    on 2026-12-21 UTC (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/20169#pullrequestreview-6434829999 \
    Independent source check by gv_primary_recheck on 2026-12-20, following \
    gvsrc on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/20169#issuecomment-7900586505"
  scope := "For 0 < δ < 1−1/q and every positive inner length, the constructed image \
    has rate at least the optimized bound and relative distance strictly above δ. \
    This gives unbounded lengths without a construction time bound."

register_result "zyablov-limit" where
  title := "Finite-alphabet bounds and the large-alphabet limit of the Zyablov rate"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Problem 12.8",
      locator := "Ch. 12, p. 387, using §12.3, (12.5) on p. 373" }
  ]
  theorems := [Cslib.Code.zyablov_bounds, Cslib.Code.tendsto_zyablov]
  review := .agentReviewed
  reviewNote := "Independent agent zy_limit_source checked Roth pp. 372–373 and 386–387 \
    on 2026-12-21 (0 human reviews). The finite bound also covers the singleton interval. \
    https://github.com/cslib-community/cslib-frontier/pull/20363"
  scope := "For integer q ≥ 2 and 0 < δ ≤ 1 − 1/q the optimized rate lies between \
    (1 − √δ)² − 1/log₂ q and (1 − √δ)². At fixed 0 < δ < 1 it therefore converges \
    to (1 − √δ)² as q tends to infinity."
