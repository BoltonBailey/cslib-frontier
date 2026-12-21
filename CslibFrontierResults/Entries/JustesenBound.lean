/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.JustesenBound

/-!
# The Justesen bound
-/

register_result "justesen-bound" where
  title := "The Justesen construction with a punctured Wozencraft ensemble"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Justesen bound",
      locator := "Ch. 12, §12.4, pp. 376–378, (12.9)–(12.12)" }
  ]
  theorems := [
    Cslib.Code.Justesen.finrank_code,
    Cslib.Code.Justesen.minDist_gt,
    Cslib.Code.Justesen.rate_minDist,
    Cslib.Code.Justesen.eventually_exists_code
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside agent codex-edemaine-source-20195 checked all four statements against \
    Roth, corrected 2007 reprint, pp. 375–378, at f8e10554998eca19bebcde9472ced6b8f4901b9b. \
    https://github.com/cslib-community/cslib-frontier/pull/20195#pullrequestreview-6435969135"
  scope := "For every 0 ≤ δ < Hq⁻¹(1/2) and rate strictly below the restricted maximum, \
    all sufficiently large inner lengths admit a linear Justesen code meeting the rate \
    and distance bounds. The finite estimates allow zero thresholds and the distance estimate also \
    allows m > N. The zero-rate upper endpoint and implementation cost remain outside this claim."
