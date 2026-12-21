/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Trellis.SevenFive

/-!
# Free distance of trellis codes
-/

register_result "trellis-free-distance" where
  title := "Free distance is at most the minimum distance at a fixed terminal state"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Equation (14.6)",
      locator := "Ch. 14, §§14.1.3 and 14.2.1, pp. 457, 460–461 and 463–464" }
  ]
  theorems := [Cslib.Code.Trellis.Encoder.freeDist_le_minDist_blockCode]
  review := .agentReviewed
  reviewNote := "Independent check by free_source on 2026-12-21 UTC (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/7209ef44fb1b753258f394557206aaa169abaeaf"
  scope := "Count individual symbols across distinct infinite outputs. The cycle bound \
    holds for any common terminal state, including empty and singleton block codes \
    with minimum distance infinity. Losslessness is unnecessary."

register_result "trellis-seven-five" where
  title := "The binary (7, 5) encoder has free distance five"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Examples 14.5 and 14.11, free distance",
      locator := "Ch. 14, pp. 463–464 and 479. Encoder in Examples 14.8, 14.10 and 14.14, \
        pp. 472–473, 477 and 485, Figure 14.13" }
  ]
  theorems := [Cslib.Code.Trellis.freeDist_sevenFive]
  review := .agentReviewed
  reviewNote := "Independent check by free_source on 2026-12-21 UTC (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/7209ef44fb1b753258f394557206aaa169abaeaf"
  scope := "For the binary encoder with generators 1 + X + X² and 1 + X², starting at 00, \
    the distance is five over all distinct infinite outputs. The state stores the newer \
    bit first. The proof uses an original potential and a two-step synchronization argument."
