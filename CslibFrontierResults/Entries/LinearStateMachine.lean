/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.LinearStateMachine

/-!
# Output sequences and the response matrix of a linear state machine
-/

register_result "linear-state-machine-response" where
  title := "Series representation of a linear state machine"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 14.2 and the following common denominator identity",
      locator := "Ch. 14, §§14.4–14.4.1, pp. 471–475, (14.15)–(14.22) and the \
        adjugate formula on p. 475" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.series_state,
    Cslib.Code.LinearStateMachine.series_output,
    Cslib.Code.LinearStateMachine.series_output_zero,
    Cslib.Code.LinearStateMachine.range_output,
    Cslib.Code.LinearStateMachine.response_rational
  ]
  review := .agentReviewed
  reviewNote := "Independent check by response_source on 2026-12-21 UTC following gvsrc \
    on 2026-12-18 (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/commit/d6485dcb42a566730ff977eda248c2b5b6d94b44"
  scope := "Over a commutative ring, the output series splits into state and input terms. \
    The outputs from zero are exactly the streams in the power series row span of the \
    response matrix. One polynomial with constant term one clears all its entries. \
    Degree bounds and coprime reduction remain open."
