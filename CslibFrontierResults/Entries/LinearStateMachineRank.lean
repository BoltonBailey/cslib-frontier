/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.LinearStateMachineRank

/-!
# Characterize losslessness and determinism of linear state machines by rank
-/

register_result "linear-state-machine-rank" where
  title := "Losslessness and determinism by rank"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 14.3 and Theorem 14.7(i)–(ii)",
      locator := "Ch. 14, §14.4.2, p. 476 and §14.8, p. 500" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.lossless_iff_linearIndependent,
    Cslib.Code.LinearStateMachine.lossless_iff_rank,
    Cslib.Code.LinearStateMachine.deterministic_iff_rank
  ]
  review := .agentReviewed
  reviewNote := "Independent agent rank14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/ca41c8904346492dd03b256f320117c2e776af80"
  scope := "Over finite fields, losslessness is equivalent to full row rank over the \
    rational function field. Over any field, determinism is equivalent to full row \
    rank at zero. These parts also hold for reducible realizations and rational \
    responses."
