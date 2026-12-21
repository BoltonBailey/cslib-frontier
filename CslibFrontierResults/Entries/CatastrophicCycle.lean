/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CatastrophicCycle

/-!
# Test catastrophic cycles by weight and extension rank
-/

register_result "convolutional-generator-cycles" where
  title := "Catastrophic cycles, bounded weights and extension field rank"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Theorem 14.7(iii) and Problem 14.31",
      locator := "Ch. 14, §14.8, pp. 496–497, 500 and p. 516" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.noCatastrophicCycle_iff,
    Cslib.Code.LinearStateMachine.lossless_and_noCatastrophicCycle_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent agent cycle14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/193bd6fa4df3a2a11d3a9e172f9b69a805dc2269"
  scope := "Assume every state is reachable from zero. Over a finite commutative ring, \
    absence of catastrophic cycles is equivalent both to a uniform input weight bound \
    at each bounded output weight and to the absence of an infinite-weight input with \
    finite-weight output as in (14.44). This extends Roth's finite-field setting. \
    Over a finite field with polynomial response, losslessness together with this cycle \
    condition is equivalent to full row rank at every nonzero point of every finite extension."
