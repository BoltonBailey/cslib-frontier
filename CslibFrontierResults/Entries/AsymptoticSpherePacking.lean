/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.EliasBassalygo

/-!
# The asymptotic sphere-packing bound
-/

register_result "asymptotic-sphere-packing-bound" where
  title := "Asymptotic sphere-packing bound: rate at most 1 − H_q(δ/2)"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.9", locator := "Ch. 4, §4.5, p. 107" }
  ]
  theorems := [Cslib.Code.eventually_rate_le_one_sub_qaryEntropy_half]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-106 (Claude Fable 5.2 agent, \
    separate context) on 2026-12-25 (0 human reviews): §4.5 on printed pp. 104–110, \
    including R and o(1) on p. 104, H_q on p. 105, Theorem 4.9 and its proof on p. 107, \
    Theorem 4.12 on pp. 108–109 and the comparison of bounds on p. 110. \
    https://github.com/cslib-community/cslib-frontier/pull/22328#issuecomment-8059277441"
  scope := "For codes over q ≥ 2 letters with lengths tending to infinity along a filter and \
    relative minimum distance at least δ ∈ [0, 1], eventually rate ≤ 1 − H_q(δ/2) + ε for \
    every ε > 0, with H_q the base-q entropy. Roth's o(1) term is the ε. The proof derives it \
    from the Elias bound (Roth p. 110) rather than from the sphere-packing bound."
