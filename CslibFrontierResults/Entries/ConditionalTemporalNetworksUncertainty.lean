/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Checker
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Reduction

/-! # Dynamic controllability of conditional simple temporal networks with uncertainty -/

register_result "hunsberger-posenato-cstnu-reduction" where
  title := "Uncertain durations in a conditional simple temporal network can be replaced by \
    observations, without changing whether there is a viable dynamic strategy (after Hunsberger \
    and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Complete,
      theorem := "Algorithm 1 (stated without proof)",
      locator := "Section 5, p. 14:8; Definitions 2, 4 and 7 to 13, pp. 14:2 to 14:6" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.toConditional_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllableOn_extremes_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllable_iff_scale,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllable_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 423dc680063e45f27c455f69ec05b3ad77766c5a, \
    recorded on #21686 \
    (https://github.com/cslib-community/cslib-frontier/pull/21686#issuecomment-8018282894). \
    Not checked: that dynamic controllability is the same without the condition on the \
    order of the observations."
  scope := "Networks with finitely many time-points, propositions and contingent links, labels \
    on constraints only (streamlined, Definition 4 of the source), and positive least durations. \
    The source states that its conversion preserves dynamic controllability, and refers to Cairo \
    and Rizzi (2017) for the restriction to the least and the greatest durations, which is there \
    for networks without observations and with delayed reaction (Corollary 14). The proof here is \
    not from the source. Strategies have to order the observations in agreement with their times, \
    which the source defines (Definition 10) but does not ask for in Definition 13. Times lie in \
    any linearly ordered commutative group and end within a horizon, which is the same for both \
    networks. The program takes integers as bounds, and its answer also holds for integer \
    multiples of one positive element. Algorithm 2 of the source and running times are not \
    covered."
