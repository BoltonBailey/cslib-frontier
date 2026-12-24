/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Checker
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.Propagation
import CslibFrontier.Algorithms.TemporalNetworks.ConditionalUncertainty.PropagationChecker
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
    multiples of one positive element. Algorithm 2 of the source is a separate entry. Running \
    times are not covered."

register_result "hunsberger-posenato-cstnu-propagation" where
  title := "Constraint propagation for conditional simple temporal networks with uncertainty is \
    sound and complete, and gives a program that decides whether there is a viable dynamic \
    strategy (after Hunsberger and Posenato 2018)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2018Complete,
      theorem := "Theorem 24 and Lemmas 21 to 23; Algorithm 2 with the rules of Table 3",
      locator := "Section 6, pp. 14:8 to 14:14; Definitions 16 to 20, pp. 14:8 to 14:10" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllable_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.CSTNU.isDynamicallyControllable_iff_exists,
    Cslib.Algorithms.TemporalNetworks.CSTNU.propagate_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllableDirect_iff,
    Cslib.Algorithms.TemporalNetworks.CSTNU.isControllableDirect_iff_scale
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 4ac9f2858b09824c2eb5aefdf104e9bb05e31471, \
    recorded on #21796 \
    (https://github.com/cslib-community/cslib-frontier/pull/21796#issuecomment-8024814721). \
    It covers the horizon and its use in the program. An earlier check of the same kind, \
    at commit 5816a520261df0869f8d91a4251b65c3dc542b0f, covers the rest and is recorded \
    on #21753 \
    (https://github.com/cslib-community/cslib-frontier/pull/21753#issuecomment-8021766104). \
    Both compared the statements and definitions with the published paper and did not \
    build the code."
  scope := "Networks with finitely many time-points, propositions and contingent links, labels \
    on constraints only (streamlined, Definition 4 of the source), and positive least durations. \
    Strategies have to order the observations in agreement with their times, which the source \
    defines (Definition 10) but does not ask for in Definition 13. \
    The rules are those of Table 3, for lower bounds of times, but three of them are also used \
    when the new bound is not positive. The proof is not from the source, which sketches \
    the one of completeness: here both directions go through the network in which \
    observations replace the durations. Times lie in a linearly ordered commutative group, which \
    is Archimedean for completeness, and end within a given horizon. The source uses the horizon \
    M * n for n time-points and the largest absolute value M of a negative edge, which is at \
    least every greatest duration, without a proof that it is enough for uncertain durations; \
    here M * (n - 1) is proved to be enough, and the program uses it. The program takes integers \
    as bounds, and its answer also holds for integer multiples of one positive element. It uses \
    all rules on all bounds in every round. No running-time claim."
