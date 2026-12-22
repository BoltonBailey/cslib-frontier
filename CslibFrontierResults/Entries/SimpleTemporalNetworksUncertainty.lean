/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Controllability

/-! # Dynamic controllability of simple temporal networks with uncertainty -/

register_result "hunsberger-stnu-fundamental-theorem" where
  title := "A simple temporal network with uncertainty is dynamically controllable iff it has no \
    semi-reducible negative loop (after Hunsberger 2016)"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2016,
      theorem := "Theorem 9, equivalence of (1) and (2)",
      locator := "Section 4, p. 137; Theorem 4, p. 118, and Theorem 8, p. 130; Table 1, p. 105; \
        Definitions 4-12, pp. 95-98, and 24-28, pp. 104-109" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_iff_not_hasSRNLoop
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit a238ee2be2707f14614391eba074add164852449, recorded \
    on #20999 \
    (https://github.com/cslib-community/cslib-frontier/pull/20999#issuecomment-7970700932). It \
    read Hunsberger's Definitions 1, 2, 4-12, 24-28, 34-37 and 41, Table 1 and Theorems 2-4 \
    and 7-9 in the publisher's version, and Sections 2, 4 and 5 of Cairo and Rizzi. It did not \
    build the code or check the Lean proofs."
  scope := "Finitely many time-points, hence finitely many contingent links, with times in any \
    linearly ordered commutative group (the source uses the reals), lower bounds above zero, and \
    lower bounds at most the upper bounds (the source has them strictly below). Activations may \
    be contingent. Requirements are a matrix, with one bound for each ordered pair. \
    There may be no time-points. The rules do not ask that a lower-case edge be its link's own, \
    or that label removal end at the activation; on paths of the network both always hold. \
    The agent reacts strictly after what it observes; instantaneous reaction is not treated. \
    Conditions (3) and (4) of Theorem 9, on shortest semi-reducible paths, are not stated. The \
    direction from loops to uncontrollability follows the source rule by rule, reading an \
    upper-case edge as a bound on the contingent time-point, which implies a wait of \
    the source's form. The converse uses \
    another strategy than Theorem 8: it waits for the earliest deadline instead of halving the \
    time left, so it needs no division, and it reduces paths by an edge at most as long as the \
    one that the proof of Theorem 8 takes from the set of shortest edges. A strategy that acts as \
    late as possible is already in Cairo and Rizzi (2017, Section 5), for networks with a fixed \
    time horizon. No algorithm and no running-time claim."

register_result "stnu-controllability-base-change" where
  title := "Dynamic controllability is the same in an ordered group of times and in any larger one"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := Hunsberger2016,
      theorem := "Theorem 9 (background)",
      locator := "Section 4, p. 137" },
    { paper := CairoRizzi2017,
      theorem := "Corollary 17 (integer case, one direction); Theorem 12 (background)",
      locator := "Section 5, p. 8:13" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_map_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit a238ee2be2707f14614391eba074add164852449, recorded \
    on #20999 \
    (https://github.com/cslib-community/cslib-frontier/pull/20999#issuecomment-7970700932). It \
    read Hunsberger's Definitions 1, 2, 4-12, 24-28, 34-37 and 41, Table 1 and Theorems 2-4 \
    and 7-9 in the publisher's version, and Sections 2, 4 and 5 of Cairo and Rizzi. It did not \
    build the code or check the Lean proofs."
  scope := "A strictly monotone homomorphism of linearly ordered commutative groups, such as the \
    integers into the reals, preserves and reflects dynamic controllability of a well-formed \
    finite network. Schedules and durations are both read in the same group: it does not say \
    that a strategy with integer times can meet real durations. The integer case is largely \
    known: for networks with a fixed time horizon, Cairo and Rizzi's Corollary 17 gives integer \
    strategies for integer bounds and durations, and the converse, which they do not state, can \
    be derived from their Theorem 12. The statement for \
    ordered groups, without a horizon, is an independent formulation. Hunsberger's paper works \
    over the reals only and does not discuss other times."
