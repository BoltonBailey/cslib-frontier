/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.TemporalConstraints

/-! # NP-completeness of temporal constraint satisfaction -/

register_result "dechter-meiri-pearl-tcsp-np-complete" where
  title := "Consistency of temporal constraint satisfaction problems is NP-complete, also with \
    at most two intervals per edge (after Dechter, Meiri and Pearl 1991)"
  topic := "NP-completeness"
  sources := [
    { paper := DechterMeiriPearl1991, theorem := "Theorem 4.1 (i) and (ii)",
      locator := "Section 4, p. 73; definitions in Section 2, pp. 64-65" }
  ]
  theorems := [
    Cslib.Complexity.TemporalCSP.npComplete,
    Cslib.Complexity.TemporalCSP.twoInterval_npComplete
  ]
  corollaries := [Cslib.Complexity.TemporalCSP.isConsistent_iff_int]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 0a2098f75c368da2fcee9c6cd8faf149cfe40294, \
    recorded on #21668 \
    (https://github.com/cslib-community/cslib-frontier/pull/21668#issuecomment-8017130990). \
    It compared the statements and definitions with the published paper and read the \
    proofs, but did not build the library."
  scope := "An instance is a list of constraints. Each one says that the distance between two \
    numbered variables lies in one of a list of closed intervals, with integers in binary \
    as endpoints, which can be missing. Times lie in any linearly ordered ring, such as \
    the real numbers. In npComplete there can be several constraints for the same two \
    variables, and in both theorems a variable can have a constraint with itself. In \
    twoInterval_npComplete there is at most one constraint for two variables, in either \
    direction, and it has at most two intervals. The source states NP-hardness and \
    attributes it to E. Davis (private communication); membership in NP is added here. As \
    in the source, a constraint on one variable is one on its distance from a variable for \
    the start. The source assumes that the intervals of a constraint are disjoint, which \
    is not required here but holds for the networks that the reduction gives. Hardness is \
    by a reduction from 3-coloring, as in the source, with one variable per vertex and one \
    constraint per edge, where the source has two variables per vertex and three \
    constraints per edge for (ii). Native NP and native polynomial-time reductions."
