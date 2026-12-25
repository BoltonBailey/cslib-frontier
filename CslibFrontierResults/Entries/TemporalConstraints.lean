/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.LinearDecoupling
import CslibFrontier.Computability.Complexity.Problems.OptimalDecoupling.Linear
import CslibFrontier.Computability.Complexity.Problems.SmallestTemporalNetwork.NPComplete
import CslibFrontier.Computability.Complexity.Problems.TemporalConstraints

/-! # NP-completeness and NP-hardness of problems on temporal constraints -/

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

register_result "smallest-part-of-temporal-network-np-hard" where
  title := "It is NP-hard to find the fewest constraints of a simple temporal network that have \
    the same schedules (after Sou 2017), also for dispatchable networks"
  topic := "NP-completeness"
  sources := [
    { paper := Sou2017, theorem := "Theorem 2 (equivalentPart_npHard)",
      locator := "Section 3.1, pp. 18-19 of the arXiv version; Definition 1 and Lemma 4" }
  ]
  theorems := [
    Cslib.Complexity.TemporalNetwork.equivalentPart_npHard,
    Cslib.Complexity.TemporalNetwork.dispatchablePart_npHard,
    Cslib.Complexity.TemporalNetwork.smallestPart_npHard
  ]
  review := .externalAgentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 28b3bf86c1a232c57904566fa4f1aeb36115f0b5, \
    recorded on #21840 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8027437915). \
    The later changes to the definitions were checked in the same way at commit \
    c2ebf7db488ee356e14d7fe1d10d7d173ab66509 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8028090056). \
    The arXiv versions of the sources were checked, not the journal versions. An agent \
    from outside the authoring fleet (reviewer-codex-edemaine) checked the entry \
    against the arXiv versions at commit 54f41ebd2cec94b620cf91db2804b601c88b3e87 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8028810147), \
    also not a human review."
  scope := "An instance is a list of numbered time-points, a list of constraints with integers \
    in binary as bounds, and a number k. Times lie in any linearly ordered ring, such \
    as the real numbers. Constraints can only be removed: whether k are enough when \
    new ones may be added is not covered. equivalentPart_npHard is the source's \
    theorem as a decision problem. The source has systems of inequalities with real \
    bounds, asks for an optimum, and assumes that there is a solution, at most one \
    constraint from one time-point to another, and none from a time-point to itself. \
    None of this is assumed here, which does not make the result stronger. The other \
    two theorems are not in the source. dispatchablePart_npHard asks for a \
    dispatchable part. smallestPart_npHard is about a promise problem: the given \
    network is dispatchable, and either at most k entries form a dispatchable network \
    with the same schedules, or every part with the same schedules has more than k. \
    Hardness is by a native polynomial-time reduction from the minimum equivalent \
    digraph problem, with all bounds zero, as in the source. Membership in NP for the \
    first two problems is a separate entry. The number k counts the entries of the matrix \
    of the network, not the listed constraints: several constraints from one time-point to \
    another count as one, with the least bound, and constraints on time-points that are not \
    listed are ignored."

register_result "smallest-part-of-temporal-network-np-complete" where
  title := "It is NP-complete to decide whether at most k constraints of a simple temporal network \
    have the same schedules (hardness after Sou 2017), also for dispatchable parts"
  topic := "NP-completeness"
  sources := [
    { paper := Sou2017,
      theorem := "Theorem 2, for the hardness in equivalentPart_npComplete only",
      locator := "Section 3.1, pp. 18-19 of the arXiv version" }
  ]
  theorems := [
    Cslib.Complexity.TemporalNetwork.equivalentPart_npComplete,
    Cslib.Complexity.TemporalNetwork.dispatchablePart_npComplete
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 521282452aa5b45adb6c4436352b36e1cb233f0a, \
    recorded on #22038 \
    (https://github.com/cslib-community/cslib-frontier/pull/22038#issuecomment-8041545344). \
    The arXiv versions of the sources were checked, not the journal versions."
  scope := "The instances and problems are those of the entry on NP-hardness, which has the \
    hardness parts of both theorems. The source has optimization problems. It discusses \
    neither membership in NP nor dispatchability. A certificate lists the constraints that \
    are kept and walks along them. Every constraint of the network has to have a walk that \
    is no heavier, or there has to be a closed walk of negative weight. For networks with a \
    schedule, the condition on walks is that of Definition 3 and Lemma 4 of the source. For \
    dispatchable parts, all walks have their negative bounds first, and the lightest ones \
    are shortest walks. The promise problem of the other entry is not covered."

register_result "optimal-temporal-decoupling-np-hard" where
  title := "It is NP-hard to decide whether a temporal decoupling with a given score exists (after \
    Planken, de Weerdt and Witteveen 2010), also for quadratic scores without negative coefficients"
  topic := "NP-completeness"
  sources := [
    { paper := PlankenEtAl2010, theorem := "Theorem 2 (hasDecouplingWithScore_npHard)",
      locator := "Section 6, p. 793; the problem is defined on the same page" }
  ]
  theorems := [
    Cslib.Complexity.OptimalDecoupling.hasDecouplingWithScore_npHard,
    Cslib.Complexity.OptimalDecoupling.hasDecouplingWithScore_nonneg_quadratic_npHard
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 78a2ee5e6a3a01a4693a9c46a78fb7bd229091ca, \
    recorded on #22226 \
    (https://github.com/cslib-community/cslib-frontier/pull/22226#issuecomment-8052885106). \
    It compared the statements and definitions with the published paper and followed \
    the proof, but did not build the library."
  scope := "An instance is a simple temporal network with integers in binary as bounds, a \
    reference point, the time-points of the first of two agents, a score and an integer to \
    reach. The bounds of the decoupling lie in any linearly ordered commutative ring, such as \
    the real numbers. The source has real numbers throughout. It allows any metric on a \
    network and its decoupling and does not say how it is given. Here the score is a \
    polynomial with integer coefficients, given by its monomials, in the shortest distances \
    of the decoupling, which have to be finite where the score uses them. The metric in the \
    source's proof is evaluated at the bounds of the decoupling. Hardness is by a native \
    polynomial-time reduction from independent set. The source reduces from vertex cover, \
    with a quadratic metric that has negative coefficients. \
    The second theorem, for degree at most two and no negative coefficients, is not in the \
    source. Membership in NP is not covered. Linear metrics (Theorem 5) have a separate \
    entry."

register_result "optimal-temporal-decoupling-linear-scores" where
  title := "For linear scores, deciding whether a good enough temporal decoupling exists \
    reduces to linear programming in polynomial time (after Planken, de Weerdt and \
    Witteveen 2010)"
  topic := "combinatorial optimization"
  sources := [
    { paper := PlankenEtAl2010,
      theorem := "The linear program of Section 7, and Theorem 5 under the hypothesis that the \
        feasibility of linear programs is in P",
      locator := "Section 7, pp. 793-794" }
  ]
  theorems := [
    Cslib.Complexity.OptimalDecoupling.linearDecoupling_polyTimeReducible_lpFeasibility
  ]
  corollaries := [
    Cslib.Complexity.OptimalDecoupling.linearDecoupling_mem_NP_inter_coNP,
    Cslib.Complexity.OptimalDecoupling.linearDecoupling_mem_P_of_lpFeasibility_mem_P,
    Cslib.Complexity.OptimalDecoupling.linearDecoupling_eq,
    Cslib.Algorithms.TemporalNetworks.IsDecouplingDistance.exists_isDecoupling,
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_isDecouplingDistance
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit e7e23f99d290d1055b761f4e71fa70afbb77af6d, \
    recorded on #22255 \
    (https://github.com/cslib-community/cslib-frontier/pull/22255#issuecomment-8054553586). \
    It compared the statements and definitions with the published paper and followed \
    the proofs in the new modules, but did not run a full build."
  scope := "The instances are those of the entry on NP-hardness, with scores of degree at most \
    one. Theorem 5 of the source says that the problem can be solved in polynomial time. That \
    linear programs can is not proved here, so membership in P has it as a hypothesis. \
    Membership in NP and coNP is unconditional and not discussed in the source. As in \
    Definition 1 of the source, the question is whether a bound can be reached. Its linear \
    program maximizes the score, and how to find the best decoupling is not covered. The \
    reduction is for two agents, as in Definition 1, while Section 7 is for any number. The \
    description by linear inequalities is for any number too. It has one inequality that the \
    source does not have: the distance between time-points of different agents is at least \
    that through the reference point. This makes no difference for scores that only use \
    distances within the parts of the agents. Without it the linear program can exceed the \
    score of every decoupling, if the score has a negative coefficient for a distance \
    between time-points of different agents. Infinite distances are allowed where the score \
    does not use them. Bounds and coefficients are integers, and the bounds of the \
    decoupling lie in any linearly ordered field."
