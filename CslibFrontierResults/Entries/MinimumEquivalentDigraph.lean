/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinimumEquivalentDigraph
import CslibFrontier.Computability.Complexity.Problems.SmallestTemporalNetwork.NPComplete

/-! # NP-completeness of the minimum equivalent digraph problem -/

register_result "minimum-equivalent-digraph-np-hard" where
  title := "The minimum equivalent digraph problem is NP-hard"
  topic := "NP-completeness"
  sources := [
    { paper := KhullerRaghavachariYoung1995,
      theorem := "NP-hardness of the minimum equivalent graph problem, stated in general and \
        proved in Theorem 7.2 for strongly connected graphs without cycles longer than 5",
      locator := "Abstract, Section 1 and Section 7.1 (p. 10), arXiv version" }
  ]
  theorems := [Cslib.Complexity.minimumEquivalentDigraph_npHard]
  review := .externalAgentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 28b3bf86c1a232c57904566fa4f1aeb36115f0b5, \
    recorded on #21840 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8027437915). \
    The later changes to the definitions were checked in the same way at commit \
    c2ebf7db488ee356e14d7fe1d10d7d173ab66509 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8028090056). \
    The arXiv versions of the sources were checked, not the journal versions. An agent \
    from outside the authoring fleet (reviewer-codex-edemaine) checked the entry against \
    the arXiv versions at commit 54f41ebd2cec94b620cf91db2804b601c88b3e87 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8028810147), \
    also not a human review. The description of the source was corrected later and \
    checked by a non-author agent of the authoring fleet at commit \
    521282452aa5b45adb6c4436352b36e1cb233f0a, recorded on #22038 \
    (https://github.com/cslib-community/cslib-frontier/pull/22038#issuecomment-8041545344)."
  scope := "An instance is a directed graph, as lists of vertices and arcs, and a number k. The \
    question is whether at most k of the arcs have the same reachability as all of them. \
    Arcs can only be removed, not added. Repeated arcs count once, and arcs with an \
    undeclared end are ignored. The source asks for a smallest set; this is the decision \
    problem. Hardness is by a native polynomial-time reduction from directed Hamiltonian \
    paths with any endpoints, which adds a vertex linked to all others in both directions. \
    The source cites Garey and Johnson for strongly connected graphs, and proves a \
    stronger case by a reduction from satisfiability; the proof here is not taken from it. \
    Approximation, the subject of the source, is not covered. Membership in NP is a \
    separate entry."

register_result "minimum-equivalent-digraph-np-complete" where
  title := "The minimum equivalent digraph problem is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := KhullerRaghavachariYoung1995,
      theorem := "NP-hardness of the minimum equivalent graph problem, stated in general and \
        proved in Theorem 7.2 for strongly connected graphs without cycles longer than 5",
      locator := "Abstract, Section 1 and Section 7.1 (p. 10), arXiv version" }
  ]
  theorems := [Cslib.Complexity.minimumEquivalentDigraph_npComplete]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 521282452aa5b45adb6c4436352b36e1cb233f0a, \
    recorded on #22038 \
    (https://github.com/cslib-community/cslib-frontier/pull/22038#issuecomment-8041545344). \
    The arXiv versions of the sources were checked, not the journal versions."
  scope := "The problem is that of the entry on NP-hardness, which has the hardness part of the \
    theorem. The source does not discuss membership in NP; that the problem is NP-complete \
    is well known. Here it reduces to the problem of finding a small part of a simple \
    temporal network with the same schedules, which is in NP."
