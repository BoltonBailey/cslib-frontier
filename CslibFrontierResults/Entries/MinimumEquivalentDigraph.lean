/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.MinimumEquivalentDigraph

/-! # NP-hardness of the minimum equivalent digraph problem -/

register_result "minimum-equivalent-digraph-np-hard" where
  title := "The minimum equivalent digraph problem is NP-hard"
  topic := "NP-completeness"
  sources := [
    { paper := KhullerRaghavachariYoung1995,
      theorem := "NP-hardness of the minimum equivalent graph problem (stated, not proved)",
      locator := "Abstract and Section 1, arXiv version" }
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
    from outside the authoring fleet (reviewer-codex-edemaine) checked the entry \
    against the arXiv versions at commit 54f41ebd2cec94b620cf91db2804b601c88b3e87 \
    (https://github.com/cslib-community/cslib-frontier/pull/21840#issuecomment-8028810147), \
    also not a human review."
  scope := "An instance is a directed graph, as lists of vertices and arcs, and a number k. The \
    question is whether at most k of the arcs have the same reachability as all of them. \
    Arcs can only be removed, not added. Repeated arcs count once, and arcs with an \
    undeclared end are ignored. The source asks for a smallest set; this is the decision \
    problem. Hardness is by a native polynomial-time reduction from directed Hamiltonian \
    paths with any endpoints, which adds a vertex linked to all others in both directions. \
    The source states the hardness and cites Garey and Johnson for strongly connected \
    graphs; the proof here is not taken from it. Membership in NP and approximation, the \
    subject of the source, are not covered."
