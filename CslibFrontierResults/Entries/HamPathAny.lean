/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints

/-! # NP-completeness of undirected Hamiltonian path without given endpoints -/

register_result "ham-path-any-np-complete" where
  title := "Undirected Hamiltonian path without given endpoints is NP-complete"
  topic := "NP-completeness"
  sources := [
    { paper := AroraBarak07, theorem := "Chapter 2, Exercise 17 (HAMPATH)",
      locator := "Web draft 2007-01-08, printed p. 64; PDF p. 80" }
  ]
  theorems := [Cslib.Complexity.HamPathAny_npComplete]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by reviewer-codex-edemaine against \
    Arora–Barak web draft 2007-01-08, Chapter 2, Exercise 17 (printed p. 64 / PDF p. 80), \
    opening HamPathAny, Graph.induced, encGraph and NPComplete, in \
    https://github.com/cslib-community/cslib-frontier/pull/5410#pullrequestreview-6010315239."
  scope := "Finite listed graphs under encGraph with an undirected Hamiltonian path (Mathlib's \
    SimpleGraph.Walk.IsHamiltonian on Graph.induced) between some declared vertices; listed \
    edges are treated as undirected and self-loops are excluded. Empty-graph convention: a graph \
    without declared vertices is not a member (HamPathAny.notMem_of_vertices_eq_nil), while a \
    single-vertex graph is (HamPathAny.mem_of_vertices_eq_singleton). Covers the HAMPATH part of \
    Exercise 17; TSP and HAMCYCLE are separate endpoints. Hardness reduces designated-endpoint \
    HamPath via DirHamPath.toAny, which attaches pendant vertices 0 and 1 to s + 2 and t + 2."
