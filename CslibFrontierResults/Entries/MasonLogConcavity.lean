/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Matroid.MasonLogConcavity

/-!
# Mason's second conjecture and spanning-forest log-concavity
-/

register_result "mason-second-conjecture-matroid-ultra-log-concavity" where
  title := "Mason's second conjecture (ultra-log-concavity of matroid independent-set and \
    spanning-forest counts)"
  topic := "combinatorics"
  sources := [
    { paper := HuhSchroterWang2022,
      theorem := "Corollary 9 (Conjecture 8(2))",
      locator := "arXiv:1806.02675, Section 1" },
    { paper := ChanPak2022,
      theorem := "Theorem 4.1",
      locator := "arXiv:2203.01533, Section 4.1, eq. (4.1)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matroid.mason_ultra_log_concave,
    Cslib.ForMathlib.SimpleGraph.spanningForestCount_ultra_log_concave
  ]
  scope := "For every finite matroid M : Matroid α ([M.Finite]) and every integer k ≥ 1, \
    (k + 1) * indepCount M (k + 1) * indepCount M (k - 1) ≤ k * (indepCount M k) ^ 2, proved \
    via the rational combinatorial contraction atlas over ℚ. Specializing to the cycle matroid \
    Cslib.ForMathlib.SimpleGraph.cycleMatroid G of any finite simple graph G ([Finite V]) yields \
    the same ultra-log-concavity bound for \
    Cslib.ForMathlib.SimpleGraph.spanningForestCount G k (all k-edge acyclic spanning subgraphs \
    H ≤ G). Establishes Mason's second conjecture, not Mason's third conjecture with the \
    additional (n - k + 1) / (n - k) factor."

register_result "matroid-independent-set-log-concavity" where
  title := "Log-concavity of matroid independent-set and spanning-forest counts"
  topic := "combinatorics"
  sources := [
    { paper := AdiprasitoHuhKatz2018,
      theorem := "Theorem 9.9(3)",
      locator := "arXiv:1511.02888, Section 9" }
  ]
  theorems := [
    Cslib.ForMathlib.Matroid.indepCount_log_concave,
    Cslib.ForMathlib.SimpleGraph.spanningForestCount_log_concave
  ]
  scope := "For every finite matroid M : Matroid α ([M.Finite]) and every integer k ≥ 1, \
    indepCount M (k + 1) * indepCount M (k - 1) ≤ (indepCount M k) ^ 2, and for every finite \
    simple graph G ([Finite V]) and k ≥ 1, \
    spanningForestCount G (k + 1) * spanningForestCount G (k - 1) ≤ \
    (spanningForestCount G k) ^ 2, where Cslib.ForMathlib.SimpleGraph.spanningForestCount G k \
    counts all k-edge acyclic spanning subgraphs H ≤ G."
