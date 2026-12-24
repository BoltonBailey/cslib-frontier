/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Monotone.BipartiteMatching.Exponential
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound

/-! # Collected results: monotone circuits for bipartite perfect matching need size `2 ^ Ω(n)` -/

register_result "monotone-bipartite-perfect-matching-exponential" where
  title := "Monotone circuits that decide whether a subgraph of K_{n,n} has a perfect matching \
    need 2^{Ω(n)} gates"
  topic := "circuit complexity"
  sources := [
    { paper := AnthropicCryptoNotes2026MonotoneMatching,
      theorem := "Theorem 1.1 (first sentence, the host K_{n,n})",
      locator := "note 000153 at crypto-notes commit a9d52cd52, PDF p. 1 (§1, Theorem 1.1); \
        proved as the case Γ = K_{n,n} of Theorem 4.1(b), stated on p. 12 and proved on p. 19" }
  ]
  theorems := [Cslib.CryptoNotes.MonotoneMatching.matching_lower_bound]
  corollaries := [
    Cslib.Circuits.Monotone.two_pow_div_lt_size_of_computes_bipartitePerfectMatching,
    Cslib.Circuits.Monotone.two_pow_div_lt_ecomplexity_bipartitePerfectMatching
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-matching-source-21589. Outside-fleet source check of the PDF and the \
    accompanying Lean of note 000153 at a9d52cd52, at PR head 249470bc56: \
    https://github.com/cslib-community/cslib-frontier/pull/21589#issuecomment-8034536057"
  scope := "SOURCE: every monotone circuit (input gates, AND and OR gates of unbounded fan-in, \
    size = number of gates) that decides whether a spanning subgraph of K_{n,n}, given by one bit \
    per edge, has a perfect matching has size 2^{Ω(n)}. LEAN: matching_lower_bound is this \
    statement for gate graphs (input gates, AND and OR gates of unbounded fan-in, nullary gates \
    as constants) that count their input gates: some c > 0 and n₀ give 2^{c n} ≤ C.size for all \
    n ≥ n₀ and every gate graph that decides the property on every spanning subgraph. \
    COROLLARIES: for some k > 0 and all large n, every circuit of the library over \
    Monotone.signature (fan-in-two AND and OR, constants) with n * n inputs that computes \
    bipartitePerfectMatching n has more than 2^{n / k} gates, and the ecomplexity form. The \
    library circuits do not count their n * n inputs, which are absorbed into k. NOT COVERED: \
    the second sentence of Theorem 1.1 and Theorem 4.1(a) for hosts of degree at most three \
    computable in space O(log n). The port proves only a nonuniform variant \
    (Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph and degreeThree_lower_bound: such hosts \
    exist, and the circuits read all n * n pairs under a promise to be correct on the subgraphs \
    of the host). The log-space computability is not formalized, and neither is the paper's \
    input model with one variable per host edge; the Lean that accompanies the note uses the same \
    all-pairs promise as the port."
