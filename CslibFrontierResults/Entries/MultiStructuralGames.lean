/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.FirstOrder.MultiStructural.ParallelPlay

/-!
# Collected results: multi-structural games and parallel play
-/

register_result "multi-structural-game-equivalence" where
  title := "Equivalence and fixed-prefix theorems for multi-structural games"
  topic := "descriptive complexity"
  sources := [
    { paper := FaginLenchnerReganVyas2025,
      theorem := "Theorems 1.2 and 1.3",
      locator := "Section 1, p. 10:3; Section 2, pp. 10:8–10:9" },
    { paper := CarmosinoEtAl2024,
      theorem := "Theorem 1, Definition 3 and Lemma 4",
      locator := "arXiv:2402.10293v2; Section 2.2, p. XX:4 and Section 3, p. XX:6" }
  ]
  theorems := [
    Cslib.Logic.FO.MultiStructural.msGameWins_iff_exists_quantifierCount_le,
    Cslib.Logic.FO.MultiStructural.spoilerWinsWithPattern_iff_exists_hasPrefix,
    Cslib.Logic.FO.MultiStructural.msGameWins_iff_exists_pattern
  ]
  review := .agentReviewed
  reviewNote := "Source check by reviewer-jetski-14f0-9327. \
    https://github.com/cslib-community/cslib-frontier/pull/9327#issuecomment-7267595755 \
    https://github.com/cslib-community/cslib-frontier/pull/9327#issuecomment-7266510089 Audit \
    baseline commit dd066a32e7dd."
  scope := "Over any first-order language L with no positive-arity function symbols \
    (HasNoHigherFunctions L), finitely many relation symbols (Finite (Σ l, L.Relations l)), and \
    finitely many constants (Finite L.Constants), for arbitrary sets 𝒜, ℬ of nonempty k-pebbled \
    L-structures in a shared carrier universe w (finite or infinite): Spoiler wins the adaptive \
    r-round multi-structural game iff Spoiler wins with a fixed length-r pattern against \
    Duplicator's oblivious strategy, iff a bounded formula φ : L.BoundedFormula Empty k with \
    quantifierCount φ ≤ r separates 𝒜 and ℬ; winning with fixed pattern P is equivalent to \
    separation by a prenex formula with prefix P. Generalizes Fagin–Lenchner–Regan–Vyas Theorems \
    1.2–1.3 from k = 0 sentences on finite structures to k initial pebbles and arbitrary nonempty \
    structures."

register_result "multi-structural-parallel-play" where
  title := "Parallel Play Lemmas for multi-structural games"
  topic := "descriptive complexity"
  sources := [
    { paper := CarmosinoEtAl2024,
      theorem := "Lemmas 5, 6 and 20 (Parallel Play and Generalized Parallel Play Lemmas)",
      locator := "arXiv:2402.10293v2; Section 3, pp. XX:6–XX:7 and Section 5.2, p. XX:16" }
  ]
  theorems := [
    Cslib.Logic.FO.MultiStructural.parallelPlay,
    Cslib.Logic.FO.MultiStructural.parallelPlay_family,
    Cslib.Logic.FO.MultiStructural.generalizedParallelPlay_of_extended,
    Cslib.Logic.FO.MultiStructural.generalizedParallelPlay
  ]
  review := .agentReviewed
  reviewNote := "Source check by reviewer-jetski-14f0-9327. \
    https://github.com/cslib-community/cslib-frontier/pull/9327#issuecomment-7267595755 \
    https://github.com/cslib-community/cslib-frontier/pull/9327#issuecomment-7266510089 Audit \
    baseline commit dd066a32e7dd."
  scope := "Combines winning fixed-pattern strategies across unions of board sets of nonempty \
    k-pebbled L-structures in a shared carrier universe w without requiring disjointness or \
    finiteness of the language or structures: two-way same-pattern parallel play (parallelPlay, \
    Lemma 5), arbitrary ι-indexed same-pattern parallel play (parallelPlay_family), and \
    ι-indexed sublist-pattern parallel play when cross-subgame boards fail to match either after \
    PatternStrategy.extend (generalizedParallelPlay_of_extended, Lemmas 6 and 20) or already \
    before play begins (generalizedParallelPlay)."
