/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Pebbling.BlackWhiteSliding
import CslibFrontier.Computability.Pebbling.BlackWhitePyramid

/-!
# Collected results: black-white pebbling sliding compression and Klawe's pyramid bound
-/

register_result "black-white-pebbling-sliding-compression" where
  title := "Non-sliding to sliding black-white pebbling compression"
  topic := "space complexity"
  sources := [
    { paper := Nordstrom2015Survey,
      theorem := "Proposition 2.5",
      locator := "Section 2.2, Definition 2.1 (p. 8), Definition 2.4 & Proposition 2.5 (p. 9; \
        25 March 2015 manuscript, PebblingSurveyTMP.pdf)" }
  ]
  theorems := [
    Cslib.Pebbling.mTr_to_slideReach,
    Cslib.Pebbling.compress_togReach_to_slideReach,
    Cslib.Pebbling.blackWhitePebblable_to_sliding
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    Nordstrom2015Survey PebblingSurveyTMP.pdf (25 March 2015, SHA-256 9fe79725); not human review."
  scope := "Formalizes the space-compression direction of Proposition 2.5 (saving one pebble by \
    introducing black and white sliding moves) without a time bound, in both endpoint-to-endpoint \
    and visiting forms. On any loopless asymmetric digraph G : Digraph V, every non-sliding \
    black-white pebbling run of budget s + 1 between configurations of size at most s compresses \
    to a disjoint sliding run (BWSlideReach G s) of budget s between their deduplicated \
    configurations (mTr_to_slideReach, compress_togReach_to_slideReach), which directly covers \
    persistent pebblings for s ≥ 1 while collapsing instantaneous size-(s + 1) peaks. On any \
    acyclic digraph G (∀ x, ¬ Relation.TransGen G.Adj x x), every non-source vertex v \
    (∃ u, G.Adj u v) with a non-sliding visiting black-white pebbling of budget s + 1 admits a \
    disjoint sliding visiting pebbling of budget s (SlidingBlackWhitePebblable G s v, \
    blackWhitePebblable_to_sliding); the non-source hypothesis is necessary because a source \
    vertex has non-sliding visiting budget 1 (s = 0) but cannot be sliding-visited at budget 0. \
    The converse direction simulating sliding runs by non-sliding runs with +1 space and at most \
    2x time is not formalized here."

register_result "black-white-pebbling-pyramid-klawe" where
  title := "Exact black-white pebbling prices of the pyramid (Klawe's theorem)"
  topic := "space complexity"
  sources := [
    { paper := Klawe1985,
      theorem := unverified,
      locator := unverified },
    { paper := Nordstrom2015Survey,
      theorem := "Theorem 4.2, Theorem 4.8, Theorem 4.20",
      locator := "Section 4 (Theorem 4.2, p. 14; Definition 4.5, p. 15; Theorem 4.8, p. 18; \
        Definitions 4.15–4.16, p. 20; Lemma 4.18, p. 21; Lemma 4.19 & Theorem 4.20, p. 23; \
        25 March 2015 manuscript)" },
    { paper := Cook1974,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Pebbling.blackWhitePebblingPrice_pyramid,
    Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid,
    Cslib.Pebbling.blackWhitePebblingPrice_pyramid_top,
    Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top,
    Cslib.Pebbling.persistentBlackWhitePebblingPrice_pyramid_top_eq_add_one,
    Cslib.Pebbling.two_mul_blackWhitePebblingPrice_pyramid_top_le,
    Cslib.Pebbling.two_mul_persistentBlackWhitePebblingPrice_pyramid_top_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    Nordstrom2015Survey PebblingSurveyTMP.pdf (25 March 2015, SHA-256 9fe79725); Klawe1985 and \
    Cook1974 paywalled/unverified; not human review."
  scope := "In Nordström's non-sliding black-white pebble game on the height-h pyramid Π_h \
    (Cslib.Pebbling.pyramid h), every non-source vertex v (v.level ≠ 0) has exact visiting \
    black-white pebbling price (v.level + 1) / 2 + 2 and persistent black-white pebbling price \
    v.level / 2 + 3 (sources have price 1). For every positive even height 2 * (m + 1), the \
    persistent price of PyramidVertex.top strictly exceeds the visiting price by 1. Together \
    with Cook's black pebbling price h + 2 (blackPebblingPrice_pyramid_top), this yields an \
    unconditional factor-2 separation (2 * visiting ≤ black + 3 and 2 * persistent ≤ black + 4). \
    Compared with Klawe (1985)'s sliding convention (⌈h/2⌉ + 1 visiting, ⌊h/2⌋ + 2 persistent), \
    the non-sliding convention adds +1 to both formulas."
