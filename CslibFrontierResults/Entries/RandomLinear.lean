/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.RandomLinear

/-!
# Uniform images and distance of random linear codes
-/

register_result "random-linear-code-uniform-image" where
  title := "Uniform image of a nonzero message under a random generator matrix"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025, theorem := "Lemma 3.1.14",
      locator := "§3.1, printed p. 59, PDF p. 74" }
  ]
  theorems := [Cslib.Code.card_filter_vecMul_eq_mul_card_pow]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-count-source-1 on 2026-12-21 UTC \
    (0 human reviews). Checked the 26 August 2025 draft. \
    https://github.com/brandonweeks/cslib-frontier/commit/02198fa32a27f6d7509b79ddb35def7f86e5ea6c"
  scope := "Over a finite division ring of size q, each target word occurs for exactly a \
    fraction 1/q^n of all k by n matrices for a fixed nonzero input. This includes the \
    finite fields of the source."

register_result "random-linear-code-distance" where
  title := "Distance of a random binary linear code"
  topic := "coding theory"
  sources := [
    { paper := Goldreich2008, theorem := "Proposition E.1",
      locator := "Appendix E, printed p. 548, equation (E.1)" }
  ]
  theorems := [Cslib.Code.one_sub_inv_two_pow_lt_card_filter_le_hammingDist]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-count-source-1 on 2026-12-21 UTC \
    (0 human reviews). Checked the published 2008 edition. \
    https://github.com/brandonweeks/cslib-frontier/commit/02198fa32a27f6d7509b79ddb35def7f86e5ea6c"
  scope := "For every admissible choice of k, n, d and t, the fraction of binary generator \
    matrices separating every two distinct messages by at least d exceeds 1 − 2⁻ᵗ. This \
    pointwise bound implies the eventual statement. The entropy condition is multiplied \
    through to avoid division by zero at relative distance one half."
