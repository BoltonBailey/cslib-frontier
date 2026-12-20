/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.ErasureDistance

/-!
# Correction and detection with erasures
-/

register_result "distance-decoding-with-erasures" where
  title := "Error correction and detection with erasures from minimum distance"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Theorem 1.7",
      locator := "Ch. 1, pp. 16–17" }
  ]
  theorems := [Cslib.Code.exists_errorsAndErasuresDecoder]
  review := .agentReviewed
  reviewNote := "Independent agent codex-erasure-source-1 (Codex GPT-6, authoring \
    fleet) checked Roth, Introduction to Coding Theory, Cambridge 2006, corrected reprint \
    2007, §1.5.3, Theorem 1.7, pp. 16–17. See \
    https://github.com/brandonweeks/cslib-frontier/commit/65a72ebf24fb6ede2d4f552fd6b3f8e2ed4f7e9a"
  scope := "One decoder works for every number ρ of erasures with 2τ(ρ) + σ(ρ) + ρ below \
    the minimum distance. It returns the transmitted codeword for at most τ(ρ) errors \
    outside the erasures and signals failure for the next σ(ρ) errors. Erased input \
    symbols and output failure are represented by none in separate option types. \
    The guarantee is pointwise for all patterns, independent of channel probabilities. \
    Lean allows any finite coordinate type and alphabets varying by position. For codes \
    with fewer than two words the library uses infinite distance. No time bound."
