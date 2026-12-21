/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.LinearConcatenation

/-!
# Dimension of concatenated linear codes
-/

register_result "linear-concatenation-dimension" where
  title := "Dimension of concatenated linear codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Dimension of a concatenated linear code",
      locator := "Ch. 12, §12.1, pp. 366–367 and §12.4, p. 376 after Proposition 12.6" }
  ]
  theorems := [Cslib.Code.finrank_linearConcatCode]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-linear-source-1 on 2026-12-20 \
    (0 human reviews). Checked the common encoder and the varying encoders in §12.4."
  scope := "For injective base-linear encoders at each coordinate, the base-field finrank \
    is the extension degree times the outer finrank. This generalizes the finite-field \
    dimension statement, with finrank zero in infinite dimension. No distance bound."
