/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GeneralizedMinimumDistance

/-!
# Generalized minimum distance decoding
-/

register_result "generalized-minimum-distance" where
  title := "Generalized minimum distance decoding of concatenated codes"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Lemmas 12.1–12.2 and Proposition 12.3",
      locator := "Ch. 12, §12.2, pp. 367–371, (12.1)–(12.2) and Figure 12.1" }
  ]
  theorems := [
    Cslib.Code.sum_gmdPenalty_eq,
    Cslib.Code.sum_gmdPenalty_le,
    Cslib.Code.exists_gmd_threshold,
    Cslib.Code.gmdDecode_sound,
    Cslib.Code.gmdDecode_eq
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-gmd-source-1 on 2026-12-20 \
    (0 human reviews), following gmdsrc on 2026-12-18. Checked odd threshold weights, \
    nearest ties and the distance test in Problem 12.6 on p. 386. A total outer decoder \
    may return any candidate beyond its guarantee. No running time claim."
  scope := "For any deterministic nearest inner decoder and any outer decoder correcting \
    twice the retained errors plus erasures strictly below D, some threshold succeeds \
    below half the product distance. The search returns the original outer word there \
    and validates every success even outside the guarantee."
