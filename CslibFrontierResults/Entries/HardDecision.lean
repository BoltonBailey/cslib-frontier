/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.HardDecision

/-!
# Hard-decision decoding of concatenated codes
-/

register_result "concatenated-hard-decision" where
  title := "Quarter-distance recovery with hard decisions on inner blocks"
  topic := "coding theory"
  sources := [
    { paper := GuruswamiRudraSudan2025,
      theorem := "Proposition 14.1.1",
      locator := "26 August 2025 draft, §14.1, pp. 289–291, Algorithm 14.1.1" }
  ]
  theorems := [Cslib.Code.hardDecision_decode_eq]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-hard-source-1 on 2026-12-20 \
    (0 human reviews), following gmdsrc on 2026-12-18. Nearest decisions follow pp. 13–14. \
    Page 290 defines B by changed blocks, but the containment on p. 291 requires wrong \
    decisions. The proof bounds wrong decisions directly."
  scope := "For inner distance at least d, nearest inner decisions followed by an outer \
    decoder correcting fewer than D/2 errors recover every message with fewer than dD/4 \
    errors. D specifies the supplied correction guarantee. Ties may be resolved arbitrarily. \
    No running time or explicit code construction is claimed."
