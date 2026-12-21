/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Wozencraft

/-!
# Punctured Wozencraft ensembles
-/

register_result "wozencraft-ensemble" where
  title := "Multiplicity and distance counts in the punctured Wozencraft ensemble"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Lemma 12.5, Proposition 12.6 and Problem 12.9",
      locator := "Ch. 12, §12.4, pp. 375–376, (12.8) and p. 388" }
  ]
  theorems := [
    Cslib.Code.Wozencraft.card_mem_range_le,
    Cslib.Code.Wozencraft.card_minDist_lt,
    Cslib.Code.Wozencraft.range_encode_injective
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by codex-woz-source-1 on 2026-12-21 UTC \
    following gmdsrc on 2026-12-18 (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/ff52c1cab6ffb37ec1805fe5c3e9dcefa634ff22"
  scope := "Count all multipliers, including zero. With l parity symbols retained, at most \
    q^(k−l) indices contain a fixed nonzero word. Multiplying by the number of nonzero \
    words of weight below d bounds the count with distance strictly below d. At d = 0 \
    both counts vanish. Positive l gives distinct codes. At l = 0 we count with multiplicity."
