/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SolidCount

/-!
# Collected results: an upper bound on the size of solid codes of fixed word length
-/

register_result "solid-codes-size-upper-bound" where
  title := "A solid code in Xⁿ has at most (1 - 1/n)^(n-1) rⁿ / n words"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 11.4 (upper bound)",
      locator := "Section 11, p. 590" }
  ]
  theorems := [
    Cslib.Language.IsSolid.ncard_le_of_forall_length_eq
  ]
  corollaries := [
    Cslib.Language.IsOverlapFree.ncard_le_of_forall_length_eq
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by claude-source-20691 at commit \
    2eeed3a387 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 521–522, 528, 552, 555, 586–590 and 604, p. 590 from the rendered page image; \
    scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/20691#issuecomment-7944614106. \
    Independent primary-source check outside the authoring fleet by \
    codex-edemaine-20691-source (Codex, for Erik Demaine) at commit 4a84fd5d65, reading \
    rendered pp. 555 and 590 and pp. 516, 521–522, 528 and 604 of the same scan: \
    https://github.com/cslib-community/cslib-frontier/pull/20691#issuecomment-7945458385. \
    Agent reviews, not human review."
  scope := "Proves the upper bound `μ_solid(n) ≤ (1 - 1/n)^(n-1) rⁿ / n` of Theorem 11.4: every \
    solid code (`IsSolid`) whose words all have length `n`, over a finite alphabet of size \
    `r`, has at most that many words. The source assumes `r > 1`; the Lean statement holds \
    for every finite alphabet and every `n` (for `n = 0` both sides are `0`). The chapter \
    gives no proof and cites Levenshtein ([77], [84]); the counting argument (a recurrence \
    for the number of words avoiding the code, followed by a ratio argument over the \
    reals) was written for this formalization, and neither [77] nor [84] was consulted. \
    The argument uses only overlap-freeness, so the same bound is also proved for \
    overlap-free sets of words of length `n ≥ 1`. The asymptotic lower bound `μ_solid(n) ≳ \
    rⁿ ln r / (n r^(r/(r-1)))` of Theorem 11.4 is not formalized."
