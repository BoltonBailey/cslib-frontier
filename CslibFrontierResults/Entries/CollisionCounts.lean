/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.IID.CrossCollisionCount

/-!
# Collision counts of fixed samples
-/

register_result "kullback-coincidences-combined" where
  title := "Coincidences of two texts combined: φ = φ₁ + φ₂ + 2χ"
  topic := "probability"
  sources := [
    { paper := Kullback1938, theorem := "Appendix G, equation (9)",
      locator := "revised edition, App. G, p. 157" }
  ]
  theorems := [Cslib.Probability.PMF.collisionCount_append]
  review := .agentReviewed
  reviewNote := "Agent source check (0 human reviews) by a separate-context Claude Opus 5.5 agent \
    started from the author's session, on 2026-12-23 UTC, PASS, against the scanned revised \
    edition (NSA release of 2013), printed pp. 156–157 (App. G) and para. 25 (agent review, not \
    human review). The scope's locator for χ was added at its suggestion. Delta re-check of \
    points 4–6 after removing [Finite α], by a second separate-context agent, 2026-12-23 UTC, \
    PASS with notes (agent review, not human review)."
  scope := "For samples x : Fin k → α and y : Fin l → α of any type with decidable equality, \
    the colliding pairs of the joined sample Fin.append x y are those within x, those within y, \
    and the pairs across them. Kullback's φ = Σ f(f − 1) counts each colliding pair in both \
    orders, so φ = 2 · collisionCount. His χ = Σ f′f″, the cross term of App. G eq. (3) and \
    defined as (25.3) in para. 25c, is crossCollisionCount x y. Kullback states the identity for \
    the letter counts of two texts over a finite alphabet; it holds for every pair of samples, \
    over any alphabet, and does not use his probabilistic setting. No adversary or computational \
    bound."
