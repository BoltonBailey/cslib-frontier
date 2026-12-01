/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.NNF.Negation.Separation

/-!
# Exponential separation for negating deterministic decomposable NNFs
-/

register_result "ddnnf-negation-exponential-separation" where
  title := "Deterministic decomposable NNFs are not polynomially closed under negation"
  topic := "circuit complexity"
  sources := [
    { paper := ArenasBroadrickLiewVanDenBroeck2026, theorem := "Theorem 1.1",
      locator := "STOC submission 1318, §1, PDF p. 3" }
  ]
  theorems := [Cslib.Circuits.NNF.exponential_separation]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr4743 checked submission 1318, Theorem 1.1 (PDF p. 3), \
    the NNF model and both size bounds, and the unbounded expander family. \
    https://github.com/cslib-community/cslib-frontier/pull/4743#issuecomment-7296143103"
  scope := "With literal and constant leaves and size measured in nodes, a d-DNNF with \
    at most 150n + 50 nodes has a negation requiring at least 2^(cn) nodes in any DNNF, \
    for one c > 0 and unbounded n = 8 * 257^12 * m, m ≥ 2. Issue #4668 tracks Proposition \
    5.2’s all-even n ≥ 6 and polynomial-time construction claims."
