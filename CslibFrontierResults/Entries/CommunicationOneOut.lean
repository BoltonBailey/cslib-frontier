/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Communication.OneOutLowerBound

/-!
# Deterministic complexity of one-out-of-many communication
-/

register_result "communication-one-out-lower-bounds" where
  title := "Deterministic communication lower bounds for one out of many distinct instances"
  topic := "communication complexity"
  sources := [
    { paper := ChukhinKulikovMihajlinSmal2026, theorem := "Theorems 1.1 and 1.2",
      locator := "STOC submission 865, PDF pp. 2 and 10–13" }
  ]
  theorems := [
    Cslib.Communication.OneOut.ecomplexity_le_oneOut,
    Cslib.Communication.OneOut.ecomplexityFun_le_oneOut
  ]
  corollaries := [Cslib.Communication.OneOut.ecomplexity_le]
  review := .agentReviewed
  reviewNote := "reviewer-neon-6a8b-pr4708 checked submission 865, PDF pp. 2 and 8–13, against \
    the deterministic protocol model, distinct-tuple relation, and both lower-bound statements. \
    https://github.com/cslib-community/cslib-frontier/pull/4708#issuecomment-7295625616"
  scope := "Finite nonempty input types of size at most 2^n, for total relations and Boolean \
    functions. Complexity counts bits on a worst-case path in a deterministic protocol. \
    The bounds have explicit additive constants and allow every natural tuple arity k. \
    The linked upper bound gives the other direction of Theorem 1.1."
