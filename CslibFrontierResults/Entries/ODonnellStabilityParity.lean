/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.StabilityParity

/-!
# Noise stability at negative correlation for odd and even functions
-/

register_result "odonnell-noise-stability-parity" where
  title := "Stab₋ρ[f] = −Stabρ[f] for odd f and Stab₋ρ[f] = Stabρ[f] for even f"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 2.36",
      locator := "arXiv:2105.10386v1, §2.6, printed p. 64" }
  ]
  theorems := [
    Cslib.BitString.noiseStability_neg_of_odd,
    Cslib.BitString.noiseStability_neg_of_even
  ]
  scope := "For every real function f on a finite cube and every real ρ: if f(−x) = −f(x) for \
    all x then Stab₋ρ[f] = −Stabρ[f], and if f(−x) = f(x) for all x then Stab₋ρ[f] = Stabρ[f]. \
    Here −x complements every bit, and ρ is not restricted to [−1, 1]."
