/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.ChernoffIdentDistrib

/-!
# The Chernoff bound for i.i.d. sums
-/

register_result "chernoff-iid-sum-lower-tail" where
  title := "Chernoff bound for the lower tail of a sum of i.i.d. random variables"
  topic := "probability"
  sources := [
    { paper := Roth2006, theorem := "Proposition 4.20", locator := "Ch. 4, Notes, pp. 139–140" }
  ]
  theorems := [Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral]
  review := .agentReviewed
  reviewNote := "Independent agent fable-reviewer-119 (Claude Fable 5.2, non-author, separate \
    context; not human review) checked Roth, Introduction to Coding Theory (Cambridge \
    University Press, 2006), Notes to Chapter 4, Proposition 4.20 (statement p. 139, \
    proof p. 140), read as page images and text, against \
    measureReal_sum_le_le_rpow_mul_integral at commit 816f06c40f. Independence, the \
    common law and z ∈ (0, 1] are the source's; accepted deviations are the per-z bound \
    in place of the infimum α_θ, integrability of z^Y (otherwise the source's \
    expectation is +∞), and an arbitrary finite index set with a reference variable Y. \
    Later commits leave the statement unchanged. \
    https://github.com/cslib-community/cslib-frontier/pull/22395#issuecomment-8063867005"
  scope := "For real random variables X_i, i ∈ s (a finite index set), independent (as a family \
    indexed by s) on a probability space with the common law of Y, and z ∈ (0, 1] with \
    z^Y integrable: Prob{∑_{i ∈ s} X_i ≤ θ|s|} ≤ (z^(−θ) E[z^Y])^|s| for every real θ. \
    Roth states the bound for X₁, …, Xₙ with the infimum α_θ over z ∈ (0, 1]; a bound \
    for every z gives the infimum, and a z without integrability contributes ∞ to it."
