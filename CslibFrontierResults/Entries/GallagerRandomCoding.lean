/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.RandomCoding

/-!
# Gallager's random coding bound
-/

register_result "gallager-random-coding-bound" where
  title := "Gallager's random coding bound for maximum-likelihood decoding"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.21", locator := "Ch. 4, Notes, pp. 140–142" }
  ]
  theorems := [Cslib.Code.sum_prod_toOuterMeasure_le_gallager]
  corollaries := [Cslib.Code.sum_prod_toOuterMeasure_le_sum_sum_rpow]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-110 (Claude Fable 5.2 agent, separate \
    context) on 2026-12-25 (0 human reviews): Notes to Chapter 4, printed pp. 140–142: \
    the random encoder, its law and the MLD on p. 140, Theorem 4.21 on p. 141, and its \
    proof with (4.26) and (4.27) on pp. 141–142. \
    https://github.com/cslib-community/cslib-frontier/pull/22350#issuecomment-8060741853 \
    Outside source check by codex-roth-source-22350 (Codex agent, not human review) at \
    c5b495d30b: \
    https://github.com/cslib-community/cslib-frontier/pull/22350#issuecomment-8061692715"
  scope := "For a channel W from a finite input set X to a finite output set Y, a distribution P \
    on X and a finite message set U of size M: if each message is encoded independently \
    by a P-distributed input (the encoder law PMF.pi (fun _ => P)) and D ε is a \
    maximum-likelihood decoder for each encoder ε, then for every message u and ρ ∈ [0, \
    1] the error probability of u averaged over the encoder is at most (M − 1)^ρ ∑_y \
    (∑_x P(x) W(y|x)^(1/(1+ρ)))^(1+ρ). Roth takes X = Fⁿ, Y = Φⁿ and a distribution Pₙ \
    on Fⁿ; the bound holds for any finite channel. The accompanying theorem is the \
    ρ-union bound of the proof, before the tilt by W(y|x)^(1/(1+ρ))."
