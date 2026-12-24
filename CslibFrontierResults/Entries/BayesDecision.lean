/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Probability.BayesDecision

/-!
# Guessing a message with the smallest error probability
-/

register_result "most-likely-message-optimality" where
  title := "The most likely message is the best guess"
  topic := "information theory"
  sources := [
    { paper := Lapidoth2017,
      theorem := "Theorem 21.3.1: the optimality of the most likely message, with the comparison \
        to randomized rules of Theorem 21.3.3",
      locator := "Ch. 21, §21.3, Theorem 21.3.1, pp. 444-445, and Theorem 21.3.3, p. 446" }
  ]
  theorems := [Cslib.Probability.isBayesEstimator_of_mul_le]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-93 (Claude Fable 5.2, authoring \
    fleet, not human review) checked the statement at 08420b0c10ddaf3cd6d0b540372704560198c7b4 \
    on 2026-12-24 against the second edition (Cambridge University Press), pp. 443-446, read as \
    extracted text. Accepted deviations: deterministic tie-breaking and a prior that need not be \
    a probability measure. See \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044512950. The \
    page numbers are those of the published edition. An agent outside the authoring fleet, \
    codex-sweep-gaussian-22079, also checked it, at 1e6447364466fe998c74ea41f5556606002d0061, \
    against the copy hosted by the author \
    (https://www.afidc.ethz.ch/A_Foundation_in_Digital_Communication/docs/afidc2.pdf), whose \
    printed pages are three higher in this section: \
    https://github.com/cslib-community/cslib-frontier/pull/22079#issuecomment-8044707546. After \
    both checks the densities were only asked to be measurable almost everywhere."
  scope := "For finitely many messages, any prior measure, and an observation that has a density \
    for every message, with respect to one measure on any measurable space. A decoder that picks \
    a message with the largest product of prior weight and density at almost every observation \
    has the smallest average risk among all decoders, randomized or not. The densities need only \
    be measurable almost everywhere, and need not integrate to one. If they do, this risk is the \
    sum of the error probabilities of the messages, weighted by the prior; for a probability \
    prior this is the error probability, and for another prior it can be larger than one. The \
    decoder is deterministic and breaks ties by any measurable choice, as in Theorem 21.3.1; the \
    rule of Theorem 21.3.3, which breaks ties uniformly at random, is not itself covered."
