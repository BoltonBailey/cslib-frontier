/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.Bhattacharyya
import CslibFrontier.Probability.Coding.Viterbi

/-!
# Bound pairwise likelihood and verify maximum likelihood Viterbi decoding
-/

register_result "memoryless-pairwise-likelihood" where
  title := "Pairwise likelihood bound for a memoryless channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Lemma 14.4 and symmetric channel specialization",
      locator := "Ch. 14, §14.7.2, pp. 493–494, (14.42)" }
  ]
  theorems := [
    Cslib.Code.memoryless_likelihood_le_bhattacharyya,
    Cslib.Code.bhattacharyya_qarySymmetric,
    Cslib.Code.qarySymmetric_likelihood_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent pair14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/fec9e3b6147b92cc2e475f48166f657db633278d"
  scope := "For finite channel outputs, the probability that a rival word ties or beats \
    the transmitted word is bounded by the product of affinities over \
    disagreements. For a q-ary symmetric channel on a finite nontrivial \
    additive group this is a power of one coefficient. The enumerator bound \
    (14.43) is separate."

register_result "trellis-maximum-likelihood" where
  title := "Maximum-likelihood decoding on a trellis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Maximum-likelihood decoding by the Viterbi algorithm",
      locator := "Ch. 14, §14.3, pp. 466–469, (14.11)–(14.12) and Figure 14.10" }
  ]
  theorems := [
    Cslib.Code.Trellis.Encoder.exists_viterbi_maximum_likelihood
  ]
  review := .agentReviewed
  reviewNote := "Independent agent pair14_source checked Roth (2006) on 2026-12-21 \
    (0 human reviews). \
    https://github.com/brandonweeks/cslib-frontier/commit/fec9e3b6147b92cc2e475f48166f657db633278d"
  scope := "For a memoryless channel with finite output, complete lists of states and tags \
    and a nonempty code, Viterbi maximizes likelihood among paths to accepted states. \
    Reverse order on products covers zeros and ties. No running time claim."
