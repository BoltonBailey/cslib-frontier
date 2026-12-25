/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelsDeletionExamples

/-!
# Collected results: the remaining claims of Example 4.1 for δ(1, l)
-/

register_result "deletion-channel-example-4-1-claims" where
  title := "Example 4.1(2)–(4): disjoint output sets for δ(1, 4), {0001, 01011} is \
    (δ(1, 5), ω)-correcting, {0011, 010111} is (δ(1, 6), *)- but not (δ(1, 6), ω)-correcting"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 4.1(2) (disjointness claim), Example 4.1(3) (K is (γ, ω)-correcting), \
        Example 4.1(4)",
      locator := "Section 4, pp. 532–533" }
  ]
  theorems := [
    Cslib.Language.Channel.disjoint_outputs_deletion_example412,
    Cslib.Language.Channel.isOmegaCorrecting_deletion_example413,
    Cslib.Language.Channel.isCorrecting_deletion_example414,
    Cslib.Language.Channel.not_isOmegaCorrecting_deletion_example414
  ]
  corollaries := [
    Cslib.Language.Channel.isOmegaCode_example414
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source checks against JurgensenKonstantinidis1997 \
    (first edition, Vol. 1, Ch. 8; scan SHA-256 10c9ada5…a83bab). (1) Outside-authoring-fleet \
    check by codex-outside-source-22177 at commit 5e3603714a (printed pp. 516, 522–524 and \
    531–534), covering the finite and right-infinite claims: \
    https://github.com/cslib-community/cslib-frontier/pull/22177#issuecomment-8051519868. (2) \
    Separate-context same-fleet check by claude-source-22177 at commit f1be8b53f1 (printed pp. \
    516, 522–524 and 531–534): \
    https://github.com/cslib-community/cslib-frontier/pull/22177#issuecomment-8049983857. Agent \
    review, not human review."
  scope := "On the deletion channel δ(m, l) of deletion-channel-correcting-examples. \
    Example 4.1(2): for γ = δ(1, 4) and K = {0⁵101, 0⁷10011, 0⁸1101, 0¹⁰110011}, \
    ⟨u⟩_γ ∩ ⟨v⟩_γ = ∅ for distinct u, v ∈ K (finite enumeration of the outputs). \
    Example 4.1(3): K = {0001, 01011} is (δ(1, 5), ω)-correcting; the source sketches a greedy \
    left-to-right decoding using that γ is a P-channel, the proof here is original and direct \
    (the output of a codeword and the next output letter determine the codeword and the length \
    of its output, so two factorizations of a common output stay synchronized). Example 4.1(4): \
    K = {0011, 010111} is (δ(1, 6), *)-correcting, asserted without proof in the source; the \
    proof here is original (decoding from the right end, the outputs of the last two codewords \
    determine the last codeword and the length of its output), and K is an ω-code but not \
    (δ(1, 6), ω)-correcting, with the printed witness (0011)(10111)^ω = (00111)(01111)^ω, an \
    output on (0011)(010111)^ω and on (010111)^ω (the witness is correct as printed). Not \
    formalized: the claim of Example 4.1(3) that K is (γ, ζ)-correcting, as the channel model \
    has no bi-infinite messages."
