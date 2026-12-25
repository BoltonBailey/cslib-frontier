/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelDecodingOmega

/-!
# Collected results: right decodability for η = ≤ω and Example 4.3
-/

register_result "channel-decodability-example43" where
  title := "{0011, 1100} is (δ(1, 4), ω)-correcting and its ω-outputs need not factor uniquely"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 4.4 (η = ≤ω) and Example 4.3",
      locator := "Section 2, p. 516 (ℕ); Section 4, pp. 538–539" }
  ]
  theorems := [
    Cslib.Language.Channel.isOmegaCorrecting_deletion_example43,
    Cslib.Language.Channel.isAdmissible_deletion_example43
  ]
  corollaries := [
    Cslib.Language.Channel.not_isRightDecodableLeOmega_deletion_example43,
    Cslib.Language.Channel.not_isRightDecodable_deletion_example43,
    Cslib.Language.Channel.mem_outputs_deletion_example43,
    Cslib.Language.Channel.eq_of_mem_outputs_deletion_example43,
    Cslib.Language.Channel.IsRightDecodableLeOmega.isRightDecodable,
    Cslib.Language.IsDeletion.exists_eraseFrom_take_eq,
    Cslib.Language.exists_eraseFrom_eq_eraseIdxOpt
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21399 at commit \
    d7f23e201d against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    523, 531, 533–534 and 538–539 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/21399#issuecomment-7999509078; agent \
    review, not human review."
  scope := "On the channel model of p-channels-error-correcting-codes with the deletion channel \
    δ(m, l) of deletion-channel-correcting-examples, defines right (γ, ≤ω)-decodability with delay \
    d (Definition 4.4, η = ≤ω) for arbitrary channels, with x and y finite words (outputs on the \
    finite words u and v) and the standing assumptions (P-channel, (γ, ≤ω)-correcting) left out of \
    the definition; it implies the η = * notion of channel-synchronization-decodability. Example \
    4.3 for K = {0011, 1100} and γ = δ(1, 4): K is (γ, ω)-correcting, which the source asserts \
    without proof; the proof is original (reading two factorizations of a common output codeword \
    by codeword, their positions stay equal or one letter apart, and the first output letter of a \
    codeword aa¬a¬a is a). The word w' = 001110001110… is an output on (uv)^ω with u = 0011, v = \
    1100, and has the two different factorizations (001)(110)(001)(110)… and \
    (0011)(100)(011)(100)(011)… over the outputs of codewords, both γ-admissible for \
    (u)(v)(u)(v)…. Original companion results, separate from the example's positive claims: the \
    example also asserts that K is right (γ, ω)-decodable with delay 0, outside the printed \
    Definition 4.4, which covers only η ∈ {*, ≤ω} and positive delays d ∈ ℕ (the positive integers \
    by p. 516). The predicates here extend Definition 4.4 to delay 0: x and y are finite words, \
    admissibility is read with empty factors (v = λ, as in channel-synchronization-decodability), \
    and both conclusions are required. For this zero-delay extension the first conclusion u = u' \
    holds, but the claim fails: for η = ≤ω, even with w restricted to ω-messages, x = 001 is an \
    output on u = 0011 and a prefix of the error-free output 0011(0011)^ω on u(0011)^ω, while the \
    remainder 1(0011)^ω is not an output on (0011)^ω; for η = * the analogous witness uses w = λ. \
    No claim is made for positive delays. Not formalized: whether K is right (γ, ≤ω)-decodable \
    with some delay d > 0 (an exhaustive search over short messages found counterexamples for d = \
    1 and d = 2 as well), Definitions 4.2 and 4.3 for η ≠ *, and left decodability."
