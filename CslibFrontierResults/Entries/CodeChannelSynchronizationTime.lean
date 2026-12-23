/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.ChannelSynchronizationTime

/-!
# Collected results: Remark 4.1 over channels that depend on time
-/

register_result "channel-remark-4-1-time-limitation" where
  title := "Remark 4.1 needs more than stationarity, P0 and P3"
  topic := "formal languages"
  original := true
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Remark 4.1 (η = *); background, limitation",
      locator := "Section 4, p. 538" }
  ]
  theorems := [
    Cslib.Language.Channel.exists_not_isAdmissibleFor_of_isRightDecodable
  ]
  corollaries := [
    Cslib.Language.Channel.not_hasAdmissibleFactorizations_delayedOn,
    Cslib.Language.Channel.not_isContextIndependent_delayedOn,
    Cslib.Language.Channel.isRightDecodable_delayedOn
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21391-r2 at commit \
    21671a8f74 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    522–524, 531 and 538 from rendered page images; scan SHA-256 10c9ada5…a83bab); earlier check \
    at d43e86ac failed on a delay-0 witness, fixed since: \
    https://github.com/cslib-community/cslib-frontier/pull/21391#issuecomment-7998876762; agent \
    review, not human review."
  scope := "Original counterexample on the channel model of p-channels-error-correcting-codes \
    and the definitions of channel-synchronization-decodability (finite messages, η = *). \
    Remark 4.1 of the source (p. 538, no proof given) says that if K is right \
    (γ, η)-decodable, then under the hypotheses of Definition 4.4 the factorization (x)(w') is \
    γ-admissible for (u)(w); channel-synchronization-decodability proves this for channels \
    whose relation ignores the times of instances. Here the time hypothesis is shown not to be \
    removable without replacement: for every delay d, over Bool, the channel delayedOn 0^{d+2} \
    outputs every input unchanged at its own time and the input 0^{d+2} also one time unit \
    late. It is stationary, accepts every input and satisfies P0 and P3; the code {0} is \
    (γ, *)-correcting and right (γ, *)-decodable with every delay; for v = 0^d (d codewords), \
    u = u' = x = 0, y = 0^d and w = w' = 0^{d+1} all finite-word and admissibility premises of \
    Channel.IsRightDecodable.isAdmissibleFor hold, with IgnoresTime omitted, but \
    (0)(0^{d+1}) is not γ-admissible for (0)(0^{d+1}), because 0^{d+2} is received at times \
    (0, 1) while a single 0 is never delayed. The printed Definition 4.4 takes d ∈ ℕ, the \
    positive integers (p. 516), so d ≥ 1 is the source's case; the library's \
    Channel.IsRightDecodable also admits d = 0, which is covered too. delayedOn z violates \
    P2 for every z and P1 for every z of length at least 2, so it is not a P-channel and the \
    hypotheses of the printed Remark 4.1 (which assumes P-channels throughout §4) are not met: \
    this does not refute Remark 4.1 for P-channels; whether Remark 4.1 \
    holds for every P-channel whose relation depends on time is open here. Not covered: η = ω \
    and η = ≤ω."
