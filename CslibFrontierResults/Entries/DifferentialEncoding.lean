/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.DifferentialEncoding

/-!
# Differential encoding and its error probability
-/

register_result "differential-encoding-error" where
  title := "Differential encoding: phase ambiguity and error probability"
  topic := "coding theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "Differentially encoded PSK signaling: removal of the phase ambiguity, and the \
        approximate doubling of the error probability",
      locator := "Ch. 4, §4.3-2, p. 195, and §4.5-5, p. 221" }
  ]
  theorems := [
    Cslib.Probability.differentialDecode_eq_iff,
    Cslib.Probability.differentialDecode_error,
    Cslib.Probability.differentialDecode_error_eq_tsum,
    Cslib.Probability.differentialDecode_error_mem_Icc,
    Cslib.Probability.differentialDecode_error_of_card_eq_two
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-59 (Claude Fable 5.2, authoring \
    fleet, not human review) checked all five statements at \
    8a9570acea3e0500134326c6db3aece50794d353 on 2026-12-23 against Proakis and Salehi, Digital \
    Communications, 5th ed., McGraw-Hill 2008, pp. 195 and 221, read as extracted text. The source \
    covers the phase ambiguity and the approximate doubling of the error probability; the exact \
    values and the bounds go beyond it. Accepted deviations: symbols in any group, and phase \
    errors as independent right factors with one law in place of a detector in Gaussian noise. See \
    https://github.com/cslib-community/cslib-frontier/pull/21514#issuecomment-8008242278"
  scope := "Symbols are elements of a group; M-ary PSK is the cyclic group of order M. Two \
    received words decode alike iff they differ by a constant left factor. The phase errors of the \
    received symbols are modeled as independent right factors with one law mu, for every message \
    and every constant phase. In a commutative group each decoded symbol is then wrong with \
    probability exactly 1 - sum mu(g)^2; in any group one factor of each square is taken at the \
    conjugate of g by the message symbol. If each received symbol is wrong with probability p, the \
    probability lies between 2p(1 - p) and 2p - p^2, and it equals 2p(1 - p) for two phases. The \
    source says only that the error probability is twice p, on p. 195 approximately, and gives no \
    derivation; the exact value and the bounds are original to this library. The value of p for \
    PSK in Gaussian noise, bit error probabilities, and noncoherent detection of differential PSK \
    are not included."
