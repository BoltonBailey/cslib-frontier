/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.MAC.CarterWegman.RandomNonce

/-! # Collected results for Carter–Wegman authentication -/

register_result "randomized-carter-wegman-computational-duf" where
  title := "Randomized Carter–Wegman authentication is strongly unforgeable"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 7.9",
      locator := "v0.6, Section 7.4, printed p. 270, equation (7.24)" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanRandomMAC_of_computationalDUF,
    Cslib.Crypto.Protocols.CarterWegman.sufCmaGame_carterWegmanRandomMAC_toReal_le_computationalDUF
  ]
  review := .agentReviewed
  reviewNote := "Independent agent reviewer-pro-6a8b-pr9424 checked Boneh–Shoup v0.6, Section 7.4, \
    printed pp. 267–273, including Attack Game 7.3, Theorem 7.9, and equation (7.24), against \
    both theorem statements and their defining games, samplers, and reductions at 2b48120f9c. \
    See https://github.com/cslib-community/cslib-frontier/pull/9424#issuecomment-7298700196."
  scope := "At security parameter n, messages have a fixed polynomial-time computable width, \
    and the nonce and XOR tag are n-bit words. The hash-key sampler is uniform on an encoded \
    finite key space. The PRF and computational XOR-DUF assumptions yield strong unforgeability \
    for uniform strict oracle-PPT adversaries. Malformed signing queries return the empty word \
    and are omitted from the transcript. The explicit strict-PPT DUF reduction guesses a digest \
    difference from the earliest signing response at the candidate nonce. If the nonce is fresh, \
    it submits equal messages, which Attack Game 7.3 rejects. The concrete bound (7.24) includes \
    the nonce birthday term, the fresh-pad guessing term, and the two reduction advantages."
