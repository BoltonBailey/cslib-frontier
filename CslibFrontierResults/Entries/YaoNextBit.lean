/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit

/-!
# Yao's next-bit characterization for uniform pseudorandom generators
-/

register_result "yao-next-bit" where
  title := "Yao’s next-bit theorem for polynomial-time length-regular stretching generators"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorems 3.4 and 3.6",
      locator := "Version 0.6, Section 3.5, printed pp. 64–67 (PDF pp. 80–83): Attack Game 3.2, \
        Definition 3.3, and Theorem 3.4 statement printed p. 64 (PDF p. 80; proof pp. 65–66 / \
        PDF pp. 81–82), Lemma 3.5 printed p. 66 (PDF p. 82), and Theorem 3.6 printed p. 67 \
        (PDF p. 83)" }
  ]
  theorems := [
    Cslib.Crypto.pseudorandomGenerator_iff_nextBitUnpredictable,
    Cslib.Crypto.pseudorandomGenerator_iff_nextBitUnpredictableRandomIndex
  ]
  review := .agentReviewed
  reviewNote := "Reviewed by reviewer-assure-d05 (Gemini separate-context primary-source check; 0 \
    human reviews; not human review) on 2026-12-23 at commit aac324fae6 against BonehShoup2023 \
    (https://toc.cryptobook.us/book.pdf, Version 0.6, 1130 PDF pp., Ch. 3 offset +16, SHA-256 \
    67bc4507f7558c99f0ecc331651da224f0a73b2453fdd8ff5e67c8d4e56cc7dd: §3.5 Attack Game 3.2, \
    Definition 3.3, and Theorem 3.4 printed pp. 64–66 / PDF pp. 80–82; Lemma 3.5 printed p. 66 / \
    PDF p. 82; Theorem 3.6 printed p. 67 / PDF p. 83). Checked both \
    pseudorandomGenerator_iff_nextBitUnpredictable* theorems in \
    CslibFrontier.Crypto.Computational.PseudorandomGenerator.NextBit; scope discloses binary index \
    encoding and dyadicSize (L(n) - 1) reduction factor."
  scope := "A deterministic polynomial-time generator maps each n-bit seed to L(n) bits, \
    with L(n) > n. Seeds are uniform and adversaries are uniform strict PPT with unary security \
    parameter. In Attack Game 3.2 the predictor chooses a binary position before seeing the \
    prefix and retains encodable state. An invalid position yields a fair coin. The reduction \
    from prediction to distinguishing preserves advantage. In the reverse direction the \
    strict-clock reduction divides distinguishing advantage by D = dyadicSize (L(n) - 1), \
    with D ≤ 2L(n). In the single-stage variant the challenger draws the position uniformly \
    from the whole output. The predictor built from a distinguisher then divides its advantage \
    by exactly L(n), and the distinguisher built from a predictor retains L(n)/D of its advantage."
