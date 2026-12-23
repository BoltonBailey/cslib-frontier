/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Redundancy

/-!
# Collected results: redundancy of codes for the natural numbers and Markov's prefix codes
-/

register_result "code-redundancy-and-markov-prefix-codes" where
  title := "Redundancy of prefix codes for ℕ is nonnegative; Markov's K(n) is an overlap-free \
    prefix code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition of the redundancy ϱ_κ (p. 590) and the properties of the \
        languages K(i, n), K(n) stated after Theorem 11.5 (p. 591); overlap-freeness for every n \
        (the source uses it for n = 2 only)",
      locator := "Section 11, pp. 590–591" }
  ]
  theorems := [
    Cslib.Language.redundancy_nonneg,
    Cslib.Language.isPrefixFree_markovCode,
    Cslib.Language.isOverlapFree_markovCode,
    Cslib.Language.MarkovLayer.length_eq,
    Cslib.Language.MarkovLayer.count_true
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21298 at commit \
    a06c498264 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    519 and 588–592 from rendered page images; scan SHA-256 10c9ada5…a83bab); it confirmed that \
    the printed ℕ-valued redundancy can be negative and that the literal prefix claim for K(n) is \
    false, and matched the K(i, n) recursion: \
    https://github.com/cslib-community/cslib-frontier/pull/21298#issuecomment-7989331458; agent \
    review, not human review."
  scope := "The chapter proves none of these facts; all proofs are our own. Defines the \
    redundancy ϱ_κ(i) = |κ(i)| - ⌊log_r i⌋ - 1 of a mapping κ : ℕ → X* \
    (r = |X|, integer-valued; the source says ℕ-valued and leaves i = 0 undefined) and proves \
    that it is nonnegative when κ is injective and length-monotonic and κ(ℕ) is a prefix code \
    (via Kraft's inequality; without the prefix condition it can be -1). Defines Markov's \
    languages K(i, n) over {0, 1} (Bool) by the recursion of p. 591 and proves the stated \
    word length n i + 1, the count of i letters 1, that K(n) is a prefix code, and that K(n) \
    is overlap-free, as Theorem 11.5(2) needs for K(2). Theorem 11.5 itself (the asymptotic \
    bounds (1)–(3), cited to Levenshtein and Markov) is not formalized, nor are the count \
    |K(i, n)| = binom(n i + 1, i) / (n i + 1), the completeness claim, or the limit computation \
    for K(2)."
