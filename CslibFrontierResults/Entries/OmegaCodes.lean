/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.OmegaCodes
import CslibFrontier.Computability.Languages.Code.Synchronization

/-!
# Collected results: ω-codes
-/

register_result "omega-codes-are-codes" where
  title := "Every ω-code is a code, and prefix codes are ω-codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 3.4–3.5, Proposition 3.1 (𝒦_ω ⊊ 𝒦_*, 𝒦_−ω ⊊ 𝒦_*), \
        Example 3.1(2)–(4)",
      locator := "Section 3, pp. 525–527, Section 6, p. 550, and Section 7, p. 559" }
  ]
  theorems := [
    Cslib.Language.IsOmegaCode.isUniquelyDecodable,
    Cslib.Language.IsPrefixFree.isOmegaCode,
    Cslib.Language.IsNegOmegaCode.isUniquelyDecodable,
    Cslib.Language.isOmegaCode_and_isNegOmegaCode_incomparable
  ]
  corollaries := [
    Cslib.Language.isOmegaCode_of_forall_length_eq,
    Cslib.Language.isUniquelyDecodable_omegaCodeExample,
    Cslib.Language.not_isOmegaCode_omegaCodeExample,
    Cslib.Language.isOmegaCode_oneZeroOne_zeroOne,
    Cslib.Language.isNegOmegaCode_oneZeroOne_zeroOne,
    Cslib.Language.IsSuffixFree.isNegOmegaCode,
    Cslib.Language.isNegOmegaCode_omegaCodeExample
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Remark 2.1 (p. 519), Definitions 3.4-3.5, Example 3.1(2)-(4) and Proposition 3.1 (pp. 525-527, \
    550, 559), with plain equality of one-sided factorizations and reversal for (-omega)-codes, \
    {101, 01} in both classes and {0, 01, 11} and its reversal separating them: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "Defines ω-codes (`IsOmegaCode K`: `[] ∉ K` and `ωSequence.flatten` is injective on \
    ω-sequences of codewords) over an inhabited alphabet, using Cslib's ω-sequences. Proves the \
    inclusion 𝒦_ω ⊆ 𝒦_* of Proposition 3.1, that prefix codes of nonempty words and block \
    codes of positive length are ω-codes, and Example 3.1(4): `{0, 01, 11}` over `Bool` is a \
    code but not an ω-code, so the inclusion is proper; Example 3.1(3) that `{101, 01}` is an \
    ω-code and a (−ω)-code. (−ω)-codes are defined by reversal (`IsNegOmegaCode K` iff the \
    reversals of the words of `K` form an ω-code, i.e. left-infinite words are read from the \
    right); every \
    (−ω)-code is a code, suffix codes are (−ω)-codes, and `{0, 01, 11}` and its reversal show \
    that ω-codes and (−ω)-codes are incomparable (§7, p. 559). Equivalence of factorizations is \
    plain equality of ω-sequences here, which agrees with the source's notion for right-infinite \
    words. The ζ-codes, the inclusions 𝒦_ζ ⊆ 𝒦_ω, 𝒦_−ω of Proposition 3.1, and the claim \
    of Example 3.1(3) that `{101, 01}` is also a ζ-code are not formalized."

register_result "codes-via-periodic-infinite-words" where
  title := "A language is a code iff periodic infinite words have few factorizations"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 3.1",
      locator := "Section 3, p. 527" }
  ]
  theorems := [
    Cslib.Language.isUniquelyDecodable_iff_forall_subsingleton_factorizations,
    Cslib.Language.isUniquelyDecodable_iff_forall_finite_factorizations,
    Cslib.Language.isUniquelyDecodable_iff_forall_finite_factorizations_append
  ]
  corollaries := [
    Cslib.Language.finite_factorizations_of_isUniquelyDecodable
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Theorem 3.1 (p. 527): (b) as subsingleton since repeating the given nonempty list supplies \
    existence, and (c)-(d) with nonmessages having no factorizations, nonempty period and \
    arbitrary finite preperiod: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "For a language `K` of nonempty words over an inhabited alphabet, with \
    `factorizations K s` the set of ω-sequences of words of `K` concatenating to `s`, proves \
    that `K` is uniquely decodable iff (b) `u^ω` has at most one factorization for every \
    `u = U.flatten` with `U` a nonempty list of codewords, iff (c) `u^ω` has finitely many \
    factorizations for every nonempty `u`, iff (d) `x v^ω` has finitely many factorizations for \
    all `x` and nonempty `v`. The source's side conditions `u^ω ∈ K^ω` and `u v^ω ∈ K^ω` in \
    (c), (d) are dropped, since otherwise the set of factorizations is empty."

register_result "unique-omega-decodability-of-encodings" where
  title := "An encoding is uniquely ω-decodable iff it is injective with an ω-code as image"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 5.1, η = ω",
      locator := "Section 5, p. 544" }
  ]
  theorems := [
    Cslib.Language.injective_flatten_map_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Definitions 5.1, 5.3 and Theorem 5.1 (pp. 541-544) for eta = omega, injectivity of stream \
    map/flatten iff the letter map is injective with an omega-code as range, with non-erasure \
    required: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "For a map `f : β → List α` with nonempty values, proves that encoding ω-sequences \
    over `β` letter by letter (`s ↦ (s.map f).flatten`) is injective if and only if `f` is \
    injective and `Set.range f` is an ω-code. The case η = * is \
    `Cslib.Language.injective_languageHom_lift_iff`; the cases η = −ω, ζ are entry \
    `unique-neg-omega-and-zeta-decodability-of-encodings`; the bounded variants are not \
    formalized."

register_result "finite-deciphering-delay-omega-codes" where
  title := "A finite language has finite deciphering delay iff it is an ω-code"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 4.4 (noiseless channel, η = *), Theorem 4.5",
      locator := "Section 4, pp. 538–539" }
  ]
  theorems := [
    Cslib.Language.exists_hasDecipheringDelay_iff_isOmegaCode
  ]
  corollaries := [
    Cslib.Language.HasDecipheringDelay.isOmegaCode,
    Cslib.Language.IsOmegaCode.exists_hasDecipheringDelay,
    Cslib.Language.hasDecipheringDelay_zero_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Definitions 4.1-4.4 and Theorem 4.5 (pp. 531, 538-539) for the identity channel and finite \
    messages, zero delay with pp. 531, 550, finiteness used only from omega-code to finite delay, \
    and asked to describe the delay as a bound: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. A second \
    check, jesse-rev-17440-a1 at the same commit, matched Theorem 4.5 (p. 539) with K.Finite and \
    [] not in K and HasDecipheringDelay with Definition 4.4 (p. 538): \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7869375705. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "Defines decodability with delay (at most) `d` for the noiseless channel \
    (`HasDecipheringDelay K d`: if a codeword followed by `d` codewords is a prefix of a \
    codeword followed by codewords, the two first codewords agree; `d` is a bound, and the \
    source's decoding delay is the least such `d`, p. 538) and proves that a finite language \
    of nonempty words has finite deciphering delay iff it is an ω-code. The direction from \
    finite delay to ω-code is proved for arbitrary languages; the converse uses Kőnig's lemma \
    (`exists_seq_forall_proj_of_forall_finite`). Also proves that delay `0` characterizes \
    prefix codes. The source's class `𝓛_rdecodable` is the class of codes with some finite \
    delay, i.e. `∃ d, HasDecipheringDelay K d`."

register_result "uniformly-synchronous-codes" where
  title := "Uniformly synchronous codes: synchronizing pairs and deciphering delay"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 4.2–4.3, Theorems 4.3–4.4, and Example 4.2 (noiseless channel, \
        η = *)",
      locator := "Section 4, pp. 535–539" }
  ]
  theorems := [
    Cslib.Language.exists_isUniformlySynchronous_iff,
    Cslib.Language.IsUniformlySynchronous.hasDecipheringDelay
  ]
  corollaries := [
    Cslib.Language.IsUniformlySynchronous.isOmegaCode,
    Cslib.Language.IsUniformlySynchronous.reverse,
    Cslib.Language.IsUniformlySynchronous.isNegOmegaCode,
    Cslib.Language.isUniformlySynchronous_example42
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    Definitions 4.2-4.3, Theorems 4.3-4.4 and Example 4.2 (pp. 535-539) for the identity channel \
    and finite messages, with delay n+n in the converse of Theorem 4.3 and delay 1 for {0001, \
    01011}, and asked to describe the delay as a bound: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "For the noiseless channel and finite messages, defines uniform synchronization with \
    delay (at most) `n` (`IsUniformlySynchronous K n`; `n` is a bound, monotone by \
    `IsUniformlySynchronous.mono`, and the source distinguishes the least such `n`, p. 535) \
    and synchronizing pairs (`IsSynchronizingPair`), \
    proves that `K` is uniformly synchronous for some delay iff for some `n` every pair of \
    products of `n` codewords is synchronizing (Theorem 4.3; the converse direction uses delay \
    `2n`, as in the source's proof), and that a uniformly \
    synchronous uniquely decodable `K` with delay `n` is decodable with delay `n` \
    (Theorem 4.4). \
    Consequently such codes of nonempty words are ω-codes and, by reversal symmetry, \
    (−ω)-codes. For Example 4.2, proves that `{0001, 01011}` is uniformly synchronous with \
    delay `1` for the noiseless channel; its noisy-channel part, P-channels with noise in \
    general, and the cases η ≠ * are not formalized."

register_result "circular-codes-uniformly-synchronous" where
  title := "A finite code is circular iff it is uniformly synchronous"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Condition (C_circular) and Corollary 6.1",
      locator := "Section 6, pp. 556–557" }
  ]
  theorems := [
    Cslib.Language.isCircularCode_iff_exists_isUniformlySynchronous
  ]
  corollaries := [
    Cslib.Language.IsCircularCode.exists_isUniformlySynchronous,
    Cslib.Language.IsUniformlySynchronous.isCircularCode,
    Cslib.Language.IsCircularCode.isUniquelyDecodable,
    Cslib.Language.IsUniformlySynchronous.mono
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by jk17440-source at commit \
    7856b15d1d, which read the page images of JurgensenKonstantinidis1997 Ch. 8 and the Lean \
    statements and definitions, accepted the alphabet generalized beyond p. 522, and matched \
    (C_circular) and Corollary 6.1 (pp. 556-557), the forbidden shift and the finite-code \
    equivalence, with circularity supplying unique decodability on epsilon-free sets: \
    https://github.com/cslib-community/cslib-frontier/pull/17440#issuecomment-7861113333. The \
    later revision only rewords docstrings and scope text as that check asked and leaves the \
    registered statements unchanged."
  scope := "Defines circular codes by the source's condition (C_circular) (`IsCircularCode`: no \
    nonempty word `w` shorter than a codeword `v₀` with `w u₀ ⋯ u_{n-1} = v₀ ⋯ v_{m-1} w`) and \
    proves, for the noiseless channel and finite messages, that a finite code of nonempty \
    words is circular iff it is uniformly synchronous for some delay. The direction from \
    uniform synchronization to circularity is proved for arbitrary codes; the converse uses \
    finiteness through a pigeonhole argument on (codeword, offset) pairs. Also proves that \
    circular languages of nonempty words are codes. `IsCircularCode` constrains only nonempty \
    codewords, so it is invariant under adding `[]` (`IsCircularCode (insert [] K) ↔ \
    IsCircularCode K`); the results that need a code assume `[] ∉ K` or unique decodability \
    separately. The source cites [107] for the corollary and [4] for a proof; Theorem 6.3 \
    (self-correcting decoding automata) is not formalized."

register_result "zeta-codes" where
  title := "ζ-codes of bi-infinite words: every ζ-code is an ω-code and a (−ω)-code, properly"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition 2.1 (bi-infinite case), Definitions 3.4–3.5 (η = ζ), Proposition 3.1 \
        (𝒦_ζ ⊊ 𝒦_ω, 𝒦_ζ ⊊ 𝒦_−ω), Example 3.1(2) ({01, 10} is not a ζ-code) and (3) \
        ({101, 01} is a ζ-code), and the remarks that prefix, suffix and bifix codes need not \
        be ζ-codes",
      locator := "Section 2, pp. 517–519, Section 3, pp. 525–527, and Section 6, pp. 550–551" }
  ]
  theorems := [
    Cslib.Language.IsZetaCode.isOmegaCode,
    Cslib.Language.IsZetaCode.isNegOmegaCode,
    Cslib.Language.exists_isBiprefix_not_isZetaCode,
    Cslib.Language.isZetaCode_oneZeroOne_zeroOne
  ]
  corollaries := [
    Cslib.Language.not_isZetaCode_zeroOne_oneZero
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-21042 at commit \
    22167599ec against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516–522, 525–527 and 550–551 from rendered page images; scan SHA-256 \
    10c9ada5…a83bab); it matched `zetaFlatten`, `zetaFactorizations` and `IsZetaCode` to \
    p. 519, Definition 2.1 with the p. 517 shift equivalence and Definitions 3.4–3.5, and \
    accepted the inhabited alphabet and the unreachable junk values of `zetaFlatten`: \
    https://github.com/cslib-community/cslib-frontier/pull/21042#issuecomment-7972491928; \
    agent review, not human review."
  scope := "Bi-infinite word schemata over an inhabited alphabet are maps `ℤ → α`. \
    `zetaFlatten φ` is the source's word schema `[φ]` for a bi-infinite sequence `φ` of words \
    (p. 519), with `φ(0)` starting at position `0`; `zetaFactorizations K y` is the set of \
    factorizations of `y` over `K` (Definition 2.1): sequences of words of `K` whose \
    concatenation equals `y` up to a shift of the positions (the equivalence of word schemata, \
    p. 517). `IsZetaCode K` (Definitions 3.4–3.5) requires `[] ∉ K` and that any two \
    factorizations of the same bi-infinite word over `K` are equivalent, that is, differ by a \
    shift of the indices (Definition 2.1); as in the source, equivalence of factorizations \
    compares the sequences of words, not the positions of the cuts. Proves both inclusions of \
    Proposition 3.1 for ζ (the ω case by the source's padding argument, the (−ω) case by \
    reversal), that `{01, 10}` over `Bool` is a bifix code, an ω-code and a (−ω)-code but not a \
    ζ-code (Example 3.1(2); p. 551; properness of both inclusions; and, since bifix codes are \
    prefix and suffix codes, the p. 550 remark that prefix and suffix codes need not be \
    ζ-codes), and that `{101, 01}` is a ζ-code (Example 3.1(3)). The alphabet is any inhabited \
    type rather than the finite alphabet with at least two letters fixed on p. 522. Not covered: \
    the bounded index sets ≤ζ, noisy channels, Theorem 3.2 for η = ζ, and the other ζ items of \
    the chapter (Corollary 11.1, Theorem 11.2 for η = ζ). Theorem 4.6 and the ζ edges of \
    Theorem 7.1 are formalized in `zeta-codes-hierarchy`."
