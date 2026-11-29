/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.UHF.CBCMAC
import CslibFrontier.Crypto.Primitives.UHF.Cascade

/-!
# Collected results: prefix-free PRFs and universal hashing
-/

register_result "cascade-prefix-free-prf" where
  title := "The cascade of a secure PRF is prefix-free secure"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 6.4",
      locator := "v0.6, Section 6.4.2, printed p. 229, equation (6.15)" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunctionOver.prefixFree_cascade,
    Cslib.Crypto.advantage_cascade_le_pointwise,
    Cslib.Crypto.isOraclePPT_cascadeDistinguisher,
    Cslib.Crypto.advantage_cascade_eq_dyadic
  ]
  scope := "The base PRF maps whole blocks to n-bit keys under a uniform n-bit key. \
    Admitted queries are aligned bit words in a polynomial-time decidable domain whose block \
    width and cap are polynomial-time computable in unary. The block width is eventually \
    positive, and prefix freedom is checked on supported transcripts of valid queries. \
    A uniform strict oracle-PPT reduction uses fair coins to sample a depth and channel \
    from dyadic ranges, with a polynomial advantage loss. At a fixed security parameter \
    and positive width, (6.15) uses the exact cap times the query budget and a strict \
    oracle-PPT reduction selected at a maximizing depth and channel."

register_result "cascade-single-pair-universality" where
  title := "The cascade of a secure PRF is computationally universal"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Corollary 7.5 (cascade single-pair case)",
      locator := "v0.6, Section 7.2.2, printed p. 260, via Theorem 7.3, printed pp. 258–259" }
  ]
  theorems := [Cslib.Crypto.PseudorandomFunctionOver.isComputationalUHF_cascade]
  scope := "The hash uses a uniform n-bit key and n-bit digests. A uniform strict PPT adversary \
    submits a pair of messages, and success requires distinct valid messages with equal digests. \
    The domain is a polynomial-time recognizable set of aligned bit words within a unary \
    polynomial-time block cap. The block width is polynomial-time computable in unary and \
    eventually positive, corresponding to an alphabet with at least two symbols. This includes \
    a fixed two-symbol alphabet. The reduction uses the extended domain with one extra block. \
    At zero-width parameters the analysis uses a restricted domain, which agrees with the \
    stated hash domain for all sufficiently large parameters."

register_result "cascade-multi-query-universality" where
  title := "The cascade is multi-query universal in the large-alphabet regime"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Corollary 7.5 (cascade multi-query case)",
      locator := "v0.6, Section 7.2.2, printed pp. 259–260, Theorem 7.4 and equation (7.11)" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunctionOver.isMultiQueryUHF_cascade,
    Cslib.Crypto.UHF.succProbability_multiQueryGame_cascade_le_pointwise
  ]
  scope := "A uniform strict PPT adversary submits a batch of aligned bit words before seeing \
    replies. The hash uses a uniform n-bit key and n-bit digests. Width and block cap are \
    polynomial-time computable in unary in the asymptotic theorem. The reduction appends \
    one fresh block and derives the needed prefix-free PRF on the extended domain. This is \
    the direct multi-query route through Theorem 7.4, with negligible reciprocal of the \
    block alphabet size, or room for a fresh block at the specified parameter. The \
    single-pair result also follows in this regime. The single-pair entry covers the route \
    through Theorem 7.3 for small alphabets. The uniform reduction gives asymptotic security. \
    The pointwise witness of (7.11) may vary with the parameter. Its advantage is for the \
    ordinary one-block PRF game, as in (6.15), and the birthday term counts unordered pairs, \
    choose(Q, 2) over 2^n."

register_result "cbc-mac-computational-universality" where
  title := "CBC-MAC from a secure PRF is computationally universal"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Corollary 7.5 (CBC-MAC case)",
      locator := "v0.6, Section 7.2.2, printed p. 260; equation (7.10) and Q = 2 specialization" }
  ]
  theorems := [
    Cslib.Crypto.PseudorandomFunction.isMultiQueryUHF_cbcMac,
    Cslib.Crypto.PseudorandomFunction.isComputationalUHF_cbcMac,
    Cslib.Crypto.UHF.succProbability_multiQueryGame_cbcMac_le,
    Cslib.Crypto.UHF.succProbability_collisionGame_cbcMac_le,
    Cslib.Crypto.UHF.isOraclePPT_cbcMacMultiQueryReduction
  ]
  scope := "The CBC-MAC case of Corollary 7.5 in the word model, with a base PRF on n-bit keys, \
    blocks and replies. The hash domain consists of zero to ℓ(n) whole blocks with a unary \
    polynomial-time cap ℓ. Uniform strict PPT adversaries submit lists of messages or pairs. \
    A collision requires two distinct valid messages. The prefix-free batch wrapper appends a \
    common fresh block to each distinct valid message when the alphabet exceeds the block \
    budget. The base-PRF reduction is certified strict oracle PPT. The concrete \
    bound uses (7.10)'s CBC term Q²(ℓ(n)+1)²/(2 · 2^n) with the sharper Q.choose 2/2^n \
    for reply collisions. The single-pair wrapper uses Q = 2 and preserves success exactly. \
    At width zero only the empty word is valid. At positive widths too small for the block \
    budget, the CBC term already bounds success by one."

register_result "extendable-prefix-free-prf-computational-universality" where
  title := "An extendable prefix-free PRF is computationally universal"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 7.3",
      locator := "v0.6, Section 7.2.2, printed pp. 258–259; equations (7.6)–(7.8)" }
  ]
  theorems := [
    Cslib.Crypto.UHF.isComputationalUHF_of_extendable_prefixFreePRF,
    Cslib.Crypto.UHF.succProbability_collisionGame_le_prefixFreeCollisionReduction,
    Cslib.Crypto.UHF.isQueryBounded_prefixFreeCollisionReduction
  ]
  scope := "Uniform strict PPT collision adversaries and a strict oracle-PPT wrapper with \
    a private uniform n-bit key and public unary security parameter. Messages are raw bit \
    lists of whole positive-width blocks. Width and hash-domain recognition are polynomial-time \
    computable. For hash inputs of one to ℓ blocks, the PRF's length clause on queries of \
    one to ℓ + 1 blocks gives fixed-width digests. The word theorem also admits the \
    zero-block hash input by extending it to one block. If the oracle domain excludes \
    the empty word, the family supplies its digest width separately, as CBC-MAC does. \
    The conclusion compares raw bit lists, which at the declared width represent \
    fixed-width bit strings. Every one-block extension of a valid hash input is PRF-valid, and \
    the reciprocal of the reply-space cardinality is negligible. The wrapper rejects \
    invalid or repeated guesses, always appends a common block to an accepted pair, and \
    caps each of its two replies at the width it computes by public PRF evaluation. \
    The resulting queries are nonempty and in the PRF domain, so the library's \
    domain-relative prefix condition applies to the source game."

register_result "extendable-prefix-free-prf-multi-query-universality" where
  title := "An extendable prefix-free PRF is computationally multi-query universal"
  topic := "cryptography"
  sources := [
    { paper := BonehShoup2023, theorem := "Theorem 7.4",
      locator := "v0.6, Section 7.2.2, printed pp. 259–260; equation (7.9)" }
  ]
  theorems := [
    Cslib.Crypto.UHF.isMultiQueryUHF_of_extendable_prefixFreePRF,
    Cslib.Crypto.UHF.succProbability_multiQueryGame_le_prefixFreeBatchReduction,
    Cslib.Crypto.UHF.isQueryBounded_prefixFreeBatchReduction
  ]
  scope := "Uniform strict PPT adversaries, a uniform n-bit key, and public unary security \
    parameter. Valid hash inputs are aligned raw bit lists within a polynomial block cap. \
    The block width and hash-domain recognition are polynomial-time computable. \
    Each one-block extension is in the PRF domain, which eventually contains the all-zero \
    block used to compute the reply width by public evaluation. Both alphabet reciprocals \
    are negligible. The wrapper filters and deduplicates the batch, appends a fresh block, \
    and tests equality of fixed-width replies. The adversary's strict PPT certificate gives \
    the query cap. Equation (7.9) keeps the sharper birthday term choose(Q, 2) over the \
    size of the reply alphabet."
