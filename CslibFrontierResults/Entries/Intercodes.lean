/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Intercode

/-!
# Collected results: intercodes of index `n`
-/

register_result "intercodes-of-index-n" where
  title := "Intercodes of index n: hierarchy, synchronization and the m-intercode collapse"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "(C_inter_n), (C_m-inter_n), (C_m-inter), Fig. 6.2, and Theorem 7.5(b) applied \
        to the m-intercodes of index n",
      locator := "Vol. 1, Ch. 8, §6, pp. 554–556, and §7, pp. 566–567" }
  ]
  theorems := [
    Cslib.Language.isIntercode_one_iff,
    Cslib.Language.IsIntercode.mono,
    Cslib.Language.isNDependenceSystem_intercodeDependent,
    Cslib.Language.IsIntercode.isPrefixFree,
    Cslib.Language.IsIntercode.isSuffixFree,
    Cslib.Language.IsIntercode.isPrimitive,
    Cslib.Language.IsIntercode.isUniformlySynchronous,
    Cslib.Language.isIntercode_two_not_isInfixFree,
    Cslib.Language.isMIntercode_one_iff,
    Cslib.Language.isMIntercodeOfIndex_iff
  ]
  corollaries := [
    Cslib.Language.IsIntercode.succ,
    Cslib.Language.isIntercode_singleton_iff,
    Cslib.Language.isMIntercodeOfIndex_iff_isMIndependent
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19663 at commit \
    2516d8fb04 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, §§6–7, \
    printed pp. 554–556 and 566–567, from the Springer-layout pages and the author-uploaded \
    chapter); \
    https://github.com/cslib-community/cslib-frontier/pull/19663#pullrequestreview-6432188063; \
    agent review, not human review."
  scope := "IsIntercode n K means [] ∉ K and no product u₁⋯uₙ₊₁ of words of K equals \
    w₁ v₁⋯vₙ w₂ with v₁, …, vₙ ∈ K and w₁, w₂ nonempty, which is the chapter's condition \
    C_inter_n (p. 554) on X⁺; n ranges over all naturals (index 0 gives the languages of \
    one-letter words). Proved: index 1 is comma-freeness; 𝓛_inter_n ⊆ 𝓛_inter_{n+1}; D_inter_n \
    is a (2n+2)-dependence system; intercodes are bifix codes of primitive words and an \
    intercode of index n is uniformly synchronous with delay n (noiseless channel, finite \
    messages), i.e. the inclusion 𝓛_inter ⊆ 𝓛_b ∩ 𝓛_unif-synch ∩ Q; {0, 1101011} (for any two \
    distinct letters 0, 1) is an intercode of index 2 that is neither an infix code nor \
    comma-free; 𝓛_1-inter = Q; the m-intercodes of index n are 𝓛_{m+1,{D_inter_n}} and, by \
    Theorem 7.5(b), equal the intercodes of index n for m ≥ 2n + 1 (Fig. 6.2). The separations \
    𝓛_1-inter ⊊ 𝓛_2-code and 𝓛_2-inter ⊊ 𝓛_b ∩ Q and the (m+1)-dependence systems D_m-inter_n, \
    D_m-inter are in intercode-hierarchy-separations. Not formalized: properness of \
    𝓛_inter ⊆ 𝓛_b ∩ 𝓛_unif-synch ∩ Q, of 𝓛_inter_n ⊆ 𝓛_inter_{n+1} for n ≥ 2 and of the other \
    Fig. 6.2 inclusions."
