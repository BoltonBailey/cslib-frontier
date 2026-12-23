/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Dependence

/-!
# Collected results: dependence systems and maximal codes
-/

register_result "code-dependence-systems-maximal-extension" where
  title := "Dependence systems for codes and extension to maximal independent sets"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definitions 6.1–6.3, Example 6.1, Remark 6.1, Lemma 6.1, the arity of the \
        n-code dependence systems (§6, p. 549), the claim of p. 546 that no n-dependence \
        system with finite n defines the codes (the case m = ℵ₀ of Theorem 7.4, p. 563), and \
        Theorem 10.4",
      locator := "Vol. 1, Ch. 8, §6, pp. 546–549, §7, p. 563, and §10, pp. 584–585" }
  ]
  theorems := [
    Cslib.Language.exists_maximal_independent,
    Cslib.Language.exists_isMaximalCode_superset,
    Cslib.Language.exists_isMaximalPrefixCode_superset,
    Cslib.Language.isDependenceSystem_notCode,
    Cslib.Language.IsNDependenceSystem.union,
    Cslib.Language.DependsOn.exists_finite,
    Cslib.Language.isNDependenceSystem_nCodeDependent,
    Cslib.Language.setOf_notMem_ne_setOf_isNCode,
    Cslib.Language.setOf_notMem_ne_setOf_isUniquelyDecodable
  ]
  corollaries := [
    Cslib.Language.IsDependenceSystem.isOfFiniteCharacter_compl,
    Cslib.Language.IsNDependenceSystem.isDependenceSystem,
    Cslib.Language.IsDependenceSystem.mem_of_subset,
    Cslib.Language.IsDependenceSystem.empty_notMem,
    Cslib.Language.subset_depSpan,
    Cslib.Language.depSpan_mono,
    Cslib.Language.isSpanClosed_sInter,
    Cslib.Language.depSpan_not_idempotent_example,
    Cslib.Language.isNDependenceSystem_prefix,
    Cslib.Language.notMem_prefixDependent_iff,
    Cslib.Language.isNDependenceSystem_zero_nCodeDependent_zero
  ]
  review := .agentReviewed
  reviewNote := "The p. 549 arity result (nCodeDependent, setOf_notMem_ne_setOf_isNCode) was \
    checked against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. \
    516, 522, 525, 546–549 and 555; scan SHA-256 10c9ada5…a83bab) by the independent agent \
    codex-source-19465 at commit ee8ee156ef, \
    https://github.com/cslib-community/cslib-frontier/pull/19465#pullrequestreview-6431101376; \
    agent review, not human review. The p. 546 claim for codes \
    (setOf_notMem_ne_setOf_isUniquelyDecodable, with Theorem 7.4, p. 563) was checked against \
    the same scan (printed pp. 516, 522, 546–549 and 561–567) by the independent agent \
    claude-source-20200 at commit 2f30938b9c, \
    https://github.com/cslib-community/cslib-frontier/pull/20200#issuecomment-7909178545; \
    agent review, not human review. The whole entry, including §10, pp. 584–585, is covered by \
    the following check. Separate-context agent primary-source check by \
    claude-source-code-dependence-systems-maximal-extension at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957781277; \
    agent review, not human review."
  scope := "Dependence systems (Definition 6.1) and n-dependence systems (Definition 6.2, n ∈ ℕ∞ \
    with ℵ₀ read as ⊤) on an arbitrary type, with dependent sets as members of D. Covered: the \
    union of an n- and an n'-dependence system is a max n n'-dependence system (Remark 6.1); the \
    span depSpan of Definition 6.3; Lemma 6.1(a) and (b); the closure-system part of Lemma 6.1(c), \
    i.e. intersections of closed sets are closed (algebraicity is in the entry \
    code-dependence-transitivity); and the example after Lemma 6.1 on {0, 1, 2} whose span is not \
    idempotent. Example 6.1: the non-codes form a dependence system on List α (the empty word is \
    allowed in the ambient set). Theorem 10.4 is proved via Mathlib's Teichmüller–Tukey lemma, \
    with the consequences that every code lies in a maximal code (IsMaximalCode) and every prefix \
    code of nonempty words in a maximal prefix code (IsMaximalPrefixCode), prefix dependence being \
    a 3-dependence system. The n-codes (IsNCode) are the independent sets of the (n + \
    1)-dependence system nCodeDependent n, and for n ≠ 0 over two distinct letters no \
    n'-dependence system with n' < n + 1 has the n-codes as its independent sets (p. 549; ℕ is the \
    positive integers in the chapter, and every language is a 0-code). Likewise no n-dependence \
    system with natural n has the codes as its independent sets (p. 546). The two letters match \
    the chapter-wide convention of a finite alphabet with |X| > 1 (p. 522); finiteness is dropped. \
    Over one letter all n-codes with n ≥ 2 are 2-codes. The ambient set is List α rather than X⁺, \
    so the empty word counts; on X⁺ the case n = 1 would fail, since every language there is a \
    1-code. Theorem 6.1 is in the entry code-dependence-transitivity. The bound n of Definition \
    6.2 ranges over ℕ∞; n = ℵ₀ is n = ⊤ (entry dependence-system-lattice-aleph-zero). Dependence \
    systems of further code classes of §6 are in the entry code-class-dependence-systems."
