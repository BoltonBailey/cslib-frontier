/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Reflective

/-!
# Collected results: reflective codes, and code classes no dependence system defines
-/

register_result "reflective-codes" where
  title := "Reflective codes are properly contained in the infix codes, and no dependence \
    system defines them"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Definition of reflective codes and the claims that L_refl is a proper subset \
        of L_i and cannot be defined by a dependence system",
      locator := "Vol. 1, Ch. 8, §6, p. 558" }
  ]
  theorems := [
    Cslib.Language.IsReflective.isInfixFree,
    Cslib.Language.isInfixFree_not_isReflective,
    Cslib.Language.setOf_notMem_ne_setOf_isReflective_and_isUniquelyDecodable
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19815 at commits \
    696df3b8c6 and d2d8e59063 against JurgensenKonstantinidis1997 (first edition, Vol. 1, \
    Ch. 8, printed pp. 522, 545–546, 550–552 and 556–558; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6432783109, \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6433051010; \
    agent review, not human review."
  scope := "A language K : Set (List α) is reflective (Cslib.Language.IsReflective) if \
    uv ∈ K implies vu ∈ K; a reflective code is a reflective language with \
    IsUniquelyDecodable. Over an arbitrary alphabet, every reflective code is infix-free. For \
    two distinct letters a ≠ b, {ab} is an infix code that is not reflective, and for every \
    dependence system D on List α the D-independent languages are not exactly the reflective \
    codes (the reflective code {ab, ba} has the non-reflective subset {ab}). The chapter gives \
    no witness for properness; {ab} is chosen here. Over a one-letter alphabet every infix \
    code is reflective, so the two separations need a ≠ b, matching the chapter's standing \
    assumption |X| > 1 (p. 522)."

register_result "semaphore-codes-not-dependence-definable" where
  title := "No dependence system defines the right or the left semaphore codes, and they are \
    properly contained in the p-infix and s-infix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Claims that L_rsema and L_lsema cannot be defined using dependence systems, \
        and that L_rsema ⊊ L_pi and L_lsema ⊊ L_si",
      locator := "Vol. 1, Ch. 8, §6, p. 557" }
  ]
  theorems := [
    Cslib.Language.setOf_notMem_ne_setOf_isRightSemaphore,
    Cslib.Language.setOf_notMem_ne_setOf_isLeftSemaphore,
    Cslib.Language.isPInfix_not_isRightSemaphore,
    Cslib.Language.isSInfix_not_isLeftSemaphore
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19815 at commits \
    696df3b8c6 and d2d8e59063 against JurgensenKonstantinidis1997 (first edition, Vol. 1, \
    Ch. 8, printed pp. 522, 545–546, 550–552 and 556–558; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6432783109, \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6433051010; \
    agent review, not human review."
  scope := "Uses Cslib.Language.IsRightSemaphore, IsLeftSemaphore, IsPInfix and IsSInfix from \
    entry semaphore-codes-infix-characterization (the inclusions L_rsema ⊆ L_pi and \
    L_lsema ⊆ L_si are IsRightSemaphore.isPInfix and IsLeftSemaphore.isSInfix there). For two \
    distinct letters a ≠ b and every dependence system D on List α, the D-independent \
    languages are not exactly the right semaphore codes, nor exactly the left semaphore codes; \
    and {a} is p-infix but not a right semaphore code, and s-infix but not a left semaphore \
    code. The chapter argues via maximality (a proper subset of a right semaphore code is not a \
    maximal prefix code); the Lean proof uses the concrete pair {a} ⊂ {w | |w| = 1} instead. \
    For languages of nonempty words over a one-letter alphabet both claims fail, matching the \
    chapter's standing assumption |X| > 1 (p. 522); on all of List α the language {[]} is \
    p-infix and s-infix but not a semaphore code, so the strict containments hold there."

register_result "bifix-codes-incomparable-with-p-infix-s-infix" where
  title := "Bifix codes are incomparable with p-infix codes and with s-infix codes"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Claim that L_b is incomparable with L_pi and L_si",
      locator := "Vol. 1, Ch. 8, §6, p. 556" }
  ]
  theorems := [
    Cslib.Language.isBiprefix_not_isPInfix_not_isSInfix,
    Cslib.Language.isPInfix_not_isBiprefix,
    Cslib.Language.isSInfix_not_isBiprefix
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19815 at commits \
    696df3b8c6 and d2d8e59063 against JurgensenKonstantinidis1997 (first edition, Vol. 1, \
    Ch. 8, printed pp. 522, 545–546, 550–552 and 556–558; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6432783109, \
    https://github.com/cslib-community/cslib-frontier/pull/19815#pullrequestreview-6433051010; \
    agent review, not human review."
  scope := "For two distinct letters a ≠ b: {a, bab} is a bifix code (Cslib.Language.IsBiprefix) \
    that is neither p-infix nor s-infix; {a, ba} is p-infix but not bifix; {a, ab} is s-infix \
    but not bifix. The chapter states the incomparability without witnesses, citing its \
    reference [50]; these witnesses are chosen here and [50] was not consulted."
