/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.Finiteness

/-!
# Collected results: regular outfix codes and hypercodes are finite
-/

register_result "finite-regular-outfix-codes-and-hypercodes" where
  title := "Regular outfix codes and hypercodes are finite"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Theorem 6.2 (a) and (e)",
      locator := "Vol. 1, Ch. 8, §6, pp. 553–554" }
  ]
  theorems := [
    Cslib.Language.IsOutfixFree.finite_of_isRegular,
    Cslib.Language.IsHypercode.finite
  ]
  corollaries := [
    Cslib.Language.IsOutfixFree.length_lt_of_mem_accepts
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-finite-regular-outfix-codes-and-hypercodes at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957783025; \
    agent review, not human review."
  scope := "Over a finite alphabet, every regular language L with IsOutfixFree L is finite \
    (part (a)), proved with Mathlib's DFA.pumping_lemma, which also bounds every word by the \
    number of states of an accepting DFA; and every set with IsHypercode is finite (part (e)), \
    proved from the finite minimal basis theorem Cslib.Language.finite_sublist_minimal \
    (Higman's lemma). The finite alphabet is the chapter's standing assumption. Parts (b)–(d), \
    on shuffle codes of index n and on context-free languages, are formalized in the entry \
    `finite-shuffle-codes-of-index-n`. The language may contain the empty word, which the \
    theorem excludes by assuming K ⊆ X⁺."
