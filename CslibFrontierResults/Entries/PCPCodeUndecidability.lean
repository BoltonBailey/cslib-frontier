/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.PCPCode

/-!
# Collected results: code undecidability for PCP-indexed languages (reduction step)
-/

register_result "pcp-code-undecidability" where
  title := "Code undecidability for PCP-indexed languages (reduction step)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "proof of Theorem 3.3 (PCP reduction step, due to S. Yu)",
      locator := "Section 3, pp. 528–529" }
  ]
  theorems := [
    Cslib.Language.PCPCode.isUniquelyDecodable_pcpCode_iff,
    Cslib.Language.PCPCode.not_computablePred_isUniquelyDecodable_pcpCode
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by \
    claude-source-pcp-code-undecidability at commit 2ce9e36e0a against \
    JurgensenKonstantinidis1997 (Vol. 1, Ch. 8, scan SHA-256 10c9ada5…a83bab, pages relied on \
    read from rendered images): \
    https://github.com/cslib-community/cslib-frontier/pull/20832#issuecomment-7957784418; \
    agent review, not human review."
  scope := "Formalizes only the PCP reduction step in the proof of Theorem 3.3, not the \
    grammar-level theorem: for a PCP instance `P : List (Domino α)` the language \
    `pcpCode P = {#} ∪ K_U ∪ K_V` over `α ⊕ Mark` is uniquely decodable (Mathlib's \
    `InformationTheory.IsUniquelyDecodable`) iff `P` has no solution, so with \
    `not_computablePred_solvable` no computable predicate on instances over an alphabet with two \
    distinct letters decides whether `pcpCode P` is a code. The index `i` is encoded in unary as \
    `0^i ¢` instead of the binary `β(i)¢` of the source. Here the language is defined directly \
    as the set of words the grammar generates, so the statement is about the computable family \
    `P ↦ pcpCode P` rather than about grammars as input. The linear grammar generating it \
    (`pcpCodeGrammar`) and the grammar-level statement are formalized in the entry \
    `linear-grammar-code-undecidability`."
