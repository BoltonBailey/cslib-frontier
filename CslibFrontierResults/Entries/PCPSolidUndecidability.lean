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
# Collected results: solid-code undecidability for a PCP-indexed language (reduction step)
-/

register_result "pcp-solid-code-undecidability" where
  title := "Solid-code undecidability for a PCP-indexed language (reduction step)"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "proof sketch of Theorem 9.5 (PCP reduction step for solid codes)",
      locator := "Section 9, pp. 581–582" }
  ]
  theorems := [
    Cslib.Language.PCPCode.not_computablePred_isSolid_pcpSolidLanguage
  ]
  corollaries := [
    Cslib.Language.PCPCode.isSolid_pcpSolidLanguage_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19460 at commit \
    cf090ec44b against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 528, 555, 581–582 and 586; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19460#pullrequestreview-6430865403; \
    agent review, not human review."
  scope := "Formalizes only the PCP-indexed reduction step for solid codes in the proof sketch \
    of Theorem 9.5, not the grammar-level theorem. For a PCP instance `P : List (Domino α)`, \
    `pcpSolidLanguage P` over `α ⊕ Mark` consists of the words `#β(i_{m-1})¢ ⋯ β(i_0)¢ \
    u_{i_0} ⋯ u_{i_{m-1}} %` and `##β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} %%` for \
    `m ≥ 1`, the construction displayed on p. 582 with a fresh letter `%`. It is a solid code \
    (`IsSolid`: no empty word, infix-free, overlap-free, as in Section 6 and p. 586) iff `P` has \
    no solution; with `not_computablePred_solvable`, being a solid code is not a computable \
    predicate of instances over an alphabet with two distinct letters. Deviations: the index \
    `i` is encoded in unary as `0^i ¢` instead of the binary `β(i)`, and the separator `$` \
    after `β(i_0)` on p. 582 is the `¢` of that encoding. Here the language is defined directly \
    as the set of words, so the statement is about the computable family \
    `P ↦ pcpSolidLanguage P` rather than about grammars as input. The linear grammar generating \
    it (`pcpSolidGrammar`) and the grammar-level statement are formalized in the entry \
    `linear-grammar-prefix-suffix-solid-code-undecidability`."
