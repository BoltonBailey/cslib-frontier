/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.ControlledGrammar.KGrammar
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# Collected results: `k`-grammars
-/

register_result "k-grammars-three-grammar-generates-anbncn" where
  title := "k-grammars: a 1-grammar is context-free, and G₁₂ as a 3-grammar generates the \
    non-context-free language {aⁿbⁿcⁿ | n ≥ 1}"
  topic := "formal languages"
  sources := [
    { paper := DassowPaunSalomaa1997,
      theorem := "Definition 2.10 and Example 2.12",
      locator := "Section 2.3, pp. 126–127" }
  ]
  theorems := [
    Cslib.Language.kLanguage_g12_three,
    Cslib.Language.kLanguage_one,
    Cslib.Language.not_isContextFree_kLanguage_g12_three
  ]
  corollaries := [
    Cslib.Language.kRewrites_one_iff,
    Cslib.Language.kProduces_one_iff,
    Cslib.Language.KRewrites.le_nonterminalCount,
    Cslib.Language.not_isContextFree_anbncn
  ]
  review := .recorded
  scope := "A k-grammar is a Mathlib ContextFreeGrammar whose derivation steps rewrite the \
    axiom by one production, or rewrite exactly k nonterminal occurrences in parallel, each by \
    some production (KRewrites). Proves that 1-grammars generate their context-free languages \
    and the 3-grammar case of Example 2.12: S → ABC, A → aA | a, B → bB | b, C → cC | c \
    generates {aⁿbⁿcⁿ | n ≥ 1}; the mixed steps (some of A, B, C continue, others stop) lead to \
    blocked forms. When b differs from both a and c, mapping a and c to the same letter \
    reduces non-context-freeness to the Bar-Hillel argument for the two-letter language. \
    The 2-grammar and k ≥ 4 cases of the example and Theorems 2.10–2.11 are open in #9974."
