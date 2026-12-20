/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularOutfix

/-!
# Collected results: deciding bifix and outfix codes for regular languages
-/

register_result "regular-bifix-outfix-decidability" where
  title := "Decidability of bifix and outfix codes for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (bifix and outfix rows, regular languages)",
      locator := "Vol. 1, Ch. 8, §9, p. 576" }
  ]
  theorems := [
    Cslib.Language.isOutfixFree_accepts_iff
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instances \
    Cslib.Language.instDecidableIsBiprefixAccepts and \
    Cslib.Language.instDecidableIsOutfixFreeAccepts decide IsBiprefix M.accepts and IsOutfixFree \
    M.accepts. Bifix decidability is the conjunction of the prefix and suffix procedures of \
    regular-prefix-suffix-infix-decidability. Outfix-freeness goes through \
    isOutfixFree_accepts_iff, a state-reachability condition on M and on the product M.inter M; \
    the formalization does not construct automata for the table's language conditions. The \
    table's entries for other language classes, including the linear languages, are not \
    formalized. The language may contain the empty word, which the table excludes by assuming \
    L ⊆ X⁺ (equivalently M.start ∉ M.accept); both Lean predicates admit the singleton \
    empty-word language. The source assumes an alphabet with |X| > 1 (p. 522); the results \
    here hold for every finite alphabet, including empty and unary ones."
