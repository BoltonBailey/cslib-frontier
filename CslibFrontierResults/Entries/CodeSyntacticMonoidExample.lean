/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.SyntacticClass
import CslibFrontier.Computability.Languages.Code.SyntacticMonoidExample

/-!
# Collected results: the syntactic monoid of `{0ⁿ1ⁿ2ⁿ}`
-/

register_result "syntactic-monoid-example-8-1" where
  title := "The syntactic monoid of the infix code {0ⁿ1ⁿ2ⁿ | n ≥ 1}"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Example 8.1",
      locator := "Section 8, p. 568" }
  ]
  theorems := [
    Cslib.Language.syntacticMonoid_zeroOneTwoBlocks
  ]
  corollaries := [
    Cslib.Language.isInfixFree_zeroOneTwoBlocks,
    Cslib.Language.not_isRegular_zeroOneTwoBlocks,
    Cslib.Language.infinite_syntacticMonoid_zeroOneTwoBlocks,
    Cslib.Language.IsInfixFree.syntacticMonoid_conditions,
    Cslib.Language.homSyntacticMonoid_eq_iff_forall_not_mem
  ]
  review := .agentReviewed
  reviewNote := "Separate-context agent primary-source check by claude-source-22169 at commit \
    63e9aadbf8 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed pp. 516, \
    567 and 568 from rendered page images; scan SHA-256 10c9ada5…a83bab): \
    https://github.com/cslib-community/cslib-frontier/pull/22169#issuecomment-8049977869; agent \
    review, not human review."
  scope := "For `X = {0, 1, 2}` (as `Fin 3`) and `L = {0ⁿ1ⁿ2ⁿ | n ≥ 1}`, proves every claim of \
    Example 8.1: `L` is an infix code; `L` is not regular (via the existing proof that it is \
    not context-free), so `syn L` is infinite; `021` lies in the residue `W_L`, which is a \
    syntactic class and the zero of `syn L`; `{λ}` is a syntactic class and `syn L \\ {1}` is a \
    subsemigroup; `L` is the class `c` of `012`, `c` is disjunctive, `1 ≠ c ≠ 0`, \
    `c = x c y → x = y = 1`, `c` is an annihilator, and the core of `syn L` is `{c, 0}`, so \
    every ideal other than `{0}` contains `c`. The structural part is proved for every infix \
    code of nonempty words (`IsInfixFree.syntacticMonoid_conditions`), and a nonempty residue \
    is shown to be a syntactic class for every language. The remark after the example that \
    these properties characterize syntactic monoids of infix codes (ref. [101]) is only \
    cited; Theorem 8.1 for infix codes is in `syntactic-monoids-of-infix-code-classes`."
