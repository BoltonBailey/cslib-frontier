/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.DollarPad

/-! # Collected results: Yu's Example 4.3 fails -/

register_result "dollar-pad-example-fails" where
  title := "Yu's L$ need not satisfy pumping in context: Example 4.3 fails for nonprime lengths"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Example 4.3",
      locator := "Vol. 1, Ch. 2, §4.1, p. 85" }
  ]
  theorems := [
    Cslib.ForMathlib.Language.not_pumping_in_context_dollarPad_nonPrimeLength,
    Cslib.ForMathlib.Language.not_isRegular_nonPrimeLength,
    Cslib.ForMathlib.Language.IsRegular.of_dollarPad
  ]
  corollaries := [
    Cslib.ForMathlib.Language.mem_dollarPad_dollarSep_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by t5-rev-16690 at commit f6858ab606 \
    against Yu1997 §1, p. 43 and §4.1, pp. 83–86 (Lemma 4.2 and Example 4.3, p. 85), \
    confirming the refutation of Example 4.3's pumping claim; \
    https://github.com/cslib-community/cslib-frontier/pull/16690#issuecomment-7676933185; agent \
    review is not human review."
  scope := "Yu's L$ for L ⊆ Σ* is the language over Option α (none as the fresh letter $) of \
    the words $⁺a₁$⁺⋯$⁺aₘ$⁺ with a₁⋯aₘ ∈ L and the words $⁺x₁$⁺⋯$⁺xₙ$⁺ with some |xᵢ| ≠ 1. \
    Example 4.3 claims that for every nonregular L, L$ is nonregular and satisfies Lemma 4.2's \
    pumping-in-context condition (with k = 3). The nonregularity holds (L$ regular implies L \
    regular, via a DFA reading $a₁$⋯$aₘ$). The pumping claim fails: for the nonregular unary \
    nonprime-length language L₀, its padding L₀$ fails the context pumping property. \
    Yu only argues the implication from u w v ∈ L$; the converse fails on $a$a⋯$a$ with a prime \
    number of letters."
