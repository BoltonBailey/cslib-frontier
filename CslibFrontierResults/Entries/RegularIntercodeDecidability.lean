/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularIntercode

/-!
# Collected results: deciding intercodes of index `n` for regular languages
-/

register_result "regular-intercode-decidability" where
  title := "Decidability of intercodes of index n for regular languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_inter_n, L regular)",
      locator := "Vol. 1, Ch. 8, §9, p. 576; class defined on p. 554" }
  ]
  theorems := [
    Cslib.Language.isIntercode_accepts_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-source-19807 at commit \
    28a1600b08 against JurgensenKonstantinidis1997 (first edition, Vol. 1, Ch. 8, printed \
    pp. 516, 522, 554–555 and 576; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/19807#pullrequestreview-6432775745; \
    agent review, not human review."
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, and every n (including n = 0; the source takes \
    n ≥ 1, p. 516), the computable instance \
    Cslib.Language.instDecidableIsIntercodeAccepts decides IsIntercode n M.accepts \
    (condition C_inter_n of p. 554 on X⁺, with [] ∉ K). The procedure checks M.start ∉ M.accept \
    and the emptiness of an explicit DFA over α × Bool × Bool whose flags guess the two \
    factorizations u₁⋯uₙ₊₁ = w₁ v₁⋯vₙ w₂ (isIntercode_accepts_iff), i.e. emptiness of \
    K^{n+1} ∩ X⁺KⁿX⁺; it is not taken from the source, which cites [125] and gives no \
    procedure. The row's undecidability entry for linear languages ([61]) is the separate \
    entry linear-grammar-intercode-undecidability (over the marked alphabets α ⊕ Mark). Not \
    formalized: the regular-language entry of the separate row L_inter (intercodes of some \
    index; decidable for regular languages by [61]). The source assumes an alphabet with \
    |X| > 1 (p. 522); the result here holds for every finite alphabet."
