/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.Inversion.Markov

/-!
# Markov's inversion-complexity theorem
-/

register_result "markov-inversion-complexity" where
  title := "The minimum number of NOT gates for a Boolean system is ⌈log₂ (d + 1)⌉"
  topic := "circuit complexity"
  sources := [
    { paper := Jukna2012,
      theorem := "Theorem 10.5 and Remark 10.6",
      locator := "§10.2, printed pp. 289–290 (with the p. 290 erratum); bool-V7.pdf pp. 283–284 \
        (PDF pp. 290–291)" },
    { paper := Markov1963,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Circuits.Boolean.exists_computes_notCost_le_iff,
    Cslib.Circuits.Boolean.ecomplexityFrom_notCost_eq_clog,
    Cslib.Circuits.Boolean.exists_computes_notCost_eq_clog
  ]
  review := .agentReviewed
  reviewNote := "source-reviewer-425b-lupanov checked Jukna2012 §10.2 (Theorem 10.5 and Remark \
    10.6, bool-V7.pdf pp. 283–284, TOC.pdf p. 289, misprints-BFC.html p. 290 erratum) against \
    the unchanged headline statements and opened definitions at fb36b82df2aa in PR #7687; \
    Markov1963 internal locators remain unverified."
  scope := "For every finite n and m and every target : BitString n → BitString m, the native \
    acyclic AND/OR/NOT/constant circuit model with shared gates has a circuit of NOT cost at \
    most k iff decrease target < 2^k. Its existing ecomplexityFrom with identity sources and \
    notCost equals Nat.clog 2 (decrease target + 1), and the bound is attained. AND, OR \
    and constants have cost zero. The lower argument counts shared NOT gates once; the upper \
    argument constructs circuits by halving the canonical chain-decrease rank. Relative to \
    Jukna2012 §10.2 (shared circuits over {∧, ∨, ¬} counting NOT gates I(F), with the p. 290 \
    erratum correcting d(f) = 2^{I(f)} - 1 to I(f) = ⌈log₂(d(f) + 1)⌉ and Remark 10.6 extending \
    to multi-output operators F : {0, 1}^n → {0, 1}^m), Boolean.signature also includes free \
    constant gates (for I(F) = 0, realizing constant monotone functions with 0 negations, \
    matching d(F) = 0 ↔ I(F) = 0; for n ≥ 1 and I(F) ≥ 1, constants are derivable from a \
    negated input), and the formal theorem also covers n = 0 and m = 0. A decrease is a \
    transition at which some output changes true to false, and the maximum is formally attained \
    on a nonempty strictly increasing input chain. No randomness or extra hypotheses occur."
