/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.NFAMatrix

/-! # Collected results: matrix representation of NFA -/

register_result "nfa-matrix-representation" where
  title := "Matrix representation of NFA: w ∈ L(A) iff π h(w) ξ = 1 over the Boolean semiring"
  topic := "automata theory"
  sources := [
    { paper := Yu1997,
      theorem := "Theorem 2.5",
      locator := "Vol. 1, Ch. 2, §2.2, p. 54" }
  ]
  theorems := [
    Cslib.ForMathlib.NFA.mem_accepts_iff_matrix
  ]
  corollaries := [
    Cslib.ForMathlib.NFA.mem_accepts_iff_series,
    Cslib.ForMathlib.NFA.toRep_tail_eq_one_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by t5-rev-16629-r2 at commit b90de8f9b1 \
    against Yu1997 §2.2, p. 54 (NNFA, matrix representation, Theorem 2.5) and the chapter \
    references, p. 110 ([107]); \
    https://github.com/cslib-community/cslib-frontier/pull/16629#issuecomment-7675379999; agent \
    review is not human review."
  scope := "NNFA (NFA with a set of start states) are Mathlib's NFA over a finite state type. \
    Cslib.ForMathlib.NFA.toRep packages the start vector π, the transition matrices h(a) and the \
    final vector ξ as a linear representation (Cslib.Automata.Weighted.Rep) over the two-element \
    Boolean semiring (Cslib.Automata.Weighted.BoolSemiring), as in the chapter. The headline \
    states π h(w) ξ = 1 with h(w) the product of the h(a) along w (h(λ) = I); equivalently the \
    series of Cslib.ForMathlib.NFA.toRep is 1 at w (Cslib.ForMathlib.NFA.mem_accepts_iff_series). \
    The chapter cites [107] (Salomaa, Jewels of Formal Language Theory) without proof."
